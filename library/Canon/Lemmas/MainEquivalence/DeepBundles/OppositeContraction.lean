import Canon.Lemmas.MainEquivalence.DeepBundles.ContractedMaps
import Canon.Lemmas.MainEquivalence.NilpotentCone.ContractionFamily
import Canon.MainEquivalence.OppositeLevi

/-!
# The contraction of the opposite attractor

The affine line acts on the attractor of a one-parameter group by endomorphisms that keep the fixed
points.  They do not change the image in the fixed points, and `0` contracts the kernel to `1`.

## Main results

* `MainEquivalence.exists_isHomFamily_opposite`: the contraction of the opposite attractor as a map
  of schemes.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open DerivedGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (IsHomFamily)
open scoped MonObj

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  (T : CharacterAction k H Λ) (l : Λ →+ ℤ)

/-- The attractor is a closed subgroup. -/
instance mono_parabolicInclusion : Mono (parabolicInclusion T l) := by
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk (attractorIdeal T l))) Ideal.Quotient.mk_surjective
  have : Mono (parabolicInclusion T l).left := inferInstanceAs (Mono (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (attractorIdeal T l)))))
  exact Over.mono_of_mono_left _

/-- **The action of the affine line** on the attractor, as a map of schemes. -/
theorem exists_isHomFamily_parabolicGroup :
    ∃ κ : (Spec (.of (Polynomial k))).asOver (Spec (.of k)) ⊗ parabolicGroup T l ⟶
        parabolicGroup T l, IsHomFamily κ ∧
      ∀ {R : Type u} [CommRing R] [Algebra k R] (δ : Polynomial k →ₐ[k] R)
        (g : Points k (H ⧸ attractorIdeal T l) R),
          lift (algHomEquivSpec δ) (algHomEquivSpec (pointHom g)) ≫ κ =
            algHomEquivSpec (pointHom (contract T l (δ Polynomial.X) g)) := by
  let φ := Ideal.Quotient.liftₐ (attractorIdeal T l)
    (contractionFamilyHom T l (Polynomial.X : Polynomial k)) fun a ha =>
      (congrArg (Polynomial.eval₂ _ _) (universalOrbit_eq_zero T l ha)).trans
        (Polynomial.eval₂_zero _ _)
  obtain ⟨κ, h⟩ : ∃ κ, κ ≫ parabolicInclusion T l =
      contractionFamily T l (Polynomial.X : Polynomial k) :=
    ⟨(specTensorIso _ _).inv ≫ algHomEquivSpec φ, by
      rw [Category.assoc, parabolicInclusion, ← algHomEquivSpec_comp]
      rfl⟩
  refine ⟨κ, fun y g g' => ?_, fun δ g => ?_⟩
  · rw [← cancel_mono (parabolicInclusion T l), MonObj.mul_comp]
    simp only [Category.assoc, h]
    exact isHomFamily_contractionFamily T l Polynomial.X y g g'
  · rw [← cancel_mono (parabolicInclusion T l), Category.assoc, h, parabolicInclusion,
      ← algHomEquivSpec_comp]
    exact lift_contractionFamily T l Polynomial.X δ g

section

variable {T l} {κ : (Spec (.of (Polynomial k))).asOver (Spec (.of k)) ⊗ parabolicGroup T l ⟶
    parabolicGroup T l}
  (hκ : ∀ {R : Type u} [CommRing R] [Algebra k R] (δ : Polynomial k →ₐ[k] R)
    (g : Points k (H ⧸ attractorIdeal T l) R),
      lift (algHomEquivSpec δ) (algHomEquivSpec (pointHom g)) ≫ κ =
        algHomEquivSpec (pointHom (contract T l (δ Polynomial.X) g)))
  {V : Over (Spec (CommRingCat.of k))}

include hκ

/-- The action on a family of points is seen on affine points. -/
theorem lift_comp_eq_of_affinePoints {Z : Over (Spec (CommRingCat.of k))}
    {y : V ⟶ (Spec (.of (Polynomial k))).asOver (Spec (.of k))} {g : V ⟶ parabolicGroup T l}
    {r : parabolicGroup T l ⟶ Z} {m : V ⟶ Z}
    (e : ∀ {R : Type u} [CommRing R] [Algebra k R] {w : (Spec (.of R)).asOver (Spec (.of k)) ⟶ V}
      {δ : Polynomial k →ₐ[k] R} {p : Points k (H ⧸ attractorIdeal T l) R},
        algHomEquivSpec δ = w ≫ y → algHomEquivSpec (pointHom p) = w ≫ g →
          algHomEquivSpec (pointHom (contract T l (δ Polynomial.X) p)) ≫ r = w ≫ m) :
    lift y g ≫ κ ≫ r = m := by
  refine hom_ext_affinePoints fun R _ _ w => ?_
  obtain ⟨δ, hδ⟩ := algHomEquivSpec.surjective (w ≫ y)
  obtain ⟨a, ha⟩ := algHomEquivSpec.surjective (w ≫ g)
  let p := Points.ofAlgHom k (H ⧸ attractorIdeal T l) a
  rw [comp_lift_assoc, ← hδ, ← ha, ← e (p := p) hδ ha, ← hκ, Category.assoc]
  rfl

/-- The action does not change the image in the fixed points. -/
theorem lift_comp_parabolicToLevi (y : V ⟶ (Spec (.of (Polynomial k))).asOver (Spec (.of k)))
    (g : V ⟶ parabolicGroup T l) :
    lift y g ≫ κ ≫ parabolicToLevi T l = g ≫ parabolicToLevi T l :=
  lift_comp_eq_of_affinePoints hκ fun {R} _ _ w δ p _ hp => by
    have h : (pointHom (contract T l (δ Polynomial.X) p)).comp
        (leviHom T l : H ⧸ fixedIdeal T l →ₐ[k] H ⧸ attractorIdeal T l) =
          (pointHom p).comp (leviHom T l : H ⧸ fixedIdeal T l →ₐ[k] H ⧸ attractorIdeal T l) :=
      congrArg pointHom (comap_leviHom_contract T l (δ Polynomial.X) p)
    rw [← Category.assoc w, ← hp, parabolicToLevi, ← algHomEquivSpec_comp, h, algHomEquivSpec_comp]

/-- The action of a constant. -/
theorem lift_comp_of_constant {c : k} {y : V ⟶ (Spec (.of k)).asOver (Spec (.of k))}
    {g m : V ⟶ parabolicGroup T l}
    (e : ∀ {R : Type u} [CommRing R] [Algebra k R] {w : (Spec (.of R)).asOver (Spec (.of k)) ⟶ V}
      {p : Points k (H ⧸ attractorIdeal T l) R}, algHomEquivSpec (pointHom p) = w ≫ g →
        algHomEquivSpec (pointHom (contract T l (algebraMap k R c) p)) = w ≫ m) :
    lift (y ≫ algHomEquivSpec (Polynomial.aeval c)) g ≫ κ = m := by
  refine (congrArg (_ ≫ ·) (Category.comp_id κ)).symm.trans
    (lift_comp_eq_of_affinePoints hκ fun {R} _ _ w δ p hδ hp => ?_)
  obtain ⟨ε, hε⟩ := algHomEquivSpec.surjective (w ≫ y)
  rw [← Category.assoc, ← hε, ← algHomEquivSpec_comp] at hδ
  have hX : δ Polynomial.X = algebraMap k R c := by
    rw [algHomEquivSpec.injective hδ]
    exact (congrArg ε (Polynomial.aeval_X _)).trans (ε.commutes c)
  rw [hX, Category.comp_id, e hp]

/-- The constant `0` takes a family of points to its image in the fixed points. -/
theorem lift_comp_of_zero (y : V ⟶ (Spec (.of k)).asOver (Spec (.of k)))
    (g : V ⟶ parabolicGroup T l) :
    lift (y ≫ algHomEquivSpec (Polynomial.aeval (0 : k))) g ≫ κ =
      g ≫ parabolicToLevi T l ≫ leviToParabolic T l :=
  lift_comp_of_constant hκ fun {R} _ _ w p hp => by
    have h : pointHom (contract T l (0 : R) p) = ((pointHom p).comp
        (leviHom T l : H ⧸ fixedIdeal T l →ₐ[k] H ⧸ attractorIdeal T l)).comp
          (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l) :
            H ⧸ attractorIdeal T l →ₐ[k] H ⧸ fixedIdeal T l) :=
      congrArg pointHom (contract_zero_eq T l (attractorIdeal_le_fixedIdeal T l) p)
    rw [map_zero, h, algHomEquivSpec_comp, algHomEquivSpec_comp, hp, Category.assoc, Category.assoc]
    rfl

end

/-- **The contraction of the opposite attractor to the fixed points**, as a map of schemes. -/
theorem exists_isHomFamily_opposite :
    ∃ κ : (algSpec (.of k)).obj (op (.of k (Polynomial k))) ⊗ parabolicGroup T (-l) ⟶
        parabolicGroup T (-l), IsHomFamily κ ∧
      (∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ _) (g : V ⟶ leviGroup T l),
        lift y (g ≫ leviToOpposite T l) ≫ κ = g ≫ leviToOpposite T l) ∧
      (∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ _) (g : V ⟶ parabolicGroup T (-l)),
        g ≫ parabolicToLevi T (-l) = 1 → lift y g ≫ κ ≫ parabolicToLevi T (-l) = 1) ∧
      (∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ (algSpec _).obj (op (.of k k)))
        (g : V ⟶ parabolicGroup T (-l)), g ≫ parabolicToLevi T (-l) = 1 →
          lift (y ≫ (algSpec _).map (CommAlgCat.ofHom (Polynomial.aeval 0)).op) g ≫ κ = 1) ∧
      ∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ (algSpec _).obj (op (.of k k)))
        (g : V ⟶ parabolicGroup T (-l)),
          lift (y ≫ (algSpec _).map (CommAlgCat.ofHom (Polynomial.aeval 1)).op) g ≫ κ = g := by
  obtain ⟨κ, h₁, hκ⟩ := exists_isHomFamily_parabolicGroup T (-l)
  have hc (c : k) : (algSpec (.of k)).map (CommAlgCat.ofHom (Polynomial.aeval c)).op =
      algHomEquivSpec (A := Polynomial k) (T := k) (Polynomial.aeval c) :=
    Over.OverMorphism.ext rfl
  refine ⟨κ, h₁, fun y g => ?_, fun y g hg => ?_, fun y g hg => ?_, fun y g => ?_⟩
  · refine (congrArg (_ ≫ ·) (Category.comp_id κ)).symm.trans
      (lift_comp_eq_of_affinePoints hκ fun {R} _ _ w δ p _ hp => ?_)
    obtain ⟨a, ha⟩ := algHomEquivSpec.surjective (w ≫ g)
    let t := Points.ofAlgHom k (H ⧸ fixedIdeal T l) a
    have e : p = Points.comap (inclusionHom (attractorIdeal_neg_le_fixedIdeal T l)) t :=
      Points.toAlgHom_injective (algHomEquivSpec.injective (hp.trans (by
        rw [← Category.assoc, ← ha, leviToOpposite, ← algHomEquivSpec_comp]
        rfl)))
    rw [e, contract_comap_inclusionHom T (-l) (by simp [fixedIdeal]), ← e, hp, Category.comp_id]
  · exact (lift_comp_parabolicToLevi hκ y g).trans hg
  · rw [hc]
    exact (lift_comp_of_zero hκ y g).trans (by rw [reassoc_of% hg, MonObj.one_comp])
  · rw [hc]
    exact lift_comp_of_constant hκ fun {R} _ _ w p hp => by rw [map_one, contract_one_left, hp]

end MainEquivalence

end
