import Canon.Lemmas.MainEquivalence.NilpotentCone.ContractionFamily
import Canon.Lemmas.MainEquivalence.NilpotentCone.FamilyInduced
import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.MainEquivalence.BundleClass
import Canon.MainEquivalence.LeviBundle

/-!
# Contraction of bundles to Levi subgroups

A family of homomorphisms `G → G'` over an affine scheme takes a bundle for `G` to a family of
bundles for `G'`, whose members are the bundles induced along the members.  For the contraction of
the attractor `P` of a one-parameter group to the fixed points `M` this family joins the bundle that
a `P`-bundle induces with the bundle that its `M`-bundle induces.

## Main results

* `ClassicalLanglands.BunPoint.exists_forall_hom_inducedFunctor`: families of induced bundles.
* `MainEquivalence.sameClass_leviBundle_of_parabolic`: the contraction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor LanglandsTheory.BunPicard

namespace ClassicalLanglands.BunPoint

variable {k : Type u} [Field k] {D : CommAlgCat.{u} k} {X G G' : Over (Spec (CommRingCat.of k))}
  [GrpObj G] [GrpObj G'] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- **A family of homomorphisms gives a family of induced bundles**: its member at a point `e` is
induced along the member `π` of the family at `e`. -/
theorem exists_forall_hom_inducedFunctor {c : (algSpec (.of k)).obj (op D) ⊗ G ⟶ G'}
    (hc : IsHomFamily c) (F : BunPoint X G) (a : F.algebra ⟶ D) :
    ∃ E : BunPoint X G', E.algebra = D ∧ ∀ (π : G ⟶ G') [IsMonHom π] (e : D ⟶ F.algebra),
      a ≫ e = 𝟙 _ → (∀ {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ (algSpec _).obj (op F.algebra))
        (g : V ⟶ G), lift (y ≫ (algSpec _).map e.op) g ≫ c = g ≫ π) →
      Nonempty (E ⟶ (inducedFunctor X π).obj F) := by
  let F' := F.torsor.pullback (X ◁ (algSpec (CommRingCat.of k)).map a.op)
  obtain ⟨T, ⟨t⟩⟩ := exists_familyMap hc (snd X ((algSpec (CommRingCat.of k)).obj (op D))) F'
  refine ⟨⟨D, T⟩, rfl, fun π _ e he h => ?_⟩
  let f := X ◁ (algSpec (CommRingCat.of k)).map e.op
  have hf : f ≫ X ◁ (algSpec (CommRingCat.of k)).map a.op = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← Functor.map_comp, ← op_comp, he, op_id,
      CategoryTheory.Functor.map_id, whiskerLeft_id]
  let s : MapOver f F.torsor F' := (MapOver.ofPullback F.torsor _).lift (.idMap F.torsor rfl) f hf
  have hw : s.hom ≫ F'.proj = F.torsor.proj ≫ f := s.isPullback.w
  have hs : (s.hom ≫ t.hom) ≫ T.proj = F.torsor.proj ≫ f := by
    rw [Category.assoc, t.hom_proj, Category.comp_id, hw]
  have hs' : F.torsor.act ≫ s.hom ≫ t.hom =
      lift (fst F.torsor.tot G ≫ s.hom ≫ t.hom) (snd F.torsor.tot G ≫ π) ≫ T.act := by
    rw [reassoc_of% s.act_hom, t.lift_hom, ← h (fst _ _ ≫ F.torsor.proj ≫ snd _ _)]
    simp only [Category.assoc, reassoc_of% hw, f, whiskerLeft_snd]
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc π (toInducedAlong π F.torsor)
    (toInducedAlong_proj _ _) (act_toInducedAlong _ _) _ hs hs'
  exact ⟨⟨e, ⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩⟩⟩

end ClassicalLanglands.BunPoint

namespace MainEquivalence

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic LanglandsSpectral ClassicalLanglands

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {T : CharacterAction k H Λ} {l : Λ →+ ℤ}

/-- The member of the family of contractions at `s`, from its values on points. -/
theorem lift_contractionFamily_eq {R D : Type u} [CommRing R] [Algebra k R] [CommRing D]
    [Algebra k D] {s : k} {t : D} {e : D →ₐ[k] R} (he : e t = algebraMap k R s)
    {φ : H →ₐ[k] H ⧸ attractorIdeal T l}
    (hφ : ∀ {S : Type u} [CommRing S] [Algebra k S] (g : Points k (H ⧸ attractorIdeal T l) S) a,
      pointHom (contract T l (algebraMap k S s) g) (Ideal.Quotient.mk _ a) = pointHom g (φ a))
    {V : Over (Spec (CommRingCat.of k))} (y : V ⟶ (Spec (.of R)).asOver (Spec (.of k)))
    (g : V ⟶ parabolicGroup T l) :
    lift (y ≫ algHomEquivSpec e) g ≫ contractionFamily T l t = g ≫ algHomEquivSpec φ := by
  refine hom_ext_affinePoints fun S _ _ w => ?_
  obtain ⟨δ, hδ⟩ := algHomEquivSpec.surjective (w ≫ y)
  obtain ⟨a, ha⟩ := algHomEquivSpec.surjective (w ≫ g)
  have h := lift_contractionFamily T l t (δ.comp e) (Points.ofAlgHom k _ a)
  have hs : (δ.comp e) t = algebraMap k S s := (congrArg δ he).trans (δ.commutes s)
  rw [comp_lift_assoc, reassoc_of% hδ.symm, ← ha, ← algHomEquivSpec_comp]
  refine h.trans ?_
  rw [hs, reassoc_of% ha.symm, ← algHomEquivSpec_comp]
  exact congrArg algHomEquivSpec (AlgHom.ext fun b => hφ _ b)

variable [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {X : Over (Spec (CommRingCat.of k))}

variable (T l) in
/-- The projection of the attractor to the fixed points, as a map to the group. -/
abbrev parabolicLimit : parabolicGroup T l ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
  parabolicToLevi T l ≫ leviToParabolic T l ≫ parabolicInclusion T l

/-- The contraction joins the bundles induced along the projection and along the inclusion. -/
theorem joined_parabolicLimit {F : BunPoint X (parabolicGroup T l)}
    (hF : Function.Bijective (algebraMap k F.algebra)) :
    ((inducedFunctor X (parabolicLimit T l)).obj F).Joined
      ((inducedFunctor X (parabolicInclusion T l)).obj F) := by
  let a : F.algebra ⟶ CommAlgCat.of k (Polynomial k) := CommAlgCat.ofHom
    ((Algebra.ofId k _).comp (AlgEquiv.ofBijective (Algebra.ofId k F.algebra) hF).symm.toAlgHom)
  let e (s : k) : CommAlgCat.of k (Polynomial k) ⟶ F.algebra :=
    CommAlgCat.ofHom (Polynomial.aeval (algebraMap k F.algebra s))
  have he (s : k) : a ≫ e s = 𝟙 _ := by
    ext b
    obtain ⟨c, rfl⟩ := hF.2 b
    exact (a ≫ e s).hom.commutes c
  obtain ⟨E, hE, h⟩ := BunPoint.exists_forall_hom_inducedFunctor
    (isHomFamily_contractionFamily T l (Polynomial.X : Polynomial k)) F a
  have m₁ := h (parabolicInclusion T l) (e 1) (he 1) fun y g =>
    lift_contractionFamily_eq (s := 1) (Polynomial.aeval_X _)
      (fun g a => by rw [map_one, contract_one_left]; rfl) y g
  have m₀ := h (parabolicLimit T l) (e 0) (he 0) fun y g => by
    rw [parabolicLimit, parabolicToLevi, leviToParabolic, parabolicInclusion,
      ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    exact lift_contractionFamily_eq (s := 0) (Polynomial.aeval_X _)
      (fun g a => by rw [map_zero]; exact (pointHom_leviAlgHom T l g a).symm) y g
  have hD : IsDomain E.algebra ∧ Algebra.FiniteType k E.algebra := by
    rw [hE]
    exact ⟨inferInstanceAs (IsDomain (Polynomial k)),
      inferInstanceAs (Algebra.FiniteType k (Polynomial k))⟩
  exact ⟨hF, hF, E, hD.1, hD.2, m₀, m₁⟩

/-- **Contraction to the Levi quotient.** A bundle that comes from the attractor is of one class
with the bundle that its Levi quotient induces. -/
theorem sameClass_leviBundle_of_parabolic [Algebra.FiniteType k H]
    {F : BunPoint X (parabolicGroup T l)} (hF : Function.Bijective (algebraMap k F.algebra)) :
    (leviBundle ((inducedFunctor X (parabolicToLevi T l)).obj F)).SameClass
      ((inducedFunctor X (parabolicInclusion T l)).obj F) := by
  obtain ⟨c₁⟩ := SatakeTheory.Tori.nonempty_bunStackMap_comp X (leviToParabolic T l)
    (parabolicInclusion T l)
  obtain ⟨c₂⟩ := SatakeTheory.Tori.nonempty_bunStackMap_comp X (parabolicToLevi T l)
    (leviToParabolic T l ≫ parabolicInclusion T l)
  let m : leviBundle ((inducedFunctor X (parabolicToLevi T l)).obj F) ⟶
    (inducedFunctor X (parabolicLimit T l)).obj F := c₁.app _ ≫ c₂.app F
  have h := joined_parabolicLimit hF
  refine (BunPoint.joined_of_hom ?_ h.1 m).sameClass.trans h.sameClass
  dsimp only [leviBundle, LanglandsTheory.BunPicard.inducedFunctor]
  exact hF

end MainEquivalence
