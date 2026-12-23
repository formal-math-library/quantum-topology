import Canon.Lemmas.MainEquivalence.Parabolic.BorelOfParabolic
import Canon.MainEquivalence.UniversalSection

/-!
# The contraction of a Borel subgroup onto that of a Levi subgroup

A dominant cocharacter contracts a Borel subgroup `B`. Let `M` be the centraliser of the
cocharacter. The contraction does not move the points of the Borel subgroup `B ∩ M` of `M`, and for
the parameter `0` it is the projection of `B` onto `B ∩ M`.

## Main results

* `MainEquivalence.Contraction.act_eq`: a contraction is known from its cocharacter.
* `MainEquivalence.exists_borelToLevi`: the maps between the Borel subgroups of `G` and `M`, and the
  contractions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsTheory.BunPicard Opposite PositiveGradedBialgebra
open SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

/-- A contraction of an affine group is known from its cocharacter. -/
theorem Contraction.act_eq {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {c c' : Contraction ((Spec (.of H)).asOver (Spec (.of k)))}
    (h : c.cocharacter = c'.cocharacter) : c.act = c'.act := by
  let e := specTensorIso (k := k) (AddMonoidAlgebra k ℕ) H
  let j : AddMonoidAlgebra k ℕ →ₐ[k] AddMonoidAlgebra k ℤ :=
    AddMonoidAlgebra.mapDomainAlgHom k k (Nat.castAddMonoidHom ℤ)
  let i : AddMonoidAlgebra k ℕ ⊗[k] H →ₐ[k] AddMonoidAlgebra k ℤ ⊗[k] H :=
    Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp j)
      Algebra.TensorProduct.includeRight fun _ _ => Commute.all _ _
  have hi : Function.Injective i := by
    have h : i.toLinearMap = j.toLinearMap.rTensor H := by
      ext
      simp [i]
    have hj : Function.Injective j := AddMonoidAlgebra.mapDomain_injective Nat.cast_injective
    exact fun x y hxy => Module.Flat.rTensor_preserves_injective_linearMap (M := H) j.toLinearMap hj
      ((LinearMap.congr_fun h x).symm.trans (Eq.trans hxy (LinearMap.congr_fun h y)))
  let u : (Spec (.of (AddMonoidAlgebra k ℤ ⊗[k] H))).asOver (Spec (.of k)) ⟶ lineUnits k :=
    algHomEquivSpec (Algebra.TensorProduct.includeLeft : AddMonoidAlgebra k ℤ →ₐ[k] _ ⊗[k] H)
  let p : (Spec (.of (AddMonoidAlgebra k ℤ ⊗[k] H))).asOver (Spec (.of k)) ⟶
      (Spec (.of H)).asOver (Spec (.of k)) :=
    algHomEquivSpec (Algebra.TensorProduct.includeRight : H →ₐ[k] AddMonoidAlgebra k ℤ ⊗[k] H)
  have key (c : Contraction ((Spec (.of H)).asOver (Spec (.of k)))) :
      algHomEquivSpec i ≫ e.hom ≫ c.act = lift (u ≫ lineUnitsInclusion k) p ≫ c.act := by
    rw [← Category.assoc]
    exact congrArg (· ≫ c.act) ((algHomEquivSpec_lift_comp_specTensorIso _ _).trans
      (congrArg (lift · _) (algHomEquivSpec_comp _ _)))
  obtain ⟨f, hf⟩ := algHomEquivSpec.surjective (e.hom ≫ c.act)
  obtain ⟨f', hf'⟩ := algHomEquivSpec.surjective (e.hom ≫ c'.act)
  rw [← cancel_epi e.hom, ← hf, ← hf']
  refine congrArg algHomEquivSpec (AlgHom.ext fun a => hi ?_)
  refine DFunLike.congr_fun (f := i.comp f) (g := i.comp f') (algHomEquivSpec.injective ?_) a
  rw [algHomEquivSpec_comp, algHomEquivSpec_comp, hf, hf', key, key, c.units_act, c'.units_act, h]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The trivial contraction of the Borel subgroup of a Levi subgroup. -/
def leviContraction (hH : IsReductive k H) (P : BorelTorus k H Λ) (l : Λ →+ ℤ) :
    Contraction (leviBorelTorus hH P l).borelGroup :=
  attractorContraction (eq_bot_mono (attractorIdeal_le_fixedIdeal _ l)
    (fixedIdeal_leviBorelTorus P hH))

section Compatible

variable (hH : IsReductive k H) {P : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : P.IsDominant l)
  {c : Contraction P.borelGroup} (hc : c.cocharacter =
    groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp P.torusRestriction))

include hl hc

/-- The contraction does not move the Borel subgroup of the Levi subgroup. -/
theorem isCompatible_leviContraction :
    (leviContraction hH P l).IsCompatible c (groupMap (leviBorelInclusion P hH l)) := by
  let hB := attractorIdeal_torusRestriction hH P hl
  refine ⟨?_, ?_⟩
  · rw [hc]
    exact (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec
      (Ideal.Quotient.algHom_ext k (AlgHom.ext fun x => rfl)))
  rw [Contraction.act_eq (c' := attractorContraction hB) hc]
  refine (congrArg (· ≫ _) (contractionAct_eq_snd (fixedIdeal_leviBorelTorus P hH))).trans ?_
  refine hom_ext_affinePoints fun R _ _ w => ?_
  obtain ⟨δ, hδ⟩ := algHomEquivSpec.surjective (w ≫ fst _ _)
  obtain ⟨f, hf⟩ := algHomEquivSpec.surjective (w ≫ snd _ _)
  have hw : w = lift (algHomEquivSpec δ) (algHomEquivSpec f) :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, hδ]) (by rw [lift_snd, hf])
  let g := Points.comap (leviBorelInclusion P hH l) (Points.ofAlgHom k _ f)
  have hg : contractPoint hB (δ (AddMonoidAlgebra.single 1 1)) g = g :=
    Points.toAlgHom_injective <| AlgHom.toLinearMap_injective <|
      linearMap_ext_grading (innerAction P.torusRestriction) fun x b hb => by
        refine (pointHom_contractPoint hB _ g hb).trans ?_
        by_cases hx : l x = 0
        · rw [hx, Int.toNat_zero, pow_zero, one_mul]
          rfl
        have hb' : leviBorelInclusion P hH l b ∈
            (innerAction (leviBorelTorus hH P l).torusRestriction).grading x :=
          map_mem_grading (s := .id Λ) (by
            rw [AddMonoidAlgebra.mapDomainBialgHom_id]
            exact BialgHom.ext fun b => by
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
              rfl) hb
        have h : leviBorelInclusion P hH l b = 0 :=
          (fixedIdeal_leviBorelTorus P hH).le (Ideal.subset_span ⟨x, hx, hb'⟩)
        have h' : pointHom g b = 0 := (congrArg f h).trans (map_zero f)
        exact (congrArg (_ * ·) h').trans ((mul_zero _).trans h'.symm)
  rw [hw, lift_snd_assoc, lift_whiskerLeft_assoc, ← algHomEquivSpec_comp]
  exact ((lift_contractionAct hB δ g).trans (congrArg (fun g => algHomEquivSpec (pointHom g))
    hg)).symm

/-- **For the parameter `0`** the contraction is the projection onto the Levi subgroup. -/
theorem lift_lineFunction_zero_act {A : CommAlgCat.{u} k}
    (p : (algSpec (.of k)).obj (op A) ⟶ P.borelGroup) :
    lift (lineFunction (0 : A)) p ≫ c.act =
      p ≫ groupMap (leviBorelProjection P hH hl) ≫ groupMap (leviBorelInclusion P hH l) := by
  let hB := attractorIdeal_torusRestriction hH P hl
  rw [Contraction.act_eq (c' := attractorContraction hB) hc]
  obtain ⟨f, rfl⟩ := algHomEquivSpec.surjective p
  have h : AddMonoidAlgebra.lift k A ℕ (powersHom A 0) (AddMonoidAlgebra.single 1 1) = 0 := by
    simp
  refine (lift_contractionAct hB (AddMonoidAlgebra.lift k A ℕ (powersHom A 0))
    (Points.ofAlgHom k _ f)).trans ?_
  rw [h, ← algHomEquivSpec_comp]
  refine Eq.trans (congrArg algHomEquivSpec (Ideal.Quotient.algHom_ext k (AlgHom.ext fun x => ?_)))
    (algHomEquivSpec_comp f _)
  exact (pointHom_leviHom P ((attractorIdeal_le_borel_iff hH P l).2 hl) hB
    (Points.ofAlgHom k _ f) x).symm

end Compatible

/-- **The Borel subgroup of a parabolic subgroup** is the inverse image of that of the Levi
subgroup. -/
theorem exists_borelToLevi (hH : IsReductive k H) (P : BorelTorus k H Λ) {l : Λ →+ ℤ}
    (hl : P.IsDominant l) :
    ∃ (a : H ⧸ attractorIdeal (innerAction P.torus) l →ₐc[k] H ⧸ P.borel)
      (q : (H ⧸ fixedIdeal (innerAction P.torus) l) ⧸ (leviBorelTorus hH P l).borel →ₐc[k]
        H ⧸ P.borel)
      (s : H ⧸ P.borel →ₐc[k]
        (H ⧸ fixedIdeal (innerAction P.torus) l) ⧸ (leviBorelTorus hH P l).borel)
      (c₀ : Contraction (leviBorelTorus hH P l).borelGroup),
      groupMap a ≫ parabolicInclusion (innerAction P.torus) l = P.borelInclusion ∧
      IsPullback (groupMap a) (groupMap q) (parabolicToLevi (innerAction P.torus) l)
        (leviBorelTorus hH P l).borelInclusion ∧
      groupMap s ≫ groupMap q = 𝟙 _ ∧ (∀ x : H, s (Ideal.Quotient.mk _ x) =
        Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) ∧
      (∀ c : Contraction P.borelGroup, c.cocharacter =
          groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp P.torusRestriction) →
        c₀.IsCompatible c (groupMap s) ∧
          ∀ {A : CommAlgCat.{u} k} (p : (algSpec (.of k)).obj (op A) ⟶ P.borelGroup),
            lift (lineFunction (0 : A)) p ≫ c.act = p ≫ groupMap q ≫ groupMap s) ∧
      ∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
        {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P l).borel},
        (∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) →
        (∀ f, (leviBorelTorus hH P l).productHom (r' f) = f ⊗ₜ[k] 1) →
          groupMap q ≫ groupMap r' = groupMap r ∧ groupMap s ≫ groupMap r = groupMap r' := by
  have hs (b) := leviBorelInclusion_leviBorelProjection P hH hl b
  refine ⟨_, leviBorelProjection P hH hl, leviBorelInclusion P hH l, leviContraction hH P l,
    (algHomEquivSpec_comp _ _).symm, isPullback_leviBorelProjection P hH hl,
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec (AlgHom.ext hs)).trans
      algHomEquivSpec_id), fun _ => rfl, fun _ hc => ⟨isCompatible_leviContraction hH hl hc,
        lift_lineFunction_zero_act hH hl hc⟩, fun hr hr' => ?_⟩
  have h := leviBorelProjection_apply P hH hl hr hr'
  exact ⟨(algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext h)),
    (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun f =>
      (congrArg (leviBorelInclusion P hH l) (h f).symm).trans (hs _)))⟩

end MainEquivalence
