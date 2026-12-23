import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyPrestack
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.VacuumChart.Scaling
import Canon.Lemmas.SatakeTheory.VacuumChart.SmoothLocus

/-!
# The locus where a family is submersive lifts along thickenings

Families lift along square-zero thickenings where they are submersive. This locus is stable under
actions of the multiplicative group.

## Main results

* `SatakeTheory.CoarseFunctor.hasInfinitesimalLifting_of_mem_smoothIdeal`
* `SatakeTheory.CoarseFunctor.exists_mem_smoothIdeal_functionWeight`
-/

noncomputable section

open CategoryTheory TensorProduct RightComodule
open ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (chartFamilies ChartFamily)

universe u

namespace DerivedGeometry.ClassicalPrestack.Scaling

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w : X.obj} (s : Scaling w)

/-- Numbers act by automorphisms. -/
theorem bijective_smul_id (a : kˣ) : Function.Bijective
    (X.p.map (s.smul (Units.map (algebraMap k (X.p.obj w)) a) (𝟙 w))).hom := by
  let u (a : kˣ) : (X.p.obj w)ˣ := Units.map (algebraMap k (X.p.obj w)) a
  have h (a b : kˣ) (hab : a * b = 1) (x : X.p.obj w) :
      (X.p.map (s.smul (u b) (𝟙 w))).hom ((X.p.map (s.smul (u a) (𝟙 w))).hom x) = x := by
    have h₁ : s.smul (u a) (𝟙 w) ≫ s.smul (u b) (𝟙 w) = 𝟙 w := by
      have h₂ (g : w ⟶ w) : Units.map (X.p.map g).hom (u a) = u a :=
        Units.ext ((X.p.map g).hom.commutes _)
      rw [s.smul_comp, h₂, Category.id_comp, ← s.mul_smul, ← map_mul, hab, map_one, s.one_smul]
    simpa using congrArg (fun g ↦ (X.p.map g).hom x) h₁
  exact Function.bijective_iff_has_inverse.2 ⟨_, h a a⁻¹ (mul_inv_cancel a),
    h a⁻¹ a (inv_mul_cancel a)⟩

end DerivedGeometry.ClassicalPrestack.Scaling

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- **Submersive families lift along square-zero thickenings.** -/
theorem IsSubmersive.hasInfinitesimalLifting [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {a : ChartFamily H C} [Algebra.FormallySmooth k a.base]
    (ha : IsSubmersive a.family) : (chartFamilies H C).HasInfinitesimalLifting a := by
  intro (t : ChartFamily H C) (t₀ : ChartFamily H C) (p : t ⟶ t₀) hs hz (f : a ⟶ t₀)
  have hsq : RingHom.ker p.base.hom.toRingHom ^ 2 = ⊥ :=
    eq_bot_iff.2 (pow_two (RingHom.ker p.base.hom.toRingHom) ▸
      Ideal.mul_le.2 fun x hx y ↦ hz x y hx)
  obtain ⟨φ, F, hφ, hF⟩ := ha.exists_lift hμ p.map hs hsq f.map
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at hF
  exact ⟨(⟨CommAlgCat.ofHom φ, F⟩ : a ⟶ t),
    ChartFamily.hom_ext_of_agrees ⟨hφ, hF.1, hF.2.1, hF.2.2⟩⟩

/-- Families lift along square-zero thickenings where they are submersive. -/
theorem hasInfinitesimalLifting_of_mem_smoothIdeal [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {a a' : ChartFamily H C} [Algebra.FormallySmooth k a.base]
    {f : a.base} (hf : f ∈ smoothIdeal a.family) (m : a ⟶ a')
    (e : CommAlgCat.of k (Localization.Away f) ≅ a'.base)
    (hm : m.base = CommAlgCat.ofHom (IsScalarTower.toAlgHom k a.base (Localization.Away f)) ≫
      e.hom) : (chartFamilies H C).HasInfinitesimalLifting a' := by
  let E : Localization.Away f ≃ₐ[k] a'.base := CommAlgCat.algEquivOfIso e
  have hE : m.base.hom.toRingHom = E.toRingEquiv.toRingHom.comp (algebraMap a.base _) :=
    congrArg (fun g ↦ g.hom.toRingHom) hm
  have : Algebra.FormallySmooth a.base (Localization.Away f) := .of_isLocalization (.powers f)
  have : Algebra.FormallySmooth k (Localization.Away f) := .comp k a.base _
  have : Algebra.FormallySmooth k a'.base := .of_equiv E
  have h₁ : m.base.hom.toRingHom.FormallySmooth := hE ▸
    (RingHom.formallySmooth_algebraMap.2 inferInstance).comp (.of_bijective E.bijective)
  refine (isSubmersive_of_isUnit h₁ m.map hf ?_).hasInfinitesimalLifting hμ
  exact (DFunLike.congr_fun hE f).symm ▸ (IsLocalization.Away.algebraMap_isUnit f).map E

/-- The locus where a family is submersive is stable under actions of the multiplicative group: if
it meets the zeros of functions of weights, this is seen by a function of weight zero for all of
several actions that commute. -/
theorem exists_mem_smoothIdeal_functionWeight [Infinite k] [Algebra.FiniteType k H]
    {a : ChartFamily H C} {ι : Type*} [Finite ι]
    {s : ι → ClassicalPrestack.Scaling (X := chartFamilies H C) a}
    (hs : ∀ i j, (s i).Commutes (s j)) {S : Set a.base}
    (hS : ∀ i, ∀ y ∈ S, ∃ n, y ∈ (s i).functionWeight n) {r : a.base}
    (hr : r ∈ smoothIdeal a.family) (hrS : r - 1 ∈ Ideal.span S) :
    ∃ f ∈ smoothIdeal a.family, (∀ i, f ∈ (s i).functionWeight 0) ∧ f - 1 ∈ Ideal.span S :=
  ClassicalPrestack.Scaling.exists_forall_mem_functionWeight_zero hs (fun i t _ hy ↦
    map_mem_smoothIdeal (.of_bijective ((s i).bijective_smul_id t)) (ChartFamily.Map.map _) hy) hS
      rfl hr hrS

end SatakeTheory.CoarseFunctor
