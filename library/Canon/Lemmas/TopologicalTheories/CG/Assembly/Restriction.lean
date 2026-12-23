/-
Values of cocycles on the boundary copies of a bounding pair.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.SurgeryCover
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.CassonGordon.Bordism.CoverValues
import Canon.Knot.CassonGordonSignature

/-!
# Cocycles on the copies of the zero surgery

The complement of the lift carries the first homology of the zero surgery along it.  So cocycles
of two fillings of the surgery that agree on the cycles of the complement agree on all loops of
the surgery; in a bounding pair this is how the character and the degree are matched with those
of other fillings.

## Main results

* `FarTopology.CG.surjective_map_liftMeridian`: the complement carries the first homology.
* `FarTopology.CG.linearCombination_comp_eq`: equality on loops from equality on the complement.
-/

open CategoryTheory AlgebraicTopology Metric SingularHomology
open Knot.IsZeroSurgeryOfLift Knot.CassonGordon
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.CG

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}

/-- **The complement of the lift carries the first homology of the surgery.** -/
theorem surjective_map_liftMeridian (hc : Knot.IsSmoothCyclicBranchedCover n K o p)
    (hN : Knot.IsLiftMeridian K o p oN f μ) : Function.Surjective (integralH1.map f) := by
  obtain ⟨hNc, c₀, hc₀⟩ := hN.exists_surjective_fundamentalGroup hc
  intro y
  obtain ⟨q, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) (f c₀) y
  induction q using Additive.rec with | ofMul q =>
  obtain ⟨q', rfl⟩ := hc₀ q
  induction q' using Quotient.inductionOn with | h l =>
  exact ⟨Hurewicz.loopClass (coeffEquiv.{0} ℤ) c₀
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))),
    (loopClass_path_map f l).symm⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- **Cocycles of two fillings with equal values on the cycles of the complement have equal values
on the cycles of the surgery.** -/
theorem linearCombination_comp_eq (hf : Function.Surjective (integralH1.map f)) {G : Type}
    [AddCommGroup G] {W P : Type} [TopologicalSpace W] [TopologicalSpace P]
    {a : singularCochain W G 1} (ha : a ∈ singularCocyclesB ℤ W G 1) {b : singularCochain P G 1}
    (hb : b ∈ singularCocyclesB ℤ P G 1) {g : C(N, W)} {i : C(N, P)}
    (h : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
      Finsupp.linearCombination ℤ a (chainImage (g.comp f) c) =
        Finsupp.linearCombination ℤ b (chainImage (i.comp f) c))
    {c : singularChain N 1} (hc : singularChainBoundary N 1 c = 0) :
    Finsupp.linearCombination ℤ a (chainImage g c) =
      Finsupp.linearCombination ℤ b (chainImage i c) := by
  obtain ⟨α, hα⟩ := exists_hom_chainClass ha
  obtain ⟨β, hβ⟩ := exists_hom_chainClass hb
  have hp : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
      (e : singularChain X 1), singularChainBoundary X 1 e = 0 →
        singularChainBoundary Y 1 (chainImage φ e) = 0 := fun φ e he => by
    refine (singularChainBoundary_singularChainPush 1 φ e).trans ?_
    rw [he, map_zero]
  rw [← hα _ (hp g c hc), ← hβ _ (hp i c hc), ← map_chainClass_eq g hc, ← map_chainClass_eq i hc]
  obtain ⟨x, hx⟩ := hf (chainClass c)
  rw [← hx]
  obtain ⟨e, he, rfl⟩ := exists_cycleClass ℤ
    (K := singularChainComplexB ℤ ↥((p ⁻¹' K.carrier)ᶜ)) 1 x
  obtain ⟨c', rfl⟩ := (singularChainLinearEquivFinsupp ℤ ↥((p ⁻¹' K.carrier)ᶜ) 1).symm.surjective e
  have hc' : singularChainBoundary ↥((p ⁻¹' K.carrier)ᶜ) 1 c' = 0 := by
    refine Eq.trans ?_ (map_zero (singularChainLinearEquivFinsupp ℤ ↥((p ⁻¹' K.carrier)ᶜ) 0))
    have h1 := LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp
      (X := ↥((p ⁻¹' K.carrier)ᶜ)) 0)
      ((singularChainLinearEquivFinsupp ℤ ↥((p ⁻¹' K.carrier)ᶜ) 1).symm c')
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    exact h1.trans (congrArg _ ((isCycle_succ_iff ℤ
      (K := singularChainComplexB ℤ ↥((p ⁻¹' K.carrier)ᶜ)) 0 _).1 he))
  change α (integralH1.map g (integralH1.map f (chainClass c'))) =
    β (integralH1.map i (integralH1.map f (chainClass c')))
  rw [map_chainClass_eq f hc', map_chainClass_eq g (hp f c' hc'), map_chainClass_eq i (hp f c' hc'),
    hα _ (hp g _ (hp f c' hc')), hβ _ (hp i _ (hp f c' hc'))]
  exact ((congrArg (Finsupp.linearCombination ℤ a) (singularChainPush_comp 1 g f c')).symm.trans
    (h c' hc')).trans (congrArg (Finsupp.linearCombination ℤ b) (singularChainPush_comp 1 i f c'))

end FarTopology.CG
