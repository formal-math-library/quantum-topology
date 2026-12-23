/-
Logarithmic corners need only be checked at vanishing scales.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.HalfSpaceForms
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTreeRestrict

/-!
# Reduction to vanishing scales

Leaving out the clusters with positive scales, admissible coordinates of a tree go smoothly to
coordinates of a smaller tree at which every scale vanishes, with the same positions.  So a form
has logarithmic corners as soon as it has them at vanishing scales.

## Main results

* `QuantisationTheory.BVBFV.isHalfSpaceLogForm_of_eq_zero`: the reduction.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}
  {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {Ω : (P → EuclideanSpace ℝ (Fin (n + 1))) →
    (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}

/-- The pull-back to the coordinates of a tree factors through the tree of some of its clusters. -/
theorem ModelTree.pullbackForm_restrictCoords (𝒯 : ModelTree P wall)
    (p : PointCluster P → Prop) [DecidablePred p] (c : TreeCoords P n) :
    𝒯.pullbackForm Ω c = ((𝒯.restrictNodes p).pullbackForm Ω
      (𝒯.restrictCoords p c)).compContinuousLinearMap (fderiv ℝ (𝒯.restrictCoords p) c) := by
  have hpos : Differentiable ℝ ((𝒯.restrictNodes p).position (n := n)) :=
    (contDiff_pi.2 (𝒯.restrictNodes p).contDiff_position).differentiable (by simp)
  have hφ : Differentiable ℝ (𝒯.restrictCoords (n := n) p) :=
    (𝒯.contDiff_restrictCoords p).differentiable (by simp)
  have e : (𝒯.position : TreeCoords P n → _) =
      (𝒯.restrictNodes p).position ∘ 𝒯.restrictCoords p :=
    funext fun c => (𝒯.position_restrictCoords p c).symm
  simp only [ModelTree.pullbackForm]
  rw [e, fderiv_comp c (hpos _) (hφ c)]
  rfl

/-- **It is enough to check vanishing scales.** -/
theorem isHalfSpaceLogForm_of_eq_zero
    (h : ∀ (𝒯 : ModelTree P wall) (c₀ : TreeCoords P n), 𝒯.IsAdmissible c₀ →
      (∀ B ∈ 𝒯.nodes, c₀.1 B = 0) → (∀ i, 𝒯.position c₀ i ∈ U) →
        ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
          IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) (𝒯.pullbackForm Ω)) :
    IsHalfSpaceLogForm wall U Ω := by
  classical
  intro 𝒯 c₀ hc₀ hU
  let p : PointCluster P → Prop := fun B => c₀.1 B = 0
  set 𝒯' := 𝒯.restrictNodes p
  set φ : TreeCoords P n → TreeCoords P n := 𝒯.restrictCoords p
  obtain ⟨hadm, hzero⟩ := 𝒯.isAdmissible_restrictCoords (p := p) hc₀
    (fun B hB hp => (hc₀.1 B hB).lt_of_ne' hp) (fun B _ hp => hp)
  obtain ⟨V', hV', hcV', hF⟩ := h 𝒯' (φ c₀) hadm hzero fun i => by
    simpa [φ, 𝒯', 𝒯.position_restrictCoords] using hU i
  obtain ⟨A, hA, hcA, hAadm⟩ := 𝒯'.exists_isOpen_isAdmissible hadm
  have hφ : ContDiff ℝ ∞ φ := 𝒯.contDiff_restrictCoords p
  refine ⟨φ ⁻¹' (V' ∩ A), (hV'.inter hA).preimage hφ.continuous, ⟨hcV', hcA⟩, ?_⟩
  have hpos : MapsTo φ (φ ⁻¹' (V' ∩ A) ∩ 𝒯.positiveCoords n) (V' ∩ 𝒯'.positiveCoords n) :=
    fun c hc => ⟨hc.1.1, hAadm _ hc.1.2 fun B _ => (𝒯.ratio_pos hc.2.2).le,
      fun B _ => 𝒯.ratio_pos hc.2.2⟩
  obtain ⟨J, k, G, hG, hFG⟩ := hF.comp (Y := TreeCoords P n) (ℓ' := 𝒯.scaleLog) hφ.contDiffOn
    (t := φ ⁻¹' (V' ∩ A)) (fun c hc => hc.1) hpos fun B => by
      refine (IsLogSmoothOn.finsetSum (Finset.univ.filter fun A : {A // A ∈ 𝒯.nodes} =>
        B.1 ≤ A.1 ∧ ¬𝒯'.upperLevel B.1 ≤ (A.1 : WithTop (PointCluster P)))
        fun A _ => isLogSmoothOn_apply (ℓ := 𝒯.scaleLog) A).congr fun c hc => ?_
      change Real.log (𝒯.ratio B.1 (𝒯'.upperLevel B.1) c) = _
      rw [ModelTree.ratio, Real.log_prod fun A hA => (hc.2.2 A (Finset.mem_filter.1 hA).1).ne']
      refine (Finset.sum_bij (fun A _ => A.1) (fun A hA => ?_)
        (fun A _ A' _ h => Subtype.ext h) (fun A hA => ?_) fun A _ => rfl).symm
      · exact Finset.mem_filter.2 ⟨A.2, (Finset.mem_filter.1 hA).2⟩
      · exact ⟨⟨A, (Finset.mem_filter.1 hA).1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hA).2⟩, rfl⟩
  refine ⟨J, k, fun j c => (G j c).compContinuousLinearMap (fderiv ℝ φ c), fun j =>
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hG j).prodMk (hφ.fderiv_right (m := ∞) (by simp)).contDiffOn), fun c hc => ?_⟩
  have e := hFG c hc
  dsimp only [φ, 𝒯'] at e
  rw [𝒯.pullbackForm_restrictCoords p c, e]
  ext v
  simp [φ]

end QuantisationTheory.BVBFV

end
