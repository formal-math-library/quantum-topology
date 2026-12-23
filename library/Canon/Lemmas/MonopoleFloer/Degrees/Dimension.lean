/-
The dimensions of the moduli spaces of trajectories are relative indices.
-/
import Canon.Lemmas.MonopoleFloer.Degree
import Canon.Lemmas.MonopoleFloer.Degrees.TrajectoryIndex
import Canon.Lemmas.MonopoleFloer.Signs.GaugeTransforms
import Canon.Lemmas.MonopoleFloer.Signs.Unknowns
import Canon.Lemmas.MonopoleFloer.Signs.Velocity

/-!
# Dimensions and relative indices

The dimension of the moduli space at a regular trajectory is the relative index of the terms of its
ends.  For a trajectory in the boundary of the blow-up the relative index exceeds the dimension
inside the boundary by one from a boundary unstable to a boundary stable class, and it is smaller by
one in the boundary obstructed case.

## Main results

* `MonopoleFloer.HasDimension.relativeIndex_eq`: the dimension.
* `MonopoleFloer.HasReducibleDimension.relativeIndex_eq`: the dimension inside the boundary.
* `MonopoleFloer.one_le_relativeIndex`: trajectories which are not constant.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot Module UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction)
open SemilinearFlow

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)} {c c' : BlownUp Y}
  {B B' : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c') (hB : IsPointTerm hn q c B)
  (hB' : IsPointTerm hn q c' B')

include hu hu0 hq hγ h₀ h₁ hB hB'

/-- The relative index from unknowns which complete the operator and a basis of its kernel. -/
private theorem relativeIndex_eq_of_mem_span (hc : IsNondegenerate he u q c)
    (hc' : IsNondegenerate he u q c') {m n : ℕ} {ψ : Fin m → ExtendedPath Y}
    (hψ : ∀ j, ψ j ∈ weightedPaths Y)
    (hon : ∀ f ∈ weightedPaths Y, (∃ R : ℝ, ∀ t, R ≤ |t| → f t = 0) →
      ∃ w ∈ weightedPaths Y, ∃ p : Fin m → ℝ,
        pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = f)
    (h0 : ∀ w ∈ weightedPaths Y, ∀ p : Fin m → ℝ,
      pathOperator he u q γ (fun _ => 0) w + ∑ j, p j • ψ j = 0 → p = 0)
    {w : Fin n → ExtendedPath Y} (hi : LinearIndependent ℝ w)
    (hw : ∀ j, w j ∈ weightedPaths Y ∧ pathOperator he u q γ (fun _ => 0) (w j) = 0)
    (hker : ∀ v ∈ weightedPaths Y, pathOperator he u q γ (fun _ => 0) v = 0 →
      v ∈ Submodule.span ℝ (range w)) : relativeIndex (freeOperator hn) B B' = n - m := by
  obtain ⟨k, w', hi', hw', hker', h⟩ :=
    exists_basis_relativeIndex_eq hu hu0 hq hγ h₀ h₁ hB hB' hc hc' hψ hon h0
  have h1 : Submodule.span ℝ (range w) = Submodule.span ℝ (range w') :=
    le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => hker' _ (hw j).1 (hw j).2))
      (Submodule.span_le.2 (range_subset_iff.2 fun j => hker _ (hw' j).1 (hw' j).2))
  have h2 := finrank_span_eq_card hi
  rw [h1, finrank_span_eq_card hi', Fintype.card_fin, Fintype.card_fin] at h2
  rw [h, h2]

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] hu hu0 hq hγ h₀ h₁ hB hB' in
/-- The ends of a trajectory are not degenerate. -/
private theorem isNondegenerate_of_tendsToPoint
    (hN : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {l : Filter ℝ} [l.NeBot]
    (h : ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e l γ c) (hc : TendsToPoint e l γ c) :
    IsNondegenerate he u q c := by
  obtain ⟨d, hd, hd'⟩ := h
  exact hd'.unique hc ▸ hN d hd.1

variable (ha : IsAdmissiblePerturbation he u q)
include ha

/-- **The dimension of a moduli space** is the relative index of the ends. -/
theorem HasDimension.relativeIndex_eq
    (hab : ¬ (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q)) {n : ℕ}
    (h : HasDimension he u q γ n) : relativeIndex (freeOperator hn) B B' = n := by
  have hc := isNondegenerate_of_tendsToPoint ha.1 hγ.2.2.2.1 h₀
  have hc' := isNondegenerate_of_tendsToPoint ha.1 hγ.2.2.2.2 h₁
  obtain ⟨m, ψ, hψ, hon, h0, hm, -⟩ :=
    hasUnknowns_zero (S := ∅) hu hu0 hq ha.1 hγ ((ha.2.1 a b _ hγ).2 hab)
  obtain ⟨w, hi, hw, hker⟩ :=
    HasDimensionWithin.exists_basis hu hu0 hq hγ hc hc' h₀ h₁ (mem_univ _) h
  rw [relativeIndex_eq_of_mem_span hu hu0 hq hγ h₀ h₁ hB hB' hc hc' hψ hon h0 hi
    (fun j => ⟨(hw j).1, (hw j).2.1⟩) fun v hv hv0 => hker v hv hv0 fun _ => mem_univ _,
    show m = 0 from hm 0 0, Nat.cast_zero, sub_zero]

/-- **Trajectories which are not constant** have a positive relative index. -/
theorem one_le_relativeIndex (hab : ¬ (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q))
    (h : ¬ IsConstantModuloGauge (e := e) he u γ) :
    1 ≤ relativeIndex (freeOperator hn) B B' := by
  have hc := isNondegenerate_of_tendsToPoint ha.1 hγ.2.2.2.1 h₀
  have hc' := isNondegenerate_of_tendsToPoint ha.1 hγ.2.2.2.2 h₁
  obtain ⟨m, ψ, hψ, hon, h0, hm, -⟩ :=
    hasUnknowns_zero (S := ∅) hu hu0 hq ha.1 hγ ((ha.2.1 a b _ hγ).2 hab)
  obtain ⟨n, w, -, -, hker, hn⟩ :=
    exists_basis_relativeIndex_eq hu hu0 hq hγ h₀ h₁ hB hB' hc hc' hψ hon h0
  rw [hn, show m = 0 from hm 0 0, Nat.cast_zero, sub_zero, Nat.one_le_cast, Nat.one_le_iff_ne_zero]
  rintro rfl
  have h1 := hker _ (velocity_mem_weightedPaths hu hu0 hq hγ hc hc' h₀ h₁)
    (pathOperator_velocity hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1)
  rw [range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
  exact h fun t => ⟨fun _ => 1, const_mem_gaugeGroup norm_one,
    (eq_of_velocity_eq_zero he hγ.1 hγ.2.1 h1 t).trans (γ 0).gauge_one.symm⟩

variable (hr : ∀ t, (γ t).radius = 0)
include hr

/-- **The dimension of a moduli space inside the boundary** is the relative index of the ends, up to
the directions normal to the boundary. -/
theorem HasReducibleDimension.relativeIndex_eq {n : ℕ} (h : HasReducibleDimension he u q γ n) :
    relativeIndex (freeOperator hn) B B' = n + boundaryShift he u q a - boundaryShift he u q b := by
  have hc := isNondegenerate_of_tendsToPoint ha.1 hγ.2.2.2.1 h₀
  have hc' := isNondegenerate_of_tendsToPoint ha.1 hγ.2.2.2.2 h₁
  have hSU {a : CriticalClass he u q} := notMem_unstableClasses (a := a) hu hu0 hq
  obtain ⟨w, hi, hw, hker⟩ := HasDimensionWithin.exists_basis hu hu0 hq hγ hc hc' h₀ h₁
    (T := boundaryVariations) (fun _ => rfl) h
  by_cases hab : a ∈ unstableClasses he u q ∧ b ∈ stableClasses he u q
  · obtain ⟨m, ψ, hψ, hon, h0, hm, -⟩ := hasUnknowns_zero (S := ∅) hu hu0 hq ha.1 hγ
      ((ha.2.1 a b _ hγ).2 fun h => hSU h.1 hab.1)
    obtain ⟨w₀, hw₀, hD₀, hneg, hw₀'⟩ := exists_normal_solution hu hu0 hq hγ hr hab.1 hab.2
    have hφ (t : ℝ) := (hγ.2.1 t).1.2.continuous
    -- the radial parts
    let ρ (t : ℝ) : slowPaths Y 0 →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ
      (isLinearMap_toTangent (δ := 0) he (hφ t) t).mk'
    let W (j : Fin n) : slowPaths Y 0 := ⟨w j, (hw j).1⟩
    have hW (j : Fin n) : ρ 0 (W j) = 0 := by
      obtain ⟨F, hF⟩ := (hw j).2.2
      exact (add_zero _).symm.trans (hF 0)
    have hnot : w₀ ∉ Submodule.span ℝ (range w) := fun h1 => by
      obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
      have h2 : ρ 0 ⟨w₀, hw₀⟩ = ρ 0 (∑ j, x j • W j) :=
        congrArg (ρ 0) (Subtype.ext (by simp [← hx, W]))
      simp only [map_sum, map_smul, hW, smul_zero, Finset.sum_const_zero] at h2
      exact (hneg 0).ne h2
    let D := (isLinearMap_pathOperator_trajectory hu hu0 hq hγ hc hc' h₀ h₁).mk'
    rw [relativeIndex_eq_of_mem_span hu hu0 hq hγ h₀ h₁ hB hB' hc hc' hψ hon h0
      (w := Fin.cons w₀ w) (linearIndependent_finCons.2 ⟨hi, hnot⟩)
      (Fin.forall_fin_succ.2 ⟨⟨hw₀, hD₀⟩, fun j => ⟨(hw j).1, (hw j).2.1⟩⟩) fun v hv hv0 => ?_,
      show m = 0 from hm 0 0, boundaryShift, if_pos hab.1, boundaryShift, if_neg (hSU hab.2)]
    · simp
    · obtain ⟨y, hy⟩ := hw₀' v hv hv0
      set z : slowPaths Y 0 := ⟨v, hv⟩ - y • ⟨w₀, hw₀⟩ with hz
      have h3 : D z = 0 := by
        rw [map_sub, map_smul, show D ⟨v, hv⟩ = 0 from hv0, show D ⟨w₀, hw₀⟩ = 0 from hD₀,
          smul_zero, sub_zero]
      have h4 (t : ℝ) : ρ t z = 0 := by
        rw [map_sub, map_smul, sub_eq_zero]
        exact hy t
      have h5 := hker z z.2 h3 fun F t => (add_zero _).trans (h4 t)
      rw [Fin.range_cons, Submodule.mem_span_insert]
      exact ⟨y, z, h5, by simp [hz]⟩
  have hker' (v : ExtendedPath Y) (hv : v ∈ weightedPaths Y)
      (hv0 : pathOperator he u q γ (fun _ => 0) v = 0) : v ∈ Submodule.span ℝ (range w) :=
    hker v hv hv0 fun F t => (add_zero _).trans
      (toTangent_radial_eq_zero hu hu0 hq hγ hr ha.1 hab hv hv0 t)
  by_cases hab' : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
  · obtain ⟨m, ψ, hψ, hon, h0, hm, -⟩ := hasUnknowns_obstructing (S := ∅) hu hu0 hq ha.1 hγ hr
      hab'.1 hab'.2 ((ha.2.1 a b _ hγ).1 hab')
    rw [relativeIndex_eq_of_mem_span hu hu0 hq hγ h₀ h₁ hB hB' hc hc' hψ hon h0 hi
      (fun j => ⟨(hw j).1, (hw j).2.1⟩) hker', show m = 1 from (hm 0 0).1, boundaryShift,
      if_neg (hSU hab'.1), boundaryShift, if_pos hab'.2, add_zero, Nat.cast_one]
  · obtain ⟨m, ψ, hψ, hon, h0, hm, -⟩ := hasUnknowns_zero (S := ∅) hu hu0 hq ha.1 hγ
      ((ha.2.1 a b _ hγ).2 hab')
    have h1 : boundaryShift he u q a = boundaryShift he u q b := by
      have h2 := mem_stableClasses_or hu hu0 hq hr ha.1 hγ.2.2.2.1
      have h3 := mem_stableClasses_or hu hu0 hq hr ha.1 hγ.2.2.2.2
      classical exact if_congr (by tauto) rfl rfl
    rw [relativeIndex_eq_of_mem_span hu hu0 hq hγ h₀ h₁ hB hB' hc hc' hψ hon h0 hi
      (fun j => ⟨(hw j).1, (hw j).2.1⟩) hker', show m = 0 from hm 0 0, h1, add_sub_cancel_right,
      Nat.cast_zero, sub_zero]

end MonopoleFloer
