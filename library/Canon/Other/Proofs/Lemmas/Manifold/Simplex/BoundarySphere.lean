import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The boundary of a simplex as a round sphere

The realisation of the boundary of the simplex on `n + 2` vertices is homeomorphic to the unit
sphere of `ℝⁿ⁺¹`, so it is locally Euclidean and, for positive `n`, connected.
-/

noncomputable section

open Set Metric
open scoped Topology

namespace Canon

open SimplicialComplex

variable {n : ℕ}

/-- The realisation of the boundary of a simplex consists of the points of the simplex with a
vanishing coordinate. -/
theorem mem_geometricRealization_simplexBoundary {y : Fin (n + 2) → ℝ} :
    y ∈ geometricRealization (simplexBoundary n) ↔ y ∈ stdSimplex ℝ (Fin (n + 2)) ∧ ∃ i,
      y i = 0 := by
  simp only [geometricRealization, mem_iUnion, closedSimplex, mem_ofPred_eq, simplexBoundary,
    exists_prop]
  constructor
  · rintro ⟨s, hs, hy, hsupp⟩
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra h
      push Not at h
      exact hs.2 (Finset.eq_univ_of_forall h)
    exact ⟨hy, i, hsupp i hi⟩
  · rintro ⟨hy, i, hi⟩
    refine ⟨Finset.univ.erase i, ⟨?_, fun h => ?_⟩, hy, fun v hv => ?_⟩
    · obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, by simp [hj]⟩
    · simpa using Finset.ext_iff.1 h i
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hv
      rw [hv, hi]

namespace SimplexBoundary

/-- The offsets of all coordinates from the last one. -/
def offsets (y : Fin (n + 2) → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k => y k.castSucc - y (Fin.last (n + 1))

/-- The least coordinate of the vector extended by zero. -/
def least (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Fin.snoc (α := fun _ => ℝ) v.ofLp 0)

/-- The vector extended by zero and moved to have least coordinate zero. -/
def lifted (v : EuclideanSpace ℝ (Fin (n + 1))) : Fin (n + 2) → ℝ := fun i =>
  Fin.snoc (α := fun _ => ℝ) v.ofLp 0 i - least v

theorem continuous_offsets : Continuous (offsets (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fun_prop)

theorem lifted_nonneg (v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 2)) : 0 ≤ lifted v i :=
  sub_nonneg.2 (Finset.inf'_le _ (Finset.mem_univ i))

theorem exists_lifted_eq_zero (v : EuclideanSpace ℝ (Fin (n + 1))) : ∃ i, lifted v i = 0 :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (Fin.snoc (α := fun _ => ℝ) v.ofLp 0)
  ⟨i, sub_eq_zero.2 hi.symm⟩

theorem offsets_lifted (v : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) :
    offsets (c • lifted v) = c • v := by
  ext k
  simp [offsets, lifted, mul_sub]

theorem sum_lifted_pos {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) : 0 < ∑ i, lifted v i := by
  refine (Finset.sum_nonneg fun i _ => lifted_nonneg v i).lt_of_ne fun h => hv ?_
  have h0 : lifted v = 0 := funext fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => lifted_nonneg v i).1 h.symm i (Finset.mem_univ i)
  have := offsets_lifted v 1
  rw [one_smul, one_smul, h0] at this
  rw [← this]
  ext k
  simp [offsets]

theorem offsets_ne_zero {y : Fin (n + 2) → ℝ}
    (hy : y ∈ geometricRealization (simplexBoundary n)) : offsets y ≠ 0 := by
  intro h
  obtain ⟨⟨-, hsum⟩, i, hi⟩ := mem_geometricRealization_simplexBoundary.1 hy
  have he : ∀ j, y j = y (Fin.last (n + 1)) := fun j =>
    Fin.lastCases rfl
      (fun k => sub_eq_zero.1 (by simpa [offsets] using congrArg (fun w => w k) h)) j
  simp [fun j => (he j).trans ((he i).symm.trans hi)] at hsum

theorem lifted_smul_offsets {y : Fin (n + 2) → ℝ}
    (hy : y ∈ geometricRealization (simplexBoundary n)) {c : ℝ} (hc : 0 < c) :
    lifted (c • offsets y) = c • y := by
  obtain ⟨⟨h0, -⟩, i, hi⟩ := mem_geometricRealization_simplexBoundary.1 hy
  have hw : ∀ j, Fin.snoc (α := fun _ => ℝ) (c • offsets y).ofLp 0 j =
      c * (y j - y (Fin.last (n + 1))) := fun j => by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp 
    · simp [offsets]
  have hl : least (c • offsets y) = c * (y i - y (Fin.last (n + 1))) := by
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i)).trans_eq (hw i))
      (Finset.le_inf' _ _ fun j _ => (mul_le_mul_of_nonneg_left ?_ hc.le).trans_eq (hw j).symm)
    linarith [h0 j]
  funext j
  rw [lifted, hw, hl, hi, Pi.smul_apply, smul_eq_mul]
  ring

theorem continuous_lifted : Continuous (lifted (n := n)) := by
  have hc : ∀ i, Continuous fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
      Fin.snoc (α := fun _ => ℝ) v.ofLp 0 i := by
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa  using continuous_const
    · simp only [Fin.snoc_castSucc]
      exact PiLp.continuous_apply 2 _ k
  exact continuous_pi fun i =>
    (hc i).sub (Continuous.finset_inf'_apply _ fun j _ => hc j)

end SimplexBoundary

open SimplexBoundary in
/-- The realisation of the boundary of a simplex is homeomorphic to the round sphere: subtract the
last coordinate and normalise; the inverse moves the least coordinate to zero and rescales. -/
def simplexBoundaryHomeo :
    geometricRealization (simplexBoundary n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toFun y := ⟨‖offsets (y : Fin (n + 2) → ℝ)‖⁻¹ • offsets (y : Fin (n + 2) → ℝ), by
    simp [norm_smul, offsets_ne_zero y.2]⟩
  invFun v := ⟨(∑ i, lifted v.1 i)⁻¹ • lifted v.1, by
    have hv : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := ne_of_mem_sphere v.2 one_ne_zero
    obtain ⟨i, hi⟩ := exists_lifted_eq_zero v.1
    refine mem_geometricRealization_simplexBoundary.2 ⟨⟨fun j => ?_, ?_⟩, i, by simp [hi]⟩
    · exact mul_nonneg (inv_nonneg.2 (sum_lifted_pos hv).le) (lifted_nonneg _ j)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ (sum_lifted_pos hv).ne'⟩
  left_inv := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    have hn : 0 < ‖offsets y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (offsets_ne_zero hy))
    show (∑ i, lifted (‖offsets y‖⁻¹ • offsets y) i)⁻¹ •
      lifted (‖offsets y‖⁻¹ • offsets y) = y
    rw [lifted_smul_offsets hy hn]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      (mem_geometricRealization_simplexBoundary.1 hy).1.2, mul_one]
    rw [inv_smul_smul₀ hn.ne']
  right_inv := by
    rintro ⟨v, hv⟩
    apply Subtype.ext
    have hv0 : v ≠ 0 := ne_of_mem_sphere hv one_ne_zero
    have hs := sum_lifted_pos hv0
    rw [mem_sphere_zero_iff_norm] at hv
    show ‖offsets ((∑ i, lifted v i)⁻¹ • lifted v)‖⁻¹ •
      offsets ((∑ i, lifted v i)⁻¹ • lifted v) = v
    rw [offsets_lifted, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs),
      inv_inv, smul_inv_smul₀ hs.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h := continuous_offsets.comp
      (continuous_subtype_val (p := (· ∈ geometricRealization (simplexBoundary n))))
    exact (h.norm.inv₀ fun y => norm_ne_zero_iff.2 (offsets_ne_zero y.2)).smul h
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have h := continuous_lifted.comp
      (continuous_subtype_val (p := (· ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))
    exact ((continuous_finsetSum _ fun i _ => (continuous_apply i).comp h).inv₀ fun v =>
      (sum_lifted_pos (ne_of_mem_sphere v.2 one_ne_zero)).ne').smul h

/-- Every point of the boundary of a simplex has a chart in the Euclidean space of its dimension. -/
theorem exists_chart_simplexBoundary (x : geometricRealization (simplexBoundary n)) :
    ∃ e : OpenPartialHomeomorph (geometricRealization (simplexBoundary n))
      (EuclideanSpace ℝ (Fin n)), x ∈ e.source := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ⟨simplexBoundaryHomeo.toOpenPartialHomeomorph.trans
    (chartAt (EuclideanSpace ℝ (Fin n)) (simplexBoundaryHomeo x)), by simp [mem_chart_source]⟩

/-- The boundary of a simplex of dimension at least two is connected. -/
theorem isConnected_simplexBoundary (hn : 0 < n) :
    ConnectedSpace (geometricRealization (simplexBoundary n)) := by
  have h := isConnected_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hn) 0 zero_le_one
  have := isConnected_iff_connectedSpace.1 h
  exact simplexBoundaryHomeo.symm.surjective.connectedSpace simplexBoundaryHomeo.symm.continuous

end Canon

end
