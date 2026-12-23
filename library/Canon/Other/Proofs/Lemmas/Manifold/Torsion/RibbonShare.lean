import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShift

/-!
# The share of the lower vertices along a ribbon

On the simplices at a subcomplex the change of the share of some lower vertices among two groups
of vertices off it is linear in a field. It is zero on the scaling field and positive on the
singular field of the subdivision, on the opposite of the field along the flags and on the field
that moves weight from the upper group to the lower one. So combinations of these have no zero.

## Main definitions

* `Canon.shareRate`, `Canon.shareField`.

## Main results

* `Canon.SmoothTriangulation.IsRibbonPoint.shareRate_pos`;
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

variable {ι : Type*}

/-- The change of the share of `P` among `P` and `G` along `W`, without the positive denominator. -/
def shareRate (P G : Finset ι) (y W : ι → ℝ) : ℝ :=
  (∑ v ∈ P, W v) * (∑ w ∈ G, y w) - (∑ v ∈ P, y v) * ∑ w ∈ G, W w

theorem shareRate_combination (P G : Finset ι) (y W W' : ι → ℝ) (a b : ℝ) :
    shareRate P G y (a • W + b • W') = a * shareRate P G y W + b * shareRate P G y W' := by
  simp only [shareRate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- The field that moves weight from `G` to `P`. -/
def shareField [DecidableEq ι] (P G : Finset ι) (y : ι → ℝ) (v : ι) : ℝ :=
  if v ∈ P then y v * ∑ w ∈ G, y w else if v ∈ G then -(y v * ∑ w ∈ P, y w) else 0

theorem continuous_shareField [DecidableEq ι] (P G : Finset ι) :
    Continuous (shareField P G) := by
  refine continuous_pi fun v => ?_
  unfold shareField
  split_ifs <;> fun_prop

theorem shareRate_scaleOff [DecidableEq ι] {D P G : Finset ι} (hP : P ⊆ D) (hG : G ⊆ D)
    (y : ι → ℝ) : shareRate P G y (scaleOff D y) = 0 := by
  have h : ∀ S ⊆ D, ∑ v ∈ S, scaleOff D y v = (∑ v ∈ S, y v) * (1 - ∑ w ∈ D, y w) :=
    fun S hS => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v hv => if_pos (hS hv)
  rw [shareRate, h P hP, h G hG]
  ring

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {P G : Finset (Fin T'.numVertices)} {y : Fin T'.numVertices → ℝ}

omit [Nonempty M] in
theorem isParallel_shareField (h : Disjoint P G) : T'.IsParallel (shareField P G) := by
  refine fun t _ y _ => ⟨?_, fun v hv => by simp [shareField, hv]⟩
  have hP : ∑ v ∈ P, shareField P G y v = (∑ v ∈ P, y v) * ∑ w ∈ G, y w := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v hv => if_pos hv
  have hG : ∑ v ∈ G, shareField P G y v = -((∑ v ∈ G, y v) * ∑ w ∈ P, y w) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v hv => by
      rw [shareField, if_neg (Finset.disjoint_right.1 h hv), if_pos hv]
  rw [← Finset.sum_subset (Finset.subset_univ (P ∪ G)) fun v _ hv => by
    simp only [Finset.mem_union, not_or] at hv
    simp [shareField, hv.1, hv.2], Finset.sum_union h, hP, hG]
  ring

/-- A point of a ribbon: in a simplex, below the upper group the lower one, which has less than
half its weight. -/
structure IsRibbonPoint (F : Fin T'.numVertices → Finset (Fin T.numVertices))
    (P G : Finset (Fin T'.numVertices)) (y : Fin T'.numVertices → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ y v
  card_le : (G.filter fun w => y w ≠ 0).card ≤ 2
  ssubset : ∀ v ∈ P, ∀ w ∈ G, y v ≠ 0 → y w ≠ 0 → F v ⊂ F w
  nonempty : ∀ v ∈ P, (F v).Nonempty
  pos : 0 < ∑ v ∈ P, y v
  two_mul_lt : 2 * ∑ v ∈ P, y v < ∑ w ∈ G, y w

namespace IsRibbonPoint

omit [Nonempty M] in
/-- The singular field of the subdivision, the opposite of the one along the flags, and with them
their mixtures, raise the share. -/
theorem shareRate_pos (h : IsRibbonPoint F P G y) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < shareRate P G y (((1 - a) * -1) • flagField F y + a • simplexField y) := by
  have hG : 0 < ∑ w ∈ G, y w := by linarith [h.pos, h.two_mul_lt]
  have hflag : shareRate P G y (flagField F y) < 0 :=
    share_flagRate_neg h.nonneg h.ssubset h.nonempty h.pos hG
  have hsimp : 0 < shareRate P G y (simplexField y) := by
    have hy : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ w ∈ G.filter (fun w => y w ≠ 0), f (y w) =
        ∑ w ∈ G, f (y w) := fun f hf => Finset.sum_subset (Finset.filter_subset _ _)
      fun w hw hw' => by simp [show y w = 0 by simpa [hw] using hw', hf]
    have key := share_simplexField_pos (P := P) (G := G.filter fun w => y w ≠ 0) h.nonneg h.card_le
      h.pos (by rw [hy (fun r => r) rfl]; exact h.two_mul_lt)
    rw [hy (fun r => r) rfl] at key
    have e : ∑ w ∈ G.filter (fun w => y w ≠ 0), simplexField y w = ∑ w ∈ G, simplexField y w :=
      Finset.sum_subset (Finset.filter_subset _ _)
        fun w hw hw' => by simp [simplexField, show y w = 0 by simpa [hw] using hw']
    rwa [e] at key
  rw [shareRate_combination]
  rcases ha.1.eq_or_lt with rfl | h0
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (neg_nonneg.2 hflag.le), mul_pos h0 hsimp]

omit [Nonempty M] in
theorem shareRate_shareField_pos (h : IsRibbonPoint F P G y) (hPG : Disjoint P G) :
    0 < shareRate P G y (shareField P G y) := by
  have hG : 0 < ∑ w ∈ G, y w := by linarith [h.pos, h.two_mul_lt]
  have e : shareRate P G y (shareField P G y) =
      ((∑ v ∈ P, y v) * ∑ w ∈ G, y w) * (∑ w ∈ G, y w + ∑ v ∈ P, y v) := by
    rw [shareRate, Finset.sum_congr rfl fun v (hv : v ∈ P) =>
        show shareField P G y v = y v * ∑ w ∈ G, y w from if_pos hv,
      Finset.sum_congr rfl fun v (hv : v ∈ G) =>
        show shareField P G y v = -(y v * ∑ w ∈ P, y w) from
          (if_neg (Finset.disjoint_right.1 hPG hv)).trans (if_pos hv),
      ← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    ring
  rw [e]
  have := h.pos
  positivity

end IsRibbonPoint

end SmoothTriangulation

end Canon

end
