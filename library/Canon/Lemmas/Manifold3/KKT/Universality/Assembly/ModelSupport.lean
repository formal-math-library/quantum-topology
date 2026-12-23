/-
The supports of a member in the planar chart.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.MemberTurn
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Model
import Canon.Lemmas.Manifold3.KKT.Universality.Node.NodeTriple

/-!
# The supports of a member lie in the planar chart

The closed solid tori of a Y-graph and the cylinders of its domes lie in the image of a compact
subset of the planar model, and so does the set of the triple point.

## Main results

* `Manifold3.KKT.NormalForm.exists_modelSupport`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.KKT.NormalForm

open Clasper Node

/-- In the coordinates of the node the solid torus of a leaf lies around its band. -/
theorem slotRot_stdFlip_stdTube_mem_farStrip (b : Bool) (k : Fin 3) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : slotRot k (stdFlip b (stdTube (t, w))) ∈ farStrip k := by
  obtain ⟨h1, h2, h3⟩ := stdTube_coords t w
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  set q := stdTube (t, w) with hq
  obtain ⟨e1, e2⟩ := slotCoord_slotRot k (stdFlip b q)
  have f1 : (stdFlip b q).2.re = 26 / 5 - q.2.re := by cases b <;> simp [stdFlip]
  have f2 : |(stdFlip b q).2.im| = |q.2.im| := by cases b <;> simp [stdFlip]
  have f3 : |(stdFlip b q).1| = |q.1| := by cases b <;> simp [stdFlip]
  have hr : |(2 + w.re / 20) * Real.cos t| ≤ 41 / 20 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + w.re / 20)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (by linarith)).trans (by linarith)
  have hi : |(2 + w.re / 20) * Real.sin t| ≤ 41 / 20 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 + w.re / 20)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (by linarith)).trans (by linarith)
  have hsin := abs_le.1 (Real.abs_sin_le_one (3 * t))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show |(stdFlip b q).1| < 1
    rw [f3, h1, abs_lt]
    constructor <;> linarith
  · rw [e1, f1, h2]
    linarith [(abs_le.1 hr).2]
  · rw [e1, f1, h2]
    linarith [(abs_le.1 hr).1]
  · rw [e2, f2, h3]
    linarith
  · rw [norm_sub_leafCentre k, show (slotRot k (stdFlip b q)).2 = slotDir k * (stdFlip b q).2 from rfl,
      conj_slotDir_mul_cancel]
    have e : ‖(stdFlip b q).2 - ((26 / 5 : ℝ) : ℂ)‖ = ‖q.2‖ := by
      cases b <;> simp [stdFlip]
    rw [e]
    have h4 : ‖q.2 - 1‖ = 2 + w.re / 20 := norm_stdTube_snd_sub_one t (by linarith)
    have h5 := norm_sub_le q.2 1
    rw [h4, norm_one] at h5
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {n : Fin nn}
  {leafAt : Fin 3 → Fin nl}

/-- **The supports lie in the planar chart.** -/
theorem exists_modelSupport (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) (hd : nd = 0)
    (hn : ∀ v, v = n) (hleaf : Function.Surjective leafAt)
    (hslot : ∀ k, (ends (Sum.inl (leafAt k))).1 = (ends (Sum.inr (Sum.inr (n, k)))).1) :
    ∃ K, IsCompact K ∧ K ⊆ planeModel ∧ atlasSupport χ ⊆ planeMap ends twist χ n leafAt '' K ∧
      χ (Sum.inr (Sum.inr n)) '' tripleSupport ⊆ planeMap ends twist χ n leafAt '' K := by
  let T : Set (ℝ × ℂ) := Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : ℂ) 1
  let b : Fin 3 → Bool := fun k => twist (ends (Sum.inr (Sum.inr (n, k)))).1
  let K : Set (ℝ × ℂ) := ((⋃ k, (fun a => slotRot k (stdFlip (b k) (stdTube a))) '' T) ∪
    ⋃ k, (fun a => slotRot k (stdTube a)) '' T) ∪ (⋃ k, slotRot k '' domeSupport) ∪ tripleSupport
  have hT : IsCompact T := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK : IsCompact K := by
    refine (((isCompact_iUnion fun k => ?_).union (isCompact_iUnion fun k => ?_)).union
      (isCompact_iUnion fun k => ?_)).union isCompact_tripleSupport
    · exact hT.image ((contDiff_slotRot k).continuous.comp
        ((contDiff_stdFlip (b k)).continuous.comp contDiff_stdTube.continuous))
    · exact hT.image ((contDiff_slotRot k).continuous.comp contDiff_stdTube.continuous)
    · exact isCompact_domeSupport.image (contDiff_slotRot k).continuous
  have htube : ∀ k, ∀ a ∈ T, slotRot k (stdTube a) ∈ nodeDomain := fun k a ha =>
    slotRot_stdTube_mem_chartDomain_of_norm_le_two
      (Sum.inr (Sum.inr (n, k)) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) a.1
      ((mem_closedBall_zero_iff.1 ha.2).trans one_le_two)
  have hdome : ∀ k, ∀ a ∈ domeSupport, slotRot k a ∈ nodeDomain := fun k a ha =>
    slotRot_mem_nodeDomain_of_mem_windingBox k (domeSupport_subset_windingBox ha)
  have htriple : ∀ q ∈ tripleSupport, q ∈ nodeDomain := fun q hq => by
    rw [← slotRot_slotRotInv 0 q]
    exact slotRot_mem_nodeDomain_of_mem_windingBox 0 (slotRotInv_mem_of_mem_tripleSupport hq 0).1
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · rintro p (((hp | hp) | hp) | hp)
    · obtain ⟨k, a, ha, rfl⟩ := mem_iUnion.1 hp
      exact farStrip_subset_planeModel k (slotRot_stdFlip_stdTube_mem_farStrip (b k) k a.1
        (mem_closedBall_zero_iff.1 ha.2))
    · obtain ⟨k, a, ha, rfl⟩ := mem_iUnion.1 hp
      exact nodeDomain_subset_planeModel (htube k a ha)
    · obtain ⟨k, a, ha, rfl⟩ := mem_iUnion.1 hp
      exact nodeDomain_subset_planeModel (hdome k a ha)
    · exact nodeDomain_subset_planeModel (htriple p hp)
  · rintro x (hx | hx)
    · obtain ⟨y, a, ha, rfl⟩ := mem_iUnion.1 hx
      rcases y with l | d | ⟨v, k⟩
      · obtain ⟨k, rfl⟩ := hleaf l
        refine ⟨slotRot k (stdFlip (b k) (stdTube a)),
          Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨k, mem_image_of_mem _ ha⟩))), ?_⟩
        rw [planeMap_eq_leaf h hslot (slotRot_stdFlip_stdTube_mem_farStrip (b k) k a.1
          (mem_closedBall_zero_iff.1 ha.2)), leafCoord_slotRot_stdFlip]
        exact congrArg (χ (Sum.inl (leafAt k))) (slotRot_zero_apply _).symm
      · exact (Fin.cast hd d).elim0
      · obtain rfl := hn v
        exact ⟨slotRot k (stdTube a),
          Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ ha⟩))),
          planeMap_eq_node _ _ _ _ _ (htube k a ha)⟩
    · obtain ⟨⟨v, k⟩, a, ha, rfl⟩ := mem_iUnion.1 hx
      obtain rfl := hn v
      exact ⟨slotRot k a, Or.inl (Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ ha⟩)),
        planeMap_eq_node _ _ _ _ _ (hdome k a ha)⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, Or.inr hq, planeMap_eq_node _ _ _ _ _ (htriple q hq)⟩

end Manifold3.KKT.NormalForm

end
