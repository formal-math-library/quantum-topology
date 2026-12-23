import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.AmbientMotion
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.OpenFamily

/-!
# Gluings pulled back

An ambient isotopy that agrees with the isotopy of a side on a compact set takes a glued tangle
to one that runs in that set as the tangle that is glued in.

## Main results

* `Canon.SlabSide.IsGlue.mem_arc_iff`: the glued tangle in the region of the side;
* `Canon.SlabSide.IsGlue.exists_pullback`: the glued tangles pulled back over a compact set.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabSide

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ} {s : SlabSide n h} {G : SlabTangle n h → SlabTangle n h}

/-- In the region of a side the arcs of a glued tangle are those of the tangle glued in. -/
theorem IsGlue.mem_arc_iff (hG : s.IsGlue G) (δ : SlabTangle n h) (i : Fin n) {y : V}
    (hy : y ∈ slabDomain n h) :
    s.toFun 1 y ∈ (G δ).toFun i '' Icc 0 1 ↔ y ∈ δ.toFun i '' Icc 0 1 := by
  constructor
  · rintro ⟨t, ht, e⟩
    by_cases hm : t ∈ Ioo s.lo s.hi
    · rw [hG.1 δ i t hm] at e
      exact ⟨s.time t, Ioo_subset_Icc_self (s.time_mem hm),
        s.injOn 1 (δ.mem_slabDomain i (s.time_mem hm)) hy e⟩
    · exact absurd (e ▸ mem_image_of_mem _ hy) (hG.2 δ δ i t ht hm).2
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ε, hε, hv⟩ := δ.vertical
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨ht.1.lt_of_ne' ?_, ht.2.lt_of_ne ?_⟩ <;> rintro rfl
      · simpa [hv i 0 (Or.inl hε)] using hy.1.1
      · simpa [hv i 1 (Or.inr (by linarith))] using hy.1.2
    have hlt := sub_pos.2 s.lo_lt_hi
    have hu : s.lo + (s.hi - s.lo) * t ∈ Ioo s.lo s.hi :=
      ⟨by linarith [mul_pos hlt ht'.1], by linarith [mul_lt_of_lt_one_right hlt ht'.2]⟩
    refine ⟨_, Icc_subset_Icc s.zero_le_lo s.hi_le_one (Ioo_subset_Icc_self hu), ?_⟩
    rw [hG.1 δ i _ hu, SlabSide.time, add_sub_cancel_left, mul_div_cancel_left₀ _ hlt.ne']

/-- Glued tangles pulled back over a compact part of the open slab are isotopic to them, run
there as the tangles glued in, at the times of the interval of the side, and outside it depend
only on those outside it. -/
theorem IsGlue.exists_pullback (hG : s.IsGlue G) {K : Set V} (hK : IsCompact K)
    (hKO : K ⊆ slabDomain n h) :
    ∃ P : SlabTangle n h → SlabTangle n h, (∀ δ, (G δ).IsIsotopic (P δ)) ∧
      (∀ δ i, ∀ y ∈ K, y ∈ (P δ).toFun i '' Icc 0 1 ↔ y ∈ δ.toFun i '' Icc 0 1) ∧
      (∀ δ δ' : SlabTangle n h,
        (∀ i, ∀ y ∉ K, y ∈ δ.toFun i '' Icc 0 1 ↔ y ∈ δ'.toFun i '' Icc 0 1) →
        ∀ i, ∀ y ∉ K, y ∈ (P δ).toFun i '' Icc 0 1 ↔ y ∈ (P δ').toFun i '' Icc 0 1) ∧
      ∀ (δ : SlabTangle n h) i, ∀ t ∈ Ioo (0 : ℝ) 1, δ.toFun i t ∈ K →
        (P δ).toFun i (s.lo + (s.hi - s.lo) * t) = δ.toFun i t := by
  obtain ⟨ψ, C, hC, hCO, hψ, hψK⟩ := exists_ambientIsotopy_of_openFamily (isOpen_slabDomain n h)
    s.smooth s.mapsTo s.injOn s.differential s.zero hK hKO
  have hinv : ∀ u, ∀ y ∉ C, ψ.symm.toFun u y = y := fun u y hy => by
    show ψ.invFun u y = y
    conv_lhs => rw [← hψ u y hy]
    exact ψ.left_inv u y
  choose P hP hiso using fun δ => SlabTangle.exists_moved ψ.symm hC hCO hinv (G δ)
  have hmem : ∀ δ i (y : V), y ∈ (P δ).toFun i '' Icc 0 1 ↔
      ψ.toFun 1 y ∈ (G δ).toFun i '' Icc 0 1 := fun δ i y => by
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by rw [hP]; exact (ψ.right_inv 1 _).symm⟩
    · rintro ⟨t, ht, e⟩
      exact ⟨t, ht, by rw [hP]; show ψ.invFun 1 _ = y; rw [e, ψ.left_inv]⟩
  refine ⟨P, hiso, fun δ i y hy => by rw [hmem, hψK y hy, hG.mem_arc_iff δ i (hKO hy)],
    fun δ δ' hd i y hy => ?_, fun δ i t ht hy => ?_⟩
  · rw [hmem, hmem]
    by_cases hr : ψ.toFun 1 y ∈ s.region
    · obtain ⟨w, hw, e⟩ := hr
      rw [← e, hG.mem_arc_iff δ i hw, hG.mem_arc_iff δ' i hw]
      refine hd i w fun hwK => hy ?_
      rw [← hψK w hwK] at e
      exact (ψ.left_inv 1 y ▸ ψ.left_inv 1 w ▸ congrArg (ψ.invFun 1) e) ▸ hwK
    · constructor <;> rintro ⟨t, ht, e⟩ <;> by_cases hm : t ∈ Ioo s.lo s.hi
      · rw [hG.1 δ i t hm] at e
        exact absurd (e ▸ mem_image_of_mem _ (δ.mem_slabDomain i (s.time_mem hm))) hr
      · exact ⟨t, ht, by rw [(hG.2 δ' δ i t ht hm).1, e]⟩
      · rw [hG.1 δ' i t hm] at e
        exact absurd (e ▸ mem_image_of_mem _ (δ'.mem_slabDomain i (s.time_mem hm))) hr
      · exact ⟨t, ht, by rw [(hG.2 δ δ' i t ht hm).1, e]⟩
  · have hlt := sub_pos.2 s.lo_lt_hi
    have hu : s.lo + (s.hi - s.lo) * t ∈ Ioo s.lo s.hi :=
      ⟨by linarith [mul_pos hlt ht.1], by linarith [mul_lt_of_lt_one_right hlt ht.2]⟩
    rw [hP, hG.1 δ i _ hu, SlabSide.time, add_sub_cancel_left, mul_div_cancel_left₀ _ hlt.ne',
      ← hψK _ hy]
    exact ψ.left_inv 1 _

end Canon.SlabSide
