/-
Equivariant marks of the cells of labels.
-/
import Mathlib.GroupTheory.GroupAction.Defs
import Canon.Lemmas.LowDimensionalTopology.Tower.ChainCoordinates
import Canon.Lemmas.LowDimensionalTopology.Tower.Developed

/-!
# Marks of the cells in the developed slice

A ray in a cell of the developed slice from its mark ends at a vector of larger label, so the slice
is labelled by cells.  The marks can be chosen to move with the group: only the identity keeps a
finite label, and a translation that keeps the label of a cusp fixes the vector of that cusp at
which the least value is one.

## Main results

* `LowDimensionalTopology.Tower.IsStraightCover.exists_exit`: the end of a ray in a cell.
* `LowDimensionalTopology.Tower.IsStraightCover.exists_marks`: equivariant marks and the cells.
-/

open Set Filter Pointwise
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future : Set V} {t : ℕ}

/-- Beyond a vector of the cone with the label of two points of a line the label stays. -/
theorem IsLabelSpace.eventually_labels_eq (hS : IsLabelSpace ρ B τ future) {m x : V}
    {A : Set G} (hm : labels B m = A) (hx : labels B x = A)
    {r : ℝ} (hr : (1 - r) • m + r • x ∈ future) (hA : labels B ((1 - r) • m + r • x) = A) :
    ∀ᶠ s in 𝓝 r, (1 - s) • m + s • x ∈ future ∧ labels B ((1 - s) • m + s • x) = A := by
  have hcont : Continuous fun s : ℝ => (1 - s) • m + s • x := by fun_prop
  filter_upwards [hcont.continuousAt.eventually (hS.eventually_labels_subset hr),
    hcont.continuousAt.eventually (hS.isOpen.mem_nhds hr)] with s hsub hs
  rw [hA] at hsub
  obtain ⟨d, hd⟩ := (hS.finite_labels hs).2
  refine ⟨hs, Subset.antisymm hsub fun e he e' => le_trans (le_of_eq ?_) (hd e')⟩
  have hdA := hsub hd
  simp only [map_add, map_smul]
  rw [apply_eq_of_mem_labels (hm.ge he) (hm.ge hdA),
    apply_eq_of_mem_labels (hx.ge he) (hx.ge hdA)]

namespace IsStraightCover

variable {z : Fin t → Fin 4 → V} {P : Fin t → Finset (Fin 4)} {g₀ : Fin t → G}
  (hS : IsLabelSpace ρ B τ future) (hC : IsStraightCover ρ B future z P g₀)
include hS hC

/-- **The end of a ray in a cell** has a larger label. -/
theorem exists_exit [FiniteDimensional ℝ V] {m x : V} (hm : m ∈ developedSlice ρ τ future z P)
    (hx : x ∈ developedSlice ρ τ future z P) (hlab : labels B m = labels B x) (hne : x ≠ m) :
    ∃ r : ℝ, 1 < r ∧ (1 - r) • m + r • x ∈ developedSlice ρ τ future z P ∧
      labels B x ⊂ labels B ((1 - r) • m + r • x) := by
  set A := labels B x with hA
  have hfin : A.Finite := by_contra fun h => hne (hC.eq_of_labels_subset hS hx hm h hlab.ge)
  have hxf := hC.mem_future_of_finite hS hx hfin
  let f : ℝ → V := fun r => (1 - r) • m + r • x
  have hf : Continuous f := by fun_prop
  have hτ : ∀ r, τ (f r) = 1 := fun r => by simp [f, hm.1, hx.1]
  have h1 : f 1 = x := by simp [f]
  let R : Set ℝ := {r | f r ∈ closure future} ∩ ⋂ a ∈ A, {r | a ∈ labels B (f r)}
  have hR : IsClosed R := (isClosed_closure.preimage hf).inter
    (isClosed_biInter fun a _ => (isClosed_setOf_mem_labels a).preimage hf)
  have hmemR : ∀ r, f r ∈ future → labels B (f r) = A → r ∈ R := fun r h hr =>
    ⟨subset_closure h, mem_iInter₂.2 fun a ha => hr.ge ha⟩
  obtain ⟨D, hD0, hD⟩ := hS.exists_norm_le
  have hbdd : BddAbove R := by
    refine ⟨(D + ‖m‖) / ‖x - m‖, fun r hr => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    calc r * ‖x - m‖ ≤ ‖r • (x - m)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg _)
      _ = ‖f r - m‖ := by congr 1; simp only [f]; module
      _ ≤ D + ‖m‖ := (norm_sub_le _ _).trans
          (add_le_add ((hD _ hr.1).trans (by rw [hτ, abs_one, mul_one])) le_rfl)
  have hbeyond : ∀ r, f r ∈ future → labels B (f r) = A → r < sSup R := fun r h hr => by
    obtain ⟨s, hs, hrs⟩ := ((hS.eventually_labels_eq hlab rfl h hr).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi r))).exists
    exact lt_of_lt_of_le hrs (le_csSup hbdd (hmemR s hs.1 hs.2))
  have h1r : 1 < sSup R := hbeyond 1 (by rwa [h1]) (by rw [h1])
  set r₀ := sSup R
  have hr₀ : r₀ ∈ R := hR.csSup_mem ⟨1, hmemR 1 (by rwa [h1]) (by rw [h1])⟩ hbdd
  have hsub : A ⊆ labels B (f r₀) := fun a ha => mem_iInter₂.1 hr₀.2 a ha
  obtain ⟨a, ha⟩ := hC.nonempty_labels hS hx
  -- the last point is a limit of vectors of the cell
  have hclose : f r₀ ∈ closure {u | τ u = 1 ∧ u ∈ future ∧ a ∈ labels B u} := by
    refine mem_closure_of_tendsto
      (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio r₀))) ?_
    filter_upwards [Ioo_mem_nhdsLT h1r] with r hr
    have hc : 0 < (r - 1) / (r₀ - 1) := div_pos (by linarith [hr.1]) (by linarith)
    have hc1 : 0 < 1 - (r - 1) / (r₀ - 1) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith [hr.2]
    have hr' : f r = (1 - (r - 1) / (r₀ - 1)) • x + ((r - 1) / (r₀ - 1)) • f r₀ := by
      have h' : r = (1 - (r - 1) / (r₀ - 1)) + (r - 1) / (r₀ - 1) * r₀ := by
        field_simp [show r₀ - 1 ≠ 0 by linarith]
        ring
      conv_lhs => rw [h']
      simp only [f]
      module
    refine ⟨hτ r, ?_, ?_⟩
    · rw [hr']
      exact hS.add_mem _ (hS.smul_mem x hxf _ hc1) _ (hS.smul_closure hc hr₀.1)
    · rw [hr', labels_add ⟨a, by rwa [labels_smul hc1], by rw [labels_smul hc]; exact hsub ha⟩,
        labels_smul hc1, labels_smul hc]
      exact ⟨ha, hsub ha⟩
  have hmem := (hC.mem_developedSlice_of_limit hS hclose).1
  refine ⟨r₀, h1r, hmem, ⟨hsub, fun h => ?_⟩⟩
  have heq : labels B (f r₀) = A := Subset.antisymm h hsub
  exact lt_irrefl r₀ (hbeyond r₀ (hC.mem_future_of_finite hS hmem (heq ▸ hfin)) heq)

open scoped Classical in
/-- **Equivariant marks**: the slice is labelled by cells, with marks that move with the group. -/
theorem exists_marks [FiniteDimensional ℝ V] (htf : ∀ g : G, g ≠ 1 → ¬IsOfFinOrder g) {o : V}
    (ho : o ∈ future) (ho1 : (1 : G) ∈ labels B o) :
    ∃ q : Set G → V, (∀ x ∈ developedSlice ρ τ future z P,
        0 < τ (q (labels B x)) ∧ labels B (q (labels B x)) = labels B x ∧
        (τ (q (labels B x)))⁻¹ • q (labels B x) ∈ developedSlice ρ τ future z P ∧
        ∀ g, q (g • labels B x) = ρ g (q (labels B x))) ∧
      IsCellLabelling (developedSlice ρ τ future z P) (cellLabel B)
        fun A => (τ (q (OrderDual.ofDual A)))⁻¹ • q (OrderDual.ofDual A) := by
  set Sl := developedSlice ρ τ future z P
  have hfam := hC.isLabelFamily hS htf ho ho1
  have hapos : ∀ x ∈ Sl, ∀ d, 0 < B d x := fun x hx d =>
    hS.apply_pos d x (hC.mem_closure hS hx) fun h => by simpa [h] using hx.1
  -- in each label the vector on which the least value is one
  have hpick : ∀ A ∈ labels B '' Sl, ∃ (x : V) (a : G), x ∈ Sl ∧ labels B x = A ∧ a ∈ A := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := hC.nonempty_labels hS hx
    exact ⟨x, a, hx, rfl, ha⟩
  have : Nonempty V := ⟨0⟩
  have : Nonempty G := ⟨1⟩
  choose! px pa hpx hpl hpa using hpick
  let n : Set G → V := fun A => (B (pa A) (px A))⁻¹ • px A
  have key : ∀ A ∈ labels B '' Sl, ∀ g : G, g • A = A → ρ g (n A) = n A := by
    intro A hA g hg
    by_cases hfin : A.Finite
    · rw [hfam.eq_one A hA hfin g hg, map_one]
      rfl
    obtain ⟨hτg, hgmem⟩ := hC.map_mem hS (hpx A hA) g
    have hgl : labels B (ρ g (px A)) = A := by rw [hS.labels_map, hpl A hA, hg]
    have heq := hC.eq_of_labels_subset hS (hpx A hA) hgmem (by rwa [hpl A hA])
      (by rw [labels_smul (inv_pos.2 hτg), hgl, hpl A hA])
    have hga : g * pa A ∈ A := by
      have := smul_mem_smul_set (a := g) (hpa A hA)
      rwa [hg, smul_eq_mul] at this
    have hB : B (pa A) (ρ g (px A)) = B (pa A) (px A) := by
      rw [apply_eq_of_mem_labels (hgl.ge (hpa A hA)) (hgl.ge hga), hS.equivariant]
    have hc : ρ g (px A) = (τ (ρ g (px A))) • px A :=
      (smul_inv_smul₀ hτg.ne' _).symm.trans (congrArg _ heq.symm)
    have hone : τ (ρ g (px A)) = 1 := by
      rw [hc, map_smul, smul_eq_mul] at hB
      exact mul_right_cancel₀ (hapos _ (hpx A hA) _).ne' (hB.trans (one_mul _).symm)
    rw [hone, one_smul] at hc
    simp only [n, map_smul, hc]
  let rep : Set G → Set G := fun A =>
    (Quotient.mk (MulAction.orbitRel G (Set G)) A).out
  have hrep : ∀ A, ∃ g : G, g • rep A = A := fun A => by
    have := Quotient.mk_out (s := MulAction.orbitRel G (Set G)) A
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Setoid.symm' _ this)
    exact ⟨g, hg⟩
  choose gA hgA using hrep
  have hrepL : ∀ A ∈ labels B '' Sl, rep A ∈ labels B '' Sl := fun A hA => by
    have := hfam.smul_mem (gA A)⁻¹ A hA
    rwa [inv_smul_eq_iff.2 (hgA A).symm] at this
  let q : Set G → V := fun A => ρ (gA A) (n (rep A))
  have heqv : ∀ A ∈ labels B '' Sl, ∀ h : G, q (h • A) = ρ h (q A) := by
    intro A hA h
    have hr : rep (h • A) = rep A := congrArg Quotient.out
      (Quot.sound ⟨h, rfl⟩)
    have hfix : ((h * gA A)⁻¹ * gA (h • A)) • rep A = rep A := by
      conv_lhs => rw [mul_smul, ← hr, hgA, mul_inv_rev, mul_smul, inv_smul_smul]
      exact inv_smul_eq_iff.2 (hgA A).symm
    have := key _ (hrepL A hA) _ hfix
    calc q (h • A) = ρ (gA (h • A)) (n (rep A)) := by simp only [q, hr]
      _ = ρ (h * gA A) (ρ ((h * gA A)⁻¹ * gA (h • A)) (n (rep A))) := by
          rw [← action_mul_apply, mul_inv_cancel_left]
      _ = ρ h (q A) := by rw [this, action_mul_apply]
  have hq : ∀ A ∈ labels B '' Sl, 0 < τ (q A) ∧ labels B (q A) = A ∧
      (τ (q A))⁻¹ • q A ∈ Sl := by
    intro A hA
    have hR := hrepL A hA
    obtain ⟨hpos, hmem⟩ := hC.map_mem hS (hpx _ hR) (gA A)
    have hc := inv_pos.2 (hapos _ (hpx _ hR) (pa (rep A)))
    simp only [q, n, map_smul, smul_eq_mul]
    refine ⟨mul_pos hc hpos, ?_, ?_⟩
    · rw [labels_smul hc, hS.labels_map, hpl _ hR, hgA]
    · rwa [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  refine ⟨q, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hle s hs => ?_, fun x hx hne => ?_,
    fun x hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hq _ (mem_image_of_mem _ hx)
    exact ⟨h1, h2, h3, heqv _ (mem_image_of_mem _ hx)⟩
  · obtain ⟨h1, h2, h3⟩ := hq _ (mem_image_of_mem _ hx)
    refine ⟨h3, ?_⟩
    exact congrArg OrderDual.toDual ((labels_smul (inv_pos.2 h1) _).trans h2)
  · have hsub : labels B x ⊆ labels B y := hle
    have hlabel := labels_segment (hC.nonempty_labels hS hx) hsub hs
    refine ⟨⟨by simp [hx.1, hy.1], ?_⟩, congrArg OrderDual.toDual hlabel⟩
    by_cases hxf : x ∈ future
    · rcases hs.1.eq_or_lt with rfl | h0
      · simpa using Or.inl hxf
      · exact .inl (hS.add_mem _ (hS.smul_mem x hxf _ (by linarith [hs.2])) _
          (hS.smul_closure h0 (hC.mem_closure hS hy)))
    · have hinf : (labels B x).Infinite := fun h => hxf (hC.mem_future_of_finite hS hx h)
      rw [← hC.eq_of_labels_subset hS hx hy hinf hsub, ← add_smul, sub_add_cancel, one_smul]
      exact hx.2
  · obtain ⟨h1, h2, h3⟩ := hq _ (mem_image_of_mem _ hx)
    obtain ⟨r, hr, hmem, hlt⟩ := hC.exists_exit hS h3 hx
      (by rw [labels_smul (inv_pos.2 h1), h2]) hne
    exact ⟨r, hr, hmem, hlt⟩
  · obtain ⟨a, ha⟩ := hC.nonempty_labels hS hx
    refine ((hfam.finite_one.image fun A => OrderDual.toDual (a • A))).subset ?_
    rintro _ ⟨⟨y, hy, rfl⟩, hle⟩
    have hay : a ∈ labels B y := (hle : labels B x ⊆ labels B y) ha
    refine ⟨a⁻¹ • labels B y, ⟨hfam.smul_mem _ _ (mem_image_of_mem _ hy), ?_⟩, ?_⟩
    · rw [mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mul_one]
      exact hay
    · show OrderDual.toDual (a • a⁻¹ • labels B y) = cellLabel B y
      rw [smul_inv_smul]
      rfl

end IsStraightCover

end LowDimensionalTopology.Tower
