/-
Cells cut out by affine functions, with their marks.
-/
import Mathlib.Data.Sign.Basic
import Mathlib.Data.Fintype.Sets
import Canon.Lemmas.LowDimensionalTopology.Tower.ChainCoordinates

/-!
# Cells cut out by affine functions

Finitely many affine functions label each point by the closed sides on which it lies, more sides
for smaller labels.  On a compact set that contains with each point the points lying on all its
sides these labels, with any marks in their cells, are a labelling by cells: a ray from a mark
leaves the compact set only at a point of smaller label.

## Main definitions and results

* `LowDimensionalTopology.Tower.sideLabel`: the closed sides on which a point lies.
* `LowDimensionalTopology.Tower.exists_isCellLabelling_sides`: the labelling by cells.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : J → E →ᵃ[ℝ] ℝ}

/-- The closed sides of the functions on which a point lies, ordered by reversed inclusion: the
side `(j, true)` is where `h j` is nonnegative, the side `(j, false)` where it is nonpositive. -/
def sideLabel (h : J → E →ᵃ[ℝ] ℝ) (x : E) : (Finset (J × Bool))ᵒᵈ :=
  OrderDual.toDual (Finset.univ.filter fun c : J × Bool => (c.2 = true ∧ 0 ≤ h c.1 x) ∨
    (c.2 = false ∧ h c.1 x ≤ 0))

theorem sideLabel_le_iff {x y : E} :
    sideLabel h y ≤ sideLabel h x ↔
      ∀ j, (0 ≤ h j x → 0 ≤ h j y) ∧ (h j x ≤ 0 → h j y ≤ 0) := by
  rw [sideLabel, sideLabel, OrderDual.toDual_le_toDual, Finset.subset_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Bool.forall_bool,
    reduceCtorEq, false_and, or_false, false_or, true_and, forall_and]
  exact and_comm

/-- A point with smaller label strictly before the end of a segment has the label of the start. -/
theorem sideLabel_segment {x y : E} (hle : sideLabel h y ≤ sideLabel h x) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    sideLabel h ((1 - t) • x + t • y) = sideLabel h x := by
  rw [sideLabel_le_iff] at hle
  have hval : ∀ j, h j ((1 - t) • x + t • y) = (1 - t) * h j x + t * h j y := fun j =>
    Convex.combo_affine_apply (f := h j) (by ring)
  refine le_antisymm (sideLabel_le_iff.2 fun j => ?_) (sideLabel_le_iff.2 fun j => ?_) <;>
    simp only [hval]
  · exact ⟨fun hx => by nlinarith [(hle j).1 hx, ht.1, ht.2],
      fun hx => by nlinarith [(hle j).2 hx, ht.1, ht.2]⟩
  · refine ⟨fun hz => ?_, fun hz => ?_⟩ <;> by_contra hx <;> rw [not_le] at hx
    · nlinarith [(hle j).2 hx.le, ht.1, ht.2]
    · nlinarith [(hle j).1 hx.le, ht.1, ht.2]

/-- **Cells cut out by affine functions.**  A compact set closed under passing to points on more
sides is labelled by cells, whatever the marks. -/
theorem exists_isCellLabelling_sides {C : Set E} (hC : IsCompact C)
    (hdown : ∀ x ∈ C, ∀ y, sideLabel h y ≤ sideLabel h x → y ∈ C) :
    ∃ p, IsCellLabelling C (sideLabel h) p := by
  have : Nonempty E := ⟨0⟩
  refine ⟨Function.invFunOn (sideLabel h) C, ⟨fun x hx => ?_, fun x hx y _ hle t ht => ?_,
    fun x hx hne => ?_, fun x _ => toFinite _⟩⟩
  · exact ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
  · have heq := sideLabel_segment hle ht
    exact ⟨hdown x hx _ heq.le, heq⟩
  set m := Function.invFunOn (sideLabel h) C (sideLabel h x)
  have hm : sideLabel h m = sideLabel h x := Function.invFunOn_eq ⟨x, hx, rfl⟩
  let f : ℝ → E := fun r => (1 - r) • m + r • x
  have hval : ∀ j r, h j (f r) = (1 - r) * h j m + r * h j x := fun j r =>
    Convex.combo_affine_apply (f := h j) (by ring)
  have hcont : ∀ j, Continuous fun r => h j (f r) := fun j => by simp only [hval]; fun_prop
  let R : Set ℝ := {r | sideLabel h (f r) ≤ sideLabel h x}
  have hR : IsClosed R := by
    have : R = ⋂ j, {r | 0 ≤ h j x → 0 ≤ h j (f r)} ∩ {r | h j x ≤ 0 → h j (f r) ≤ 0} := by
      ext r; simp [R, sideLabel_le_iff]
    rw [this]
    refine isClosed_iInter fun j => IsClosed.inter ?_ ?_
    · by_cases hj : 0 ≤ h j x <;> simp [hj, isClosed_le continuous_const (hcont j)]
    · by_cases hj : h j x ≤ 0 <;> simp [hj, isClosed_le (hcont j) continuous_const]
  obtain ⟨B, hB⟩ := hC.isBounded.exists_norm_le
  have hbdd : BddAbove R := by
    refine ⟨(B + ‖m‖) / ‖x - m‖, fun r hr => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))]
    calc r * ‖x - m‖ ≤ ‖r • (x - m)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg _)
      _ = ‖f r - m‖ := by congr 1; simp only [f]; module
      _ ≤ B + ‖m‖ := (norm_sub_le _ _).trans (add_le_add (hB _ (hdown x hx _ hr)) le_rfl)
  have h1 : f 1 = x := by simp [f]
  have h1R : (1 : ℝ) ∈ R := by simp [R, h1]
  set r₀ := sSup R
  have hr₀ : r₀ ∈ R := hR.csSup_mem ⟨1, h1R⟩ hbdd
  have hlt : sideLabel h (f r₀) < sideLabel h x := by
    refine lt_of_le_of_ne hr₀ fun heq => ?_
    -- then the label stays a little beyond the supremum
    have hev : ∀ᶠ r in nhds r₀, r ∈ R := by
      simp only [R, mem_ofPred_eq, sideLabel_le_iff, Filter.eventually_all]
      intro j
      have e0 := sideLabel_le_iff.1 heq.ge j
      rcases lt_trichotomy (h j (f r₀)) 0 with hs | hs | hs
      · filter_upwards [(hcont j).continuousAt.eventually (gt_mem_nhds hs)] with r hr
        exact ⟨fun hx0 => absurd (sideLabel_le_iff.1 hr₀ j |>.1 hx0) hs.not_ge, fun _ => hr.le⟩
      · have hm0 : h j m = 0 := le_antisymm
          ((sideLabel_le_iff.1 hm.le j).2 (e0.2 hs.le))
          ((sideLabel_le_iff.1 hm.le j).1 (e0.1 hs.ge))
        have hx0 : h j x = 0 := le_antisymm (e0.2 hs.le) (e0.1 hs.ge)
        exact .of_forall fun r => by simp [hval, hm0, hx0]
      · filter_upwards [(hcont j).continuousAt.eventually (lt_mem_nhds hs)] with r hr
        exact ⟨fun _ => hr.le, fun hx0 => absurd (sideLabel_le_iff.1 hr₀ j |>.2 hx0) hs.not_ge⟩
    obtain ⟨r, hrR, hr⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi r₀))).exists
    exact (le_csSup hbdd hrR).not_gt hr
  refine ⟨r₀, lt_of_le_of_ne (le_csSup hbdd h1R) fun h' => ?_, hdown x hx _ hr₀, hlt⟩
  rw [← h', h1] at hlt
  exact lt_irrefl _ hlt

end LowDimensionalTopology.Tower
