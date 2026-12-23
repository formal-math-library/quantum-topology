import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.PointedMorita.OccupiedGrid
import Canon.Lemmas.PointedMorita.Positions

/-!
# Basic families of cells

A cell is basic if its two labels in every direction are equal or consecutive, so that it meets at
most one hyperplane perpendicular to each axis.  The grid around a family of basic cells is cellular
over `K`, and so are, the other way round, the cells of a cellular grid basic.

## Main definitions and results

* `FactorizationHomology.CellFamily.IsBasic`: families of basic cells.
* `FactorizationHomology.CellFamily.cellular_hatOver_iff`: these are the families whose grid is
  cellular.
* `FactorizationHomology.OccupiedGrid.isBasic_family`: the cells of a cellular grid are basic.
* `FactorizationHomology.BoxTuple.isBasic_toCellFamily`: basic boxes have basic cells.
-/

universe u

open CategoryTheory InfinityCat

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

namespace CellFamily

/-- The families of cells whose two labels in every direction are equal or consecutive. -/
def IsBasic : ObjectProperty (CellFamily.{u} K) := fun p =>
  ∀ a d, (p.hi a d : ℕ) ≤ p.lo a d + 1

variable {p : CellFamily.{u} K}

theorem IsBasic.restrict (hp : IsBasic p) {m : ℕ} (i : Fin m ↪ Fin p.card) :
    IsBasic (p.restrict i) :=
  fun a => hp (i a)

namespace Cut

variable {d : Fin n}

/-- Two consecutive cuts with the same cells before have equal or consecutive labels. -/
theorem label_le_of_covBy {x y : Cut p d} (h : x ⋖ y) (hb : x.before = y.before) :
    (y.label : ℕ) ≤ x.label + 1 := by
  by_contra! hl
  have hx : (x.label : ℕ) + 1 < (K d).len + 1 := hl.trans y.label.isLt
  refine h.2 (c := ⟨x.before, ⟨x.label + 1, hx⟩, x.mem_of_le, fun a ha => (x.hi_le a ha).trans ?_,
    fun a ha => le_trans ?_ (y.le_lo a (hb ▸ ha))⟩) ?_ ?_
  · exact Fin.le_def.2 (Nat.le_succ _)
  · exact Fin.le_def.2 hl.le
  · exact lt_of_le_not_ge ⟨subset_rfl, Fin.le_def.2 (Nat.le_succ _)⟩ fun h' =>
      (Nat.lt_succ_self (x.label : ℕ)).not_ge (Fin.le_def.1 h'.2)
  · exact lt_of_le_not_ge ⟨hb.subset, Fin.le_def.2 hl.le⟩ fun h' => hl.not_ge (Fin.le_def.1 h'.2)

/-- Consecutive cuts of a basic family have equal or consecutive labels. -/
theorem label_le_of_isBasic (hp : IsBasic p) {x y : Cut p d} (h : x ⋖ y) :
    (y.label : ℕ) ≤ x.label + 1 := by
  by_cases hb : x.before = y.before
  · exact label_le_of_covBy h hb
  · obtain ⟨a, ha, ha'⟩ := Set.exists_of_ssubset (h.1.le.1.ssubset_of_ne hb)
    have h₁ : x = start p a d := (h.wcovBy.eq_or_eq (le_start_iff.2 ha')
      ((start_covBy_stop p a d).1.le.trans (stop_le_iff.2 ha))).elim Eq.symm fun h' =>
        ((start_covBy_stop p a d).1.trans_le (stop_le_iff.2 ha)).ne h' |>.elim
    have h₂ : y = stop p a d := (h.wcovBy.eq_or_eq ((le_start_iff.2 ha').trans
      (start_covBy_stop p a d).1.le) (stop_le_iff.2 ha)).elim (fun h' =>
        ((le_start_iff.2 ha').trans_lt (start_covBy_stop p a d).1).ne' h' |>.elim) Eq.symm
    rw [h₁, h₂]
    exact hp a d

end Cut

/-- The grid around a family of cells is cellular if and only if the cells are basic. -/
theorem cellular_hatOver_iff : DeltaN.cellular K (hatOver p) ↔ IsBasic p := by
  refine ⟨fun h a d => ?_, fun hp d i => ?_⟩
  · have h' := h d (hatStep p a d)
    change ((cutAt p d (hatStep p a d).succ).label : ℕ) ≤
      (cutAt p d (hatStep p a d).castSucc).label + 1 at h'
    rw [succ_hatStep, castSucc_hatStep, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply] at h'
    exact h'
  · exact Cut.label_le_of_isBasic hp
      ((apply_covBy_apply_iff (cutAt p d)).2
        ⟨Fin.castSucc_lt_succ, fun _ h h' => h'.not_ge (Fin.castSucc_lt_iff_succ_le.1 h)⟩)

end CellFamily

/-- The occupied cells of a cellular grid are basic. -/
theorem OccupiedGrid.isBasic_family {g : OccupiedGrid.{u} K} (h : DeltaN.cellular K g.over) :
    CellFamily.IsBasic g.family :=
  fun a d => h d (g.cell a d)

/-- An aligned family of basic boxes has basic cells. -/
theorem BoxTuple.isBasic_toCellFamily {s : ∀ d, Fin (K d).len → ℝ}
    {U : (IsAligned (n := n)).FullSubcategory} (h : ∀ a, (U.obj.box a).IsBasic s) :
    CellFamily.IsBasic ((toCellFamily.{u} s).obj U) :=
  fun a d => h a d

end FactorizationHomology
