import Canon.InfinityCat.DeltaCut
import Canon.Lemmas.HigherCat.CutIndex
import Canon.Lemmas.PointedMorita.CellFamily
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Data.Finset.Sort

/-!
# The shape around a family of cells

A family of cells for `K` lies in a full grid over `K`.  In every direction its vertices are the
places where the rows can be cut: an initial segment of the rows and a label between the labels of
the rows before and after.  A map of families that forgets no cell pulls cuts back, so it gives a
map of the grids; no choice of the empty rows is needed.

## Main definitions

* `FactorizationHomology.CellFamily.Cut p d`: the cuts of the rows in the direction `d`.
* `FactorizationHomology.CellFamily.hat`: the functor from families of cells, with the maps that
  forget no cell, to the opposite of `Δⁿ_{/K}`.
* `FactorizationHomology.CellFamily.hatCell`: the cells of the family among those of the grid.

## Main results

* `FactorizationHomology.CellFamily.cutCell_hatMap`: a map of families is the restriction of that
  of grids.
-/

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

namespace CellFamily

/-- A *cut* of a family of cells in the direction `d`: the cells before it, which fill some first
rows, and a label that is not smaller than the labels of the cells before and not larger than those
of the cells after. -/
@[ext]
structure Cut (p : CellFamily.{u} K) (d : Fin n) where
  /-- The cells before the cut. -/
  before : Set (Fin p.card)
  /-- The label of the cut. -/
  label : Fin ((K d).len + 1)
  mem_of_le : ∀ a b, p.row a d ≤ p.row b d → b ∈ before → a ∈ before
  hi_le : ∀ a ∈ before, p.hi a d ≤ label
  le_lo : ∀ a ∉ before, label ≤ p.lo a d

namespace Cut

variable {p : CellFamily.{u} K} {d : Fin n}

/-- The cuts are ordered by the cells before them and by their labels. -/
instance : PartialOrder (Cut p d) :=
  PartialOrder.lift (fun x => (x.before, x.label)) fun _ _ h =>
    Cut.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- If a cell lies before `y` and not before `x`, then the cut `x` is the earlier one. -/
theorem le_of_mem {x y : Cut p d} {a : Fin p.card} (hx : a ∉ x.before) (hy : a ∈ y.before) :
    x ≤ y :=
  ⟨fun b hb => y.mem_of_le b a (le_of_not_ge fun h => hx (x.mem_of_le a b h hb)) hy,
    (x.le_lo a hx).trans ((p.lo_le_hi a d).trans (y.hi_le a hy))⟩

instance : LinearOrder (Cut p d) where
  le_total x y := by
    by_cases h : x.before = y.before
    · exact (le_total x.label y.label).imp (fun h' => ⟨h.subset, h'⟩) fun h' => ⟨h.symm.subset, h'⟩
    · by_cases h' : x.before ⊆ y.before
      · obtain ⟨a, hy, hx⟩ := Set.exists_of_ssubset (h'.ssubset_of_ne h)
        exact .inl (le_of_mem hx hy)
      · obtain ⟨a, hx, hy⟩ := Set.not_subset.1 h'
        exact .inr (le_of_mem hy hx)
  toDecidableLE := Classical.decRel _

instance : Fintype (Cut p d) :=
  have : Finite (Cut p d) := Finite.of_injective (fun x => (x.before, x.label)) fun _ _ h =>
    Cut.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  Fintype.ofFinite _

instance : Nonempty (Cut p d) :=
  ⟨⟨∅, 0, fun _ _ _ h => h, fun _ h => h.elim, fun _ _ => Fin.zero_le _⟩⟩

/-- The cut just before a cell. -/
def start (p : CellFamily.{u} K) (a : Fin p.card) (d : Fin n) : Cut p d where
  before := {b | p.row b d < p.row a d}
  label := p.lo a d
  mem_of_le _ _ h h' := h.trans_lt h'
  hi_le b h := p.hi_le_lo b a d h
  le_lo b h := by
    rcases (not_lt.1 (Set.notMem_ofPred_iff.1 h)).eq_or_lt with h | h
    · exact (p.lo_eq a b d h).le
    · exact (p.lo_le_hi a d).trans (p.hi_le_lo a b d h)

/-- The cut just after a cell. -/
def stop (p : CellFamily.{u} K) (a : Fin p.card) (d : Fin n) : Cut p d where
  before := {b | p.row b d ≤ p.row a d}
  label := p.hi a d
  mem_of_le _ _ h h' := h.trans h'
  hi_le b h := by
    rcases (Set.mem_ofPred.1 h).eq_or_lt with h | h
    · exact (p.hi_eq b a d h).le
    · exact (p.hi_le_lo b a d h).trans (p.lo_le_hi a d)
  le_lo b h := p.hi_le_lo a b d (not_le.1 h)

/-- A cut is before a cell or after it. -/
theorem le_start_iff {a : Fin p.card} {x : Cut p d} : x ≤ start p a d ↔ a ∉ x.before :=
  ⟨fun h h' => lt_irrefl (p.row a d) (h.1 h'), fun h => ⟨fun _ hb => lt_of_not_ge fun h' => h
    (x.mem_of_le _ _ h' hb), x.le_lo a h⟩⟩

theorem stop_le_iff {a : Fin p.card} {x : Cut p d} : stop p a d ≤ x ↔ a ∈ x.before :=
  ⟨fun h => h.1 (le_refl (p.row a d)), fun h => ⟨fun b hb => x.mem_of_le b a hb h, x.hi_le a h⟩⟩

/-- There is no cut between the start and the end of a cell. -/
theorem start_covBy_stop (p : CellFamily.{u} K) (a : Fin p.card) (d : Fin n) :
    start p a d ⋖ stop p a d := by
  refine ⟨not_le.1 fun h => le_start_iff.1 h (le_refl (p.row a d)), fun x h h' => ?_⟩
  by_cases hx : a ∈ x.before
  · exact (stop_le_iff.2 hx).not_gt h'
  · exact (le_start_iff.2 hx).not_gt h

end Cut

variable {p q : CellFamily.{u} K}

/-- A map that forgets no cell, as a map of sets. -/
def toFun (f : p ⟶ q) (hf : totalMaps (index K) f) (a : Fin p.card) : Fin q.card :=
  (f.1 a).get (hf a)

theorem apply_eq_some (f : p ⟶ q) (hf : totalMaps (index K) f) (a : Fin p.card) :
    f.1 a = some (toFun f hf a) :=
  (Option.some_get _).symm

theorem toFun_eq (f : p ⟶ q) (hf : totalMaps (index K) f) {a : Fin p.card} {b : Fin q.card}
    (h : f.1 a = some b) : toFun f hf a = b :=
  Option.some_injective _ ((apply_eq_some f hf a).symm.trans h)

/-- The cut of the source of a map given by a cut of its target. -/
def Cut.pull (f : p ⟶ q) (hf : totalMaps (index K) f) {d : Fin n} (x : Cut q d) : Cut p d where
  before := toFun f hf ⁻¹' x.before
  label := x.label
  mem_of_le a b h :=
    x.mem_of_le _ _ (f.2.2 a b _ _ (apply_eq_some f hf a) (apply_eq_some f hf b) d h)
  hi_le a h := (f.2.1 a _ (apply_eq_some f hf a) d).2.trans (x.hi_le _ h)
  le_lo a h := (x.le_lo _ h).trans (f.2.1 a _ (apply_eq_some f hf a) d).1

theorem Cut.pull_mono (f : p ⟶ q) (hf : totalMaps (index K) f) (d : Fin n) :
    Monotone (Cut.pull f hf : Cut q d → Cut p d) :=
  fun _ _ h => ⟨fun _ ha => h.1 ha, h.2⟩

/-- In every direction the number of cuts of a family of cells, less one. -/
def hatShape (p : CellFamily.{u} K) (d : Fin n) : SimplexCategory :=
  .mk (Fintype.card (Cut p d) - 1)

/-- The cuts of a family of cells, numbered in their order. -/
def cutAt (p : CellFamily.{u} K) (d : Fin n) : Fin ((hatShape p d).len + 1) ≃o Cut p d :=
  Fintype.orderIsoFinOfCardEq _ (Nat.sub_add_cancel Fintype.card_pos).symm

/-- The grid around a family of cells: in every direction its vertices are the cuts, with their
labels. -/
def hatOver (p : CellFamily.{u} K) : Over (DeltaN.of.{u} K) :=
  Over.mk (Y := DeltaN.of (hatShape p)) fun d =>
    SimplexCategory.Hom.mk ⟨fun i => (cutAt p d i).label, fun _ _ h => ((cutAt p d).monotone h).2⟩

theorem Cut.pull_comp {r : CellFamily.{u} K} (f : p ⟶ q) (g : q ⟶ r) (hf : totalMaps (index K) f)
    (hg : totalMaps (index K) g) (h : totalMaps (index K) (f ≫ g)) {d : Fin n} (x : Cut r d) :
    x.pull (f ≫ g) h = (x.pull g hg).pull f hf := by
  refine Cut.ext (Set.ext fun a => ?_) rfl
  change toFun (f ≫ g) h a ∈ x.before ↔ toFun g hg (toFun f hf a) ∈ x.before
  rw [toFun_eq (f ≫ g) h (b := toFun g hg (toFun f hf a))]
  change (f.1 a).bind g.1 = _
  rw [apply_eq_some f hf, Option.bind_some, apply_eq_some g hg]

/-- A map that forgets no cell, as a map of grids. -/
def hatMap (f : p ⟶ q) (hf : totalMaps (index K) f) : hatOver q ⟶ hatOver p :=
  Over.homMk (fun d => SimplexCategory.Hom.mk
    ⟨fun i => (cutAt p d).symm ((cutAt q d i).pull f hf),
      fun _ _ h => (cutAt p d).symm.monotone (Cut.pull_mono _ _ d ((cutAt q d).monotone h))⟩) (by
    funext d
    ext i
    change Fin.val (cutAt p d ((cutAt p d).symm _)).label = _
    rw [OrderIso.apply_symm_apply]
    rfl)

/-- The functor from families of cells, with the maps that forget no cell, to the opposite of
`Δⁿ_{/K}`: cuts pull back. -/
def hat (K : Fin n → SimplexCategory) :
    WideSubcategory (totalMaps (index.{u} K)) ⥤ (Over (DeltaN.of.{u} K))ᵒᵖ where
  obj p := op (hatOver p.obj)
  map f := (hatMap f.1 f.2).op
  map_id p := Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun d => by
    ext i
    exact congrArg Fin.val ((cutAt p.obj d).symm_apply_apply i)))
  map_comp {p q r} f g := Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun d => by
    ext i
    refine congrArg Fin.val (congrArg (cutAt p.obj d).symm ?_)
    change _ = Cut.pull _ _ (cutAt q.obj d ((cutAt q.obj d).symm _))
    rw [OrderIso.apply_symm_apply]
    exact Cut.pull_comp f.1 g.1 f.2 g.2 _ _))

/-- The step of the grid that is the row of a cell. -/
def hatStep (p : CellFamily.{u} K) (a : Fin p.card) (d : Fin n) : Fin (hatShape p d).len :=
  ((cutAt p d).symm (Cut.start p a d)).castPred (ne_of_lt
    (((cutAt p d).symm.strictMono (Cut.start_covBy_stop p a d).1).trans_le (Fin.le_last _)))

theorem castSucc_hatStep (p : CellFamily.{u} K) (a : Fin p.card) (d : Fin n) :
    (hatStep p a d).castSucc = (cutAt p d).symm (Cut.start p a d) :=
  Fin.castSucc_castPred _ _

theorem succ_hatStep (p : CellFamily.{u} K) (a : Fin p.card) (d : Fin n) :
    (hatStep p a d).succ = (cutAt p d).symm (Cut.stop p a d) := by
  have h := (apply_covBy_apply_iff (cutAt p d).symm).2 (Cut.start_covBy_stop p a d)
  rw [← castSucc_hatStep] at h
  exact le_antisymm (Fin.castSucc_lt_iff_succ_le.1 h.1) (not_lt.1 (h.2 Fin.castSucc_lt_succ))

/-- The cell of the grid that is a cell of the family. -/
def hatCell (p : CellFamily.{u} K) (a : Fin p.card) : DeltaN.Cell (hatShape p) :=
  hatStep p a

theorem hatCell_injective (p : CellFamily.{u} K) : Function.Injective (hatCell p) := by
  intro a b h
  refine p.row_injective (funext fun d => ?_)
  have h₁ : Cut.stop p a d = Cut.stop p b d := (cutAt p d).symm.injective (by
    rw [← succ_hatStep, ← succ_hatStep]
    exact congrArg Fin.succ (congrFun h d))
  have h₂ := congrArg Cut.before h₁
  exact le_antisymm (h₂.subset (le_refl (p.row a d))) (h₂.superset (le_refl (p.row b d)))

/-- A map of families that forgets no cell is the restriction of the map of grids. -/
theorem cutCell_hatMap (f : p ⟶ q) (hf : totalMaps (index K) f) (a : Fin p.card) :
    DeltaN.cutCell (hatMap f hf).left (hatCell p a) = some (hatCell q (toFun f hf a)) := by
  have h (d : Fin n) : HigherCat.cutIndex ((hatMap f hf).left d).toOrderHom (hatCell p a d).succ =
      (hatCell q (toFun f hf a) d).succ := by
    refine (HigherCat.cutIndex_eq_succ_iff _ _ _).2 ⟨?_, ?_⟩
    · refine lt_of_le_of_lt ?_ (Fin.castSucc_lt_succ (i := hatStep p a d))
      rw [castSucc_hatStep]
      refine (cutAt p d).symm.monotone (Cut.le_start_iff.2 fun h => ?_)
      change toFun f hf a ∈ (cutAt q d (hatStep q (toFun f hf a) d).castSucc).before at h
      rw [castSucc_hatStep, OrderIso.apply_symm_apply] at h
      exact lt_irrefl (q.row (toFun f hf a) d) h
    · refine (succ_hatStep p a d).le.trans ((cutAt p d).symm.monotone (Cut.stop_le_iff.2 ?_))
      change toFun f hf a ∈ (cutAt q d (hatStep q (toFun f hf a) d).succ).before
      rw [succ_hatStep, OrderIso.apply_symm_apply]
      exact le_refl (q.row (toFun f hf a) d)
  exact (dif_pos fun d => (h d).trans_ne (Fin.succ_ne_zero _)).trans
    (congrArg some (funext fun d => (Fin.pred_eq_iff_eq_succ _).2 (h d)))

end CellFamily

end FactorizationHomology
