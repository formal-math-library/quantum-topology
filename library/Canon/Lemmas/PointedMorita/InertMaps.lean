import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.PointedMorita.Members
import Canon.Lemmas.PointedMorita.OccupiedGrid

/-!
# Maps that only forget cells

A map of families of cells that keeps the labels and the order of the rows, and forgets no cell, is
undone by the map that forgets the other cells.  For grids with occupied cells such maps are seen on
the cells themselves: a map is inert if the occupied cells of its target are occupied cells of its
source, and an inclusion if it is the other way round.

## Main definitions

* `FactorizationHomology.CellFamily.Undoes`: one map of families undoes another.
* `FactorizationHomology.OccupiedGrid.IsInert`, `FactorizationHomology.OccupiedGrid.IsInclusion`.

## Main results

* `FactorizationHomology.OccupiedGrid.IsInert.exists_undoes` and
  `FactorizationHomology.OccupiedGrid.IsInclusion.exists_undoes`: inert maps undo maps of families,
  and inclusions are undone by maps of families.
* `FactorizationHomology.OccupiedGrid.isInert_fromHat`: the map to a grid from the grid around its
  occupied cells is inert.
* `FactorizationHomology.CellFamily.Undoes.isInclusion_hatGrid`: a map of families that can be
  undone gives an inclusion of the grids around them.
-/

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory}

namespace CellFamily

variable {p q : CellFamily.{u} K}

/-- A map `f` of families of cells *undoes* `s` if `s` forgets no cell and `f` is its inverse on the
cells in the image and forgets all others. -/
def Undoes (f : p ⟶ q) (s : q ⟶ p) : Prop :=
  totalMaps (index K) s ∧ ∀ a b, f.1 a = some b ↔ s.1 b = some a

theorem undoes_proj (p : CellFamily.{u} K) {m : ℕ} (i : Fin m ↪ Fin p.card) :
    Undoes (p.proj i) (p.incl i) :=
  ⟨fun _ => rfl, fun a b => (p.proj_apply i a b).trans Option.some_inj.symm⟩

theorem Undoes.comp {x y z : CellFamily.{u} K} {f : x ⟶ y} {s : y ⟶ x} {f' : y ⟶ z} {s' : z ⟶ y}
    (h : Undoes f s) (h' : Undoes f' s') : Undoes (f ≫ f') (s' ≫ s) := by
  refine ⟨(totalMaps (index K)).comp_mem _ _ h'.1 h.1, fun a b => ?_⟩
  change (f.1 a).bind f'.1 = some b ↔ (s'.1 b).bind s.1 = some a
  simp only [Option.bind_eq_some_iff, h.2, h'.2, and_comm]

namespace Undoes

variable {f : p ⟶ q} {s : q ⟶ p} (h : Undoes f s)

include h

theorem apply_toFun (b : Fin q.card) : f.1 (toFun s h.1 b) = some b :=
  (h.2 _ _).2 (apply_eq_some s h.1 b)

theorem injective : Function.Injective s.1 := fun b b' hb =>
  Option.some_injective _ ((h.apply_toFun b).symm.trans
    ((h.2 _ b').2 (hb.symm.trans (apply_eq_some s h.1 b))))

theorem comp_eq_id : s ≫ f = 𝟙 q :=
  hom_ext (funext fun b => by
    change (s.1 b).bind f.1 = some b
    rw [apply_eq_some s h.1]
    exact h.apply_toFun b)

theorem lo_eq (b : Fin q.card) (d : Fin n) : p.lo (toFun s h.1 b) d = q.lo b d :=
  (s.2.1 _ _ (apply_eq_some s h.1 b) d).1.antisymm (f.2.1 _ _ (h.apply_toFun b) d).1

theorem hi_eq (b : Fin q.card) (d : Fin n) : p.hi (toFun s h.1 b) d = q.hi b d :=
  (f.2.1 _ _ (h.apply_toFun b) d).2.antisymm (s.2.1 _ _ (apply_eq_some s h.1 b) d).2

theorem row_le_iff (b b' : Fin q.card) (d : Fin n) :
    p.row (toFun s h.1 b) d ≤ p.row (toFun s h.1 b') d ↔ q.row b d ≤ q.row b' d :=
  ⟨f.2.2 _ _ _ _ (h.apply_toFun b) (h.apply_toFun b') d,
    s.2.2 _ _ _ _ (apply_eq_some s h.1 b) (apply_eq_some s h.1 b') d⟩

/-- The cut before a cell pulls back to the cut before it. -/
theorem pull_start (b : Fin q.card) (d : Fin n) :
    (Cut.start p (toFun s h.1 b) d).pull s h.1 = Cut.start q b d :=
  Cut.ext (Set.ext fun c => lt_iff_lt_of_le_iff_le (h.row_le_iff b c d)) (h.lo_eq b d)

/-- The cut after a cell pulls back to the cut after it. -/
theorem pull_stop (b : Fin q.card) (d : Fin n) :
    (Cut.stop p (toFun s h.1 b) d).pull s h.1 = Cut.stop q b d :=
  Cut.ext (Set.ext fun c => h.row_le_iff c b d) (h.hi_eq b d)

end Undoes

/-- A map that forgets no cell and keeps the labels and the order of the rows can be undone. -/
theorem exists_undoes (s : q ⟶ p) (hs : totalMaps (index K) s)
    (hl : ∀ b d, q.lo b d ≤ p.lo (toFun s hs b) d ∧ p.hi (toFun s hs b) d ≤ q.hi b d)
    (hr : ∀ b b' d, p.row (toFun s hs b) d ≤ p.row (toFun s hs b') d → q.row b d ≤ q.row b' d) :
    ∃ f, Undoes f s := by
  let i : Fin q.card ↪ Fin p.card := ⟨toFun s hs, fun b b' h => q.row_injective (funext fun d =>
    le_antisymm (hr _ _ _ (by rw [h])) (hr _ _ _ (by rw [h])))⟩
  have hi {a} {b : Fin q.card} : (p.proj i).1 a = some b ↔ s.1 b = some a :=
    (p.proj_apply i a b).trans (Option.some_inj.symm.trans
      (Eq.congr_left (apply_eq_some s hs b).symm))
  refine ⟨⟨(p.proj i).1, fun a b h d => ?_, fun a a' b b' h h' d hd => ?_⟩, hs, fun a b => hi⟩
  · obtain rfl := toFun_eq s hs (hi.1 h)
    exact hl b d
  · obtain rfl := toFun_eq s hs (hi.1 h)
    obtain rfl := toFun_eq s hs (hi.1 h')
    exact hr _ _ _ hd

end CellFamily

namespace OccupiedGrid

variable {g g' : OccupiedGrid.{u} K}

/-- A map of grids with occupied cells is *inert* if every occupied cell of its target is an
occupied cell of its source. -/
def IsInert (f : g ⟶ g') : Prop :=
  ∀ b, ∃ a, DeltaN.cellHom.{u} _ (g'.cell b) ≫ f.base.left = DeltaN.cellHom.{u} _ (g.cell a)

/-- A map of grids with occupied cells is an *inclusion* if every occupied cell of its source is an
occupied cell of its target. -/
def IsInclusion (f : g ⟶ g') : Prop :=
  ∀ a, ∃ b, DeltaN.cellHom.{u} _ (g'.cell b) ≫ f.base.left = DeltaN.cellHom.{u} _ (g.cell a)

theorem cellHom_comp_eq_iff {X Y : DeltaN.{u} n} {f : X ⟶ Y} {c : DeltaN.Cell X.shape}
    {c' : DeltaN.Cell Y.shape} : DeltaN.cellHom _ c ≫ f = DeltaN.cellHom _ c' ↔
      ∀ d, (f d).toOrderHom (c d).castSucc = (c' d).castSucc ∧
        (f d).toOrderHom (c d).succ = (c' d).succ := by
  refine ⟨fun h d => ?_, fun h => funext fun d => ?_⟩
  · have hd := congrArg (fun φ => (φ : DeltaN.corolla n ⟶ Y) d) h
    exact ⟨congrArg (fun φ => φ.toOrderHom 0) hd, congrArg (fun φ => φ.toOrderHom 1) hd⟩
  · ext i
    fin_cases i
    · exact congrArg Fin.val (h d).1
    · exact congrArg Fin.val (h d).2

section Cells

variable (f : g ⟶ g') {a a' : Fin g.card} {b b' : Fin g'.card}
  (h : DeltaN.cellHom.{u} _ (g'.cell b) ≫ f.base.left = DeltaN.cellHom.{u} _ (g.cell a))

include h

/-- Only one occupied cell lies over an occupied cell of the target that is one of the source. -/
theorem index_eq_some_iff {c : Fin g.card} : f.index c = some b ↔ c = a := by
  rw [cellHom_comp_eq_iff] at h
  rw [← (Option.map_injective g'.cell.injective).eq_iff, f.map_index c]
  refine (DeltaN.cutCell_eq_some_iff _ _ _).trans ?_
  refine ⟨fun h' => g.cell.injective (funext fun d => ?_), ?_⟩
  · obtain ⟨h₁, h₂⟩ := h' d
    rw [(h d).1] at h₁
    rw [(h d).2] at h₂
    exact le_antisymm (Fin.succ_le_succ_iff.1 h₂) (Fin.castSucc_le_castSucc_iff.1 h₁)
  · rintro rfl d
    exact ⟨(h d).1.le, (h d).2.ge⟩

theorem lo_eq_of_cell (d : Fin n) : g'.family.lo b d = g.family.lo a d :=
  (hom_base f d _).symm.trans (congrArg _ (cellHom_comp_eq_iff.1 h d).1)

theorem hi_eq_of_cell (d : Fin n) : g'.family.hi b d = g.family.hi a d :=
  (hom_base f d _).symm.trans (congrArg _ (cellHom_comp_eq_iff.1 h d).2)

theorem row_le_of_cell
    (h' : DeltaN.cellHom.{u} _ (g'.cell b') ≫ f.base.left = DeltaN.cellHom.{u} _ (g.cell a'))
    (d : Fin n) (hd : g'.family.row b d ≤ g'.family.row b' d) :
    g.family.row a d ≤ g.family.row a' d := by
  refine Nat.cast_le.2 (Fin.castSucc_le_castSucc_iff.1 ?_)
  rw [← (cellHom_comp_eq_iff.1 h d).1, ← (cellHom_comp_eq_iff.1 h' d).1]
  exact (f.base.left d).toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.2 (Nat.cast_le.1 hd))

end Cells

/-- An inert map of grids undoes a map of the families of occupied cells. -/
theorem IsInert.exists_undoes {f : g ⟶ g'} (hf : IsInert f) :
    ∃ s, CellFamily.Undoes ((toFamily K).map f) s := by
  choose i hi using hf
  refine ⟨⟨fun b => some (i b), fun b a h d => ?_, fun b b' a a' h h' d hd => ?_⟩, fun _ => rfl,
    fun a b => ?_⟩
  · obtain rfl := Option.some_injective _ h
    exact ⟨(lo_eq_of_cell f (hi b) d).ge, (hi_eq_of_cell f (hi b) d).le⟩
  · obtain rfl := Option.some_injective _ h
    obtain rfl := Option.some_injective _ h'
    exact row_le_of_cell f (hi b) (hi b') d hd
  · exact (index_eq_some_iff f (hi b)).trans (eq_comm.trans Option.some_inj.symm)

/-- An inclusion of grids is undone by a map of the families of occupied cells. -/
theorem IsInclusion.exists_undoes {f : g ⟶ g'} (hf : IsInclusion f) :
    ∃ r, CellFamily.Undoes r ((toFamily K).map f) := by
  choose i hi using hf
  have h (a : Fin g.card) : f.index a = some (i a) := (index_eq_some_iff f (hi a)).2 rfl
  have ht : totalMaps (CellFamily.index K) ((toFamily K).map f) :=
    fun a => Option.isSome_iff_exists.2 ⟨_, h a⟩
  have h' a : CellFamily.toFun ((toFamily K).map f) ht a = i a := CellFamily.toFun_eq _ ht (h a)
  refine CellFamily.exists_undoes _ ht (fun a d => ?_) fun a a' d => ?_
  · rw [h']
    exact ⟨(lo_eq_of_cell f (hi a) d).ge, (hi_eq_of_cell f (hi a) d).le⟩
  · rw [h', h']
    exact row_le_of_cell f (hi a) (hi a') d

/-- An inert morphism of grids gives an inert map of full grids. -/
theorem isInert_full_map {X Y : (Over (DeltaN.of.{u} K))ᵒᵖ} (f : X ⟶ Y)
    (hf : DeltaN.IsInert f.unop.left) : IsInert ((full K).map f) := by
  intro b
  let c : DeltaN.Cell Y.unop.left.shape := ((full K).obj Y).cell b
  have h (d : Fin n) : ((f.unop.left d).toOrderHom (c d).castSucc : ℕ) + 1 =
      (f.unop.left d).toOrderHom (c d).succ := by
    rw [hf d, hf d (c d).succ]
    rfl
  let c' : DeltaN.Cell X.unop.left.shape := fun d =>
    ⟨(f.unop.left d).toOrderHom (c d).castSucc,
      Nat.lt_of_succ_lt_succ ((h d).trans_lt (Fin.is_lt _))⟩
  refine ⟨DeltaN.cellEquiv _ c', cellHom_comp_eq_iff.2 fun d => ?_⟩
  change _ = Fin.castSucc ((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ c') d) ∧
    _ = Fin.succ ((DeltaN.cellEquiv _).symm (DeltaN.cellEquiv _ c') d)
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl, Fin.ext (h d).symm⟩

/-- A grid with occupied cells is included in the full grid. -/
theorem isInclusion_toFull (g : OccupiedGrid.{u} K) : IsInclusion g.toFull := fun a =>
  ⟨DeltaN.cellEquiv _ (g.cell a), (Category.comp_id _).trans
    (congrArg (DeltaN.cellHom _) ((DeltaN.cellEquiv _).symm_apply_apply (g.cell a)))⟩

theorem vertexCut_castSucc (g : OccupiedGrid.{u} K) (a : Fin g.card) (d : Fin n) :
    g.vertexCut d (g.cell a d).castSucc = CellFamily.Cut.start g.family a d :=
  CellFamily.Cut.ext (Set.ext fun b => Fin.succ_le_castSucc_iff.trans
    (Nat.cast_lt (α := ℝ) (m := g.cell b d) (n := g.cell a d)).symm) rfl

theorem vertexCut_succ (g : OccupiedGrid.{u} K) (a : Fin g.card) (d : Fin n) :
    g.vertexCut d (g.cell a d).succ = CellFamily.Cut.stop g.family a d :=
  CellFamily.Cut.ext (Set.ext fun b => Fin.succ_le_succ_iff.trans
    (Nat.cast_le (α := ℝ) (m := g.cell b d) (n := g.cell a d)).symm) rfl

/-- The map to a grid from the grid around its occupied cells is inert. -/
theorem isInert_fromHat (g : WideSubcategory (totalMaps (index.{u} K))) :
    IsInert ((fromHat K).app g) := fun a =>
  ⟨a, cellHom_comp_eq_iff.2 fun d =>
    ⟨(congrArg _ (g.obj.vertexCut_castSucc a d)).trans
        (CellFamily.castSucc_hatStep g.obj.family a d).symm,
      (congrArg _ (g.obj.vertexCut_succ a d)).trans
        (CellFamily.succ_hatStep g.obj.family a d).symm⟩⟩

end OccupiedGrid

namespace CellFamily

variable {p q : CellFamily.{u} K} {f : p ⟶ q} {s : q ⟶ p}

/-- A map of families that can be undone gives an inclusion of the grids around them. -/
theorem Undoes.isInclusion_hatGrid (h : Undoes f s) :
    OccupiedGrid.IsInclusion ((hatGrid K).map (⟨s, h.1⟩ : (⟨q⟩ : WideSubcategory _) ⟶ ⟨p⟩)) :=
  fun (b : Fin q.card) => ⟨toFun s h.1 b, OccupiedGrid.cellHom_comp_eq_iff.2 fun d => by
    change (cutAt q d).symm ((cutAt p d (hatStep p _ d).castSucc).pull s h.1) =
      (hatStep q b d).castSucc ∧
        (cutAt q d).symm ((cutAt p d (hatStep p _ d).succ).pull s h.1) = (hatStep q b d).succ
    rw [castSucc_hatStep, castSucc_hatStep, succ_hatStep, succ_hatStep, OrderIso.apply_symm_apply,
      OrderIso.apply_symm_apply, h.pull_start, h.pull_stop]
    exact ⟨rfl, rfl⟩⟩

end CellFamily

end FactorizationHomology
