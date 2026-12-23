import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.UnitInsertion
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsInert
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Inert pointed maps into partial grids

For a point of a finite pointed set `m`, the partial grids under `m` along inert maps of occupied
cells which keep this point form a category with weakly contractible nerve. Those with a single
occupied cell map out of their single discs, which all map to the unit disc; a general one maps
onto boxes around the kept disc, and the maps out of it onto grids with one occupied cell factor
through the boxes they cover.

## Main definitions

* `Canon.PartialGrid.InertArrows`

## Main results

* `Canon.PartialGrid.isWeakEquivalence_keptArrows`
-/

open CategoryTheory Limits Opposite Simplicial

namespace Canon

/-- Inert maps of pointed sets compose. -/
theorem SegalGamma.IsInert.comp {X Y Z : SegalGamma} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SegalGamma.IsInert f) (hg : SegalGamma.IsInert g) : SegalGamma.IsInert (f ≫ g) :=
  fun j ↦ by
    obtain ⟨y, hy, huy⟩ := hg j
    obtain ⟨x, hx, hux⟩ := hf y
    refine ⟨x, Option.bind_eq_some_iff.2 ⟨y, hx, hy⟩, fun x' h ↦ ?_⟩
    obtain ⟨y', hx', hy'⟩ := Option.bind_eq_some_iff.1 h
    exact hux x' (huy y' hy' ▸ hx')

/-- A map following an inert map is inert when the composite is. -/
theorem SegalGamma.IsInert.of_comp {X Y Z : SegalGamma} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SegalGamma.IsInert f) (hfg : SegalGamma.IsInert (f ≫ g)) : SegalGamma.IsInert g :=
  fun j ↦ by
    obtain ⟨x, hx, hux⟩ := hfg j
    obtain ⟨y, hy, hy'⟩ := Option.bind_eq_some_iff.1 hx
    refine ⟨y, hy', fun y' h ↦ ?_⟩
    obtain ⟨x', hx', -⟩ := hf y'
    obtain rfl := hux x' (Option.bind_eq_some_iff.2 ⟨y', hx', h⟩)
    exact Option.some.inj (hx'.symm.trans hy)

namespace PartialGrid

variable {n : ℕ}

/-- The position of an occupied cell along an axis. -/
abbrev axisCell (X : PartialGrid n) (s : Fin X.size.card) (i : Fin n) : Fin (X.index i).len :=
  finPiFinEquiv.symm (X.cell s) i

theorem covers_axisCell {X Y : PartialGrid n} (u : X ⟶ Y) {s : Fin X.size.card}
    {r : Fin Y.size.card} (h : (occupiedMap u).toFun s = some r) (i : Fin n) :
    SegalGamma.Covers (u.1 i) (Y.axisCell r i) (X.axisCell s i) :=
  (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 ((occupiedMap_eq_some_iff u s r).1 h) i

/-- Maps out of one disc carrying it to the same cell are equal. -/
theorem hom_ext_of_single {X V : PartialGrid n} {s : Fin X.size.card} {r : Fin V.size.card}
    {a b : single X s ⟶ V} (ha : (occupiedMap a).toFun (0 : Fin 1) = some r)
    (hb : (occupiedMap b).toFun (0 : Fin 1) = some r) : a = b := by
  refine Subtype.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun x ↦ ?_)))
  have hc : ∀ {u : single X s ⟶ V}, (occupiedMap u).toFun (0 : Fin 1) = some r →
      (((u.1 i).toOrderHom x : ℕ) = if (x : ℕ) ≤ V.axisCell r i then 0 else 1) := fun {u} hu ↦ by
    obtain ⟨h₀, h₁⟩ := covers_axisCell u hu i
    have hz : ((single X s).axisCell (0 : Fin 1) i : ℕ) = 0 :=
      congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ 0)
    have hx : ((u.1 i).toOrderHom x : ℕ) < 2 := ((u.1 i).toOrderHom x).isLt
    rw [hz] at h₀ h₁
    split_ifs with h
    · have := Fin.le_def.1 ((u.1 i).toOrderHom.monotone
        (show x ≤ (V.axisCell r i).castSucc from Fin.le_def.2 h))
      omega
    · have := Fin.le_def.1 ((u.1 i).toOrderHom.monotone
        (show (V.axisCell r i).succ ≤ x from Fin.le_def.2 (by rw [Fin.val_succ]; omega)))
      omega
  exact Fin.ext ((hc ha).trans (hc hb).symm)

/-- The unit disc as a partial grid with one cell. -/
noncomputable def unitDisc (n : ℕ) : PartialGrid n where
  index := MultiSimplex.one n
  coord _ _ := 0
  radius := 1
  radius_pos := one_pos
  spaced _ (e e' : Fin 1) h := absurd h (Subsingleton.elim e e').not_lt
  size := SegalGamma.mk 1
  cell _ := finPiFinEquiv fun _ ↦ (0 : Fin 1)
  cell_injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  inside _ := by
    rw [show (WithLp.toLp 2 fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl, norm_zero, zero_add]

/-- One disc into the unit disc. -/
noncomputable def toUnitDisc (X : PartialGrid n) (s : Fin X.size.card) :
    single X s ⟶ unitDisc n :=
  ⟨𝟙 _, fun r γ _ ↦ ⟨(0 : Fin 1), finPiFinEquiv.symm.injective
    (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _), by
      have h₀ : (unitDisc n).centre (0 : Fin 1) = 0 := rfl
      rw [h₀, dist_zero_right]
      exact X.inside s⟩⟩

/-- The inclusion of an interval of edges. -/
def shiftHom (a : SimplexCategory) (p l : ℕ) (h : p + l ≤ a.len) : ⦋l⦌ ⟶ a :=
  SimplexCategory.Hom.mk ⟨fun x : Fin (l + 1) ↦
    (⟨p + x, by omega⟩ : Fin (a.len + 1)), fun x y hxy ↦ Fin.le_def.2 (by
      simp only
      have : (x : ℕ) ≤ (y : ℕ) := hxy
      omega)⟩

theorem covers_shiftHom {a : SimplexCategory} {p l : ℕ} {h : p + l ≤ a.len}
    {j : Fin (⦋l⦌ : SimplexCategory).len} {e : Fin a.len} :
    SegalGamma.Covers (shiftHom a p l h) j e ↔ (e : ℕ) = p + (j : ℕ) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ by
    change p + (j : ℕ) ≤ e at h₁
    change (e : ℕ) < p + ((j : ℕ) + 1) at h₂
    omega,
  fun he ↦ ⟨show p + (j : ℕ) ≤ e by omega, show (e : ℕ) < p + ((j : ℕ) + 1) by omega⟩⟩

/-- A box of cells around an occupied one with no other occupied cell. -/
structure Box (X : PartialGrid n) (s : Fin X.size.card) where
  /-- The first vertices. -/
  lo : ∀ i, Fin ((X.index i).len + 1)
  /-- The last vertices. -/
  hi : ∀ i, Fin ((X.index i).len + 1)
  lo_le : ∀ i, (lo i : ℕ) ≤ X.axisCell s i
  lt_hi : ∀ i, (X.axisCell s i : ℕ) < hi i
  only : ∀ s', (∀ i, (lo i : ℕ) ≤ X.axisCell s' i ∧ (X.axisCell s' i : ℕ) < hi i) → s' = s

namespace Box

variable {X V : PartialGrid n} {s : Fin X.size.card} (B : Box X s)

theorem lo_add_le (i : Fin n) : (B.lo i : ℕ) + ((B.hi i : ℕ) - B.lo i) ≤ (X.index i).len := by
  have := B.lo_le i
  have := B.lt_hi i
  have := (B.hi i).isLt
  omega

/-- The disc in its box. -/
noncomputable def grid : PartialGrid n where
  index i := ⦋(B.hi i : ℕ) - B.lo i⦌
  coord i e := X.coord i ⟨B.lo i + e,
    lt_of_lt_of_le (Nat.add_lt_add_left e.isLt _) (B.lo_add_le i)⟩
  radius := X.radius
  radius_pos := X.radius_pos
  spaced i e e' h := X.spaced i _ _ (Fin.lt_def.2 (Nat.add_lt_add_left h _))
  size := SegalGamma.mk 1
  cell _ := finPiFinEquiv fun i ↦ ⟨(X.axisCell s i : ℕ) - B.lo i, by
    have := B.lo_le i
    have := B.lt_hi i
    show _ < (B.hi i : ℕ) - B.lo i
    omega⟩
  cell_injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  inside _ := by
    refine le_of_eq_of_le ?_ (X.inside s)
    refine congrArg (fun v : Fin n → ℝ ↦ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ +
      X.radius) (funext fun i ↦ congrArg (X.coord i) (Fin.ext ?_))
    refine (congrArg (fun k : ℕ ↦ (B.lo i : ℕ) + k)
      (congrArg Fin.val (congrFun (finPiFinEquiv.symm_apply_apply _) i))).trans ?_
    exact Nat.add_sub_cancel' (B.lo_le i)

theorem axisCell_grid (r : Fin B.grid.size.card) (i : Fin n) :
    (B.grid.axisCell r i : ℕ) = (X.axisCell s i : ℕ) - B.lo i :=
  congrArg Fin.val (congrFun (finPiFinEquiv.symm_apply_apply _) i)

theorem centre_grid (r : Fin B.grid.size.card) : B.grid.centre r = X.centre s := by
  refine congrArg (WithLp.toLp 2) (funext fun i ↦ congrArg (X.coord i) (Fin.ext ?_))
  have := B.lo_le i
  show (B.lo i : ℕ) + (B.grid.axisCell r i : ℕ) = X.axisCell s i
  rw [B.axisCell_grid r i]
  omega

/-- The restriction of a grid to a box. -/
noncomputable def toHom : X ⟶ B.grid :=
  ⟨fun i ↦ shiftHom (X.index i) (B.lo i) _ (B.lo_add_le i), fun s' γ h ↦ by
    have hc := fun i ↦ covers_shiftHom.1 ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 h i)
    obtain rfl : s' = s := B.only s' fun i ↦ by
      have := (finPiFinEquiv.symm γ i).isLt
      have := hc i
      change (finPiFinEquiv.symm γ i : ℕ) < (B.hi i : ℕ) - B.lo i at *
      exact ⟨show (B.lo i : ℕ) ≤ finPiFinEquiv.symm (X.cell s') i by omega,
        show (finPiFinEquiv.symm (X.cell s') i : ℕ) < B.hi i by omega⟩
    refine ⟨⟨0, Nat.one_pos⟩, finPiFinEquiv.symm.injective (funext fun i ↦ Fin.ext ?_), ?_⟩
    · refine (B.axisCell_grid _ i).trans ?_
      have := hc i
      show (finPiFinEquiv.symm (X.cell s') i : ℕ) - B.lo i = _
      omega
    · show dist _ (B.grid.centre ⟨0, Nat.one_pos⟩) + X.radius ≤ X.radius
      rw [B.centre_grid, dist_self, zero_add]⟩

theorem toHom_apply_self : (occupiedMap B.toHom).toFun s = some ⟨0, Nat.one_pos⟩ :=
  (occupiedMap_eq_some_iff _ _ _).2 ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦
    (covers_shiftHom (h := B.lo_add_le i)).2 (by
      have := B.lo_le i
      show (X.axisCell s i : ℕ) = B.lo i + (B.grid.axisCell ⟨0, Nat.one_pos⟩ i : ℕ)
      rw [B.axisCell_grid]
      omega))

theorem occupiedMap_toHom : occupiedMap B.toHom = SegalGamma.proj X.size.card s := by
  refine SegalGamma.Hom.ext (funext fun s' ↦ ?_)
  show _ = if s' = s then some (0 : Fin 1) else none
  split_ifs with hs
  · subst hs
    exact B.toHom_apply_self
  · by_contra hne
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
    refine hs (B.only s' fun i ↦ ?_)
    have := (covers_shiftHom (h := B.lo_add_le i)).1 (covers_axisCell B.toHom hr i)
    have := (B.grid.axisCell r i).isLt
    change (B.grid.axisCell r i : ℕ) < (B.hi i : ℕ) - B.lo i at this
    constructor <;> omega

/-- Maps out of a box are known after restriction to it. -/
theorem toHom_cancel {a b : B.grid ⟶ V} (h : B.toHom ≫ a = B.toHom ≫ b) : a = b :=
  Subtype.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by
    have e := congrArg (fun u : X ⟶ V ↦ ((u.1 i).toOrderHom x : ℕ)) h
    change (B.lo i : ℕ) + ((a.1 i).toOrderHom x : ℕ) =
      B.lo i + ((b.1 i).toOrderHom x : ℕ) at e
    exact Fin.ext (by omega))))

variable (u : X ⟶ V) {r : Fin V.size.card} (hu : (occupiedMap u).toFun s = some r)
  (honly : ∀ s', (occupiedMap u).toFun s' ≠ none → s' = s)

/-- The box of the cells covered by a map keeping one disc. -/
noncomputable def ofHom : Box X s where
  lo i := (u.1 i).toOrderHom 0
  hi i := (u.1 i).toOrderHom (Fin.last _)
  lo_le i := (Fin.le_def.1 ((u.1 i).toOrderHom.monotone (Fin.zero_le _))).trans
    (covers_axisCell u hu i).1
  lt_hi i := lt_of_lt_of_le (covers_axisCell u hu i).2
    (Fin.le_def.1 ((u.1 i).toOrderHom.monotone (Fin.le_last _)))
  only s' h := honly s' fun hn ↦ by
    choose γ _ _ hγ using fun i ↦ SegalGamma.exists_covers_of_between (u.1 i) (X.axisCell s' i)
      (V.index i).len 0 (Fin.last _) (Nat.zero_add _).symm (h i).1 (h i).2
    have hs := (SegalGamma.ofSimplicesHom_eq_some_iff u.1 (X.cell s') (finPiFinEquiv γ)).2
      fun i ↦ by rw [Equiv.symm_apply_apply]; exact hγ i
    obtain ⟨t, ht, -⟩ := u.2 s' _ hs
    have := (occupiedMap_eq_some_iff u s' t).2 (ht ▸ hs)
    rw [hn] at this
    exact Option.some_ne_none t this.symm

/-- A map keeping one disc factors through its box. -/
noncomputable def factor : (ofHom u hu honly).grid ⟶ V :=
  ⟨fun i ↦ SimplexCategory.Hom.mk
    ⟨fun x ↦ (⟨((u.1 i).toOrderHom x : ℕ) - (u.1 i).toOrderHom 0, Nat.lt_succ_of_le
        (Nat.sub_le_sub_right (Fin.le_def.1 ((u.1 i).toOrderHom.monotone (Fin.le_last x))) _)⟩ :
          Fin (((u.1 i).toOrderHom (Fin.last _) : ℕ) - (u.1 i).toOrderHom 0 + 1)),
      fun x y hxy ↦ Fin.le_def.2 (Nat.sub_le_sub_right
        (Fin.le_def.1 ((u.1 i).toOrderHom.monotone hxy)) _)⟩, fun s₀ γ h ↦ by
    have hs : (SegalGamma.ofSimplicesHom u.1).toFun (X.cell s) = some γ := by
      refine (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ ?_
      have hz := (ofHom u hu honly).axisCell_grid s₀ i
      obtain ⟨h₁, h₂⟩ := (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 h i
      change ((u.1 i).toOrderHom _ : ℕ) - (u.1 i).toOrderHom 0 ≤
        (ofHom u hu honly).grid.axisCell s₀ i at h₁
      change ((ofHom u hu honly).grid.axisCell s₀ i : ℕ) <
        ((u.1 i).toOrderHom _ : ℕ) - (u.1 i).toOrderHom 0 at h₂
      rw [hz] at h₁ h₂
      change ((u.1 i).toOrderHom _ : ℕ) - _ ≤ (X.axisCell s i : ℕ) - (u.1 i).toOrderHom 0 at h₁
      change (X.axisCell s i : ℕ) - ((u.1 i).toOrderHom 0 : ℕ) < _ at h₂
      have := Fin.le_def.1 ((u.1 i).toOrderHom.monotone
        (Fin.zero_le (finPiFinEquiv.symm γ i).castSucc))
      have : ((u.1 i).toOrderHom 0 : ℕ) ≤ X.axisCell s i := (ofHom u hu honly).lo_le i
      refine ⟨show _ ≤ (X.axisCell s i : ℕ) by omega, show (X.axisCell s i : ℕ) < _ by omega⟩
    obtain ⟨t, ht, hd⟩ := u.2 s γ hs
    exact ⟨t, ht, by rwa [centre_grid]⟩⟩

theorem toHom_factor : (ofHom u hu honly).toHom ≫ factor u hu honly = u :=
  Subtype.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    Fin.ext (by
      show ((u.1 i).toOrderHom 0 : ℕ) +
        (((u.1 i).toOrderHom x : ℕ) - (u.1 i).toOrderHom 0) = (u.1 i).toOrderHom x
      have := Fin.le_def.1 ((u.1 i).toOrderHom.monotone (Fin.zero_le x))
      omega))))

variable {B} {B' : Box X s}

/-- A box inside another. -/
def Le (B B' : Box X s) : Prop :=
  ∀ i, (B.lo i : ℕ) ≤ B'.lo i ∧ (B'.hi i : ℕ) ≤ B.hi i

/-- Restriction to a smaller box. -/
noncomputable def shrink (h : Le B B') : B.grid ⟶ B'.grid :=
  ⟨fun i ↦ shiftHom (B.grid.index i) ((B'.lo i : ℕ) - B.lo i) _ (by
      have := h i
      have := B'.lo_le i
      have := B'.lt_hi i
      show _ ≤ (B.hi i : ℕ) - B.lo i
      omega), fun r γ hγ ↦ by
    refine ⟨⟨0, Nat.one_pos⟩, finPiFinEquiv.symm.injective (funext fun i ↦ Fin.ext ?_), ?_⟩
    · have hc := covers_shiftHom.1 ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 hγ i)
      have hz := B.axisCell_grid r i
      have hi := h i
      have hl := B'.lo_le i
      refine (B'.axisCell_grid _ i).trans ?_
      simp only [axisCell] at hz hl ⊢
      omega
    · show dist _ (B'.grid.centre ⟨0, Nat.one_pos⟩) + X.radius ≤ X.radius
      rw [centre_grid, centre_grid, dist_self, zero_add]⟩

theorem toHom_shrink (h : Le B B') : B.toHom ≫ shrink h = B'.toHom :=
  Subtype.ext (funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦
    Fin.ext (by
      show (B.lo i : ℕ) + (((B'.lo i : ℕ) - B.lo i) + (x : ℕ)) = (B'.lo i : ℕ) + x
      have := h i
      omega))))

variable (X s) in
/-- The occupied cell alone. -/
noncomputable def exact : Box X s where
  lo i := (X.axisCell s i).castSucc
  hi i := (X.axisCell s i).succ
  lo_le _ := le_rfl
  lt_hi i := Nat.lt_succ_self _
  only s' h := X.cell_injective (finPiFinEquiv.symm.injective (funext fun i ↦ Fin.ext (by
    have := h i
    simp only [Fin.val_castSucc, Fin.val_succ, axisCell] at this
    omega)))

theorem le_exact : Le B (exact X s) := fun i ↦ by
  have := B.lo_le i
  have := B.lt_hi i
  simp only [exact, Fin.val_castSucc, Fin.val_succ]
  omega

end Box

variable (n) (m : SegalGamma)

/-- The inert pointed maps out of `m` into occupied cells. -/
abbrev InertArrows : Type :=
  ObjectProperty.FullSubcategory fun f : StructuredArrow m (occupied n) ↦ SegalGamma.IsInert f.hom

variable (t : Fin m.card)

/-- The inert pointed maps out of `m` which keep a point. -/
abbrev KeptArrows : Type :=
  ObjectProperty.FullSubcategory fun f : InertArrows n m ↦ f.obj.hom.toFun t ≠ none

/-- Those onto grids with one occupied cell. -/
abbrev KeptSingles : Type :=
  ObjectProperty.FullSubcategory fun f : KeptArrows n m t ↦ f.obj.obj.right.size.card = 1

variable {n m t}

/-- An arrow keeping the point. -/
noncomputable abbrev keptObj (X : PartialGrid n) (f : m ⟶ X.size) (hf : SegalGamma.IsInert f)
    (ht : f.toFun t ≠ none) : KeptArrows n m t :=
  ⟨⟨StructuredArrow.mk (T := occupied n) f, hf⟩, ht⟩

/-- The grid of an arrow keeping the point. -/
noncomputable abbrev keptGrid (A : KeptArrows n m t) : PartialGrid n :=
  A.obj.obj.right

/-- A map of arrows keeping the point. -/
noncomputable abbrev keptHom {A B : KeptArrows n m t} (v : keptGrid A ⟶ keptGrid B)
    (w : A.obj.obj.hom ≫ (occupied n).map v = B.obj.obj.hom) : A ⟶ B :=
  ObjectProperty.homMk (ObjectProperty.homMk (StructuredArrow.homMk v w))

theorem keptHom_ext {A B : KeptArrows n m t} {a b : A ⟶ B}
    (h : a.hom.hom.right = b.hom.hom.right) : a = b :=
  InducedCategory.hom_ext (InducedCategory.hom_ext (StructuredArrow.hom_ext _ _ h))

/-- The kept cell. -/
noncomputable def keptPoint (A : KeptArrows n m t) : Fin (keptGrid A).size.card :=
  (Option.ne_none_iff_exists'.1 A.property).choose

theorem keptPoint_spec (A : KeptArrows n m t) :
    A.obj.obj.hom.toFun t = some (keptPoint A) :=
  (Option.ne_none_iff_exists'.1 A.property).choose_spec

theorem map_keptPoint {A B : KeptArrows n m t} (a : A ⟶ B) :
    (occupiedMap a.hom.hom.right).toFun (keptPoint A) = some (keptPoint B) := by
  have h := congrArg (fun f : m ⟶ (keptGrid B).size ↦ f.toFun t)
    (StructuredArrow.w a.hom.hom)
  change (A.obj.obj.hom.toFun t).bind _ = B.obj.obj.hom.toFun t at h
  rw [keptPoint_spec, keptPoint_spec] at h
  exact h

/-- The point of one of the grids with one occupied cell. -/
theorem eq_keptPoint (B : KeptSingles n m t) (r : Fin (keptGrid B.obj).size.card) :
    r = keptPoint B.obj :=
  Fin.ext (by
    have := r.isLt
    have := (keptPoint B.obj).isLt
    have h₁ : (keptGrid B.obj).size.card = 1 := B.property
    omega)

/-- Into a grid with one occupied cell only the kept disc is carried. -/
theorem eq_keptPoint_of_ne_none {A : KeptArrows n m t} {B : KeptSingles n m t} (a : A ⟶ B.obj)
    {s : Fin (keptGrid A).size.card} (hs : (occupiedMap a.hom.hom.right).toFun s ≠ none) :
    s = keptPoint A := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hs
  obtain ⟨t', ht', -⟩ := A.obj.property s
  have h := congrArg (fun f : m ⟶ (keptGrid B.obj).size ↦ f.toFun t')
    (StructuredArrow.w a.hom.hom)
  change (A.obj.obj.hom.toFun t').bind _ = B.obj.obj.obj.hom.toFun t' at h
  rw [ht'] at h
  replace h : some r = B.obj.obj.obj.hom.toFun t' := hr.symm.trans h
  rw [eq_keptPoint B r] at h
  obtain rfl : t' = t := (B.obj.obj.property (keptPoint B.obj)).unique h.symm (keptPoint_spec _)
  exact Option.some.inj (ht'.symm.trans (keptPoint_spec A))

/-- A map onto the kept disc alone. -/
noncomputable abbrev alongPoint (A : KeptArrows n m t) : m ⟶ SegalGamma.mk 1 :=
  A.obj.obj.hom ≫ SegalGamma.proj _ (keptPoint A)

theorem alongPoint_ne_none (A : KeptArrows n m t) : (alongPoint A).toFun t ≠ none := by
  show (A.obj.obj.hom.toFun t).bind _ ≠ none
  rw [keptPoint_spec]
  exact ne_of_eq_of_ne (if_pos rfl) (Option.some_ne_none (0 : Fin 1))

theorem isInert_alongPoint (A : KeptArrows n m t) : SegalGamma.IsInert (alongPoint A) :=
  A.obj.property.comp fun j ↦ ⟨keptPoint A, by
    simp [SegalGamma.proj, Subsingleton.elim (α := Fin 1) j 0], fun i h ↦ by
      simp [SegalGamma.proj] at h
      exact h.1⟩

section Singles

/-- The kept disc alone. -/
noncomputable def keptSingle (A : KeptArrows n m t) : KeptSingles n m t :=
  ⟨keptObj (single (keptGrid A) (keptPoint A)) (alongPoint A) (isInert_alongPoint A)
    (alongPoint_ne_none A), rfl⟩

theorem subsingleton_hom_keptSingle (A : KeptArrows n m t) (B : KeptSingles n m t) :
    Subsingleton (keptSingle A ⟶ B) := by
  refine ⟨fun a b ↦ InducedCategory.hom_ext (keptHom_ext ?_)⟩
  have h : ∀ c : keptSingle A ⟶ B, (occupiedMap c.hom.hom.hom.right).toFun (0 : Fin 1) =
      some (keptPoint B.obj) := fun c ↦ by
    rw [← map_keptPoint c.hom]
    exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)
  exact hom_ext_of_single (h a) (h b)

theorem alongPoint_comp_fromSingle (A : KeptSingles n m t) :
    alongPoint A.obj ≫ occupiedMap (fromSingle (keptGrid A.obj) (keptPoint A.obj)) =
      A.obj.obj.obj.hom := by
  have h : (occupiedMap (fromSingle (keptGrid A.obj) (keptPoint A.obj))).toFun (0 : Fin 1) =
      some (keptPoint A.obj) := by
    refine (occupiedMap_eq_some_iff _ _ _).2 ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2
      fun i ↦ ?_)
    have hz : (finPiFinEquiv.symm ((single (keptGrid A.obj) (keptPoint A.obj)).cell (0 : Fin 1))
        i : ℕ) = 0 := congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ 0)
    refine ⟨?_, ?_⟩ <;> rw [hz]
    · exact le_of_eq (congrArg Fin.val (if_pos le_rfl :
        (if (axisCell (keptGrid A.obj) (keptPoint A.obj) i).castSucc ≤
          (axisCell (keptGrid A.obj) (keptPoint A.obj) i).castSucc then (0 : Fin 2) else 1) = 0))
    · exact Nat.one_pos.trans_le (le_of_eq (congrArg Fin.val (if_neg (fun hle ↦
        absurd (Fin.le_def.1 hle) (Nat.not_succ_le_self _)) :
        (if (axisCell (keptGrid A.obj) (keptPoint A.obj) i).succ ≤
          (axisCell (keptGrid A.obj) (keptPoint A.obj) i).castSucc then (0 : Fin 2)
              else 1) = 1)).symm)
  refine SegalGamma.Hom.ext (funext fun t' ↦ ?_)
  show ((A.obj.obj.obj.hom.toFun t').bind (SegalGamma.proj _ (keptPoint A.obj)).toFun).bind _ = _
  rcases ht' : A.obj.obj.obj.hom.toFun t' with - | r
  · rfl
  · obtain rfl := eq_keptPoint A r
    show ((SegalGamma.proj _ (keptPoint A.obj)).toFun (keptPoint A.obj)).bind _ = _
    erw [show (SegalGamma.proj _ (keptPoint A.obj)).toFun (keptPoint A.obj) =
      some (0 : Fin 1) from if_pos rfl]
    exact h

/-- The kept disc alone, functorially. -/
noncomputable def singleFunctor : KeptSingles n m t ⥤ KeptSingles n m t where
  obj A := keptSingle A.obj
  map {A B} a := ObjectProperty.homMk (keptHom
    (fromSingle (keptGrid A.obj) (keptPoint A.obj) ≫ a.hom.hom.hom.right ≫
      toSingle (keptGrid B.obj) (keptPoint B.obj)) (by
      refine (congrArg (fun g : SegalGamma.mk 1 ⟶ SegalGamma.mk 1 ↦ alongPoint A.obj ≫ g)
        (((occupied n).map_comp _ _).trans (congrArg _ ((occupied n).map_comp _ _)))).trans ?_
      show alongPoint A.obj ≫ occupiedMap (fromSingle (keptGrid A.obj) (keptPoint A.obj)) ≫
        occupiedMap a.hom.hom.hom.right ≫ occupiedMap (toSingle _ _) = _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ occupiedMap _ ≫ occupiedMap _)
        (alongPoint_comp_fromSingle A)).trans ((Category.assoc _ _ _).symm.trans ?_))
      rw [occupiedMap_toSingle]
      exact congrArg (· ≫ SegalGamma.proj _ (keptPoint B.obj))
        (StructuredArrow.w a.hom.hom.hom)))
  map_id _ := (subsingleton_hom_keptSingle _ _).elim _ _
  map_comp _ _ := (subsingleton_hom_keptSingle _ _).elim _ _

theorem eqvGen_keptSingles (T : KeptSingles n m t) :
    ∃ U : KeptSingles n m t, Relation.EqvGen HasNatTrans (𝟭 _) ((Functor.const _).obj U) := by
  let f : m ⟶ (unitDisc n).size := alongPoint T.obj
  refine ⟨⟨keptObj (unitDisc n) f (isInert_alongPoint _) (alongPoint_ne_none _), rfl⟩,
    .trans _ (singleFunctor (t := t)) _ (.symm _ _ (.rel _ _ ⟨?_⟩)) (.rel _ _ ⟨?_⟩)⟩
  · exact
      { app := fun A ↦ ObjectProperty.homMk (keptHom
          (fromSingle (keptGrid A.obj) (keptPoint A.obj)) (alongPoint_comp_fromSingle A))
        naturality := fun _ _ _ ↦ (subsingleton_hom_keptSingle _ _).elim _ _ }
  · refine
      { app := fun A ↦ ObjectProperty.homMk (keptHom
          (toUnitDisc (keptGrid A.obj) (keptPoint A.obj)) ?_)
        naturality := fun _ _ _ ↦ (subsingleton_hom_keptSingle _ _).elim _ _ }
    show alongPoint A.obj ≫ occupiedMap (toUnitDisc _ _) = f
    refine SegalGamma.Hom.ext (funext fun t' ↦ ?_)
    have hT : (occupiedMap (toUnitDisc (keptGrid A.obj) (keptPoint A.obj))).toFun (0 : Fin 1) =
        some (0 : Fin 1) := by
      refine (occupiedMap_eq_some_iff _ _ _).2 ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2
        fun i ↦ ?_)
      rw [show finPiFinEquiv.symm ((unitDisc n).cell (0 : Fin 1)) i = (0 : Fin 1) from
        Subsingleton.elim (α := Fin 1) _ _]
      exact ⟨le_of_eq_of_le rfl (Nat.zero_le _), show _ < 1 from
        lt_of_eq_of_lt (congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ 0)) Nat.one_pos⟩
    have hall : ∀ B : KeptSingles n m t, ∀ t', (alongPoint B.obj).toFun t' =
        if t' = t then some (0 : Fin 1) else none := fun B t' ↦ by
      split_ifs with h
      · subst h
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (alongPoint_ne_none B.obj)
        rw [hr]
        exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
      · by_contra hne
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 (alongPoint_ne_none B.obj)
        exact h ((isInert_alongPoint B.obj r).unique hr
          (hr'.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))))
    show ((alongPoint A.obj).toFun t').bind _ = (alongPoint T.obj).toFun t'
    rw [hall A t', hall T t']
    split_ifs
    · exact (Option.bind_some _ _).trans hT
    · rfl

end Singles

section Boxes

variable (A : KeptArrows n m t)

/-- The disc in a box, with the map onto the kept disc. -/
noncomputable abbrev boxObj (B : Box (keptGrid A) (keptPoint A)) : KeptSingles n m t :=
  ⟨keptObj B.grid (alongPoint A) (isInert_alongPoint A) (alongPoint_ne_none A), rfl⟩

/-- A box around the kept disc, under the arrow. -/
noncomputable abbrev boxArrow (B : Box (keptGrid A) (keptPoint A)) :
    StructuredArrow A (ObjectProperty.ι fun f : KeptArrows n m t ↦
      f.obj.obj.right.size.card = 1) :=
  StructuredArrow.mk (T := ObjectProperty.ι fun f : KeptArrows n m t ↦
      f.obj.obj.right.size.card = 1) (Y := boxObj A B) (show A ⟶ keptObj B.grid (alongPoint A)
          (isInert_alongPoint A)
      (alongPoint_ne_none A) from keptHom B.toHom (by
      show A.obj.obj.hom ≫ occupiedMap B.toHom = _
      rw [B.occupiedMap_toHom]
      rfl))

theorem subsingleton_hom_boxArrow (B : Box (keptGrid A) (keptPoint A))
    (C : StructuredArrow A (ObjectProperty.ι fun f : KeptArrows n m t ↦
      f.obj.obj.right.size.card = 1)) : Subsingleton (boxArrow A B ⟶ C) := by
  refine ⟨fun a b ↦ StructuredArrow.hom_ext _ _ (InducedCategory.hom_ext (keptHom_ext
    (B.toHom_cancel ?_)))⟩
  exact congrArg (fun c : A ⟶ C.right.obj ↦ c.hom.hom.right)
    ((StructuredArrow.w a).trans (StructuredArrow.w b).symm)

variable {A}

/-- The box covered by an arrow onto a grid with one occupied cell. -/
noncomputable abbrev coveredBox (C : StructuredArrow A (ObjectProperty.ι
    fun f : KeptArrows n m t ↦ f.obj.obj.right.size.card = 1)) :
    Box (keptGrid A) (keptPoint A) :=
  Box.ofHom C.hom.hom.hom.right (map_keptPoint C.hom)
    fun _ hs ↦ eq_keptPoint_of_ne_none C.hom hs

theorem le_coveredBox {C C' : StructuredArrow A (ObjectProperty.ι
    fun f : KeptArrows n m t ↦ f.obj.obj.right.size.card = 1)} (c : C ⟶ C') :
    Box.Le (coveredBox C) (coveredBox C') := fun i ↦ by
  have hθ : C'.hom.hom.hom.right.1 i =
      c.right.hom.hom.hom.right.1 i ≫ C.hom.hom.hom.right.1 i :=
    (congrArg (fun a : A ⟶ C'.right.obj ↦ a.hom.hom.right.1 i) (StructuredArrow.w c)).symm
  constructor
  · show ((C.hom.hom.hom.right.1 i).toOrderHom 0 : ℕ) ≤ (C'.hom.hom.hom.right.1 i).toOrderHom 0
    rw [hθ]
    exact Fin.le_def.1 ((C.hom.hom.hom.right.1 i).toOrderHom.monotone (Fin.zero_le _))
  · show ((C'.hom.hom.hom.right.1 i).toOrderHom (Fin.last _) : ℕ) ≤
      (C.hom.hom.hom.right.1 i).toOrderHom (Fin.last _)
    rw [hθ]
    exact Fin.le_def.1 ((C.hom.hom.hom.right.1 i).toOrderHom.monotone (Fin.le_last _))

/-- A map of boxes under the arrow. -/
noncomputable def shrinkHom {B B' : Box (keptGrid A) (keptPoint A)} (h : Box.Le B B') :
    boxArrow A B ⟶ boxArrow A B' :=
  StructuredArrow.homMk (ObjectProperty.homMk (keptHom (Box.shrink h) (by
    show alongPoint A ≫ occupiedMap (Box.shrink h) = alongPoint A
    refine (congrArg (fun g ↦ (A.obj.obj.hom ≫ g) ≫ occupiedMap (Box.shrink h))
      B.occupiedMap_toHom.symm).trans ((Category.assoc _ _ _).trans (congrArg _ ?_))
    exact (((occupied n).map_comp B.toHom (Box.shrink h)).symm.trans
      (congrArg occupiedMap (Box.toHom_shrink h))).trans B'.occupiedMap_toHom)))
    (keptHom_ext (Box.toHom_shrink h))

variable (A) in
theorem eqvGen_structuredArrow : Relation.EqvGen HasNatTrans (𝟭 _)
    ((Functor.const (StructuredArrow A (ObjectProperty.ι fun f : KeptArrows n m t ↦
      f.obj.obj.right.size.card = 1))).obj (boxArrow A (Box.exact _ _))) := by
  let G : StructuredArrow A (ObjectProperty.ι fun f : KeptArrows n m t ↦
      f.obj.obj.right.size.card = 1) ⥤ StructuredArrow A (ObjectProperty.ι
        fun f : KeptArrows n m t ↦ f.obj.obj.right.size.card = 1) :=
    { obj := fun C ↦ boxArrow A (coveredBox C)
      map := fun c ↦ shrinkHom (le_coveredBox c)
      map_id := fun _ ↦ (subsingleton_hom_boxArrow _ _ _).elim _ _
      map_comp := fun _ _ ↦ (subsingleton_hom_boxArrow _ _ _).elim _ _ }
  refine .trans _ G _ (.symm _ _ (.rel _ _ ⟨?_⟩)) (.rel _ _ ⟨?_⟩)
  · refine
      { app := fun C ↦ StructuredArrow.homMk (ObjectProperty.homMk (keptHom
          (Box.factor _ (map_keptPoint C.hom) fun _ hs ↦ eq_keptPoint_of_ne_none C.hom hs) ?_))
            (keptHom_ext (Box.toHom_factor _ _ _))
        naturality := fun _ _ _ ↦ (subsingleton_hom_boxArrow _ _ _).elim _ _ }
    refine Eq.trans ?_ (StructuredArrow.w C.hom.hom.hom)
    show alongPoint A ≫ occupiedMap (Box.factor C.hom.hom.hom.right (map_keptPoint C.hom)
      fun _ hs ↦ eq_keptPoint_of_ne_none C.hom hs) = A.obj.obj.hom ≫ occupiedMap C.hom.hom.hom.right
    refine (congrArg (fun g ↦ (A.obj.obj.hom ≫ g) ≫ _)
      (coveredBox C).occupiedMap_toHom.symm).trans ((Category.assoc _ _ _).trans (congrArg _ ?_))
    exact ((occupied n).map_comp _ _).symm.trans (congrArg occupiedMap (Box.toHom_factor _ _ _))
  · exact
      { app := fun C ↦ shrinkHom Box.le_exact
        naturality := fun _ _ _ ↦ (subsingleton_hom_boxArrow _ _ _).elim _ _ }

end Boxes

variable (n m t) in
/-- The inert pointed maps out of `m` into occupied cells which keep a point have weakly
contractible nerve. -/
theorem isWeakEquivalence_keptArrows :
    IsWeakEquivalence (terminal.from (nerve (KeptArrows n m t))) := by
  let ι := ObjectProperty.ι fun f : KeptArrows n m t ↦ f.obj.obj.right.size.card = 1
  have h := isWeakEquivalence_nerveMap_of_final ι fun A ↦
    isWeakEquivalence_terminalFrom_nerve_of_eqvGen _ (eqvGen_structuredArrow A)
  have ht : SegalGamma.IsInert (SegalGamma.proj m.card t) := fun j ↦ ⟨t, by
    simp [SegalGamma.proj, Subsingleton.elim (α := Fin 1) j 0], fun i hi ↦ by
      by_contra hne
      simp [SegalGamma.proj, hne] at hi⟩
  let T : KeptSingles n m t := ⟨keptObj (unitDisc n) (SegalGamma.proj m.card t) ht
    (ne_of_eq_of_ne (if_pos rfl) (Option.some_ne_none (0 : Fin 1))), rfl⟩
  obtain ⟨U, hU⟩ := eqvGen_keptSingles T
  have hK := isWeakEquivalence_terminalFrom_nerve_of_eqvGen U hU
  rw [← terminal.comp_from (nerveMap ι)] at hK
  exact (IsWeakEquivalence.comp_iff_right h).1 hK

end PartialGrid

end Canon
