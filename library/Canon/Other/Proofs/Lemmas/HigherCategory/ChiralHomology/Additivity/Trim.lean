import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.LiftDiscs

/-!
# Inert lifts restricted to the range of their maps

An inert lift over a partial grid may hold discs which its map forgets. Cut down to the edges in
the range of the map it keeps the other discs, naturally.

## Main definitions

* `Canon.PartialGrid.InertLift.discs`: the aligned discs of the points with a target.
* `Canon.PartialGrid.InertLift.trim`, with `trimUnit` from the identity.
-/

open CategoryTheory Simplicial

namespace Canon


namespace PartialGrid

variable {n : ℕ} {m : SegalGamma} {Y : PartialGrid n}

theorem mem_range_of_covers {a b : SimplexCategory} {θ : a ⟶ b} {γ : Fin a.len} {j : Fin b.len}
    (h : SegalGamma.Covers θ γ j) :
    (θ.toOrderHom 0 : ℕ) ≤ j ∧ (j : ℕ) < θ.toOrderHom (Fin.last _) :=
  ⟨(Fin.le_def.1 (θ.toOrderHom.monotone (Fin.zero_le γ.castSucc))).trans h.1,
    h.2.trans_le (Fin.le_def.1 (θ.toOrderHom.monotone (Fin.le_last γ.succ)))⟩

namespace InertLift

noncomputable section

variable (w : InertLift m Y)

/-- The partial grid of a lift. -/
abbrev grid : PartialGrid n :=
  w.obj.right.left

/-- The map of a lift to the given partial grid. -/
abbrev toGrid : w.grid ⟶ Y :=
  w.obj.right.hom

/-- The map of pointed sets from `m` to the given grid. -/
noncomputable def pointed : m ⟶ Y.size :=
  w.obj.hom ≫ occupiedMap w.toGrid

theorem exists_cell (s : Fin (activeCard Y w.pointed)) : ∃ u : Fin w.grid.size.card,
    w.obj.hom.toFun (active Y w.pointed s) = some u ∧
      (occupiedMap w.toGrid).toFun u = some (target Y w.pointed s) :=
  Option.bind_eq_some_iff.1 (toFun_active Y w.pointed s)

/-- The disc of the `s`-th point with a target. -/
noncomputable def disc (s : Fin (activeCard Y w.pointed)) : Fin w.grid.size.card :=
  (w.exists_cell s).choose

theorem toFun_disc (s : Fin (activeCard Y w.pointed)) :
    w.obj.hom.toFun (active Y w.pointed s) = some (w.disc s) :=
  (w.exists_cell s).choose_spec.1

theorem occupiedMap_disc (s : Fin (activeCard Y w.pointed)) :
    (occupiedMap w.toGrid).toFun (w.disc s) = some (target Y w.pointed s) :=
  (w.exists_cell s).choose_spec.2

theorem disc_injective : Function.Injective w.disc := fun s s' h ↦ by
  refine active_injective Y w.pointed ((w.property (w.disc s')).unique ?_ (w.toFun_disc s'))
  rw [← h]
  exact w.toFun_disc s

/-- A disc which the map does not forget is that of a point with a target. -/
theorem exists_disc_eq {u : Fin w.grid.size.card} {t : Fin Y.size.card}
    (h : (occupiedMap w.toGrid).toFun u = some t) : ∃ s, w.disc s = u := by
  obtain ⟨i, hi, -⟩ := w.property u
  have hp : w.pointed.toFun i = some t := Option.bind_eq_some_iff.2 ⟨u, hi, h⟩
  obtain ⟨s, rfl⟩ := exists_active Y w.pointed (by simp [hp] : w.pointed.toFun i ≠ none)
  exact ⟨s, Option.some.inj ((w.toFun_disc s).symm.trans hi)⟩

theorem dist_le (s : Fin (activeCard Y w.pointed)) :
    dist (w.grid.centre (w.disc s)) (targetCentres Y w.pointed s) + w.grid.radius ≤ Y.radius := by
  obtain ⟨t, ht, hd⟩ := w.toGrid.2 _ _
    ((occupiedMap_eq_some_iff w.toGrid _ _).1 (w.occupiedMap_disc s))
  rw [Y.cell_injective ht] at hd
  exact hd

/-- The discs of the points with a target. -/
noncomputable def discs : DiscsOver Y w.pointed where
  centre s := w.grid.centre (w.disc s)
  radius := w.grid.radius
  radius_pos := w.grid.radius_pos
  aligned s s' i := by
    show w.grid.coord i _ = w.grid.coord i _ ∨ w.grid.coord i _ + _ ≤ w.grid.coord i _ ∨
      w.grid.coord i _ + _ ≤ w.grid.coord i _
    rcases lt_trichotomy (finPiFinEquiv.symm (w.grid.cell (w.disc s)) i)
      (finPiFinEquiv.symm (w.grid.cell (w.disc s')) i) with h | h | h
    · exact .inr (.inl (w.grid.spaced i _ _ h))
    · exact .inl (congrArg (w.grid.coord i) h)
    · exact .inr (.inr (w.grid.spaced i _ _ h))
  injective s s' (h : w.grid.centre (w.disc s) = w.grid.centre (w.disc s')) :=
    w.disc_injective <| by
    by_contra hne
    have := w.grid.two_radius_le_dist hne
    rw [h, dist_self] at this
    linarith [w.grid.radius_pos]
  dist_le := w.dist_le

/-- The first vertex of the range of the map along an axis. -/
def lo (i : Fin n) : ℕ :=
  ((w.toGrid.1 i).toOrderHom 0 : ℕ)

/-- The last vertex of the range of the map along an axis. -/
def top (i : Fin n) : ℕ :=
  ((w.toGrid.1 i).toOrderHom (Fin.last _) : ℕ)

theorem top_le (i : Fin n) : w.top i ≤ (w.grid.index i).len :=
  Nat.lt_succ_iff.1 (Fin.is_lt _)

theorem lo_le (i : Fin n) (k : Fin ((Y.index i).len + 1)) :
    w.lo i ≤ ((w.toGrid.1 i).toOrderHom k : ℕ) :=
  Fin.le_def.1 ((w.toGrid.1 i).toOrderHom.monotone (Fin.zero_le k))

theorem le_top (i : Fin n) (k : Fin ((Y.index i).len + 1)) :
    ((w.toGrid.1 i).toOrderHom k : ℕ) ≤ w.top i :=
  Fin.le_def.1 ((w.toGrid.1 i).toOrderHom.monotone (Fin.le_last k))

theorem cell_mem_range (s : Fin (activeCard Y w.pointed)) (i : Fin n) :
    w.lo i ≤ (finPiFinEquiv.symm (w.grid.cell (w.disc s)) i : ℕ) ∧
      (finPiFinEquiv.symm (w.grid.cell (w.disc s)) i : ℕ) < w.top i :=
  mem_range_of_covers ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1
    ((occupiedMap_eq_some_iff w.toGrid _ _).1 (w.occupiedMap_disc s)) i)

/-- The edge of a point with a target, counted in the range. -/
noncomputable def trimEdge (s : Fin (activeCard Y w.pointed)) (i : Fin n) :
    Fin (w.top i - w.lo i) :=
  ⟨(finPiFinEquiv.symm (w.grid.cell (w.disc s)) i : ℕ) - w.lo i, by
    have := w.cell_mem_range s i
    omega⟩

/-- An edge of the range, in the whole. -/
def edgeIn (i : Fin n) (e : Fin (w.top i - w.lo i)) : Fin (w.grid.index i).len :=
  ⟨w.lo i + e, by have := e.isLt; have := w.top_le i; omega⟩

theorem edgeIn_trimEdge (s : Fin (activeCard Y w.pointed)) (i : Fin n) :
    w.edgeIn i (w.trimEdge s i) = finPiFinEquiv.symm (w.grid.cell (w.disc s)) i :=
  Fin.ext (by have := w.cell_mem_range s i; simp [edgeIn, trimEdge]; omega)

/-- The grid of a lift on the range of its map. -/
abbrev trimGrid : PartialGrid n where
  index i := ⦋w.top i - w.lo i⦌
  coord i e := w.grid.coord i (w.edgeIn i e)
  radius := w.grid.radius
  radius_pos := w.grid.radius_pos
  spaced i e e' h := w.grid.spaced i _ _ (Nat.add_lt_add_left h (w.lo i))
  size := SegalGamma.mk (activeCard Y w.pointed)
  cell s := finPiFinEquiv fun i ↦ w.trimEdge s i
  cell_injective s s' h := w.disc_injective <| w.grid.cell_injective <|
    finPiFinEquiv.symm.injective <| funext fun i ↦ by
      rw [← w.edgeIn_trimEdge s i, ← w.edgeIn_trimEdge s' i,
        show w.trimEdge s i = w.trimEdge s' i from congrFun (finPiFinEquiv.injective h) i]
  inside s := by
    refine le_of_eq_of_le ?_ (w.grid.inside (w.disc s))
    refine congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ ‖p‖ + _) (PiLp.ext fun i ↦ ?_)
    exact (congrArg (fun e ↦ w.grid.coord i (w.edgeIn i e))
      (congrFun (finPiFinEquiv.symm_apply_apply fun i ↦ w.trimEdge s i) i)).trans
      (congrArg (w.grid.coord i) (w.edgeIn_trimEdge s i))

theorem trimGrid_cell (s : Fin (activeCard Y w.pointed)) (i : Fin n) :
    finPiFinEquiv.symm (w.trimGrid.cell s) i = w.trimEdge s i :=
  congrFun (finPiFinEquiv.symm_apply_apply _) i

theorem trimGrid_centre (s : Fin (activeCard Y w.pointed)) :
    w.trimGrid.centre s = w.grid.centre (w.disc s) :=
  PiLp.ext fun i ↦
    (congrArg (fun e ↦ w.grid.coord i (w.edgeIn i e)) (w.trimGrid_cell s i)).trans
      (congrArg (w.grid.coord i) (w.edgeIn_trimEdge s i))

/-- The inclusion of the range along an axis. -/
def rangeIn (i : Fin n) : ⦋w.top i - w.lo i⦌ ⟶ w.grid.index i :=
  SimplexCategory.Hom.mk ⟨fun k ↦ ⟨w.lo i + k, by
    have hk : (k : ℕ) < w.top i - w.lo i + 1 := k.isLt
    have := w.top_le i
    have hle : w.lo i ≤ w.top i := w.le_top i 0
    omega⟩,
    fun _ _ h ↦ Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) _)⟩

/-- The map corestricted to its range along an axis. -/
def rangeOut (i : Fin n) : Y.index i ⟶ ⦋w.top i - w.lo i⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦ ⟨((w.toGrid.1 i).toOrderHom k : ℕ) - w.lo i, by
    show _ < w.top i - w.lo i + 1
    have := w.le_top i k
    omega⟩,
    fun _ _ h ↦ Fin.le_def.2
      (Nat.sub_le_sub_right (Fin.le_def.1 ((w.toGrid.1 i).toOrderHom.monotone h)) _)⟩

theorem covers_rangeIn {i : Fin n} {e : Fin (w.top i - w.lo i)} {j : Fin (w.grid.index i).len}
    (h : SegalGamma.Covers (w.rangeIn i) e j) : w.edgeIn i e = j := by
  obtain ⟨h₁, h₂⟩ := h
  change w.lo i + (e : ℕ) ≤ j at h₁
  change (j : ℕ) < w.lo i + ((e : ℕ) + 1) at h₂
  exact Fin.ext (by simp only [edgeIn]; omega)

theorem covers_rangeIn_trimEdge (s : Fin (activeCard Y w.pointed)) (i : Fin n) :
    SegalGamma.Covers (w.rangeIn i) (w.trimEdge s i)
      (finPiFinEquiv.symm (w.grid.cell (w.disc s)) i) := by
  have := w.cell_mem_range s i
  constructor
  · show w.lo i + (w.trimEdge s i : ℕ) ≤ _
    simp only [trimEdge]; omega
  · show _ < w.lo i + ((w.trimEdge s i : ℕ) + 1)
    simp only [trimEdge]; omega

theorem nests_rangeIn : Nests w.grid w.trimGrid fun i ↦ w.rangeIn i := fun u γ hu ↦ by
  have hcov := (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 hu
  have hγ : ∀ i, w.edgeIn i (finPiFinEquiv.symm γ i) = finPiFinEquiv.symm (w.grid.cell u) i :=
    fun i ↦ w.covers_rangeIn (hcov i)
  have hlt : ∀ i, w.lo i ≤ (finPiFinEquiv.symm (w.grid.cell u) i : ℕ) ∧
      (finPiFinEquiv.symm (w.grid.cell u) i : ℕ) < w.top i := fun i ↦ by
    rw [← hγ i]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_of_lt_sub' (finPiFinEquiv.symm γ i).isLt⟩
  choose δ _ _ hδ using fun i ↦ SegalGamma.exists_covers_of_between (w.toGrid.1 i)
    (finPiFinEquiv.symm (w.grid.cell u) i) (Y.index i).len 0 (Fin.last _) (by simp)
    (hlt i).1 (hlt i).2
  have hY : (SegalGamma.ofSimplicesHom w.toGrid.1).toFun (w.grid.cell u) =
      some (finPiFinEquiv δ) :=
    (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ by
      rw [Equiv.symm_apply_apply]; exact hδ i
  obtain ⟨t, ht, -⟩ := w.toGrid.2 u _ hY
  obtain ⟨s, rfl⟩ := w.exists_disc_eq ((occupiedMap_eq_some_iff _ _ t).2 (ht ▸ hY))
  refine ⟨s, finPiFinEquiv.symm.injective (funext fun i ↦ ?_), ?_⟩
  · rw [trimGrid_cell]
    have h₁ := w.edgeIn_trimEdge s i
    rw [← hγ i] at h₁
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h₁))
  · rw [trimGrid_centre, dist_self, zero_add]

theorem rangeOut_rangeIn (i : Fin n) : w.rangeOut i ≫ w.rangeIn i = w.toGrid.1 i := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ Fin.ext ?_))
  show w.lo i + (((w.toGrid.1 i).toOrderHom k : ℕ) - w.lo i) = _
  have := w.lo_le i k
  omega

theorem nests_rangeOut : Nests w.trimGrid Y fun i ↦ w.rangeOut i := fun s γ hs ↦ by
  have hcov := (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1 hs
  have hg : (SegalGamma.ofSimplicesHom w.toGrid.1).toFun (w.grid.cell (w.disc s)) = some γ :=
    (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ by
      obtain ⟨h₁, h₂⟩ := hcov i
      rw [trimGrid_cell] at h₁ h₂
      change ((w.toGrid.1 i).toOrderHom _ : ℕ) - w.lo i ≤ (w.trimEdge s i : ℕ) at h₁
      change (w.trimEdge s i : ℕ) < ((w.toGrid.1 i).toOrderHom _ : ℕ) - w.lo i at h₂
      simp only [trimEdge] at h₁ h₂
      have := w.cell_mem_range s i
      exact ⟨by omega, by omega⟩
  refine ⟨target Y w.pointed s, Option.some.inj
    (((occupiedMap_eq_some_iff _ _ _).1 (w.occupiedMap_disc s)).symm.trans hg), ?_⟩
  rw [trimGrid_centre]
  exact w.dist_le s

/-- The map onto the range. -/
noncomputable def toTrimGrid : w.grid ⟶ w.trimGrid :=
  ⟨fun i ↦ w.rangeIn i, w.nests_rangeIn⟩

/-- The map of the range. -/
noncomputable def trimToGrid : w.trimGrid ⟶ Y :=
  ⟨fun i ↦ w.rangeOut i, w.nests_rangeOut⟩

theorem toTrimGrid_trimToGrid : w.toTrimGrid ≫ w.trimToGrid = w.toGrid :=
  Subtype.ext (funext fun i ↦ w.rangeOut_rangeIn i)

theorem occupiedMap_toTrimGrid (s : Fin (activeCard Y w.pointed)) :
    (occupiedMap w.toTrimGrid).toFun (w.disc s) = some s :=
  (occupiedMap_eq_some_iff w.toTrimGrid _ _).2
    ((SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ by
      rw [trimGrid_cell]; exact w.covers_rangeIn_trimEdge s i)

/-- The lift on the range of its map. -/
noncomputable def trim : InertLift m Y where
  obj := StructuredArrow.mk (Y := Over.mk w.trimToGrid) (w.obj.hom ≫ occupiedMap w.toTrimGrid)
  property := fun (s : Fin (activeCard Y w.pointed)) ↦ by
    refine ⟨active Y w.pointed s,
      Option.bind_eq_some_iff.2 ⟨_, w.toFun_disc s, w.occupiedMap_toTrimGrid s⟩, fun i hi ↦ ?_⟩
    obtain ⟨u, hu, hus⟩ := Option.bind_eq_some_iff.1 hi
    obtain rfl : u = w.disc s := by
      refine w.grid.cell_injective (finPiFinEquiv.symm.injective (funext fun i ↦ ?_))
      have h := (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1
        ((occupiedMap_eq_some_iff w.toTrimGrid _ _).1 hus) i
      rw [trimGrid_cell] at h
      exact (w.covers_rangeIn h).symm.trans (w.edgeIn_trimEdge s i)
    exact (w.property _).unique hu (w.toFun_disc s)

variable {w} {w' : InertLift m Y} (h : w ⟶ w')

include h in
theorem pointed_eq : w.pointed = w'.pointed := by
  have e : occupiedMap w.toGrid = occupiedMap h.hom.right.left ≫ occupiedMap w'.toGrid :=
    (congrArg occupiedMap (Over.w h.hom.right)).symm.trans ((occupied n).map_comp _ _)
  exact (congrArg (w.obj.hom ≫ ·) e).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ occupiedMap w'.toGrid) (StructuredArrow.w h.hom)))

theorem toGrid_apply (i : Fin n) (k : Fin ((Y.index i).len + 1)) :
    (w.toGrid.1 i).toOrderHom k =
      (h.hom.right.left.1 i).toOrderHom ((w'.toGrid.1 i).toOrderHom k) :=
  (congrArg (fun g : w.grid ⟶ Y ↦ (g.1 i).toOrderHom k) (Over.w h.hom.right)).symm

/-- The map of ranges along an axis. -/
def rangeMap (i : Fin n) : ⦋w'.top i - w'.lo i⦌ ⟶ ⦋w.top i - w.lo i⦌ :=
  SimplexCategory.Hom.mk ⟨fun k ↦
    ⟨((h.hom.right.left.1 i).toOrderHom ((w'.rangeIn i).toOrderHom k) : ℕ) - w.lo i, by
      have := Fin.le_def.1 ((h.hom.right.left.1 i).toOrderHom.monotone
        (show (w'.rangeIn i).toOrderHom k ≤ (w'.toGrid.1 i).toOrderHom (Fin.last _) from
          Fin.le_def.2 (by
            show w'.lo i + (k : ℕ) ≤ w'.top i
            have hk : (k : ℕ) < w'.top i - w'.lo i + 1 := k.isLt
            have hle : w'.lo i ≤ w'.top i := w'.le_top i 0
            omega)))
      rw [← toGrid_apply h] at this
      change _ ≤ w.top i at this
      show _ < w.top i - w.lo i + 1
      omega⟩,
    fun _ _ hk ↦ Fin.le_def.2 (Nat.sub_le_sub_right (Fin.le_def.1
      ((h.hom.right.left.1 i).toOrderHom.monotone ((w'.rangeIn i).toOrderHom.monotone hk))) _)⟩

theorem rangeMap_rangeIn (i : Fin n) :
    rangeMap h i ≫ w.rangeIn i = w'.rangeIn i ≫ h.hom.right.left.1 i := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ Fin.ext ?_))
  show w.lo i + (((h.hom.right.left.1 i).toOrderHom ((w'.rangeIn i).toOrderHom k) : ℕ) - w.lo i) =
    ((h.hom.right.left.1 i).toOrderHom ((w'.rangeIn i).toOrderHom k) : ℕ)
  have := Fin.le_def.1 ((h.hom.right.left.1 i).toOrderHom.monotone
    (show (w'.toGrid.1 i).toOrderHom 0 ≤ (w'.rangeIn i).toOrderHom k from
      Fin.le_def.2 (Nat.le_add_right _ _)))
  rw [← toGrid_apply h] at this
  change w.lo i ≤ _ at this
  omega

theorem rangeOut_rangeMap (i : Fin n) : w'.rangeOut i ≫ rangeMap h i = w.rangeOut i := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ Fin.ext ?_))
  show ((h.hom.right.left.1 i).toOrderHom ((w'.rangeOut i ≫ w'.rangeIn i).toOrderHom k) : ℕ) -
    w.lo i = ((w.toGrid.1 i).toOrderHom k : ℕ) - w.lo i
  rw [rangeOut_rangeIn, ← toGrid_apply h]

theorem nests_rangeMap : Nests w.trimGrid w'.trimGrid fun i ↦ rangeMap h i := fun s γ hs ↦ by
  have hcomp : (SegalGamma.ofSimplicesHom fun i ↦ rangeMap h i ≫ w.rangeIn i).toFun
      (w.grid.cell (w.disc s)) = some γ := by
    have e : SegalGamma.ofSimplicesHom (fun i ↦ rangeMap h i ≫ w.rangeIn i) =
        SegalGamma.ofSimplicesHom w.toTrimGrid.1 ≫
          SegalGamma.ofSimplicesHom (a := w'.trimGrid.index) (b := w.trimGrid.index)
            fun i ↦ rangeMap h i :=
      (SegalGamma.ofSimplices n).map_comp (Quiver.Hom.op w.toTrimGrid.1)
        (Quiver.Hom.op (X := w'.trimGrid.index) (Y := w.trimGrid.index) fun i ↦ rangeMap h i)
    rw [e]
    exact Option.bind_eq_some_iff.2
      ⟨_, (occupiedMap_eq_some_iff w.toTrimGrid _ _).1 (w.occupiedMap_toTrimGrid s), hs⟩
  rw [show (fun i ↦ rangeMap h i ≫ w.rangeIn i) =
    (fun i ↦ w'.rangeIn i ≫ h.hom.right.left.1 i) from funext fun i ↦ rangeMap_rangeIn h i] at hcomp
  obtain ⟨t, ht, hd⟩ := (h.hom.right.left ≫ w'.toTrimGrid).2 _ _ hcomp
  refine ⟨t, ht, le_trans (le_of_eq ?_) hd⟩
  rw [trimGrid_centre]

/-- The map of lifts on their ranges. -/
noncomputable def trimMap : w.trimGrid ⟶ w'.trimGrid :=
  ⟨fun i ↦ rangeMap h i, nests_rangeMap h⟩

theorem toTrimGrid_trimMap : w.toTrimGrid ≫ trimMap h = h.hom.right.left ≫ w'.toTrimGrid :=
  Subtype.ext (funext fun i ↦ rangeMap_rangeIn h i)

/-- The map of lifts on their ranges, as lifts. -/
noncomputable def trimHom : w.trim ⟶ w'.trim :=
  ObjectProperty.homMk (StructuredArrow.homMk
    (Over.homMk (trimMap h) (Subtype.ext (funext fun i ↦ rangeOut_rangeMap h i))) (by
    show (w.obj.hom ≫ occupiedMap w.toTrimGrid) ≫ occupiedMap (trimMap h) =
      w'.obj.hom ≫ occupiedMap w'.toTrimGrid
    have e : occupiedMap w.toTrimGrid ≫ occupiedMap (trimMap h) =
        occupiedMap h.hom.right.left ≫ occupiedMap w'.toTrimGrid :=
      ((occupied n).map_comp _ _).symm.trans
        ((congrArg occupiedMap (toTrimGrid_trimMap h)).trans ((occupied n).map_comp _ _))
    exact (Category.assoc _ _ _).trans ((congrArg (w.obj.hom ≫ ·) e).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ occupiedMap w'.toTrimGrid) (StructuredArrow.w h.hom))))))

theorem hom_ext {a b : InertLift m Y} {f g : a ⟶ b}
    (e : f.hom.right.left.1 = g.hom.right.left.1) : f = g :=
  ObjectProperty.hom_ext _ (StructuredArrow.ext _ _ (Over.OverMorphism.ext (Subtype.ext e)))

theorem rangeMap_unique (i : Fin n) {φ : ⦋w'.top i - w'.lo i⦌ ⟶ ⦋w.top i - w.lo i⦌}
    (e : φ ≫ w.rangeIn i = w'.rangeIn i ≫ h.hom.right.left.1 i) : rangeMap h i = φ := by
  have hm : Function.Injective (w.rangeIn i).toOrderHom := fun a b hab ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ hm ?_))
  exact congrArg (fun ψ ↦ SimplexCategory.Hom.toOrderHom ψ k) ((rangeMap_rangeIn h i).trans e.symm)

variable (m Y) in
/-- Cutting lifts down to the ranges of their maps. -/
noncomputable def trimFunctor : InertLift m Y ⥤ InertLift m Y where
  obj := trim
  map h := trimHom h
  map_id w := hom_ext (funext fun i ↦ rangeMap_unique (𝟙 w) i
    ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp {a b c} h h' := hom_ext (funext fun i ↦ rangeMap_unique (h ≫ h') i (by
    show (rangeMap h' i ≫ rangeMap h i) ≫ a.rangeIn i =
      c.rangeIn i ≫ h'.hom.right.left.1 i ≫ h.hom.right.left.1 i
    rw [Category.assoc, rangeMap_rangeIn, ← Category.assoc, rangeMap_rangeIn, Category.assoc]))

variable (m Y) in
/-- The maps onto the ranges. -/
noncomputable def trimUnit : 𝟭 (InertLift m Y) ⟶ trimFunctor m Y where
  app w := ObjectProperty.homMk (StructuredArrow.homMk
    (Over.homMk w.toTrimGrid w.toTrimGrid_trimToGrid))
  naturality a b h := hom_ext (funext fun i ↦ (rangeMap_rangeIn h i).symm)

end

end InertLift

end PartialGrid

end Canon
