import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.GridCover
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Trim
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred

/-!
# Aligned discs model the inert lifts

Aligned discs over a map of pointed sets are the discs of the grid of their centres, an inert
lift. Any lift maps naturally to its cut-down to the range of its map, to which the grid of its
centres maps naturally. So the aligned discs and the inert lifts have equivalent nerves.

## Main definitions

* `Canon.PartialGrid.hullLift`

## Main results

* `Canon.PartialGrid.isWeakEquivalence_nerveMap_hullLift_op`
-/

open CategoryTheory Simplicial Opposite

namespace Canon.PartialGrid

variable {n : ℕ} {m : SegalGamma} {Y : PartialGrid n}

/-- The radius of aligned discs suits the grid of their centres. -/
theorem isHullRadius_centre {β : m ⟶ Y.size} (d : DiscsOver Y β) :
    IsHullRadius d.centre d.radius where
  pos := d.radius_pos
  spaced i e e' he := by
    obtain ⟨s, rfl⟩ := projectionEdge_surjective d.centre i e
    obtain ⟨s', rfl⟩ := projectionEdge_surjective d.centre i e'
    have hlt := ((projections d.centre i).orderEmbOfFin rfl).strictMono he
    rw [orderEmbOfFin_projectionEdge, orderEmbOfFin_projectionEdge] at hlt ⊢
    rcases d.aligned s s' i with h | h | h
    · linarith
    · exact h
    · linarith [d.radius_pos]
  inside s := by
    have h := norm_le_norm_add_norm_sub' (d.centre s) (targetCentres Y β s)
    have h' : ‖targetCentres Y β s‖ + Y.radius ≤ 1 := Y.inside (target Y β s)
    have := d.dist_le s
    rw [dist_eq_norm] at this
    linarith

variable (Y) in
/-- The arrow which keeps the points with a target. -/
noncomputable def activeArrow (β : m ⟶ Y.size) : m ⟶ SegalGamma.mk (activeCard Y β) :=
  ⟨fun i ↦ Function.partialInv (active Y β) i⟩

theorem activeArrow_eq_some_iff {β : m ⟶ Y.size} {i : Fin m.card} {s : Fin (activeCard Y β)} :
    (activeArrow Y β).toFun i = some s ↔ active Y β s = i :=
  (active_injective Y β).isPartialInv s i

theorem activeArrow_eq_none {β : m ⟶ Y.size} {i : Fin m.card} (h : β.toFun i = none) :
    (activeArrow Y β).toFun i = none :=
  Option.eq_none_iff_forall_ne_some.2 fun s hs ↦
    toFun_active_ne_none Y β s ((activeArrow_eq_some_iff.1 hs).symm ▸ h)

/-- The grid of the centres of aligned discs. -/
noncomputable def discsGrid (p : LiftDiscs m Y) : PartialGrid n :=
  hull p.2.injective (isHullRadius_centre p.2)

theorem exists_discsGrid_hom (p : LiftDiscs m Y) : ∃ g : discsGrid p ⟶ Y,
    ∀ s, (occupiedMap g).toFun s = some (target Y p.1 s) :=
  exists_hull_hom _ _ Y _ p.2.dist_le

/-- The inert lift of aligned discs: the grid of their centres. -/
noncomputable def hullObj (p : LiftDiscs m Y) : InertLift m Y where
  obj := StructuredArrow.mk (Y := Over.mk (exists_discsGrid_hom p).choose) (activeArrow Y p.1)
  property := fun (s : Fin (activeCard Y p.1)) ↦
    ⟨active Y p.1 s, activeArrow_eq_some_iff.2 rfl,
      fun _ hi ↦ (activeArrow_eq_some_iff.1 hi).symm⟩

theorem pointed_hullObj (p : LiftDiscs m Y) : (hullObj p).pointed = p.1 := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  show ((activeArrow Y p.1).toFun i).bind
    (occupiedMap (exists_discsGrid_hom p).choose).toFun = _
  rcases h : p.1.toFun i with - | t
  · rw [activeArrow_eq_none h]
    rfl
  · obtain ⟨s, rfl⟩ := exists_active Y p.1 (by simp [h] : p.1.toFun i ≠ none)
    rw [activeArrow_eq_some_iff.2 rfl]
    exact ((exists_discsGrid_hom p).choose_spec s).trans ((toFun_active Y p.1 s).symm.trans h)

theorem toFun_arrow_comp {w w' : InertLift m Y} (h : w ⟶ w') (i : Fin m.card) :
    w'.obj.hom.toFun i = (w.obj.hom.toFun i).bind (occupiedMap h.hom.right.left).toFun :=
  congrArg (fun φ : m ⟶ w'.grid.size ↦ φ.toFun i) (StructuredArrow.w h.hom).symm

instance subsingleton_hullObj_hom (p : LiftDiscs m Y) (w : InertLift m Y) :
    Subsingleton (hullObj p ⟶ w) := ⟨fun f g ↦ by
  have key : ∀ (h : hullObj p ⟶ w) (s : Fin (activeCard Y p.1)),
      (occupiedMap h.hom.right.left).toFun s = w.obj.hom.toFun (active Y p.1 s) := fun h s ↦ by
    rw [toFun_arrow_comp h, show (hullObj p).obj.hom.toFun (active Y p.1 s) = some s from
      activeArrow_eq_some_iff.2 rfl]
    rfl
  refine InertLift.hom_ext (congrArg Subtype.val (hull_hom_ext (hP := p.2.injective)
    (h := isHullRadius_centre p.2) (SegalGamma.Hom.ext (funext fun s ↦
        (key f s).trans (key g s).symm)) fun s hs ↦ ?_))
  refine toFun_active_ne_none Y p.1 s ?_
  refine ((congrArg (fun φ : m ⟶ Y.size ↦ φ.toFun (active Y p.1 s))
    ((pointed_hullObj p).symm.trans (InertLift.pointed_eq f))).trans ?_)
  exact congrArg (·.bind (occupiedMap w.toGrid).toFun) ((key f s).symm.trans hs)⟩

/-- The grid of the centres maps to a lift with discs around them. -/
theorem nonempty_hullObj_hom (p : LiftDiscs m Y) (w : InertLift m Y) (e : w.pointed = p.1)
    (t : Fin (activeCard Y p.1) → Fin w.grid.size.card)
    (ht : ∀ s, w.obj.hom.toFun (active Y p.1 s) = some (t s))
    (hn : ∀ i, p.1.toFun i = none → w.obj.hom.toFun i = none)
    (hd : ∀ s, dist (p.2.centre s) (w.grid.centre (t s)) + p.2.radius ≤ w.grid.radius) :
    Nonempty (hullObj p ⟶ w) := by
  obtain ⟨g, hg⟩ := exists_hull_hom p.2.injective (isHullRadius_centre p.2) w.grid t hd
  have hg' : ∀ s, (occupiedMap w.toGrid).toFun (t s) = some (target Y p.1 s) := fun s ↦ by
    have h : ((w.obj.hom.toFun (active Y p.1 s)).bind (occupiedMap w.toGrid).toFun) =
        p.1.toFun (active Y p.1 s) :=
      congrArg (fun φ : m ⟶ Y.size ↦ φ.toFun (active Y p.1 s)) e
    rw [ht s, toFun_active] at h
    exact h
  refine ⟨ObjectProperty.homMk (StructuredArrow.homMk (Over.homMk g (GridLift.hull_hom_eq
    (fun s ↦ GridLift.occupiedMap_comp_apply g w.toGrid (hg s) (hg' s))
    (exists_discsGrid_hom p).choose_spec)) ?_)⟩
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  show ((activeArrow Y p.1).toFun i).bind (occupiedMap g).toFun = _
  rcases h : p.1.toFun i with - | u
  · rw [activeArrow_eq_none h, hn i h]
    rfl
  · obtain ⟨s, rfl⟩ := exists_active Y p.1 (by simp [h] : p.1.toFun i ≠ none)
    rw [activeArrow_eq_some_iff.2 rfl, ht s]
    exact hg s

theorem nonempty_hullObj_hom_of_le {p p' : LiftDiscs m Y} (h : p ≤ p') :
    Nonempty (hullObj p ⟶ hullObj p') := by
  obtain @⟨β, d, d', hd⟩ := h
  refine nonempty_hullObj_hom _ _ (pointed_hullObj _) id
    (fun s ↦ activeArrow_eq_some_iff.2 rfl) (fun i hi ↦ activeArrow_eq_none hi) fun s ↦ ?_
  refine le_of_eq_of_le ?_ (hd s)
  exact congrArg (fun c ↦ dist (d.centre s) c + d.radius)
    (hull_centre d'.injective (isHullRadius_centre d') s)

variable (m Y) in
/-- The inert lifts of aligned discs, functorially. -/
noncomputable def hullLift : LiftDiscs m Y ⥤ InertLift m Y where
  obj := hullObj
  map f := (nonempty_hullObj_hom_of_le (leOfHom f)).some
  map_id _ := @Subsingleton.elim _ (subsingleton_hullObj_hom _ _) _ _
  map_comp _ _ := @Subsingleton.elim _ (subsingleton_hullObj_hom _ _) _ _

/-- Aligned discs are nested if they are at each point. -/
theorem liftDiscs_le {p p' : LiftDiscs m Y} (e : p.1 = p'.1)
    (h : ∀ s s', active Y p.1 s = active Y p'.1 s' →
      dist (p.2.centre s) (p'.2.centre s') + p.2.radius ≤ p'.2.radius) : p ≤ p' := by
  obtain ⟨β, d⟩ := p
  obtain ⟨β', d'⟩ := p'
  subst e
  exact Sigma.mk_le_mk_iff.2 fun s ↦ h s s rfl

theorem pointed_discs_le {w w' : InertLift m Y} (h : w ⟶ w') :
    (⟨w.pointed, w.discs⟩ : LiftDiscs m Y) ≤ ⟨w'.pointed, w'.discs⟩ := by
  refine liftDiscs_le (InertLift.pointed_eq h) fun s s' hs ↦ ?_
  have hu := toFun_arrow_comp h (active Y w'.pointed s')
  rw [w'.toFun_disc, ← hs, w.toFun_disc] at hu
  obtain ⟨t, ht, hd⟩ := h.hom.right.left.2 _ _ ((occupiedMap_eq_some_iff _ _ _).1 hu.symm)
  rwa [w'.grid.cell_injective ht] at hd

variable (m Y) in
/-- The aligned discs of lifts, functorially. -/
noncomputable def toLiftDiscs : InertLift m Y ⥤ LiftDiscs m Y where
  obj w := ⟨w.pointed, w.discs⟩
  map h := homOfLE (pointed_discs_le h)

theorem disc_hullObj (p : LiftDiscs m Y) {s : Fin (activeCard Y (hullObj p).pointed)}
    {s' : Fin (activeCard Y p.1)} (h : active Y (hullObj p).pointed s = active Y p.1 s') :
    (hullObj p).grid.centre ((hullObj p).disc s) = p.2.centre s' := by
  have hs := (hullObj p).toFun_disc s
  rw [h] at hs
  obtain rfl : s' = (hullObj p).disc s :=
    Option.some.inj ((activeArrow_eq_some_iff.2 rfl).symm.trans hs)
  exact hull_centre p.2.injective (isHullRadius_centre p.2) _

theorem le_discs_hullObj (p : LiftDiscs m Y) :
    p ≤ (toLiftDiscs m Y).obj (hullObj p) :=
  liftDiscs_le (pointed_hullObj p).symm fun s s' hs ↦ by
    show dist _ ((hullObj p).grid.centre _) + p.2.radius ≤ p.2.radius
    rw [disc_hullObj p hs.symm, dist_self, zero_add]

theorem nonempty_hom_trim (w : InertLift m Y) :
    Nonempty (hullObj ((toLiftDiscs m Y).obj w) ⟶ w.trim) := by
  have hs : ∀ s, w.trim.obj.hom.toFun (active Y w.pointed s) = some s := fun s ↦
    Option.bind_eq_some_iff.2 ⟨_, w.toFun_disc s, w.occupiedMap_toTrimGrid s⟩
  refine nonempty_hullObj_hom _ _
    (InertLift.pointed_eq ((InertLift.trimUnit m Y).app w)).symm id hs (fun i hi ↦ ?_)
    fun (s : Fin (activeCard Y w.pointed)) ↦ ?_
  · refine Option.eq_none_iff_forall_ne_some.2 fun s h ↦ toFun_active_ne_none Y w.pointed s ?_
    rw [← (w.trim.property s).unique h (hs s)]
    exact hi
  · show dist (w.grid.centre (w.disc s)) (w.trimGrid.centre s) + w.grid.radius ≤ w.grid.radius
    rw [InertLift.trimGrid_centre, dist_self, zero_add]

variable (m Y) in
/-- The grids of the centres map to the lifts cut down to the ranges of their maps. -/
noncomputable def hullToTrim :
    toLiftDiscs m Y ⋙ hullLift m Y ⟶ InertLift.trimFunctor m Y where
  app w := (nonempty_hom_trim w).some
  naturality _ _ _ := @Subsingleton.elim _ (subsingleton_hullObj_hom _ _) _ _

/-- **Aligned discs model the inert lifts.** -/
theorem isWeakEquivalence_nerveMap_hullLift_op :
    IsWeakEquivalence (nerveMap (hullLift m Y).op) :=
  isWeakEquivalence_nerveMap_of_eqvGen (hullLift m Y).op (toLiftDiscs m Y).op
    (.rel _ _ ⟨NatTrans.op (F := 𝟭 (LiftDiscs m Y)) (G := hullLift m Y ⋙ toLiftDiscs m Y)
      { app := fun p ↦ homOfLE (le_discs_hullObj p) }⟩)
    (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨NatTrans.op (hullToTrim m Y)⟩))
      (.rel _ _ ⟨NatTrans.op (InertLift.trimUnit m Y)⟩))

end Canon.PartialGrid
