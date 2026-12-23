import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.PartialGrid
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Data.Finset.Sort

/-!
# The partial grids over a configuration

For a configuration of points in discs of a partial grid, the partial grids over it with one
occupied disc around each point form a cofiltered category: the small grid of the projections of
the points maps uniquely to each of them.

## Main definitions

* `Canon.PartialGrid.hull`: the grid of the projections of a configuration.
* `Canon.GridLift`: a partial grid over a configuration.

## Main statements

* `Canon.GridLift.isCofiltered`
-/

open CategoryTheory Opposite Simplicial Filter Topology

namespace Canon

/-- Two maps to a simplex agree when every edge of the target is covered by one edge under both. -/
theorem SegalGamma.Covers.hom_ext_of_forall {a b : SimplexCategory} {θ θ' : a ⟶ b}
    (h : ∀ j, ∃ γ, SegalGamma.Covers θ γ j ∧ SegalGamma.Covers θ' γ j) : θ = θ' := by
  have key : ∀ {φ ψ : a ⟶ b}, (∀ j, ∃ γ, SegalGamma.Covers φ γ j ∧ SegalGamma.Covers ψ γ j) →
      ∀ k, (ψ.toOrderHom k : ℕ) ≤ φ.toOrderHom k := fun {φ ψ} hc k ↦ by
    by_contra hlt
    push Not at hlt
    have hψ := (ψ.toOrderHom k).isLt
    obtain ⟨γ, ⟨-, h₂⟩, h₁', -⟩ := hc ⟨φ.toOrderHom k, by omega⟩
    have hk : k ≤ γ.castSucc := by
      by_contra hk
      have := Fin.le_def.1 (φ.toOrderHom.monotone (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hk)))
      change (φ.toOrderHom k : ℕ) < (φ.toOrderHom γ.succ : ℕ) at h₂
      omega
    have := Fin.le_def.1 (ψ.toOrderHom.monotone hk)
    change (ψ.toOrderHom γ.castSucc : ℕ) ≤ (φ.toOrderHom k : ℕ) at h₁'
    omega
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ Fin.ext <|
    le_antisymm (key (fun j ↦ (h j).imp fun _ hγ ↦ hγ.symm) k) (key h k)))

/-- A monotone map of edges is covered by some map of simplices. -/
theorem SegalGamma.exists_covers_of_monotone {a b : SimplexCategory} (c : Fin b.len → Fin a.len)
    (hc : Monotone c) : ∃ θ : a ⟶ b, ∀ j, SegalGamma.Covers θ (c j) j := by
  refine ⟨SimplexCategory.Hom.mk ⟨fun k ↦
      ⟨(Finset.univ.filter fun j ↦ (c j : ℕ) < k).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩, fun k l hkl ↦ ?_⟩,
    fun j ↦ ⟨?_, ?_⟩⟩
  · show (Finset.univ.filter fun j ↦ (c j : ℕ) < k).card ≤
      (Finset.univ.filter fun j ↦ (c j : ℕ) < l).card
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_lt_of_le hj (Fin.le_def.1 hkl)
  · show (Finset.univ.filter fun j' ↦ (c j' : ℕ) < (c j : ℕ)).card ≤ (j : ℕ)
    refine (Finset.card_le_card (t := Finset.Iio j) fun j' hj' ↦ ?_).trans (Fin.card_Iio j).le
    rw [Finset.mem_Iio]
    by_contra hle
    exact absurd (Finset.mem_filter.1 hj').2 (not_lt.2 (Fin.le_def.1 (hc (not_lt.1 hle))))
  · show (j : ℕ) < (Finset.univ.filter fun j' ↦ (c j' : ℕ) < (c j : ℕ) + 1).card
    refine lt_of_lt_of_le (Nat.lt_succ_self j) ((Fin.card_Iic j).ge.trans
      (Finset.card_le_card fun j' hj' ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩))
    show (c j' : ℕ) < (c j : ℕ) + 1
    exact Nat.lt_succ_of_le (Fin.le_def.1 (hc (Finset.mem_Iic.1 hj')))

namespace PartialGrid

variable {n T : ℕ} (P : Fin T → EuclideanSpace ℝ (Fin n))

/-- The coordinates of the points along an axis. -/
noncomputable def projections (i : Fin n) : Finset ℝ :=
  Finset.univ.image fun s ↦ P s i

/-- The edge at the coordinate of a point along an axis. -/
noncomputable def projectionEdge (i : Fin n) (s : Fin T) : Fin (projections P i).card :=
  ((projections P i).orderIsoOfFin rfl).symm ⟨P s i, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩

theorem orderEmbOfFin_projectionEdge (i : Fin n) (s : Fin T) :
    (projections P i).orderEmbOfFin rfl (projectionEdge P i s) = P s i := by
  rw [← Finset.coe_orderIsoOfFin_apply, projectionEdge, OrderIso.apply_symm_apply]

theorem projectionEdge_surjective (i : Fin n) : Function.Surjective (projectionEdge P i) := by
  intro j
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 ((projections P i).orderIsoOfFin rfl j).2
  exact ⟨s, (OrderIso.symm_apply_eq _).2 (Subtype.ext hs)⟩

/-- A radius small enough for the grid of the projections. -/
structure IsHullRadius (r : ℝ) : Prop where
  pos : 0 < r
  spaced : ∀ i (e e' : Fin (projections P i).card), e < e' →
    (projections P i).orderEmbOfFin rfl e + 2 * r ≤ (projections P i).orderEmbOfFin rfl e'
  inside : ∀ s, ‖P s‖ + r ≤ 1

variable {P} {r : ℝ}

/-- The grid of the projections of a configuration, occupied at the points. -/
noncomputable def hull (hP : Function.Injective P) (h : IsHullRadius P r) : PartialGrid n where
  index i := ⦋(projections P i).card⦌
  coord i := (projections P i).orderEmbOfFin rfl
  radius := r
  radius_pos := h.pos
  spaced := h.spaced
  size := SegalGamma.mk T
  cell s := finPiFinEquiv fun i ↦ projectionEdge P i s
  cell_injective s s' e := hP <| PiLp.ext fun i ↦ by
    rw [← orderEmbOfFin_projectionEdge P i s, ← orderEmbOfFin_projectionEdge P i s',
      show projectionEdge P i s = projectionEdge P i s' from
        congrFun (finPiFinEquiv.injective e) i]
  inside s := by
    convert h.inside s using 3
    refine PiLp.ext fun i ↦ ?_
    simp only [Equiv.symm_apply_apply]
    exact orderEmbOfFin_projectionEdge P i s

theorem hull_cell (hP : Function.Injective P) (h : IsHullRadius P r) (s : Fin T) (i : Fin n) :
    finPiFinEquiv.symm ((hull hP h).cell s) i = projectionEdge P i s :=
  congrFun (finPiFinEquiv.symm_apply_apply _) i

theorem hull_centre (hP : Function.Injective P) (h : IsHullRadius P r) (s : Fin T) :
    (hull hP h).centre s = P s :=
  PiLp.ext fun i ↦
    (congrArg ((projections P i).orderEmbOfFin rfl) (hull_cell hP h s i)).trans
      (orderEmbOfFin_projectionEdge P i s)

/-- A map from the grid of the projections is determined by the discs of the points. -/
theorem hull_hom_ext {hP : Function.Injective P} {h : IsHullRadius P r} {Y : PartialGrid n}
    {g g' : hull hP h ⟶ Y} (e : occupiedMap g = occupiedMap g')
    (hg : ∀ s : Fin T, (occupiedMap g).toFun s ≠ none) : g = g' := by
  refine Subtype.ext (funext fun i ↦ SegalGamma.Covers.hom_ext_of_forall fun j ↦ ?_)
  obtain ⟨s, rfl⟩ := projectionEdge_surjective P i j
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (hg s)
  have h₁ := (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1
    ((occupiedMap_eq_some_iff g s t).1 ht) i
  have h₂ := (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).1
    ((occupiedMap_eq_some_iff g' s t).1 (e ▸ ht)) i
  rw [hull_cell] at h₁ h₂
  exact ⟨_, h₁, h₂⟩

/-- The grid of the projections maps to every partial grid with discs around the points. -/
theorem exists_hull_hom (hP : Function.Injective P) (h : IsHullRadius P r) (Y : PartialGrid n)
    (t : Fin T → Fin Y.size.card) (ht : ∀ s, dist (P s) (Y.centre (t s)) + r ≤ Y.radius) :
    ∃ g : hull hP h ⟶ Y, ∀ s, (occupiedMap g).toFun s = some (t s) := by
  set e : ∀ i, Fin T → Fin (Y.index i).len := fun i s ↦ finPiFinEquiv.symm (Y.cell (t s)) i
  have hclose : ∀ i s, |P s i - Y.coord i (e i s)| < Y.radius := fun i s ↦ by
    have h' := ht s
    rw [dist_eq_norm] at h'
    have := PiLp.norm_apply_le (P s - Y.centre (t s)) i
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    show |P s i - (Y.centre (t s)) i| < _
    linarith [h.pos]
  have hmono : ∀ i s s', P s i ≤ P s' i → e i s ≤ e i s' := fun i s s' hle ↦ by
    by_contra hlt
    have := Y.spaced i _ _ (not_le.1 hlt)
    have := abs_lt.1 (hclose i s)
    have := abs_lt.1 (hclose i s')
    linarith
  choose σ hσ using fun i ↦ projectionEdge_surjective P i
  have hle : ∀ i j j', j ≤ j' → P (σ i j) i ≤ P (σ i j') i := fun i j j' hj ↦ by
    rw [← orderEmbOfFin_projectionEdge P i, ← orderEmbOfFin_projectionEdge P i, hσ, hσ]
    exact ((projections P i).orderEmbOfFin rfl).monotone hj
  choose θ hθ using fun i ↦ SegalGamma.exists_covers_of_monotone
    (a := Y.index i) (b := ⦋(projections P i).card⦌) (fun j ↦ e i (σ i j))
    fun j j' hj ↦ hmono i _ _ (hle i j j' hj)
  have hcov : ∀ s : Fin T,
      (SegalGamma.ofSimplicesHom (a := Y.index) (b := (hull hP h).index) θ).toFun
      ((hull hP h).cell s) = some (Y.cell (t s)) := fun s ↦ by
    refine (SegalGamma.ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ ?_
    rw [hull_cell]
    have he : P (σ i (projectionEdge P i s)) i = P s i := by
      rw [← orderEmbOfFin_projectionEdge P i, hσ, orderEmbOfFin_projectionEdge]
    have := hθ i (projectionEdge P i s)
    rwa [le_antisymm (hmono i _ _ he.le) (hmono i _ _ he.ge)] at this
  refine ⟨⟨θ, fun s γ hs ↦ ⟨t s, Option.some.inj ((hcov s).symm.trans hs), ?_⟩⟩,
    fun s ↦ (occupiedMap_eq_some_iff _ s (t s)).2 (hcov s)⟩
  exact (congrArg (dist · _ + r) (hull_centre hP h s)).trans_le (ht s)

/-- Small radii are good for the grid of the projections of points in the unit disc. -/
theorem eventually_isHullRadius (hP : ∀ s, ‖P s‖ < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), IsHullRadius P r := by
  have hsmall : ∀ (a b c : ℝ), a < b → ∀ᶠ r in 𝓝[>] (0 : ℝ), a + c * r ≤ b := fun a b c hab ↦
    ((Continuous.tendsto' (by fun_prop) (0 : ℝ) a (by simp)).eventually_le_const hab).filter_mono
      nhdsWithin_le_nhds
  have h₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i (e e' : Fin (projections P i).card), e < e' →
      (projections P i).orderEmbOfFin rfl e + 2 * r ≤ (projections P i).orderEmbOfFin rfl e' := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun e ↦ eventually_all.2 fun e' ↦ ?_
    by_cases h : e < e'
    · exact (hsmall _ _ 2 (((projections P i).orderEmbOfFin rfl).strictMono h)).mono fun r hr _ ↦ hr
    · exact .of_forall fun r h' ↦ absurd h' h
  filter_upwards [self_mem_nhdsWithin, h₁, eventually_all.2 fun s ↦ hsmall _ _ 1 (hP s)]
    with r h₀ h₁ h₂
  exact ⟨h₀, h₁, fun s ↦ by simpa using h₂ s⟩

theorem eventually_dist_add_le {Y : PartialGrid n} {t : Fin T → Fin Y.size.card}
    (h : ∀ s, dist (P s) (Y.centre (t s)) < Y.radius) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s, dist (P s) (Y.centre (t s)) + r ≤ Y.radius :=
  eventually_all.2 fun s ↦
    ((Continuous.tendsto' (by fun_prop) (0 : ℝ) _ (add_zero _)).eventually_le_const
      (h s)).filter_mono nhdsWithin_le_nhds

end PartialGrid

open PartialGrid

variable {n T : ℕ} (Y : PartialGrid n) (f : Fin T → Fin Y.size.card)
  (P : Fin T → EuclideanSpace ℝ (Fin n))

/-- A partial grid over a configuration `P` in discs of `Y`: one occupied disc around each point,
nested in the disc of that point. -/
structure GridLift where
  /-- The partial grid. -/
  grid : PartialGrid n
  /-- Its map to the given one. -/
  map : grid ⟶ Y
  /-- The disc of each point. -/
  label : Fin T ≃ Fin grid.size.card
  occupiedMap_label : ∀ s, (occupiedMap map).toFun (label s) = some (f s)
  mem : ∀ s, dist (P s) (grid.centre (label s)) < grid.radius

namespace GridLift

variable {Y f P}

theorem norm_lt_one (hin : ∀ s, dist (P s) (Y.centre (f s)) < Y.radius) (s : Fin T) :
    ‖P s‖ < 1 := by
  have := norm_le_norm_add_norm_sub' (P s) (Y.centre (f s))
  have := hin s
  have : ‖Y.centre (f s)‖ + Y.radius ≤ 1 := Y.inside (f s)
  rw [dist_eq_norm] at *
  linarith


instance : Category (GridLift Y f P) where
  Hom L L' := {h : L.grid ⟶ L'.grid //
    h ≫ L'.map = L.map ∧ ∀ s, (occupiedMap h).toFun (L.label s) = some (L'.label s)}
  id L := ⟨𝟙 _, Category.id_comp _, fun s ↦ by
    rw [show occupiedMap (𝟙 L.grid) = 𝟙 _ from (occupied n).map_id _]
    rfl⟩
  comp g g' := ⟨g.1 ≫ g'.1, by rw [Category.assoc, g'.2.1, g.2.1], fun s ↦ by
    rw [show occupiedMap (g.1 ≫ g'.1) = _ from (occupied n).map_comp g.1 g'.1]
    show ((occupiedMap g.1).toFun _).bind _ = _
    rw [g.2.2 s]
    exact g'.2.2 s⟩

theorem occupiedMap_comp_apply {X X' X'' : PartialGrid n} (g : X ⟶ X') (g' : X' ⟶ X'')
    {s : Fin X.size.card} {t : Fin X'.size.card} {u : Fin X''.size.card}
    (h : (occupiedMap g).toFun s = some t) (h' : (occupiedMap g').toFun t = some u) :
    (occupiedMap (g ≫ g')).toFun s = some u := by
  rw [show occupiedMap (g ≫ g') = _ from (occupied n).map_comp g g']
  show ((occupiedMap g).toFun s).bind _ = _
  rw [h]
  exact h'

theorem hull_hom_eq {hP : Function.Injective P} {r : ℝ} {h : IsHullRadius P r}
    {Z : PartialGrid n} {t : Fin T → Fin Z.size.card} {g g' : hull hP h ⟶ Z}
    (hg : ∀ s, (occupiedMap g).toFun s = some (t s))
    (hg' : ∀ s, (occupiedMap g').toFun s = some (t s)) : g = g' :=
  hull_hom_ext (SegalGamma.Hom.ext (funext fun s ↦ (hg s).trans (hg' s).symm))
    fun s ↦ by simp [hg s]

/-- The grid of the projections, with a small radius, as a lift over a map to a given one. -/
theorem exists_hom_hull (hP : Function.Injective P)
    (hin : ∀ s, dist (P s) (Y.centre (f s)) < Y.radius) (L L' : GridLift Y f P) :
    ∃ (r : ℝ) (h : IsHullRadius P r) (g : hull hP h ⟶ Y) (g₁ : hull hP h ⟶ L.grid)
      (g₂ : hull hP h ⟶ L'.grid),
      (∀ s, (occupiedMap g).toFun s = some (f s)) ∧
      (∀ s, (occupiedMap g₁).toFun s = some (L.label s)) ∧
      ∀ s, (occupiedMap g₂).toFun s = some (L'.label s) := by
  obtain ⟨r, hr, h₀, h₁, h₂⟩ := ((eventually_isHullRadius (norm_lt_one hin)).and
    ((eventually_dist_add_le hin).and ((eventually_dist_add_le L.mem).and
      (eventually_dist_add_le L'.mem)))).exists
  obtain ⟨g, hg⟩ := exists_hull_hom hP hr Y f h₀
  obtain ⟨g₁, hg₁⟩ := exists_hull_hom hP hr L.grid L.label h₁
  obtain ⟨g₂, hg₂⟩ := exists_hull_hom hP hr L'.grid L'.label h₂
  exact ⟨r, hr, g, g₁, g₂, hg, hg₁, hg₂⟩

/-- The lift at a radius of the projections. -/
noncomputable def ofHull {hP : Function.Injective P} {r : ℝ} {h : IsHullRadius P r}
    (g : hull hP h ⟶ Y) (hg : ∀ s, (occupiedMap g).toFun s = some (f s)) : GridLift Y f P where
  grid := hull hP h
  map := g
  label := Equiv.refl _
  occupiedMap_label := hg
  mem s := by
    show dist (P s) ((hull hP h).centre s) < r
    exact (congrArg (dist (P s)) (hull_centre hP h s)).trans (dist_self _) ▸ h.pos

/-- The map of lifts from that of the projections. -/
def homOfHull {hP : Function.Injective P} {r : ℝ} {h : IsHullRadius P r} {g : hull hP h ⟶ Y}
    {hg : ∀ s, (occupiedMap g).toFun s = some (f s)} {L : GridLift Y f P}
    (g₁ : hull hP h ⟶ L.grid) (hg₁ : ∀ s, (occupiedMap g₁).toFun s = some (L.label s)) :
    ofHull g hg ⟶ L :=
  ⟨g₁, hull_hom_eq (fun s ↦ occupiedMap_comp_apply g₁ L.map (hg₁ s) (L.occupiedMap_label s)) hg,
    hg₁⟩

/-- **The lifts over a configuration are cofiltered.** -/
theorem isCofiltered (hP : Function.Injective P)
    (hin : ∀ s, dist (P s) (Y.centre (f s)) < Y.radius) : IsCofiltered (GridLift Y f P) :=
  have : IsCofilteredOrEmpty (GridLift Y f P) :=
    { cone_objs := fun L L' ↦ by
        obtain ⟨r, h, g, g₁, g₂, hg, hg₁, hg₂⟩ := exists_hom_hull hP hin L L'
        exact ⟨ofHull g hg, homOfHull g₁ hg₁, homOfHull g₂ hg₂, trivial⟩
      cone_maps := fun L L' a b ↦ by
        obtain ⟨r, h, g, g₁, g₂, hg, hg₁, -⟩ := exists_hom_hull hP hin L L
        exact ⟨ofHull g hg, homOfHull g₁ hg₁, Subtype.ext (hull_hom_eq (t := L'.label)
          (fun s ↦ occupiedMap_comp_apply g₁ a.1 (hg₁ s) (a.2.2 s))
          (fun s ↦ occupiedMap_comp_apply g₁ b.1 (hg₁ s) (b.2.2 s)))⟩ }
  { this with
    nonempty := by
      obtain ⟨r, hr, h₀⟩ :=
        ((eventually_isHullRadius (norm_lt_one hin)).and (eventually_dist_add_le hin)).exists
      obtain ⟨g, hg⟩ := exists_hull_hom hP hr Y f h₀
      exact ⟨ofHull g hg⟩ }

end GridLift

end Canon
