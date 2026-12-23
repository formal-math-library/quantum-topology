import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.CutDegree
import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets
import Mathlib.Analysis.Convex.Combination

/-!
# Events and the fans at them

The points where a transverse surface meets the vertical arc of a crossing are numbered along it
from the over end. Near such a point the surface is cut by the four sectors of the arc, each
triangle lies in one of them, and it does not change across edges off the graph. So the triangles
on one side at the white edge of a corner reach, round the point, the black edge that continues
that corner on that side.

## Main definitions

* `Canon.Flyping.FrameCells.axisPlace`: the place of a point along the vertical arc.

## Main results

* `Canon.Flyping.FrameCells.exists_eventPoint`: the numbering of the events.
* `Canon.Flyping.FrameCells.IsCut.exists_fan_upper`,
  `Canon.Flyping.FrameCells.IsCut.exists_fan_lower`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {C : Type*} {F : Frame C} (S : FrameCells F E) {T R : Finset (Finset E)}

open Classical in
/-- The place of an inner point of an edge of the vertical arc, counted from the over end: the
number of edges before it and the fraction of its own; zero elsewhere. -/
def axisPlace (c : C) (x : E) : ℝ :=
  if h : ∃ p : ℕ × ℝ, p.1 < S.axisLength c ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      x = (1 - p.2) • S.axis c p.1 + p.2 • S.axis c (p.1 + 1) then h.choose.1 + h.choose.2 else 0

/-- An edge of the vertical arc has two different ends. -/
theorem axis_ne {c : C} {i : ℕ} (hi : i < S.axisLength c) : S.axis c i ≠ S.axis c (i + 1) :=
  fun h => by
    have := S.axis_injOn c (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) h
    omega

/-- A cell that holds an inner point of an edge of a vertical arc holds the edge. -/
theorem subset_of_mem_axis {c : C} {e τ : Finset E}
    (he : e ∈ chainEdges (S.axis c) (S.axisLength c)) {x : E} (hx : x ∈ openFace e)
    (hτ : τ ∈ S.triangles) (hxτ : x ∈ convexHull ℝ (τ : Set E)) : e ⊆ τ := by
  obtain ⟨-, t, -, ht, het⟩ := exists_white_of_mem_axis he false
  exact subset_of_mem_cell ht het hτ hx hxτ

/-- An inner point of an edge of a vertical arc is inner to no other edge of a vertical arc. -/
theorem eq_of_mem_openFace_axis {c c' : C} {e e' : Finset E}
    (he : e ∈ chainEdges (S.axis c) (S.axisLength c))
    (he' : e' ∈ chainEdges (S.axis c') (S.axisLength c')) {x : E} (hx : x ∈ openFace e)
    (hx' : x ∈ openFace e') : c = c' ∧ e = e' := by
  obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_axis (c', false) e' he').symm ▸ Nat.one_pos)
  obtain ⟨htw, het⟩ := mem_filter.1 ht
  have htri : t ∈ S.triangles := (S.mem_triangles t).2 (.inl ⟨_, htw⟩)
  have hA := S.isEmbedded.affineIndependent t htri
  have het' : e ⊆ t := S.subset_of_mem_axis he hx htri
    (convexHull_mono (coe_subset.2 het) (openFace_subset_convexHull _ hx'))
  obtain rfl : e = e' :=
    (subset_of_mem_openFace hA het' het hx (openFace_subset_convexHull _ hx')).antisymm
      (subset_of_mem_openFace hA het het' hx' (openFace_subset_convexHull _ hx))
  exact ⟨S.eq_of_mem_axis c c' e he he', rfl⟩

/-- A point between two consecutive points of the vertical arc is inner to their edge. -/
theorem combo_mem_openFace_axis {c : C} {i : ℕ} (hi : i < S.axisLength c) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - a) • S.axis c i + a • S.axis c (i + 1) ∈ openFace {S.axis c i, S.axis c (i + 1)} := by
  classical
  have hne := S.axis_ne hi
  refine ⟨fun y => if y = S.axis c i then 1 - a else a, fun y hy => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs <;> linarith [ha.1, ha.2]
  · simp [sum_pair hne, hne.symm]
  · simp [sum_pair hne, hne.symm]

/-- The place of a point of an edge of the vertical arc. -/
theorem axisPlace_eq {c : C} {i : ℕ} (hi : i < S.axisLength c) {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    S.axisPlace c ((1 - a) • S.axis c i + a • S.axis c (i + 1)) = i + a := by
  have hex : ∃ p : ℕ × ℝ, p.1 < S.axisLength c ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      (1 - a) • S.axis c i + a • S.axis c (i + 1) =
        (1 - p.2) • S.axis c p.1 + p.2 • S.axis c (p.1 + 1) := ⟨(i, a), hi, ha, rfl⟩
  rw [axisPlace, dif_pos hex]
  obtain ⟨hj, hb, heq⟩ := hex.choose_spec
  set j := hex.choose.1
  set b := hex.choose.2
  have hmem : ∀ k, k < S.axisLength c →
      ({S.axis c k, S.axis c (k + 1)} : Finset E) ∈ chainEdges (S.axis c) (S.axisLength c) :=
    fun k hk => mem_image.2 ⟨k, mem_range.2 hk, rfl⟩
  have he := (S.eq_of_mem_openFace_axis (hmem i hi) (hmem j hj)
    (S.combo_mem_openFace_axis hi ha) (heq ▸ S.combo_mem_openFace_axis hj hb)).2
  have hinj := S.axis_injOn c
  have h₁ := mem_insert.1 (he ▸ mem_insert_self _ _ : S.axis c i ∈ ({S.axis c j, _} : Finset E))
  have h₂ := mem_insert.1 (he ▸ mem_insert_of_mem (mem_singleton_self _) :
    S.axis c (i + 1) ∈ ({S.axis c j, _} : Finset E))
  simp only [mem_singleton] at h₁ h₂
  have hj' : j = i := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      have k₁ := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h₁ <;>
      have k₂ := hinj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h₂ <;> omega
  rw [hj'] at heq ⊢
  have hz : (b - a) • (S.axis c (i + 1) - S.axis c i) = 0 := by
    rw [← sub_eq_zero] at heq
    refine Eq.trans ?_ (neg_eq_zero.2 heq)
    module
  rcases smul_eq_zero.1 hz with h | h
  · linarith
  · exact absurd (sub_eq_zero.1 h).symm (S.axis_ne hi)

/-- An inner point of an edge of the vertical arc, by the number of the edge and the fraction. -/
theorem exists_combo_of_mem_axis {c : C} {e : Finset E}
    (he : e ∈ chainEdges (S.axis c) (S.axisLength c)) {x : E} (hx : x ∈ openFace e) :
    ∃ i, ∃ a ∈ Set.Ioo (0 : ℝ) 1, i < S.axisLength c ∧
      x = (1 - a) • S.axis c i + a • S.axis c (i + 1) := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 he
  rw [mem_range] at hi
  obtain ⟨w, hw, hw₁, rfl⟩ := hx
  rw [sum_pair (S.axis_ne hi)] at hw₁ ⊢
  have h₀ := hw _ (mem_insert_self _ _)
  have h₁ := hw _ (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨i, w (S.axis c (i + 1)), ⟨h₁, by linarith⟩, hi, ?_⟩
  rw [show 1 - w (S.axis c (i + 1)) = w (S.axis c i) by linarith]

/-- Points of the vertical arc at one place are equal. -/
theorem axisPlace_injOn (R : Finset (Finset E)) (c : C) :
    Set.InjOn (S.axisPlace c) (S.axisPoints R c) := by
  classical
  intro x hx y hy hxy
  obtain ⟨e, he, hxe⟩ := (mem_filter.1 hx).2
  obtain ⟨e', he', hye⟩ := (mem_filter.1 hy).2
  obtain ⟨i, a, ha, hi, rfl⟩ := S.exists_combo_of_mem_axis he hxe
  obtain ⟨j, b, hb, hj, rfl⟩ := S.exists_combo_of_mem_axis he' hye
  rw [S.axisPlace_eq hi ha, S.axisPlace_eq hj hb] at hxy
  have hij : i = j := by
    have h₁ : (i : ℝ) < (j : ℝ) + 1 := by linarith [ha.1, hb.2]
    have h₂ : (j : ℝ) < (i : ℝ) + 1 := by linarith [hb.1, ha.2]
    norm_cast at h₁ h₂
    omega
  subst hij
  rw [add_left_cancel hxy]

/-- **The events.** With as many events at each crossing as the hanging part has points on its
vertical arc, the events are these points, counted from the over end; points at different
crossings differ. -/
theorem exists_eventPoint (M : Marks F)
    (hev : ∀ c, M.numEvents c = (S.axisPoints R c).card) :
    ∃ ev : ∀ c, Fin (M.numEvents c) → E,
      (∀ c x, x ∈ S.axisPoints R c ↔ ∃ j, ev c j = x) ∧
      (∀ c, StrictMono fun j => S.axisPlace c (ev c j)) ∧
      ∀ c c' j j', ev c j = ev c' j' → c = c' ∧ (j : ℕ) = j' := by
  classical
  have key : ∀ c, ∃ f : Fin (M.numEvents c) → E,
      (∀ x, x ∈ S.axisPoints R c ↔ ∃ j, f j = x) ∧ StrictMono fun j => S.axisPlace c (f j) := by
    intro c
    have hcard : ((S.axisPoints R c).image (S.axisPlace c)).card = M.numEvents c := by
      rw [card_image_of_injOn (S.axisPlace_injOn R c), hev]
    set g := ((S.axisPoints R c).image (S.axisPlace c)).orderEmbOfFin hcard
    have hg : ∀ j, ∃ x ∈ S.axisPoints R c, S.axisPlace c x = g j := fun j =>
      mem_image.1 (orderEmbOfFin_mem _ hcard j)
    choose f hf hfg using hg
    refine ⟨f, fun x => ⟨fun hx => ?_, ?_⟩, fun a b hab => by simpa [hfg] using hab⟩
    · obtain ⟨j, hj⟩ : S.axisPlace c x ∈ Set.range g := by
        rw [range_orderEmbOfFin]
        exact mem_coe.2 (mem_image_of_mem _ hx)
      exact ⟨j, S.axisPlace_injOn R c (hf j) hx ((hfg j).trans hj)⟩
    · rintro ⟨j, rfl⟩
      exact hf j
  choose ev hmem hmono using key
  refine ⟨ev, hmem, hmono, fun c c' j j' h => ?_⟩
  obtain ⟨e, he, hx⟩ := (mem_filter.1 ((hmem c _).2 ⟨j, rfl⟩)).2
  obtain ⟨e', he', hx'⟩ := (mem_filter.1 ((hmem c' _).2 ⟨j', rfl⟩)).2
  obtain ⟨rfl, -⟩ := S.eq_of_mem_openFace_axis he he' hx (h ▸ hx')
  exact ⟨rfl, congrArg Fin.val ((hmono c).injective (congrArg (S.axisPlace c) h))⟩

/-- The sector of a white corner on a side: upper for `true`. -/
def sector (k : C × Bool) (σ : Bool) : Set E :=
  cond σ (S.upper k) (S.lower k)

/-- Sectors are open. -/
theorem isOpen_sector (k : C × Bool) (σ : Bool) : IsOpen (S.sector k σ) := by
  cases σ
  exacts [S.isOpen_lower k, S.isOpen_upper k]

/-- The parity tells the side of a sector. -/
theorem side_of_mem_sector {k : C × Bool} {σ : Bool} {y : E} (hy : y ∈ S.sector k σ) :
    decide (S.parity y = 0) = σ := by
  cases σ
  · simp [S.parity_lower k y hy]
  · simp [S.parity_upper k y hy]

/-- Sectors at one crossing are disjoint. -/
theorem eq_of_mem_sector {c : C} {b b' σ : Bool} {y : E} (hy : y ∈ S.sector (c, b) σ)
    (hy' : y ∈ S.sector (c, b') σ) : b = b' := by
  by_contra hne
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  cases σ
  exacts [Set.disjoint_left.1 (S.disjoint_lower (c, b)) hy hy',
    Set.disjoint_left.1 (S.disjoint_upper (c, b)) hy hy']

variable {S}

/-- **Fans at an event.** At a point of the surface on a vertical arc, with one edge in the white
face of either corner, the fan of the triangle on one side at the white edge of a corner holds
the triangle on that side at the black edge of the sector it starts in. -/
theorem IsCut.exists_fan (h : S.IsCut T R) (hred : F.IsReduced) {side : Finset E → Bool}
    (hside : Sided R (S.cutGraph R) side)
    (hpar : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0)) {c : C} {a : Finset E}
    (ha : a ∈ chainEdges (S.axis c) (S.axisLength c)) {x : E} (hx : x ∈ openFace a)
    (hW : ∀ b, ((S.whiteEdges R (c, b)).filter (x ∈ ·)).card = 1) (b σ : Bool) :
    ∃ e ∈ S.whiteEdges R (c, b), ∃ f ∈ S.blackEdges R (c, if σ then b else !b),
      x ∈ e ∧ x ∈ f ∧ ∃ s ∈ R, ∃ t ∈ R, e ⊆ s ∧ f ⊆ t ∧ side s = σ ∧ side t = σ ∧
        Relation.ReflTransGen (Adj R fun g => x ∈ g ∧ g ∉ S.cutGraph R) s t := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (S.near_axis c a ha x hx)
  -- off the cells the points near `x` lie in the sectors
  have hoff : ∀ y ∈ Metric.ball x r, y ∉ S.space →
      ∃ b', y ∈ S.sector (c, b') (decide (S.parity y = 0)) := by
    intro y hy hns
    rcases hball y hy with ⟨t, ht, hyt⟩ | ⟨b', h' | h'⟩
    · exact absurd (Set.mem_iUnion₂.2 ⟨t, ht, hyt⟩) hns
    · exact ⟨b', by rw [S.parity_upper _ y h']; simpa [sector] using h'⟩
    · exact ⟨b', by rw [S.parity_lower _ y h']; simpa [sector] using h'⟩
  -- each triangle at `x` has one sector
  have hsec : ∀ u ∈ R, ∃ b',
      openFace u ∩ Metric.ball x r ⊆ S.sector (c, b') (side u) := by
    intro u hu
    have hsub : openFace u ∩ Metric.ball x r ⊆
        S.sector (c, false) (side u) ∪ S.sector (c, true) (side u) := fun y hy => by
      obtain ⟨b', hb'⟩ := hoff y hy.2 (h.notMem_space hu hy.1)
      rw [← hpar u hu y hy.1] at hb'
      cases b'
      exacts [.inl hb', .inr hb']
    refine (IsPreconnected.subset_or_subset (S.isOpen_sector _ _) (S.isOpen_sector _ _)
      (Set.disjoint_left.2 fun y hy hy' => Bool.false_ne_true (S.eq_of_mem_sector hy hy')) hsub
      ((convex_openFace u).inter (convex_ball x r)).isPreconnected).elim
      (fun h' => ⟨false, h'⟩) fun h' => ⟨true, h'⟩
  choose! bOf hbOf using hsec
  have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  -- a point of an edge at `x` in a sector tells that of a triangle at it
  have hnear : ∀ {u e : Finset E} {O : Set E} {m : E}, u ∈ R → e ⊆ u → m ∈ openFace e →
      m ∈ Metric.ball x r → IsOpen O → m ∈ O →
      ∃ y ∈ openFace u, y ∈ O ∧ y ∈ S.sector (c, bOf u) (side u) := by
    intro u e O m hu heu hm hmb hO hmO
    obtain ⟨y, hy, hyO, hyb⟩ := exists_mem_openFace_inter
      (convexHull_mono (coe_subset.2 heu) (openFace_subset_convexHull _ hm))
      (hO.inter Metric.isOpen_ball) ⟨hmO, hmb⟩
    exact ⟨y, hy, hyO, hbOf u hu ⟨hy, hyb⟩⟩
  have hcross : ∀ u w, u ∈ R → w ∈ R → ∀ g ∈ edges R, x ∈ g → g ∉ S.cutGraph R → g ⊆ u →
      g ⊆ w → bOf u = bOf w := by
    intro u w hu hw g hg hxg hgG hgu hgw
    obtain ⟨m, hm, hmb⟩ := exists_mem_openFace_inter (t := g)
      (subset_convexHull ℝ _ (mem_coe.2 hxg)) Metric.isOpen_ball hxball
    have hns : m ∉ S.space := fun hmem => by
      obtain ⟨τ, hτ, hmτ⟩ := Set.mem_iUnion₂.1 hmem
      exact hgG (mem_cutGraph.2 (.inr ⟨hg, τ, hτ, h.subset_of_mem hu hgu hm hτ subset_rfl hmτ⟩))
    obtain ⟨b', hb'⟩ := hoff m hmb hns
    obtain ⟨y, hy, hyO, hyu⟩ := hnear hu hgu hm hmb (S.isOpen_sector _ _) hb'
    obtain ⟨z, hz, hzO, hzw⟩ := hnear hw hgw hm hmb (S.isOpen_sector _ _) hb'
    rw [← S.side_of_mem_sector hyu, S.side_of_mem_sector hyO] at hyu
    rw [← S.side_of_mem_sector hzw, S.side_of_mem_sector hzO] at hzw
    exact (S.eq_of_mem_sector hyu hyO).trans (S.eq_of_mem_sector hzO hzw)
  -- the edges of the graph at `x` lie in the walls
  have hoffLink : ∀ {e}, x ∈ e → e ∉ boundary R := fun hxe hb =>
    notMem_linkSet_of_mem_axis hred ha hx (h.boundary_space ▸
      Set.mem_iUnion₂.2 ⟨_, hb, subset_convexHull ℝ _ (mem_coe.2 hxe)⟩)
  have hwall : ∀ {e u τ : Finset E}, e ∈ S.cutGraph R → x ∈ e → τ ∈ S.triangles →
      (e : Set E) ⊆ convexHull ℝ (τ : Set E) → u ∈ R → e ⊆ u → a ⊆ τ ∧
      ∃ m ∈ openFace τ, ∀ O O' : Set E,
        (∀ᶠ y in 𝓝 m, y ∈ convexHull ℝ (τ : Set E) ∨ y ∈ O ∨ y ∈ O') →
        ∃ y, (y ∈ O ∨ y ∈ O') ∧ y ∈ S.sector (c, bOf u) (side u) := by
    intro e u τ he hxe hτ heτ hu heu
    refine ⟨S.subset_of_mem_axis ha hx hτ
      (convexHull_min heτ (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_coe.2 hxe))), ?_⟩
    obtain ⟨m, hm, hmb⟩ := exists_mem_openFace_inter (t := e)
      (subset_convexHull ℝ _ (mem_coe.2 hxe)) Metric.isOpen_ball hxball
    obtain ⟨-, -, -, τ', hτ', -, hmτ', -, -, -⟩ := h.exists_openFace he (hoffLink hxe) hm
    obtain rfl : τ = τ' := eq_of_mem_openFace hτ' hτ hmτ'
      (convexHull_min heτ (convex_convexHull ℝ _) (openFace_subset_convexHull _ hm))
    refine ⟨m, hmτ', fun O O' hev => ?_⟩
    obtain ⟨V, hV, hVo, hmV⟩ := eventually_nhds_iff.1 hev
    obtain ⟨y, hy, hyV, hysec⟩ := hnear hu heu hm hmb hVo hmV
    refine ⟨y, ?_, hysec⟩
    exact (hV y hyV).resolve_left fun hyt =>
      h.notMem_space hu hy (Set.mem_iUnion₂.2 ⟨τ, hτ, hyt⟩)
  -- the white edge starts in its corner, the black one continues it
  obtain ⟨e, he⟩ := card_pos.1 ((hW b).symm ▸ Nat.one_pos)
  obtain ⟨hewh, hxe⟩ := mem_filter.1 he
  obtain ⟨hed, τ, hτw, heτ⟩ := mem_filter.1 hewh
  have heG := (mem_sdiff.1 hed).1
  obtain ⟨s, hs, hes, hsσ⟩ := hside.exists_of_side heG (hoffLink hxe) σ
  have hwhite : ∀ {e u τ : Finset E} {b' : Bool}, e ∈ S.cutGraph R → x ∈ e →
      τ ∈ S.white (c, b') → (e : Set E) ⊆ convexHull ℝ (τ : Set E) → u ∈ R → e ⊆ u →
      bOf u = b' := by
    intro e u τ b' he hxe hτw heτ hu heu
    obtain ⟨haτ, m, hm, hn⟩ :=
      hwall he hxe ((S.mem_triangles τ).2 (.inl ⟨_, hτw⟩)) heτ hu heu
    obtain ⟨y, hy, hys⟩ := hn _ _ (S.near_white (c, b') a ha τ hτw haτ m hm)
    have hσ := S.side_of_mem_sector hys
    rcases hy with hy | hy
    · rw [S.parity_upper _ y hy] at hσ
      exact S.eq_of_mem_sector hys (by rw [← hσ]; simpa [sector] using hy)
    · rw [S.parity_lower _ y hy] at hσ
      exact S.eq_of_mem_sector hys (by rw [← hσ]; simpa [sector] using hy)
  have hsb : bOf s = b := hwhite heG hxe hτw heτ hs hes
  obtain ⟨A, hA, hA2, hfan⟩ := hside.exists_touched ⟨e, heG, hxe⟩ hs (hes hxe)
  obtain ⟨f, hfA, hfe⟩ := exists_mem_ne (by omega : 1 < A.card) e
  obtain ⟨hfG, hxf, -⟩ := mem_filter.1 (hA hfA)
  obtain ⟨t, ht, hft, hst⟩ := hfan f hfA
  have htσ : side t = σ := (hside.side_eq_of_joined (fun _ hP => hP.2) hst).symm.trans hsσ
  have htb : bOf t = b := by
    rw [← hsb]
    clear hft htσ ht
    induction hst with
    | refl => rfl
    | @tail p q _ hpq ih =>
      obtain ⟨hp, hq, g, hg, ⟨hxg, hgG⟩, hgp, hgq⟩ := hpq
      exact (hcross p q hp hq g hg hxg hgG hgp hgq).symm.trans ih
  obtain ⟨τ', hτ', hfτ⟩ := ((mem_cutGraph.1 hfG).resolve_left (hoffLink hxf)).2
  obtain ⟨haτ, m, hm, hn⟩ := hwall hfG hxf hτ' hfτ ht hft
  obtain ⟨b', hb' | hb'⟩ := S.exists_of_mem_axis c a ha τ' hτ' haτ
  · -- the other white edge lies in another sector
    obtain rfl : b' = b := (hwhite hfG hxf hb' hfτ ht hft).symm.trans htb
    have hf' : f ∈ (S.whiteEdges R (c, b')).filter (x ∈ ·) :=
      mem_filter.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨hfG, hoffLink hxf⟩, τ', hb', hfτ⟩, hxf⟩
    exact absurd (card_le_one.1 (hW b').le f hf' e he) hfe
  · obtain ⟨y, hy, hys⟩ := hn _ _ (S.near_black (c, b') a ha τ' hb' haτ m hm)
    rw [htb, htσ] at hys
    have hσ := S.side_of_mem_sector hys
    have hb'b : b' = if σ then b else !b := by
      rcases hy with hy | hy
      · rw [S.parity_upper _ y hy] at hσ
        have hσ' : σ = true := by simpa using hσ.symm
        subst hσ'
        exact S.eq_of_mem_sector (σ := true) hy hys
      · rw [S.parity_lower _ y hy] at hσ
        have hσ' : σ = false := by simpa using hσ.symm
        subst hσ'
        have := S.eq_of_mem_sector (b := !b') (σ := false) hy hys
        simp [← this]
    subst hb'b
    exact ⟨e, hewh, f, mem_filter.2 ⟨mem_sdiff.2 ⟨hfG, hoffLink hxf⟩, τ', hb', hfτ⟩, hxe, hxf,
      s, hs, t, ht, hes, hft, hsσ, htσ, hst⟩

/-- The fan above at an event joins the white and the black edge of one corner. -/
theorem IsCut.exists_fan_upper (h : S.IsCut T R) (hred : F.IsReduced) {side : Finset E → Bool}
    (hside : Sided R (S.cutGraph R) side)
    (hpar : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0)) {a : Finset E}
    (k : C × Bool) (ha : a ∈ chainEdges (S.axis k.1) (S.axisLength k.1)) {x : E}
    (hx : x ∈ openFace a) {t₀ : Finset E} (ht₀ : t₀ ∈ T)
    (hxt : x ∈ convexHull ℝ (t₀ : Set E)) :
    ∃ e ∈ S.whiteEdges R k, ∃ f ∈ S.blackEdges R k, x ∈ e ∧ x ∈ f ∧
      ∃ s ∈ R, ∃ t ∈ R, e ⊆ s ∧ f ⊆ t ∧ side s = true ∧ side t = true ∧
        Relation.ReflTransGen (Adj R fun g => x ∈ g ∧ g ∉ S.cutGraph R) s t :=
  h.exists_fan hred hside hpar ha hx (fun b => ((h.card_axis hred ha hx ⟨t₀, ht₀, hxt⟩).2.2 b).1) k.2 true

/-- The fan below at an event joins the white edge of a corner and the black edge of the
other. -/
theorem IsCut.exists_fan_lower (h : S.IsCut T R) (hred : F.IsReduced) {side : Finset E → Bool}
    (hside : Sided R (S.cutGraph R) side)
    (hpar : ∀ s ∈ R, ∀ z ∈ openFace s, side s = decide (S.parity z = 0)) {a : Finset E}
    (k : C × Bool) (ha : a ∈ chainEdges (S.axis k.1) (S.axisLength k.1)) {x : E}
    (hx : x ∈ openFace a) {t₀ : Finset E} (ht₀ : t₀ ∈ T)
    (hxt : x ∈ convexHull ℝ (t₀ : Set E)) :
    ∃ e ∈ S.whiteEdges R k, ∃ f ∈ S.blackEdges R (Frame.flip k), x ∈ e ∧ x ∈ f ∧
      ∃ s ∈ R, ∃ t ∈ R, e ⊆ s ∧ f ⊆ t ∧ side s = false ∧ side t = false ∧
        Relation.ReflTransGen (Adj R fun g => x ∈ g ∧ g ∉ S.cutGraph R) s t :=
  h.exists_fan hred hside hpar ha hx (fun b => ((h.card_axis hred ha hx ⟨t₀, ht₀, hxt⟩).2.2 b).1) k.2
    false

end Canon.Flyping.FrameCells
