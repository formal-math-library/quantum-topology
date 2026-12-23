/-
The gluing of panels given by a folding.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Glued

/-!
# The gluing of panels of a folding

The foldings pair the rays at the spots, and the steps around a point reach all its spots: a
class of a folding of short sides holds at most one corner, so the walk through it comes back to
the corner it started at.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding.panels`: the gluing.
* `Surface.FatGraph.FatMap.Folding.pt_eq_pt_iff`: its points.
-/

noncomputable section

open Set Filter Topology Complex

namespace Surface

namespace FatGraph

namespace FatMap

variable {G : FatGraph} {g : FatMap G G}

namespace Folding

open Rectangles

variable (R : g.Folding)

variable {R}

/-- Points which are glued to each other and to nothing else glue two rays. -/
theorem raysGlued_of {u v : R.shape.Spot} {P Q : ℝ → RectPoint G}
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      R.SamePoint (P δ) (unzee (R.shape.ray u (R.shape.dir u) δ)) ∧
      R.SamePoint (Q δ) (unzee (R.shape.ray v (R.shape.backDir v) δ)) ∧ R.Related (P δ) (Q δ) ∧
      ∀ x, R.Related (P δ) x → R.SamePoint (P δ) x ∨ R.SamePoint (Q δ) x) :
    R.shape.RaysGlued R.gluedSetoid u v := by
  filter_upwards [h, R.shape.eventually_inPanel_ray u (Or.inl rfl),
    R.shape.eventually_inPanel_ray v (Or.inr rfl)] with δ ⟨hP, hQ, hPQ, hall⟩ hu hv
  have hpP : R.Related (unzee (R.shape.ray u (R.shape.dir u) δ)) (P δ) :=
    hP.symm.related (R.inRect_unzee.2 hu.1)
  refine ⟨⟨_, hu.1⟩, ⟨_, hv.1⟩, rfl, rfl, ?_, fun p' hp' => ?_⟩
  · exact hpP.trans _ _ _
      (hPQ.trans _ _ _ (hQ.symm.related (R.inRect_unzee.2 hv.1)).symm)
  · rcases hall _ (hpP.symm.trans _ _ _ hp') with e | e
    · exact (R.samePoint_unzee (p := ⟨_, hu.1⟩) (hP.symm.trans e)).imp_right Or.inl
    · exact Or.inr (Or.inr (R.samePoint_unzee (p := ⟨_, hv.1⟩) (hQ.symm.trans e)))

theorem raysGlued_short {a b : G.Dart × ℝ} (h : R.cross.IsNext a b) :
    R.shape.RaysGlued R.gluedSetoid (R.shortSpot a) (R.shortSpot b) := by
  refine raysGlued_of (P := fun δ => shortPt (a.1, a.2 + δ))
    (Q := fun δ => shortPt (b.1, b.2 - δ)) ?_
  filter_upwards [h] with δ ⟨ha, hb, hab, hex⟩
  exact ⟨Or.inl (unzee_ray_shortSpot h.mem.1 δ), Or.inl (unzee_backRay_shortSpot h.mem.2 δ),
    .rel _ _ (Glued.short _ _ _ _ (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab),
    fun x hx => samePoint_of_short ha hb hex hx⟩

theorem raysGlued_long {a b : G.Dart × ℝ} (h : R.along.IsNext a b) :
    R.shape.RaysGlued R.gluedSetoid (R.longSpot b) (R.longSpot a) := by
  refine raysGlued_of (P := fun δ => longPt (b.1, b.2 - δ))
    (Q := fun δ => longPt (a.1, a.2 + δ)) ?_
  filter_upwards [h] with δ ⟨ha, hb, hab, hex⟩
  refine ⟨Or.inr (unzee_ray_longSpot h.mem.2 δ), samePoint_backRay_longSpot h.mem.1 δ,
    .rel _ _ (Glued.long _ _ _ _ (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self ha) hab.symm),
    fun x hx => samePoint_of_long hb ha (fun e he hr => ?_) hx⟩
  exact (hex e he (R.along.rel_trans R.len_pos (Ioo_subset_Icc_self ha)
    (Ioo_subset_Icc_self hb) he hab hr)).symm

theorem dir_sq_shortSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ico 0 (R.wid a.1)) :
    R.shape.dir (R.shortSpot a) ^ 2 = -1 := by
  simp [PanelShape.dir, shortSpot_val (Ico_subset_Icc_self ha), shape, ha.2]

theorem backDir_sq_shortSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ioc 0 (R.wid a.1)) :
    R.shape.backDir (R.shortSpot a) ^ 2 = -1 := by
  have hv := shortSpot_val (Ioc_subset_Icc_self ha)
  rcases ha.2.eq_or_lt with e | e
  · simp [PanelShape.dir, PanelShape.backDir, PanelShape.quarters, hv, shape, e]
  · simp [PanelShape.dir, PanelShape.backDir, PanelShape.quarters, hv, shape, e, e.ne, ha.1.ne']

theorem dir_sq_longSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ioc 0 (R.len a.1)) :
    R.shape.dir (R.longSpot a) ^ 2 = 1 := by
  have hv := (longSpot_val (Ioc_subset_Icc_self ha)).trans (if_neg ha.1.ne')
  have h1 : R.wid a.1 ≤ R.wid a.1 + R.len a.1 - a.2 := by linarith [ha.2]
  simp [PanelShape.dir, hv, shape, R.isLength_wid.2, h1.not_gt]

theorem backDir_sq_longSpot {a : G.Dart × ℝ} (ha : a.2 ∈ Ico 0 (R.len a.1)) :
    R.shape.backDir (R.longSpot a) ^ 2 = 1 := by
  have hw := R.wid_pos a.1
  have hv := longSpot_val (Ico_subset_Icc_self ha)
  rcases ha.1.eq_or_lt with e | e
  · simp [PanelShape.dir, PanelShape.backDir, PanelShape.quarters, hv, shape, ← e, hw]
  · rw [if_neg e.ne'] at hv
    have h1 : R.wid a.1 < R.wid a.1 + R.len a.1 - a.2 := by linarith [ha.2]
    have h2 : R.wid a.1 + R.len a.1 - a.2 ≠ 0 := by linarith
    simp [PanelShape.dir, PanelShape.backDir, PanelShape.quarters, hv, shape, R.isLength_wid.2,
      h1.not_gt, h1.ne', h2]

variable (R)

theorem exists_step (u : R.shape.Spot) :
    ∃ v, R.shape.RaysGlued R.gluedSetoid u v ∧
      R.shape.dir u ^ 2 = R.shape.backDir v ^ 2 := by
  rcases R.forward_cases u with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨b, hb⟩ := R.cross.exists_isNext R.wid_pos ha
    exact ⟨_, raysGlued_short hb,
      (dir_sq_shortSpot ha).trans (backDir_sq_shortSpot hb.mem.2).symm⟩
  · obtain ⟨a, ha⟩ := R.along.exists_isPrev R.len_pos hb
    exact ⟨_, raysGlued_long ha,
      (dir_sq_longSpot hb).trans (backDir_sq_longSpot ha.mem.1).symm⟩

/-- The spot whose backward ray continues the forward one. -/
def next (u : R.shape.Spot) : R.shape.Spot :=
  (R.exists_step u).choose

theorem next_eq {u v : R.shape.Spot} (h : R.shape.RaysGlued R.gluedSetoid u v) : R.next u = v :=
  PanelShape.RaysGlued.right_unique R.shape (R.exists_step u).choose_spec.1 h

theorem next_injective : Function.Injective R.next := fun u u' h => by
  have h1 := (R.exists_step u).choose_spec.1
  rw [show (R.exists_step u).choose = (R.exists_step u').choose from h] at h1
  exact PanelShape.RaysGlued.left_unique R.shape h1 (R.exists_step u').choose_spec.1

theorem related_next (u : R.shape.Spot) :
    R.Related (unzee (R.shape.spotPoint u).1) (unzee (R.shape.spotPoint (R.next u)).1) := by
  have hu : ∀ {a : G.Dart × ℝ}, a.2 ∈ Icc 0 (R.wid a.1) →
      R.SamePoint (shortPt a) (unzee (R.shape.spotPoint (R.shortSpot a)).1) := fun ha =>
    Or.inl (unzee_edge_shortSpot ha)
  have hl : ∀ {a : G.Dart × ℝ}, a.2 ∈ Icc 0 (R.len a.1) →
      R.SamePoint (longPt a) (unzee (R.shape.spotPoint (R.longSpot a)).1) := fun ha =>
    samePoint_edge_longSpot ha
  rcases R.forward_cases u with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨b, hb⟩ := R.cross.exists_isNext R.wid_pos ha
    rw [R.next_eq (raysGlued_short hb)]
    have h1 := Ico_subset_Icc_self ha
    have h2 := Ioc_subset_Icc_self hb.mem.2
    exact ((hu h1).related (inRect_shortPt h1)).symm.trans _ _ _
      ((Relation.EqvGen.rel _ _ (Glued.short _ _ _ _ h1 h2 (hb.rel R.wid_pos))).trans _ _ _
        ((hu h2).related (inRect_shortPt h2)))
  · obtain ⟨a, ha⟩ := R.along.exists_isPrev R.len_pos hb
    rw [R.next_eq (raysGlued_long ha)]
    have h1 := Ioc_subset_Icc_self hb
    have h2 := Ico_subset_Icc_self ha.mem.1
    exact ((hl h1).related (inRect_longPt h1)).symm.trans _ _ _
      ((Relation.EqvGen.rel _ _ (Glued.long _ _ _ _ h1 h2 (ha.rel R.len_pos).symm)).trans _ _ _
        ((hl h2).related (inRect_longPt h2)))

theorem exists_iterate_next_eq_self (u : R.shape.Spot) :
    ∃ n, 0 < n ∧ R.next^[n] u = u := by
  set a := unzee (R.shape.spotPoint u).1
  set T : Set R.shape.Spot := {v | R.Related a (unzee (R.shape.spotPoint v).1)}
  have hT : T.Finite := (R.finite_related (R.inRect_unzee.2 (R.shape.spotPoint u).2)).preimage
    fun v _ w _ h => R.shape.spot_ext (congrArg Prod.fst (unzee_injective h) :)
      (congrArg Prod.snd (unzee_injective h) :)
  have hmem : ∀ k, R.next^[k] u ∈ T := by
    intro k
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans _ _ _ (R.related_next _)
  obtain ⟨i, -, j, -, hne, hij⟩ :=
    infinite_univ.exists_ne_map_eq_of_mapsTo (fun k _ => hmem k) hT
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨j - i, by omega, R.next_injective.iterate i ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, hij]
  · refine ⟨i - j, by omega, R.next_injective.iterate j ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' h.le, hij]

/-- The spot `v` follows `u` around a point. -/
def Follows (u v : R.shape.Spot) : Prop :=
  ∃ n : ℕ, R.next^[n] u = v

theorem Follows.refl (u : R.shape.Spot) : R.Follows u u :=
  ⟨0, rfl⟩

variable {R}

theorem Follows.trans {u v w : R.shape.Spot} (h : R.Follows u v) (h' : R.Follows v w) :
    R.Follows u w := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, rfl⟩ := h'
  exact ⟨m + n, Function.iterate_add_apply _ _ _ _⟩

theorem Follows.symm {u v : R.shape.Spot} (h : R.Follows u v) : R.Follows v u := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨N, hN, hu⟩ := R.exists_iterate_next_eq_self u
  refine ⟨n * (N - 1), ?_⟩
  have : n * (N - 1) + n = N * n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hN, mul_comm]
  rw [← Function.iterate_add_apply, this]
  exact (Function.IsPeriodicPt.mul_const hu n).eq

theorem follows_of_raysGlued {u v : R.shape.Spot} (h : R.shape.RaysGlued R.gluedSetoid u v) :
    R.Follows u v :=
  ⟨1, R.next_eq h⟩

theorem Follows.reflTransGen {u v : R.shape.Spot} (h : R.Follows u v) :
    Relation.ReflTransGen (R.shape.RaysGlued R.gluedSetoid) u v := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (R.exists_step _).choose_spec.1

/-- The walk through the short sides from a corner comes back to it. -/
theorem follows_corner (c d : G.Dart) (hd : G.σ d = c) :
    R.Follows (R.shortSpot (c, 0)) (R.shortSpot (d, R.wid d)) := by
  have hc : (0 : ℝ) ∈ Icc 0 (R.wid c) := ⟨le_rfl, (R.wid_pos c).le⟩
  obtain ⟨N, hN, hu⟩ := R.exists_iterate_next_eq_self (R.shortSpot (c, 0))
  by_contra hno
  have key : ∀ k, ∃ a : G.Dart × ℝ, R.next^[k] (R.shortSpot (c, 0)) = R.shortSpot a ∧
      a.2 ∈ Ico 0 (R.wid a.1) ∧ R.cross.Rel (c, 0) a ∧ (0 < k → 0 < a.2) := by
    intro k
    induction k with
    | zero =>
      exact ⟨(c, 0), rfl, ⟨le_rfl, R.wid_pos c⟩, R.cross.rel_refl R.wid_pos hc,
        fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ k ih =>
      obtain ⟨a, hk, ha, hrel, -⟩ := ih
      obtain ⟨⟨e, t⟩, hb⟩ := R.cross.exists_isNext R.wid_pos ha
      obtain ⟨ht0, ht⟩ : 0 < t ∧ t ≤ R.wid e := hb.mem.2
      have hnext : R.next^[k + 1] (R.shortSpot (c, 0)) = R.shortSpot (e, t) := by
        rw [Function.iterate_succ_apply', hk, R.next_eq (raysGlued_short hb)]
      have hce : R.cross.Rel (c, 0) (e, t) := R.cross.rel_trans R.wid_pos hc
        (Ico_subset_Icc_self ha) ⟨ht0.le, ht⟩ hrel (hb.rel R.wid_pos)
      rcases ht.eq_or_lt with rfl | ht
      · refine absurd ⟨k + 1, ?_⟩ hno
        obtain rfl := R.corner_unique c (G.σ e) (R.cross.rel_trans R.wid_pos hc
          ⟨ht0.le, le_rfl⟩ ⟨le_rfl, (R.wid_pos _).le⟩ hce (cross_rel_end e))
        rwa [G.σ.injective hd]
      · exact ⟨(e, t), hnext, ⟨ht0.le, ht⟩, hce, fun _ => ht0⟩
  obtain ⟨a, hk, ha, -, hpos⟩ := key N
  have := congrArg Subtype.val (hu.symm.trans hk)
  rw [shortSpot_val hc, shortSpot_val (Ico_subset_Icc_self ha)] at this
  exact (hpos hN).ne (congrArg Prod.snd this)

theorem follows_of_cross {a b : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.wid a.1))
    (hb : b.2 ∈ Icc 0 (R.wid b.1)) (h : R.cross.Rel a b) :
    R.Follows (R.shortSpot a) (R.shortSpot b) := by
  have key := R.cross.eqvGen_of_rel R.wid_pos ha hb h
  clear ha hb h
  induction key with
  | rel x y hxy =>
    rcases hxy with h | ⟨h1, rfl⟩
    · exact follows_of_raysGlued (raysGlued_short h)
    · have := follows_corner (R := R) (G.σ x.1) x.1 rfl
      rw [show x = (x.1, R.wid x.1) from Prod.ext rfl h1]
      exact this.symm
  | refl x => exact Follows.refl R _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

theorem follows_of_along {a b : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1))
    (hb : b.2 ∈ Icc 0 (R.len b.1)) (h : R.along.Rel a b) :
    R.Follows (R.longSpot a) (R.longSpot b) := by
  have key := R.along.eqvGen_of_rel R.len_pos ha hb h
  clear ha hb h
  induction key with
  | rel x y hxy =>
    rcases hxy with h | ⟨h1, rfl⟩
    · exact (follows_of_raysGlued (raysGlued_long h)).symm
    · rw [show x = (x.1, R.len x.1) from Prod.ext rfl h1, longSpot_end, longSpot_start]
      exact (follows_corner (R := R) (G.nextPerm x.1) (G.τ x.1) rfl).symm
  | refl x => exact Follows.refl R _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- A spot follows the spot of every short-side name of its point. -/
theorem follows_shortName {u : R.shape.Spot} {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.wid a.1))
    (h : R.SamePoint (shortPt a) (unzee (R.shape.spotPoint u).1)) :
    R.Follows u (R.shortSpot a) := by
  rcases R.backward_cases u with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · have hb' := Ioc_subset_Icc_self hb
    rw [shortPt_unique h (Or.inl (unzee_edge_shortSpot hb'))]
    exact Follows.refl R _
  · have hb' := Ico_subset_Icc_self hb
    obtain ⟨e, he, he'⟩ := exists_corner h (samePoint_edge_longSpot hb')
    have h1 : ((0 : ℝ) ∈ Icc 0 (R.wid e)) := ⟨le_rfl, (R.wid_pos e).le⟩
    have h2 : ((0 : ℝ) ∈ Icc 0 (R.len e)) := ⟨le_rfl, (R.len_pos e).le⟩
    exact (follows_of_along (a := b) (b := (e, 0)) hb' h2 he').trans
      (longSpot_start (R := R) e ▸ (follows_of_cross (a := a) (b := (e, 0)) ha h1 he).symm)

/-- A spot follows the spot of every long-side name of its point. -/
theorem follows_longName {u : R.shape.Spot} {a : G.Dart × ℝ} (ha : a.2 ∈ Icc 0 (R.len a.1))
    (h : R.SamePoint (longPt a) (unzee (R.shape.spotPoint u).1)) :
    R.Follows u (R.longSpot a) := by
  rcases R.backward_cases u with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
  · have hb' := Ioc_subset_Icc_self hb
    obtain ⟨e, he, he'⟩ := exists_corner (Or.inl (unzee_edge_shortSpot hb')) h
    have h1 : ((0 : ℝ) ∈ Icc 0 (R.wid e)) := ⟨le_rfl, (R.wid_pos e).le⟩
    have h2 : ((0 : ℝ) ∈ Icc 0 (R.len e)) := ⟨le_rfl, (R.len_pos e).le⟩
    exact (follows_of_cross (a := b) (b := (e, 0)) hb' h1 he).trans
      (longSpot_start (R := R) e ▸ (follows_of_along (a := a) (b := (e, 0)) ha h2 he').symm)
  · rw [longPt_unique h (samePoint_edge_longSpot (Ico_subset_Icc_self hb))]
    exact Follows.refl R _

theorem follows_atCorner {u : R.shape.Spot} {c : G.Dart}
    (h : R.AtCorner (unzee (R.shape.spotPoint u).1) c) :
    R.Follows u (R.longSpot (c, 0)) := by
  rcases h with ⟨p, q, hp, hq, hpq, hu, hc⟩ | ⟨p, q, hp, hq, hpq, hu, hc⟩
  · obtain rfl := shortPt_unique hc (Or.inl rfl : R.SamePoint (shortPt (c, 0)) _)
    rw [longSpot_start]
    exact (follows_shortName hp hu).trans (follows_of_cross hp hq hpq)
  · obtain rfl := longPt_unique hc (Or.inl rfl : R.SamePoint (longPt (c, 0)) _)
    exact (follows_longName hp hu).trans (follows_of_along hp hq hpq)

theorem follows_of_related {u v : R.shape.Spot}
    (h : R.gluedSetoid (R.shape.spotPoint u) (R.shape.spotPoint v)) : R.Follows u v := by
  rcases (R.related_iff (R.inRect_unzee.2 (R.shape.spotPoint u).2)).1 (R.gluedSetoid_iff.1 h) with
    h | ⟨p, q, hp, hq, hpq, hu, hv⟩ | ⟨p, q, hp, hq, hpq, hu, hv⟩ | ⟨c, c', hc, hc', hcc⟩
  · rcases R.backward_cases u with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · have hb' := Ioc_subset_Icc_self hb
      exact (follows_shortName hb' (SamePoint.trans (Or.inl (unzee_edge_shortSpot hb')) h)).symm
    · have hb' := Ico_subset_Icc_self hb
      exact (follows_longName hb' ((samePoint_edge_longSpot hb').trans h)).symm
  · exact (follows_shortName hp hu).trans
      ((follows_of_cross hp hq hpq).trans (follows_shortName hq hv).symm)
  · exact (follows_longName hp hu).trans
      ((follows_of_along hp hq hpq).trans (follows_longName hq hv).symm)
  · exact (follows_atCorner hc).trans
      ((follows_of_along (a := (c, 0)) (b := (c', 0)) ⟨le_rfl, (R.len_pos c).le⟩
        ⟨le_rfl, (R.len_pos c').le⟩ hcc).trans (follows_atCorner hc').symm)

variable (R)

/-- The gluing of panels of a folding. -/
abbrev panels : Panels G.Dart where
  toPanelShape := R.shape
  rel := R.gluedSetoid
  turn_rel := R.turn_related
  inner_rel _ _ hp h := R.inner_related hp h
  exists_raysGlued u := ⟨_, (R.exists_step u).choose_spec.1⟩
  parallel u v h := by
    obtain ⟨w, hw, hdir⟩ := R.exists_step u
    rwa [PanelShape.RaysGlued.right_unique R.shape h hw]
  cycle _ _ h := (follows_of_related h).reflTransGen
  finite_class p := ((R.finite_related (R.inRect_unzee.2 p.2)).preimage
    (f := fun q : R.shape.Point => unzee q.1)
    fun _ _ _ _ h => Subtype.ext (unzee_injective h)).subset fun _ h => h
  isClosed_rel := R.isClosed_related

theorem pt_eq_pt_iff {p q : RectPoint G} (hp : R.InRect p) (hq : R.InRect q) :
    R.panels.pt (R.point p hp) = R.panels.pt (R.point q hq) ↔ R.Related p q := by
  refine R.panels.pt_eq_pt.trans (R.gluedSetoid_iff.trans ?_)
  rw [R.unzee_point, R.unzee_point]

end Folding

end FatMap

end FatGraph

end Surface

end
