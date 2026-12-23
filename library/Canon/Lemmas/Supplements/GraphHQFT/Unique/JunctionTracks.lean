/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CompositeIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.EndPatch
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SeamPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TrimGraph

/-!
# The tracks of inserted coupons

Where two coloured cobordisms are glued, a coupon is inserted at every marked point of the surface
between them.  Its morphism is read off along a track of the marked point, and its definition asks
that this track differs from a track of the coupon by the same element on both sides.  Such a track
of the marked point exists for every track of the coupon.

In boxes that the surface cuts straight both arcs end in the same square of the surface, and the
middle of the coupon is the middle line of this square.  A path in the surface to the front of the
square gives the tracks of both arcs.

## Main results

* `Supplements.GraphHQFT.exists_differsBy_leg`: the track of the marked point.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT
open FurtherTheorems.GraphHQFT (inward unitTile)
open FurtherTheorems.GraphHQFT.Thickening

section Seam

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Δ : RibbonGraph W} {j : V.W → W.W}
  {arc : Fin Γ.arcs → Fin Δ.arcs} {coupon : Fin Γ.coupons → Fin Δ.coupons} {ι : Type}
  {tip : ι → Fin Γ.arcs × Bool} {joint : ι → Fin Δ.coupons × Bool} {tail : ι → ℝ × ℝ × ℝ → W.W}
  (h : IsSeam j arc coupon tip joint tail) (i : ι)

theorem inward_inward (e : Bool) (t : ℝ) : inward e (inward e t) = t := by
  cases e <;> simp [inward]

/-- The half of a coupon that is in the piece runs along the arc there. -/
theorem exists_arc_eq_coupon {t z : ℝ} (ht : t ∈ uIcc (1 / 2) (level (joint i).2))
    (hz : z ∈ Icc (-1 : ℝ) 1) : ∃ t' ∈ Icc (0 : ℝ) 1,
      Δ.coupon (joint i).1 (1 / 2, t, z) = j (h.graph.arc (tip i).1 (1 / 2, t', z)) := by
  replace ht : inward (joint i).2 t ∈ Icc (0 : ℝ) (1 / 2) := by
    cases he : (joint i).2 <;> rw [he] at ht
    · rwa [uIcc_comm, uIcc_of_le (by norm_num [level])] at ht
    · rw [uIcc_of_le (by norm_num [level])] at ht
      exact ⟨sub_nonneg.2 ht.2, by linarith [show inward true t = 1 - t from rfl, ht.1]⟩
  let u := inward (tip i).2 (-(inward (joint i).2 t / 3))
  have hu : inward (tip i).2 u = -(inward (joint i).2 t / 3) := inward_inward _ _
  have hu' : inward (tip i).2 u ∈ Icc (-(1 / 6) : ℝ) 0 := by
    rw [hu]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨t', ht', H⟩ := (h.cutBox (tip i).1).exists_height_eq (s := 1 / 2) (by norm_num) hz
    (w := u) fun e => by
      obtain rfl | rfl := Bool.eq_or_eq_not e (tip i).2
      · exact ⟨fun _ => hu'.1, fun h => (h (mem_range_self i)).elim⟩
      · rw [inward_not]
        exact ⟨fun _ => by linarith [hu'.2], fun _ => by linarith [hu'.2]⟩
  refine ⟨t', ht', (h.tail_strip i u t hu' (by rw [hu]; ring) z hz).symm.trans (Eq.trans ?_
    ((h.cutBox (tip i).1).apply (p := (1 / 2, t', z)) ⟨by norm_num, ht', hz⟩).symm)⟩
  rw [FurtherTheorems.GraphHQFT.withHeight, H]
  rcases hu'.2.lt_or_eq with h₀ | h₀
  · rw [prolonged_of_neg h₀, h.tails_tip]
  · rw [inward_eq_zero_iff.1 h₀]
    refine (h.tail_strip i _ (level (joint i).2) ?_ ?_ z hz).trans
      ((Δ.end_eq_coupon (h.legs_joint i) hz).symm.trans (prolonged_of_mem fun e =>
        inward_nonneg (p := (1 / 2, _, z)) ⟨by norm_num, level_mem_Icc _, hz⟩ e).symm) <;>
      simp [inward_eq_zero_iff.2 rfl]

/-- The middle of such a coupon is the end of the arc. -/
theorem coupon_mid_eq {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Δ.coupon (joint i).1 (1 / 2, 1 / 2, z) =
      j (h.graph.arc (tip i).1 (1 / 2, level (tip i).2, z)) := by
  refine (((h.eventually_arc_tip i (inward_inward _ _)).self_of_nhdsSet (1 / 2, z)
    ⟨by norm_num, hz⟩).trans (h.tail_strip i _ (1 / 2) ?_ ?_ z hz)).symm
  · rw [inward_inward]
    norm_num
  · rw [inward_inward]
    cases (joint i).2 <;> norm_num [inward]

/-- The coordinates beyond the end of an arc, in the middle of a coupon. -/
theorem onward_of_inward {top e : Bool} {u : ℝ} (hu : inward e u = -(1 / 6)) (s z : ℝ) :
    onward top e (s, u, z) = (if e = top then 1 - s else s, 1 / 2, z) := by
  have h : inward top (onward top e (s, u, z)).2.1 = 1 / 2 := by
    rw [inward_onward, hu]
    norm_num
  have h' : (onward top e (s, u, z)).2.1 = 1 / 2 := by
    cases top <;> simp only [inward, cond_true, cond_false] at h <;> linarith
  refine Prod.ext ?_ (Prod.ext h' ?_) <;> unfold onward <;> split_ifs <;> rfl

end Seam

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

section End

variable {P : ColouredXGraph S φ} {M : ColouredSurface S φ} {o : Bool} (r : M.EndIso P o)
  {a : M.marks} {p : M.Point} (γ : M.Arrival p a)

/-- A path that arrives in a marked point can be left, when it is close to it, for a path to the
front of the square across the end of the arc there. -/
theorem eventually_exists_front : ∀ᶠ t in 𝓝[<] (1 : I), ∀ ht : t < 1, ∃ (m : ↥M.marksᶜ)
    (κ : Path (⟨γ.1 t, γ.2.1 t ht⟩ : ↥M.marksᶜ) m),
      r.toFun m = P.graph.arc (r.tip a).1 (1 / 2, level (r.tip a).2, 1) ∧
      ∀ u, ∃ q ∈ unitTile, 0 < q.2 ∧
        r.toFun (κ u) = P.graph.arc (r.tip a).1 (q.1, level (r.tip a).2, q.2) := by
  filter_upwards [γ.2.2 (r.eventually_mem_wedge a (by norm_num : (0 : ℝ) < 1 / 2))] with t hy ht
  obtain ⟨y, hy, hyt⟩ := hy
  obtain ⟨e, -, he⟩ :=
    RibbonGraph.level_of_mem_boundary (Γ := P.graph) hy.1 (hyt ▸ r.mem_boundary _)
  obtain rfl : e = (r.tip a).2 := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hy.2.2.1
    rw [he, Real.dist_eq] at h
    cases e <;> cases h' : (r.tip a).2 <;>
      first | rfl | (exfalso; norm_num [h', level, abs_lt] at h)
  obtain ⟨B, U, -, hB, hU, -, hr, -⟩ := r.exists_isPatch a
  let z : I → EuclideanSpace ℝ (Fin 2) := fun u =>
    AffineMap.lineMap !₂[y.1, y.2.2] !₂[1 / 2, 1] (u : ℝ)
  have hz : ∀ u, z u ∈ tile := fun u => convex_tile.lineMap_mem ⟨hy.1.1, hy.1.2.2⟩
    (by constructor <;> constructor <;> norm_num) u.2
  have hz' : ∀ u, 0 < z u 1 := fun u => by
    have h : z u 1 = (1 - u) * y.2.2 + u := by
      simp [z, AffineMap.lineMap_apply]
      ring
    rw [h]
    rcases (unitInterval.nonneg u).eq_or_lt with h | h
    · rw [← h]
      simpa using hy.2.1
    · nlinarith [hy.2.1, unitInterval.le_one u]
  have hzr : ∀ u, r.toFun (B (z u)) =
      P.graph.arc (r.tip a).1 (z u 0, level (r.tip a).2, z u 1) := fun u => hr _ (hU (hz u))
  have hm : ∀ u, B (z u) ∈ M.marksᶜ := fun u h =>
    P.graph.thick_notMem (.inl (r.tip a).1) ⟨(hz u).1, RibbonGraph.level_mem _, (hz u).2⟩
      (hz' u).ne' ((congrArg (· ∈ P.graph.support) (hzr u)).mp ((r.mem_marks _).2 h))
  have hc : Continuous fun u => B (z u) :=
    hB.contMDiffOn.continuousOn.comp_continuous (by fun_prop) fun u => hU (hz u)
  refine ⟨⟨B (z 1), hm 1⟩, ⟨⟨fun u => ⟨B (z u), hm u⟩, hc.subtype_mk _⟩,
    Subtype.ext (r.injective ?_), rfl⟩, (hzr 1).trans (by simp [z]),
      fun u => ⟨(z u 0, z u 1), hz u, hz' u, hzr u⟩⟩
  refine (hzr 0).trans (Eq.trans ?_ hyt)
  rw [← he]
  simp [z]
  rfl

/-- The track of the arc is given by such a path to the front of the square. -/
theorem track_eq_tipTrack {t : I} (ht : r.IsAbove γ t) {m : ↥M.marksᶜ}
    (κ : Path (⟨γ.1 t, γ.2.1 t ht.1⟩ : ↥M.marksᶜ) m)
    (hm : r.offMarks m = P.graph.copyPoint (.inl (r.tip a).1) (RibbonGraph.endPlace (r.tip a).2))
    (hκ : ∀ u, r.toFun (κ u) ∈ P.graph.above (.inl (r.tip a).1)) :
    r.track γ.track = GGraph.TipTrack.track (P := P.toXGraph) (p := r.point p) (a := r.tip a)
      (.mk ((((γ.cut t ht.1).trans κ).map r.offMarks.continuous).cast rfl hm.symm)) := by
  have h : ∀ b, (P.graph.copyPoint (.inl (r.tip a).1) b : P.space.W) ∈
      P.graph.above (.inl (r.tip a).1) := fun b =>
    ⟨(b.1.1, b.1.2, 1), ⟨⟨b.2.1, b.2.2, by norm_num⟩, one_pos⟩, rfl⟩
  refine (r.track_eq γ ht (ρ := ((κ.map r.offMarks.continuous).cast rfl hm.symm).trans
    (P.graph.copyPath _ _ _)) (P.graph.trans_mem_above hκ fun _ => h _)).trans ?_
  rw [GGraph.TipTrack.track, Path.map_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩

end End

/-- Two graphs end in the same squares of a surface.  Then every marked point has a track that gives
the tracks of both arcs by one path to the front of the square. -/
theorem exists_tipTracks {P R Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {g₀ : P.mapClass.Rep}
    {g₁ : R.mapClass.Rep} {j₀ : P.space.W → Q.space.W} {j₁ : R.space.W → Q.space.W}
    {M : ColouredSurface S φ} (r : M.EndIso P true) (s : M.EndIso R false)
    (hj : Function.Injective j₁) (hrs : ∀ m, j₀ (r.toFun m) = j₁ (s.toFun m))
    (hg : ∀ m, g₁.1.1 (s.offMarks m) = g₀.1.1 (r.offMarks m)) (a : M.marks)
    (ht : ∀ q ∈ unitTile, j₀ (P.graph.arc (r.tip a).1 (q.1, level (r.tip a).2, q.2)) =
      j₁ (R.graph.arc (s.tip a).1 (q.1, level (s.tip a).2, q.2))) :
    ∃ (m : M.Point) (γ : M.Track m a) (τ₀ : P.TipTrack (r.point m) (r.tip a))
      (τ₁ : R.TipTrack (s.point m) (s.tip a)), r.track γ = τ₀.track ∧ s.track γ = τ₁.track ∧
        ∀ {q : Q.Point} {w : ↥Q.graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 w} {b : G},
          GGraph.DiffersBy φ h g₀ γ' τ₀ b → GGraph.DiffersBy φ h g₁ γ' τ₁ b := by
  obtain ⟨p, ⟨hp, hpa⟩, -⟩ := M.existsUnique_basepoint (a : M.M)
  obtain ⟨γ⟩ := MarkedSurface.nonempty_arrival (M := M.toMarkedSurface) (a := a)
    (p := ⟨⟨p, fun h => disjoint_left.1 M.disjoint_marks h hp⟩, hp⟩)
    (connectedComponent_eq hpa ▸ mem_connectedComponent)
  have := nhdsLT_neBot_of_exists_lt (b := (1 : I)) ⟨0, zero_lt_one⟩
  obtain ⟨t, ⟨ht₀, ht₁⟩, hf⟩ := (((r.eventually_isAbove γ).and (s.eventually_isAbove γ)).and
    (eventually_exists_front r γ)).exists
  obtain ⟨m, κ, hm, hκ⟩ := hf ht₀.1
  refine ⟨_, γ.track, _, _, track_eq_tipTrack r γ ht₀ κ (Subtype.ext hm) fun u => ?_,
    track_eq_tipTrack s γ ht₁ κ (Subtype.ext ?_) fun u => ?_, fun h => h.congr fun u => hg _⟩
  · obtain ⟨q, hq, hq₀, h⟩ := hκ u
    exact ⟨_, ⟨⟨hq.1, RibbonGraph.level_mem _, hq.2⟩, hq₀⟩, h.symm⟩
  · exact hj ((hrs _).symm.trans ((congrArg j₀ hm).trans
      (ht (1 / 2, 1) ⟨by norm_num, by norm_num⟩)))
  · obtain ⟨q, hq, hq₀, h⟩ := hκ u
    exact ⟨_, ⟨⟨hq.1, RibbonGraph.level_mem _, hq.2⟩, hq₀⟩,
      hj ((ht q hq).symm.trans ((congrArg j₀ h).symm.trans (hrs _)))⟩

variable {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N} (K : P.Composite R Q)

/-- In boxes that are cut straight both arcs at a marked point end in the same square. -/
theorem tile_eq {K : P.Composite R Q} (T : K.Trim) (a : M.marks) {q : ℝ × ℝ} (hq : q ∈ unitTile) :
    K.j₀ (T.left.graph.arc (P.target.tip a).1 (q.1, level (P.target.tip a).2, q.2)) =
      K.j₁ (T.right.graph.arc (R.source.tip a).1 (q.1, level (R.source.tip a).2, q.2)) := by
  refine ((T.isSeam_left.eventually_arc_tip a (inward_inward _ _)).self_of_nhdsSet q hq).trans
    (Eq.trans (congrArg (T.box a).passage ((onward_of_inward (inward_inward _ _) _ _).trans
      (Eq.trans ?_ (onward_of_inward (inward_inward _ _) _ _).symm)))
        ((T.isSeam_right.eventually_arc_tip a (inward_inward _ _)).self_of_nhdsSet q hq).symm)
  have h := (P.target.sign_eq a).symm.trans (R.source.sign_eq a)
  cases h₀ : (P.target.tip a).2 <;> cases h₁ : (R.source.tip a).2 <;> simp [h₀, h₁] at h ⊢

section Matches

variable {P₁ : ColouredCobordism L M} {R₁ : ColouredCobordism M N} {Q₁ : ColouredXGraph S φ}
  {f : P.toColouredXGraph.Iso P₁.toColouredXGraph} {r : R.toColouredXGraph.Iso R₁.toColouredXGraph}
  {g : Q.toColouredXGraph.Iso Q₁} {j₀ : P₁.space.W → Q₁.space.W} {j₁ : R₁.space.W → Q₁.space.W}

/-- The track of the marked point, if the graphs in other boxes end in the same squares of the
surface and the inserted coupon runs along both arcs there. -/
theorem exists_differsBy_leg_of_matches
    (hf : ∀ m, P₁.target.toFun m = f.toDiffeomorph (P.target.toFun m))
    (hr : ∀ m, R₁.source.toFun m = r.toDiffeomorph (R.source.toFun m))
    (H₀ : K.part₀.Matches f g j₀) (H₁ : K.part₁.Matches r g j₁) {a : M.marks}
    (ht : ∀ q ∈ unitTile,
      j₀ (P₁.graph.arc (P₁.target.tip a).1 (q.1, level (P₁.target.tip a).2, q.2)) =
        j₁ (R₁.graph.arc (R₁.source.tip a).1 (q.1, level (R₁.source.tip a).2, q.2)))
    (hm : Q₁.graph.coupon (g.coupon (K.junction a).coupon) (1 / 2, 1 / 2, 1) =
      j₀ (P₁.graph.arc (P₁.target.tip a).1 (1 / 2, level (P₁.target.tip a).2, 1)))
    (hc₀ : ∀ t ∈ uIcc (1 / 2) (level false), ∃ t' ∈ Icc (0 : ℝ) 1,
      Q₁.graph.coupon (g.coupon (K.junction a).coupon) (1 / 2, t, 1) =
        j₀ (P₁.graph.arc (P₁.target.tip a).1 (1 / 2, t', 1)))
    (hc₁ : ∀ t ∈ uIcc (1 / 2) (level true), ∃ t' ∈ Icc (0 : ℝ) 1,
      Q₁.graph.coupon (g.coupon (K.junction a).coupon) (1 / 2, t, 1) =
        j₁ (R₁.graph.arc (R₁.source.tip a).1 (1 / 2, t', 1)))
    {q : Q.Point} (ρ : Q.Track q (.inr (K.junction a).coupon)) :
    ∃ (m : M.Point) (γ : M.Track m a) (b : G),
      (∀ l, GGraph.DiffersBy φ K.gluedMap K.part₀.map (GGraph.leg ρ false l)
        (P.target.track γ) b) ∧
      ∀ l, GGraph.DiffersBy φ K.gluedMap K.part₁.map (GGraph.leg ρ true l)
        (R.source.track γ) b := by
  have hj : ∀ m, j₀ (P₁.target.toFun m) = j₁ (R₁.source.toFun m) := fun m => by
    rw [hf, H₀.apply_eq, K.glue_apply, hr, H₁.apply_eq]
  have hg : ∀ m, (r.carryRep K.part₁.map).1.1 (R₁.source.offMarks m) =
      (f.carryRep K.part₀.map).1.1 (P₁.target.offMarks m) := fun m => by
    rw [show P₁.target.offMarks m = f.mapCompl (P.target.offMarks m) from Subtype.ext (hf m),
      show R₁.source.offMarks m = r.mapCompl (R.source.offMarks m) from Subtype.ext (hr m),
      r.carryRep_apply, f.carryRep_apply]
    exact (K.map_eq _ _ (K.glue_apply m)).symm
  obtain ⟨m, γ, τ₀, τ₁, h₀, h₁, h₂⟩ := exists_tipTracks (h := g.carryRep K.gluedMap)
    P₁.target R₁.source H₁.isClosedEmbedding.injective hj hg a ht
  obtain ⟨q', hq⟩ := g.exists_point q
  obtain ⟨ρ', hρ⟩ := g.exists_mapsTrack hq ρ
  have hb : GGraph.DiffersBy φ (g.carryRep K.gluedMap) (f.carryRep K.part₀.map) ρ' τ₀ _ :=
    ⟨(H₀.isPart.2.2.2 _ _ hm).symm, rfl⟩
  have hl := fun top => RibbonGraph.length_of_eq_map (g.legs_eq (K.junction a).coupon top)
  refine ⟨m, γ, _, fun l => H₀.differsBy (by simp [(K.junction a).legs_bottom])
    (P.target.mapsTrack_track P₁.target f.toGraphIso hf γ)
    (g.mapsTrack_leg hρ false (l.cast (hl _).symm)) (h₀ ▸ H₀.isPart.differsBy_leg_of_mem
      H₀.isClosedEmbedding ?_ (fun t ht => ?_) hm hb _), fun l => H₁.differsBy
    (by simp [(K.junction a).legs_top]) (R.source.mapsTrack_track R₁.source r.toGraphIso hr γ)
    (g.mapsTrack_leg hρ true (l.cast (hl _).symm)) (h₁ ▸ H₁.isPart.differsBy_leg_of_mem
      H₁.isClosedEmbedding ?_ (fun t ht => ?_)
        (hm.trans (ht (1 / 2, 1) ⟨by norm_num, by norm_num⟩)) (h₂ hb) _)⟩
  · rw [g.legs_eq, (K.junction a).legs_bottom, P.target.tip_eq_map P₁.target f.toGraphIso hf a]
    simp
  · obtain ⟨t', ht', h⟩ := hc₀ t ht
    exact ⟨_, ⟨(1 / 2, t', 1), ⟨rfl, ht', rfl⟩, rfl⟩, h.symm⟩
  · rw [g.legs_eq, (K.junction a).legs_top, R.source.tip_eq_map R₁.source r.toGraphIso hr a]
    simp
  · obtain ⟨t', ht', h⟩ := hc₁ t ht
    exact ⟨_, ⟨(1 / 2, t', 1), ⟨rfl, ht', rfl⟩, rfl⟩, h.symm⟩

end Matches

/-- **Every track of an inserted coupon** differs from the tracks of both arcs there that some track
of the marked point determines, by the same element. -/
theorem exists_differsBy_leg (a : M.marks) {q : Q.Point}
    (ρ : Q.Track q (.inr (K.junction a).coupon)) : ∃ (m : M.Point) (γ : M.Track m a) (b : G),
      (∀ l, GGraph.DiffersBy φ K.gluedMap K.part₀.map (GGraph.leg ρ false l)
        (P.target.track γ) b) ∧
      ∀ l, GGraph.DiffersBy φ K.gluedMap K.part₁.map (GGraph.leg ρ true l)
        (R.source.track γ) b := by
  obtain ⟨T⟩ := K.nonempty_trim
  obtain ⟨⟨⟨P₁, c₀⟩, s₀, t₀⟩, hP, f, hf, hfa, hfc, hf'⟩ :=
    P.exists_withBoxes T.isSeam_left.sameStrata
  obtain ⟨⟨⟨R₁, c₁⟩, s₁, t₁⟩, hR, r, hr, hra, hrc, hr'⟩ :=
    R.exists_withBoxes T.isSeam_right.sameStrata
  obtain ⟨⟨⟨Q₁, c₂⟩, s₂, t₂⟩, hQ, g, hg, hga, hgc, hg'⟩ :=
    Q.exists_withBoxes T.narrowing.rebox.sameStrata
  subst hP hR hQ
  have H₀ := K.part₀.matches_graph T.narrowing T.isSeam_left (fun w => eq_of_heq (hf w))
    (fun r => eq_of_heq (hfa r)) (fun c => eq_of_heq (hfc c)) (fun w => eq_of_heq (hg w))
    (fun r => eq_of_heq (hga r)) fun c => eq_of_heq (hgc c)
  have H₁ := K.part₁.matches_graph T.narrowing T.isSeam_right (fun w => eq_of_heq (hr w))
    (fun r => eq_of_heq (hra r)) (fun c => eq_of_heq (hrc c)) (fun w => eq_of_heq (hg w))
    (fun r => eq_of_heq (hga r)) fun c => eq_of_heq (hgc c)
  have e₀ : t₀.tip a = P.target.tip a :=
    (P.target.tip_eq_map t₀ f.toGraphIso hf'.2.1 a).trans (Prod.ext (eq_of_heq (hfa _)) rfl)
  have e₁ : s₁.tip a = R.source.tip a :=
    (R.source.tip_eq_map s₁ r.toGraphIso hr'.1.1 a).trans (Prod.ext (eq_of_heq (hra _)) rfl)
  have e₂ : g.coupon (K.junction a).coupon = (K.junction a).coupon := eq_of_heq (hgc _)
  refine exists_differsBy_leg_of_matches K hf'.2.1 hr'.1.1 H₀ H₁ (fun q hq => ?_) ?_
    (fun t ht => ?_) (fun t ht => ?_) ρ
  · have h := tile_eq T a hq
    rw [← e₀, ← e₁] at h
    exact h
  · have h := coupon_mid_eq T.isSeam_left a (z := 1) (by norm_num)
    rw [← e₀, ← e₂] at h
    exact h
  · have h := exists_arc_eq_coupon T.isSeam_left a (z := 1) ht (by norm_num)
    rw [← e₀, ← e₂] at h
    exact h
  · have h := exists_arc_eq_coupon T.isSeam_right a (z := 1) ht (by norm_num)
    rw [← e₁, ← e₂] at h
    exact h

end Supplements.GraphHQFT
