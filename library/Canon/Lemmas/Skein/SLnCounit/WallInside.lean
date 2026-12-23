/-
What a resolved drawing has in a box at the wall.
-/
import Canon.Lemmas.Skein.SLnCounit.ShiftedPoints
import Canon.Lemmas.Skein.SLnCounit.WallParts

/-!
# The inside of the box

Up to the level `1/2` a resolved drawing has the framed points of the drawing, except at the
vertices.  A leg whose half edge leaves the vertex along the ray of its place on the coupon stays
on the half edge: the resolved drawing has its points from the coupon on.  Over the box, the
collar of a vertical end is the collar of the picture.

## Main definitions

* `Skein.SLnCounit.rayTime`: the time on the half edge along such a leg.
* `Skein.SLnCounit.IsStraightLeg`: such a leg.
* `Skein.SLnCounit.wallEnd`: the end point of a given height in the box.

## Main results

* `Skein.SLnCounit.Fits.mem_resolvedPoints_iff_framedPoints`: the points up to the level `1/2`.
* `Skein.SLnCounit.Fits.endCollarSet_eq_collarSet`: the collar over the box.
* `Skein.SLnCounit.Fits.squeeze_endCollar_notMem_column`: the other collars miss the column.
-/

open Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-- The end point of height `a` in the box at the wall. -/
def wallEnd (r a : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + r * a, 1 / 2 + r * a, 1 / 2)

/-- The time on the half edge of the point of a straight leg at the time `u`. -/
def rayTime (η c ρ u : ℝ) : ℝ :=
  spiderRadius η c ρ u / ρ

/-- The leg `x` at the vertex `c` leaves it along the ray of its place on the coupon. -/
def IsStraightLeg (D : Drawing N) (C : Choice N) (x : Fin N.edges × Bool) (c : Fin N.vertices)
    (hx : N.attach x = .inr c) : Prop :=
  legLift D C c x = 0 ∧ C.angle x = spiderAngle (C.slope c x hx)

variable [NeZero n] {D : Drawing N} {C : Choice N} {η δ : ℝ} {r : Fin N.vertices → ℝ}

namespace Fits

variable (h : Fits D C η δ r)
include h

/-- Up to the margin an edge is the line of its end. -/
theorem edge_intoTime_eq (x : Fin N.edges × Bool) {u : ℝ} (hu : u ∈ Icc 0 δ) :
    D.edge x.1 (intoTime x.2 u) = D.reading.pos x + u • D.away x := by
  have habs : |intoTime x.2 u - endTime x.2| ≤ δ := by
    cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg hu.1, hu.2]
  rw [(h.straight x _ habs).1, Drawing.away, smul_smul]
  congr 2
  simp only [intoTime]
  ring

/-- Inside the margin an edge has the velocity of its end. -/
theorem deriv_edge_intoTime (x : Fin N.edges × Bool) {u : ℝ} (hu : 0 ≤ u) (hu' : u < δ) :
    deriv (D.edge x.1) (intoTime x.2 u) = (-outward x.2) • D.away x := by
  have habs : |intoTime x.2 u - endTime x.2| < δ := by
    cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg hu, hu']
  have hev : D.edge x.1 =ᶠ[𝓝 (intoTime x.2 u)]
      fun s => D.reading.pos x + (s - endTime x.2) • D.reading.vel x :=
    ((by fun_prop : Continuous fun s : ℝ => |s - endTime x.2|).continuousAt.eventually
      (eventually_lt_nhds habs)).mono fun s hs => (h.straight x s hs.le).1
  have hd : HasDerivAt (fun s => D.reading.pos x + (s - endTime x.2) • D.reading.vel x)
      (D.reading.vel x) (intoTime x.2 u) := by
    simpa using (((hasDerivAt_id' (intoTime x.2 u)).sub_const (endTime x.2)).smul_const
      (D.reading.vel x)).const_add (D.reading.pos x)
  rw [hev.deriv_eq, hd.deriv, Drawing.away, smul_smul]
  cases x.2 <;> simp [outward]

/-- Inside the margin an edge has the framing of its end. -/
theorem edgeFraming_intoTime (x : Fin N.edges × Bool) {u : ℝ} (hu : u ∈ Icc 0 δ) :
    D.edgeFraming x.1 (intoTime x.2 u) = D.reading.frame x := by
  refine (h.straight x _ ?_).2
  cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg hu.1, hu.2]

/-- The time along a straight leg increases, from its value at the coupon to the time. -/
theorem rayTime_spec {x : Fin N.edges × Bool} {c : Fin N.vertices} (hx : N.attach x = .inr c) :
    0 < rayTime η (C.slope c x hx) (legSpeed D C c x) 0 ∧
      rayTime η (C.slope c x hx) (legSpeed D C c x) 0 < 2 * η ∧
      StrictMono (rayTime η (C.slope c x hx) (legSpeed D C c x)) ∧
      ∀ u, η ≤ u → rayTime η (C.slope c x hx) (legSpeed D C c x) u = u := by
  set ρ := legSpeed D C c x
  have hs := h.scale.2 x c hx
  have hc : C.slope c x hx ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := spiderSlope_mem _ _
  have hρ : 0 < ρ := hs.speed_pos
  have hmono : StrictMono (rayTime η (C.slope c x hx) ρ) := fun a b hab =>
    div_lt_div_of_pos_right (strictMono_spiderRadius hs hc hab) hρ
  have hlate : ∀ u, η ≤ u → rayTime η (C.slope c x hx) ρ u = u := fun u hu => by
    rw [rayTime, spiderRadius, smoothStep_of_ge h.pos hu]
    field_simp
    ring
  refine ⟨div_pos (spiderRadius_pos hs hc le_rfl) hρ, ?_, hmono, hlate⟩
  refine (hmono h.pos).trans_le ?_
  rw [hlate η le_rfl]
  linarith [h.pos]

omit h [NeZero n] in
/-- The derivative of a point moving along a straight leg. -/
theorem hasDerivAt_rayTime_smul (c ρ : ℝ) (p w : ℝ × ℝ × ℝ) (u : ℝ) :
    HasDerivAt (fun u => p + rayTime η c ρ u • w)
      (((ρ - η ^ 2 * spiderArm c * deriv (smoothStep 0 η) u) / ρ) • w) u :=
  (((hasDerivAt_spiderRadius η c ρ u).div_const ρ).smul_const w).const_add p

/-- **A straight leg runs on its half edge.** -/
theorem endPiece_of_straight {x : Fin N.edges × Bool} {c : Fin N.vertices}
    {hx : N.attach x = .inr c} (hs : IsStraightLeg D C x c hx) (u : ℝ) :
    endPiece D C η x u =
      D.reading.pos x + rayTime η (C.slope c x hx) (legSpeed D C c x) u • D.away x := by
  have hρ : legSpeed D C c x ≠ 0 := (h.scale.2 x c hx).speed_pos.ne'
  obtain ⟨e1, e2⟩ := h.adapted.coord_eq x c hx
  have key := chartPoint_chartCoord (h.adapted.cross_ne_zero x c hx) 0 (D.away x)
  rw [zero_add, show chartCoord (C.up c) (D.reading.frame x) (D.away x) =
    (legSpeed D C c x * Real.cos (C.angle x), legSpeed D C c x * Real.sin (C.angle x),
      legLift D C c x) from Prod.ext e1 (Prod.ext e2 rfl)] at key
  rw [endPiece_of_inr D C η hx, ← key]
  simp only [chartPoint, spiderPoint, spiderTurn, hs.1, hs.2, sub_self, mul_zero, zero_mul,
    add_zero, zero_add, zero_smul, smul_add, smul_smul, rayTime]
  match_scalars <;> field_simp

/-- A straight leg runs forwards on its half edge. -/
theorem deriv_endPiece_of_straight {x : Fin N.edges × Bool} {c : Fin N.vertices}
    {hx : N.attach x = .inr c} (hs : IsStraightLeg D C x c hx) (u : ℝ) :
    ∃ a : ℝ, 0 < a ∧ deriv (endPiece D C η x) u = a • D.away x := by
  have hc : C.slope c x hx ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := spiderSlope_mem _ _
  refine ⟨_, div_pos (deriv_spiderRadius_pos (h.scale.2 x c hx) hc u)
    (h.scale.2 x c hx).speed_pos, ?_⟩
  rw [show endPiece D C η x = _ from funext fun w => h.endPiece_of_straight hs w]
  exact (hasDerivAt_rayTime_smul _ _ _ _ u).deriv

/-- Two points of short half edges that are equal are one, or both are the vertex. -/
theorem edge_intoTime_inj {x y : Fin N.edges × Bool} {u t : ℝ} (hu : u ∈ Icc 0 (2 * η))
    (ht : t ∈ Icc 0 (2 * η))
    (he : D.edge x.1 (intoTime x.2 u) = D.edge y.1 (intoTime y.2 t)) :
    (x = y ∧ u = t) ∨ (u = 0 ∧ t = 0 ∧ ∃ c, N.attach x = .inr c ∧ N.attach y = .inr c) := by
  have hm := h.margin
  have hm' := h.margin_le
  have hI : ∀ (b : Bool) {w : ℝ}, w ∈ Icc 0 (2 * η) → intoTime b w ∈ Icc (0 : ℝ) 1 := by
    intro b w hw
    cases b <;> simp [intoTime, endTime, outward] <;> constructor <;> linarith [hw.1, hw.2]
  rcases h.good.embedded.edge_injective x.1 y.1 _ (hI x.2 hu) _ (hI y.2 ht) he with
    ⟨h1, h2⟩ | ⟨e, e', c, hs, hs', hc, hc'⟩
  · left
    obtain ⟨j, b⟩ := x
    obtain ⟨j', b'⟩ := y
    cases b <;> cases b' <;> simp [intoTime, endTime, outward] at h2 ⊢
    · exact ⟨h1, h2⟩
    · linarith [hu.1, hu.2, ht.1, ht.2]
    · linarith [hu.1, hu.2, ht.1, ht.2]
    · exact ⟨h1, by linarith⟩
  · right
    obtain ⟨j, b⟩ := x
    obtain ⟨j', b'⟩ := y
    have key : ∀ {b e : Bool} {w : ℝ}, w ∈ Icc 0 (2 * η) → intoTime b w = endTime e →
        e = b ∧ w = 0 := by
      intro b e w hw he
      cases b <;> cases e <;> simp [intoTime, endTime, outward] at he ⊢ <;> linarith [hw.1, hw.2]
    obtain ⟨rfl, hu0⟩ := key hu hs
    obtain ⟨rfl, ht0⟩ := key ht hs'
    exact ⟨hu0, ht0, c, hc, hc'⟩

/-- From the time `0` on the continuation of an end point is its line. -/
theorem endPiece_of_end {x : Fin N.edges × Bool} {i : Fin N.ends} (hx : N.attach x = .inl i)
    {u : ℝ} (hu : 0 ≤ u) :
    endPiece D C η x u = D.reading.pos x + u • D.away x ∧
      deriv (endPiece D C η x) u = D.away x := by
  have hp : (D.reading.pos x).2.2 = 1 / 2 :=
    (N.attach_eq_inl x i).1 hx ▸ h.good.placed.end_level i
  have heq : ∀ w, 0 ≤ w → endPiece D C η x w = D.reading.pos x + w • D.away x := fun w hw => by
    rw [endPiece_of_inl D C η hx, collarPoint_of_nonneg h.pos hp (h.away_neg hx) hw]
  refine ⟨heq u hu, (uniqueDiffOn_Ici (0 : ℝ) u hu).eq_deriv _
    (((h.contDiff_endPiece x).1.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt) ?_⟩
  exact ((((hasDerivAt_id u).smul_const (D.away x)).const_add _).congr_deriv
    (one_smul ℝ _)).hasDerivWithinAt.congr heq (heq u hu)

/-- **Up to the level `1/2` a resolved drawing has the framed points of the drawing**, at a point
where every small piece at a vertex is missed or is on its straight half edge, and there from the
coupon on. -/
theorem mem_resolvedPoints_iff_framedPoints {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hz : z.1.2.2 ≤ 1 / 2)
    (hlegs : ∀ x c (hx : N.attach x = .inr c), IsStraightLeg D C x c hx ∨
      ∀ u ∈ Icc 0 (2 * η),
        z.1 ≠ endPiece D C η x u ∧ z.1 ≠ D.edge x.1 (intoTime x.2 u)) :
    z ∈ resolvedPoints D C η ↔ z ∈ D.reading.framedPoints ∧
      ∀ x c (hx : N.attach x = .inr c), IsStraightLeg D C x c hx → ∀ u ∈ Ico 0 (2 * η),
        z.1 = D.edge x.1 (intoTime x.2 u) →
          rayTime η (C.slope c x hx) (legSpeed D C c x) 0 ≤ u := by
  have hη := h.pos
  have hm := h.margin
  have hm' := h.margin_le
  rw [h.mem_resolvedPoints_iff]
  constructor
  · -- a point of the resolved drawing is the point of the half edge at a time after the coupon
    have hline : ∀ y : Fin N.edges × Bool, ∀ u ∈ Ico (startTime D y) (2 * η),
        z.1 = endPiece D C η y u → ∃ t ∈ Ico 0 (2 * η), z.1 = D.edge y.1 (intoTime y.2 t) ∧
          (∀ c (hy : N.attach y = .inr c),
            rayTime η (C.slope c y hy) (legSpeed D C c y) 0 ≤ t) ∧
          ∃ a : ℝ, 0 < a ∧ deriv (endPiece D C η y) u = a • D.away y := by
      intro y u hu hp
      obtain ⟨i, hy⟩ | ⟨c, hy⟩ :
          (∃ i, N.attach y = .inl i) ∨ ∃ c, N.attach y = .inr c := by
        cases N.attach y <;> simp
      · have hu0 : 0 ≤ u := by
          by_contra hu0
          rw [hp, endPiece_of_inl D C η hy] at hz
          simp only [collarPoint] at hz
          nlinarith [h.away_neg hy]
        obtain ⟨e1, e2⟩ := h.endPiece_of_end hy hu0
        refine ⟨u, ⟨hu0, hu.2⟩, ?_, fun c hc => absurd (hy.symm.trans hc) (by simp), 1,
          one_pos, by rw [e2, one_smul]⟩
        rw [h.edge_intoTime_eq y ⟨hu0, by linarith [hu.2]⟩, hp, e1]
      · have hu0 : 0 ≤ u := by simpa [startTime, hy] using hu.1
        rcases hlegs y c hy with hs | hfar
        swap
        · exact absurd hp (hfar u ⟨hu0, hu.2.le⟩).1
        obtain ⟨hpos, -, hmono, hlate⟩ := h.rayTime_spec hy
        have h2 : rayTime η (C.slope c y hy) (legSpeed D C c y) u < 2 * η :=
          (hmono hu.2).trans_le (hlate _ (by linarith)).le
        have h1 : 0 ≤ rayTime η (C.slope c y hy) (legSpeed D C c y) u :=
          hpos.le.trans (hmono.monotone hu0)
        refine ⟨_, ⟨h1, h2⟩, ?_, fun c' hc' => ?_, h.deriv_endPiece_of_straight hs u⟩
        · rw [h.edge_intoTime_eq y ⟨h1, by linarith⟩, hp, h.endPiece_of_straight hs]
        · obtain rfl : c = c' := Sum.inr.inj (hy.symm.trans hc')
          exact hmono.monotone hu0
    intro hres
    refine ⟨?_, fun x c hx _ u hu he => ?_⟩
    · rcases hres with ⟨i, s, hs, hp, hf⟩ | ⟨j, s, hs, hp, hf⟩ | ⟨y, u, hu, hp, hf⟩
      · exact Or.inl (mem_iUnion.2 ⟨i, s, hs, hp, hf⟩)
      · exact Or.inr (mem_iUnion.2 ⟨j, s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hp, hf⟩)
      · obtain ⟨t, ht, hpt, -, a, ha, hd⟩ := hline y u hu hp
        refine Or.inr (mem_iUnion.2 ⟨y.1, intoTime y.2 t, ?_, hpt, ?_⟩)
        · cases y.2 <;> simp [intoTime, endTime, outward] <;> constructor <;>
            linarith [ht.1, ht.2]
        · have hfr : endPieceFraming D y u = D.reading.frame y := by
            cases hy : N.attach y with
            | inr c => exact endPieceFraming_of_inr D hy u
            | inl i =>
              refine endPieceFraming_eq h.good.toIsShaped y ?_
              by_contra hu0
              rw [hp, endPiece_of_inl D C η hy] at hz
              simp only [collarPoint] at hz
              nlinarith [h.away_neg hy]
          rw [hd, smul_comm, hfr] at hf
          show SameFrame (deriv (D.edge y.1) (intoTime y.2 t))
            (D.edgeFraming y.1 (intoTime y.2 t)) _ _
          rw [h.deriv_edge_intoTime y ht.1 (by linarith [ht.2]),
            h.edgeFraming_intoTime y ⟨ht.1, by linarith [ht.2]⟩]
          exact SameFrame.trans ⟨a, 1, 0, ha, one_pos, rfl, by simp⟩ hf
    · have hI : intoTime x.2 u ∈ Icc (0 : ℝ) 1 := by
        cases x.2 <;> simp [intoTime, endTime, outward] <;> constructor <;> linarith [hu.1, hu.2]
      rcases hres with ⟨i, s, hs, hp, -⟩ | ⟨j, s, hs, hp, -⟩ | ⟨y, w, hw, hp, -⟩
      · exact absurd (hp.symm.trans he) (h.good.embedded.loop_edge i x.1 s hs _ hI)
      · rcases h.good.embedded.edge_injective j x.1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩ _
          hI (hp.symm.trans he) with ⟨-, hse⟩ | ⟨e', -, -, hse, -⟩
        · cases hb : x.2 <;> simp [hb, intoTime, endTime, outward] at hse <;>
            linarith [hs.1, hs.2, hu.2]
        · cases e' <;> simp [endTime] at hse <;> linarith [hs.1, hs.2]
      · obtain ⟨t, ht, hpt, hmin, -⟩ := hline y w hw hp
        rcases h.edge_intoTime_inj ⟨hu.1, hu.2.le⟩ ⟨ht.1, ht.2.le⟩ (he.symm.trans hpt) with
          ⟨rfl, rfl⟩ | ⟨-, rfl, c', -, hy⟩
        · exact hmin c hx
        · exact absurd (hmin c' hy) (not_le.2 (h.rayTime_spec hy).1)
  · rintro ⟨hzD, hmin⟩
    rcases hzD with hzD | hzD
    · exact Or.inl (mem_iUnion.1 hzD)
    obtain ⟨j, s, hs, hp, hf⟩ := mem_iUnion.1 hzD
    by_cases hmid : s ∈ Icc (2 * η) (1 - 2 * η)
    · exact Or.inr (Or.inl ⟨j, s, hmid, hp, hf⟩)
    obtain ⟨b, hb⟩ : ∃ b, intoTime b s < 2 * η := by
      rcases lt_or_ge s (2 * η) with h0 | h0
      · exact ⟨false, by rwa [intoTime_false]⟩
      · exact ⟨true, by rw [intoTime_true]; linarith [not_le.1 fun h1 => hmid ⟨h0, h1⟩]⟩
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Ico 0 (2 * η), intoTime b u = s := by
      refine ⟨intoTime b s, ⟨?_, hb⟩, intoTime_intoTime _ _⟩
      cases b <;> simp [intoTime, endTime, outward] <;> linarith [hs.1, hs.2]
    change z.1 = D.edge j (intoTime b u) at hp
    change SameFrame (deriv (D.edge (j, b).1) (intoTime (j, b).2 u))
      (D.edgeFraming (j, b).1 (intoTime (j, b).2 u)) _ _ at hf
    rw [h.deriv_edge_intoTime (j, b) hu.1 (by linarith [hu.2]),
      h.edgeFraming_intoTime (j, b) ⟨hu.1, by linarith [hu.2]⟩] at hf
    refine Or.inr (Or.inr ?_)
    cases hx : N.attach (j, b) with
    | inl i =>
      obtain ⟨e1, e2⟩ := h.endPiece_of_end hx hu.1
      refine ⟨(j, b), u, ⟨(startTime_nonpos h.good.toIsShaped _).trans hu.1, hu.2⟩, ?_, ?_⟩
      · rw [e1, hp]
        exact h.edge_intoTime_eq (j, b) ⟨hu.1, by linarith [hu.2]⟩
      · rw [e2, endPieceFraming_eq h.good.toIsShaped _ hu.1]
        exact hf
    | inr c =>
      rcases hlegs (j, b) c hx with hsl | hfar
      swap
      · exact absurd hp (hfar u ⟨hu.1, hu.2.le⟩).2
      obtain ⟨-, -, hmono, hlate⟩ := h.rayTime_spec hx
      have hcont : Continuous (rayTime η (C.slope c (j, b) hx) (legSpeed D C c (j, b))) := by
        unfold rayTime spiderRadius
        exact (((continuous_const.mul (continuous_const.sub (contDiff_smoothStep _ _).continuous)
          ).add (continuous_const.mul continuous_id))).div_const _
      obtain ⟨w, hw, hwu⟩ := intermediate_value_Ico (by linarith : (0 : ℝ) ≤ 2 * η)
        hcont.continuousOn
        ⟨hmin (j, b) c hx hsl u hu hp, by rw [hlate _ (by linarith)]; exact hu.2⟩
      refine ⟨(j, b), w, ⟨by simpa [startTime, hx] using hw.1, hw.2⟩, ?_, ?_⟩
      · rw [h.endPiece_of_straight hsl, hwu, hp]
        exact h.edge_intoTime_eq (j, b) ⟨hu.1, by linarith [hu.2]⟩
      · obtain ⟨a, ha, hd⟩ := h.deriv_endPiece_of_straight hsl w
        rw [hd, endPieceFraming_of_inr D hx, smul_comm]
        exact SameFrame.trans (SameFrame.symm ⟨a, 1, 0, ha, one_pos, rfl, by simp⟩) hf

/-- **The collar of a vertical end in the box is the collar of the picture.** -/
theorem endCollarSet_eq_collarSet {q : Fin N.ends → ℝ} {i : Fin N.ends} {s a : ℝ}
    (hp : D.reading.pos (N.freeEnd i) = wallEnd s a)
    (hfr : D.reading.frame (N.freeEnd i) = (1, 0, 0))
    (h1 : (D.away (N.freeEnd i)).1 = 0) (h2 : (D.away (N.freeEnd i)).2.1 = 0) :
    endCollarSet D η q i = collarSet s a (q i) (N.freeEnd i).2 := by
  have hw := h.away_neg ((N.attach_eq_inl (N.freeEnd i) i).2 rfl)
  set w := D.away (N.freeEnd i) with hwdef
  have hcol : endCollar D η q i = fun u => collarCurve s a (q i) (1 / 2 + u * w.2.2) := by
    funext u
    simp only [endCollar, collarPoint, collarCurve, hp, ← hwdef, h1, h2, wallEnd, mul_zero,
      sub_zero]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    ring
  have hfram : ∀ u, collarFraming 1 w u = (1, 0, 0) := fun u => by simp [collarFraming]
  have hsame : ∀ u, SameFrame ((-outward (N.freeEnd i).2) • deriv (endCollar D η q i) u) (1, 0, 0)
      (outward (N.freeEnd i).2 • deriv (collarCurve s a (q i)) (1 / 2 + u * w.2.2)) (1, 0, 0) := by
    intro u
    have hd : HasDerivAt (endCollar D η q i)
        (w.2.2 • deriv (collarCurve s a (q i)) (1 / 2 + u * w.2.2)) u := by
      rw [hcol]
      exact ((contDiff_collarCurve s a (q i)).differentiable (by simp) _).hasDerivAt.scomp u
        (by simpa using ((hasDerivAt_id u).mul_const w.2.2).const_add (1 / 2))
    refine ⟨(-w.2.2)⁻¹, 1, 0, inv_pos.2 (neg_pos.2 hw), one_pos, ?_, by simp⟩
    rw [hd.deriv, smul_smul, smul_smul]
    congr 1
    have := hw.ne
    field_simp
  ext z
  simp only [endCollarSet, collarSet, framedSet, mem_ofPred_eq, hfr, ← hwdef, hfram]
  constructor
  · rintro ⟨u, hu, hzp, hf⟩
    refine ⟨1 / 2 + u * w.2.2, ⟨?_, ?_⟩, by rw [hzp, hcol], (hsame u).symm.trans hf⟩
    · nlinarith [hu.2]
    · linarith [collarPoint_level_time hw, mul_le_mul_of_nonpos_right hu.1 hw.le]
  · rintro ⟨t, ht, hzp, hf⟩
    have hu : 1 / 2 + (t - 1 / 2) / w.2.2 * w.2.2 = t := by
      rw [div_mul_cancel₀ _ hw.ne]
      ring
    refine ⟨(t - 1 / 2) / w.2.2, ⟨?_, ?_⟩, ?_, SameFrame.trans (hsame _) ?_⟩
    · rw [le_div_iff_of_neg hw]
      linarith [collarPoint_level_time hw, ht.2]
    · exact div_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) hw.le
    · rw [hcol, hzp]
      simp only [hu]
    · rw [hu]
      exact hf

/-- **A collar of an end outside, led outside the block, misses the column.** -/
theorem squeeze_endCollar_notMem_column {q : Fin N.ends → ℝ} {i : Fin N.ends} {s ρ : ℝ}
    {Z : ℝ → ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel s Z) (hp : s ≤ |(D.reading.pos (N.freeEnd i)).1 - 1 / 2|)
    (hsmall : η * |(D.away (N.freeEnd i)).1| < s * (1 - ρ))
    (hq : q i ∉ Icc (1 / 2 : ℝ) (3 / 4)) {u : ℝ} (hu : u ≤ 0) :
    squeeze false (endCollar D η q i u) ∉ column s ρ Z '' Icc 0 1 := by
  rw [mem_column_image_iff hs hs' hρ hZ]
  have hw : (level false + (endCollar D η q i u).2.2) / 2 = (endCollar D η q i u).2.2 / 2 := by
    simp [level]
  simp only [squeeze, hw]
  rintro ⟨-, hx, hy⟩
  set T := (endCollar D η q i u).2.2 with hT
  rcases le_or_gt T (7 / 10) with hle | hgt
  · have hx' : (endCollar D η q i u).1 = (D.reading.pos (N.freeEnd i)).1 -
        η * collarDrift (-u / η) * (D.away (N.freeEnd i)).1 := by
      simp only [endCollar, collarPoint] at hT ⊢
      rw [smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num) (hT ▸ by linarith)]
      ring
    simp only [columnWidth, hx', smoothStep_of_le (show (36 / 100 : ℝ) < 39 / 100 by norm_num)
      (by linarith : T / 2 ≤ 36 / 100)] at hx
    have hd := abs_drift_le h.pos hu (D.away (N.freeEnd i)).1
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    rcases le_abs.1 hp with hp | hp <;> nlinarith
  · have hy' : (endCollar D η q i u).2.1 = q i := by
      simp only [endCollar, collarPoint] at hT ⊢
      rw [smoothStep_of_ge (show (6 / 10 : ℝ) < 7 / 10 by norm_num) (hT ▸ hgt.le)]
      ring
    simp only [columnMid, columnDepth, columnShare, hy',
      smoothStep_of_ge (show (3 / 10 : ℝ) < 35 / 100 by norm_num)
        (by linarith : 35 / 100 ≤ T / 2)] at hy
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    exact hq ⟨by linarith, by linarith⟩

end Fits

end Skein.SLnCounit

end
