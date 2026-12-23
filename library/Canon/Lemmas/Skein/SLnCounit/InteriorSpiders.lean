/-
Resolved drawings near vertices whose legs are the rays of their coupons.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorTransfer

/-!
# Vertices with straight spiders

When every vertex of a web in a box has the vertical framing along the first coordinate and its
legs are straight rays in the directions in which the legs of a coupon leave its base, nothing
turns in the resolution: inside the box the resolved drawing consists of the web cut at the bases
of the coupons, and the coupons.

## Main definitions

* `Skein.SLnCounit.spiderRay`: the directions.
* `Skein.SLnCounit.cutFigure`: the web cut at the coupons.

## Main results

* `Skein.SLnCounit.slope_eq_of_spiderAngle`: the slopes are then those of the rays.
* `Skein.SLnCounit.pictureInside_straightSpiders`: the part inside.
-/

open CategoryTheory MonoidalCategory Set Filter Metric RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The direction of the first piece of a leg with the slope `c`, for the vertical upward
direction and the framing along the first coordinate. -/
def spiderRay (c : ℝ) : ℝ × ℝ × ℝ :=
  (0, Real.cos (spiderAngle c), Real.sin (spiderAngle c))

/-- The square of the coupon at the point `p` at the size `η`. -/
def rayPlaque (p : ℝ × ℝ × ℝ) (η : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + (0, η ^ 2 * (q.1 - 1 / 2), η ^ 2 * (q.2 - 2))

/-- The directions are not zero. -/
theorem spiderRay_ne_zero (c : ℝ) : spiderRay c ≠ 0 := fun h => by
  have hc : Real.cos (spiderAngle c) = 0 := congrArg (fun p => p.2.1) h
  have hs : Real.sin (spiderAngle c) = 0 := congrArg (fun p => p.2.2) h
  have := Real.sin_sq_add_cos_sq (spiderAngle c)
  rw [hc, hs] at this
  norm_num at this

/-- An angle of a first piece is a principal one. -/
theorem spiderAngle_mem_Ioc (c : ℝ) : spiderAngle c ∈ Ioc (-Real.pi) Real.pi := by
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (c / 2)
  constructor <;> simp only [spiderAngle] <;> linarith [Real.pi_pos]

/-- In the chart of the vertical upward direction and the framing along the first coordinate. -/
theorem chartCoord_vertical (w : ℝ × ℝ × ℝ) :
    chartCoord (0, 0, 1) (1, 0, 0) w = (w.2.1, w.2.2, w.1) := by
  simp [chartCoord, cross, det3]

/-- The framing along the first coordinate has the vertical upward direction. -/
theorem upOf_one_zero_zero : upOf ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (0, 0, 1) := by
  simp [upOf]

/-- Positive multiples of one velocity give the same framed points. -/
theorem sameFrame_smul_smul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w μ : ℝ × ℝ × ℝ) :
    SameFrame (a • w) μ (b • w) μ :=
  ⟨b / a, 1, 0, div_pos hb ha, one_pos, by rw [smul_smul, div_mul_cancel₀ _ ha.ne'], by simp⟩

/-- Two times measured from the ends are equal only for the same end and time. -/
theorem intoTime_inj {b b' : Bool} {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 3))
    (hu' : u' ∈ Icc (0 : ℝ) (1 / 3)) (h : intoTime b u = intoTime b' u') : b = b' ∧ u = u' := by
  cases b <;> cases b' <;> simp only [intoTime_false, intoTime_true] at h
  · exact ⟨rfl, h⟩
  · exfalso; linarith [hu.2, hu'.2]
  · exfalso; linarith [hu.2, hu'.2]
  · exact ⟨rfl, by linarith⟩

variable {n : ℕ}

/-- Positive multiples of the directions are equal only for the same slope and factor. -/
theorem eq_of_smul_spiderRay_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k l : Fin n}
    (h : a • spiderRay (spiderSlope n k) = b • spiderRay (spiderSlope n l)) : k = l ∧ a = b := by
  have h1 := congrArg (fun p => p.2.1) h
  have h2 := congrArg (fun p => p.2.2) h
  simp only [spiderRay, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  have hk : spiderAngle (spiderSlope n k) = spiderAngle (spiderSlope n l) := by
    rw [← Complex.arg_mul_cos_add_sin_mul_I ha (spiderAngle_mem_Ioc (spiderSlope n k)),
      ← Complex.arg_mul_cos_add_sin_mul_I hb (spiderAngle_mem_Ioc (spiderSlope n l))]
    refine congrArg Complex.arg (Complex.ext ?_ ?_) <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im, h1, h2]
  obtain rfl := (strictMono_spiderSlope n).injective (strictMono_spiderAngle.injective hk)
  exact ⟨rfl, smul_left_injective ℝ (spiderRay_ne_zero _) h⟩

variable {N : Net n}

/-- **When the angles of the legs are the first angles, the slopes are the same.** -/
theorem slope_eq_of_spiderAngle {D : Drawing N} {C : Choice N} (hC : C.IsAdapted D)
    (c : Fin N.vertices)
    (k : N.legs c → Fin n) (hk : ∀ x, C.angle x.1 = spiderAngle (spiderSlope n (k x)))
    (x : N.legs c) : C.slope c x.1 x.2 = spiderSlope n (k x) := by
  have hangle : StrictMono fun l => C.angle (C.legOrder c l).1 := by
    refine (C.monotone_angle_legOrder c).strictMono_of_injective fun a b e => ?_
    by_contra hne
    exact (hC.window _ _ c (C.legOrder c a).2 (C.legOrder c b).2
      fun he => hne ((C.legOrder c).injective (Subtype.ext he))).1 e
  have hmono : StrictMono fun l => k (C.legOrder c l) := fun a b hab => by
    have h := hangle hab
    simp only [hk] at h
    exact (strictMono_spiderSlope n).lt_iff_lt.1 (strictMono_spiderAngle.lt_iff_lt.1 h)
  have e := congrFun hmono.eq_id ((C.legOrder c).symm x)
  simp only [Equiv.apply_symm_apply, id_eq] at e
  show spiderSlope n _ = _
  rw [← e]

variable [NeZero n] {R : Type u} [CommRing R] (v : Rˣ) {κ : Type*}

/-- The figure of the framed points `S` cut at the coupons at the points `pt`, and the
coupons, sinks for `kind c = true`. -/
def cutFigure (pt : κ → ℝ × ℝ × ℝ) (kind : κ → Bool)
    (S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (η : ℝ) : Figure (VectorCat R n v) :=
  ((fun z => (z.1, z.2.1, z.2.2, colour v)) '' {z ∈ S | ∀ c k, ∀ s : ℝ,
      0 ≤ s → s < η ^ 2 * spiderArm (spiderSlope n k) →
        z.1 ≠ pt c + s • spiderRay (spiderSlope n k)},
    range fun c => (unitSquare.domRestrict (rayPlaque (pt c) η),
      Arrow.mk ((listPowIso n v (!kind c) n).hom ≫ vertexColour v (!kind c))))

/-- **Straight spiders are only cut.** -/
theorem pictureInside_straightSpiders {B : Set (ℝ × ℝ × ℝ)} (hB : IsClosed B)
    (hlevel : ∀ p ∈ B, p.2.2 < 1 / 2) {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {pt : κ → ℝ × ℝ × ℝ} {kind : κ → Bool}
    (hpt : specialPoints W ∩ B = range pt) (hint : ∀ c, pt c ∈ interior B)
    (hG : ∀ c, G (pt c) = (1, 0, 0)) {ε : ℝ} (hε : 0 < ε)
    (hray : ∀ z ∈ cubeFrames W, ∀ c, dist z.1 (pt c) < ε → ∃ k, ∃ s a : ℝ,
      0 ≤ s ∧ z.1 = pt c + s • spiderRay (spiderSlope n k) ∧ 0 < a ∧
        z.2.1 = (-outward (kind c) * a) • spiderRay (spiderSlope n k)) :
    PictureInside v B W G fun η =>
      cutFigure v pt kind (cubeFrames W ∩ {z | z.1 ∈ B}) η := by
  classical
  intro N D C hgood hadapt hframes hspec hends
  -- the ends inside
  have hin : ∀ x, D.reading.pos x ∈ B →
      ∃ c w, N.attach x = .inr w ∧ D.reading.pos x = pt c := by
    intro x hx
    obtain ⟨c, hc⟩ : D.reading.pos x ∈ range pt := hpt ▸ ⟨hspec ▸ mem_range_self x, hx⟩
    cases hxi : N.attach x with
    | inl i =>
      exact absurd ((N.attach_eq_inl x i).1 hxi ▸ hgood.placed.end_level i) (hlevel _ hx).ne
    | inr w => exact ⟨c, w, rfl, hc.symm⟩
  have hpos' : ∀ x, D.reading.pos x ∈ B → D.reading.pos x ∈ interior B := fun x hx => by
    obtain ⟨c, -, -, e⟩ := hin x hx
    exact e ▸ hint c
  obtain ⟨δ, r, hv⟩ := drawingVal_eq (R := ℤ) 1 hgood hadapt
  set U : ℝ × ℝ × ℝ → Set (ℝ × ℝ × ℝ) := fun p =>
    if p ∈ B then interior B ∩ ball p ε else Bᶜ with hUdef
  have hU : ∀ x, U (D.reading.pos x) ∈ 𝓝 (D.reading.pos x) := fun x => by
    simp only [hUdef]
    split_ifs with hx
    · exact inter_mem (isOpen_interior.mem_nhds (hpos' x hx)) (ball_mem_nhds _ hε)
    · exact hB.isOpen_compl.mem_nhds hx
  filter_upwards [hv, eventually_pieces_mem (C := C) hU
    (fun c => hU (N.legEquiv c 0).1)] with η hη hnear T hT
  have hfit := hη.1
  obtain ⟨hpiece, hsquare⟩ := hnear δ r hfit
  have hη0 := hfit.pos
  have hη1 : 2 * η ≤ 1 / 3 := hfit.margin.trans hfit.margin_le
  have hline : ∀ (x : Fin N.edges × Bool), ∀ u ∈ Icc 0 (2 * η),
      D.edge x.1 (intoTime x.2 u) = D.reading.pos x + u • D.away x ∧
        D.edgeFraming x.1 (intoTime x.2 u) = D.reading.frame x := by
    intro x u hu
    have habs : |intoTime x.2 u - endTime x.2| ≤ δ := by
      have := hfit.margin
      cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg hu.1] <;> linarith [hu.2]
    refine ⟨?_, (hfit.straight x _ habs).2⟩
    rw [(hfit.straight x _ habs).1, Drawing.away, smul_smul]
    congr 2
    simp only [intoTime]
    ring
  have hvel : ∀ (x : Fin N.edges × Bool), ∀ u ∈ Ico 0 (2 * η),
      deriv (D.edge x.1) (intoTime x.2 u) = D.reading.vel x := by
    intro x u hu
    have hnhds : ∀ᶠ s in 𝓝 (intoTime x.2 u), |s - endTime x.2| ≤ δ := by
      refine eventually_of_mem ((isOpen_lt (continuous_id.sub continuous_const).abs
        continuous_const).mem_nhds (show |intoTime x.2 u - endTime x.2| < δ from ?_))
        fun s hs => le_of_lt (α := ℝ) hs
      have := hfit.margin
      cases x.2 <;> simp [intoTime, endTime, outward, abs_of_nonneg hu.1] <;> linarith [hu.2]
    refine ((((hasDerivAt_id (intoTime x.2 u)).sub_const (endTime x.2)).smul_const
      (D.reading.vel x)).const_add (D.reading.pos x)).congr_of_eventuallyEq
      (hnhds.mono fun s hs => (hfit.straight x s hs).1) |>.deriv.trans (one_smul ℝ _)
  -- the legs at the vertices inside
  have hleg : ∀ x c w, D.reading.pos x = pt c → N.attach x = .inr w →
      ∃ k ρ, 0 < ρ ∧ D.away x = ρ • spiderRay (spiderSlope n k) ∧ N.kind w = kind c ∧
        D.reading.frame x = (1, 0, 0) ∧ C.up w = (0, 0, 1) ∧ legSpeed D C w x = ρ ∧
        legLift D C w x = 0 ∧ C.angle x = spiderAngle (spiderSlope n k) := by
    intro x c w hc hw
    have hxB : D.reading.pos x ∈ B := hc ▸ interior_subset (hint c)
    obtain ⟨hfr, hc'⟩ := hends x hxB
    obtain ⟨hup, hang⟩ := hc' w hw
    rw [hc, hG] at hfr hup
    rw [upOf_one_zero_zero] at hup
    have hu : η ∈ Icc (0 : ℝ) (2 * η) := ⟨hη0.le, by linarith⟩
    have hmem := (hpiece x η hu).2
    simp only [hUdef, if_pos hxB] at hmem
    have hs01 : intoTime x.2 η ∈ Icc (0 : ℝ) 1 := by
      cases x.2 <;> simp [intoTime, endTime, outward] <;> constructor <;> linarith
    have hz := D.reading.edge_mem_framedPoints x.1 hs01 (SameFrame.refl _ _)
    have hd := mem_ball.1 hmem.2
    rw [hc] at hd
    obtain ⟨k, s, a, hs, he, ha, hvz⟩ :=
      hray _ ((hframes _ (interior_subset hmem.1)).1 hz) c hd
    simp only [Drawing.reading] at he hvz
    rw [hvel x η ⟨hη0.le, by linarith⟩] at hvz
    rw [(hline x η hu).1, hc, add_right_inj] at he
    have haway : D.away x = (s / η) • spiderRay (spiderSlope n k) := by
      rw [div_eq_inv_mul, mul_smul, ← he, inv_smul_smul₀ hη0.ne']
    have hvel' : D.away x = (outward x.2 * outward (kind c) * a) • spiderRay (spiderSlope n k) := by
      rw [Drawing.away, hvz, smul_smul]
      congr 1
      ring
    have hcoef : s / η = outward x.2 * outward (kind c) * a :=
      smul_left_injective ℝ (spiderRay_ne_zero _) (haway.symm.trans hvel')
    have hρ : 0 < s / η := by
      refine lt_of_le_of_ne (div_nonneg hs hη0.le) fun e => ?_
      rw [hcoef] at e
      rcases outward_mul_cases x.2 (kind c) with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rw [e1] at e <;> linarith
    have hkind : N.kind w = kind c := by
      rw [← N.side_eq x w hw]
      rw [hcoef] at hρ
      revert hρ
      cases x.2 <;> cases kind c <;> simp [outward] <;> linarith
    have hsp : legSpeed D C w x = s / η := by
      rw [legSpeed, hup, hfr, chartCoord_vertical, haway]
      simp only [spiderRay, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hρ.le]
    refine ⟨k, s / η, hρ, haway, hkind, hfr, hup, hsp, ?_, ?_⟩
    · rw [legLift, hup, hfr, chartCoord_vertical, haway]
      simp [spiderRay]
    · rw [hang, hup, hfr, chartCoord_vertical, haway]
      simp only [spiderRay, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      convert Complex.arg_mul_cos_add_sin_mul_I hρ
        (spiderAngle_mem_Ioc (spiderSlope n k)) using 2
      refine Complex.ext ?_ ?_ <;>
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
          Complex.sin_ofReal_im]
  -- the piece at such an end
  have hend : ∀ x, D.reading.pos x ∈ B → ∃ c w k ρ, D.reading.pos x = pt c ∧
      N.attach x = .inr w ∧ N.kind w = kind c ∧ D.reading.frame x = (1, 0, 0) ∧ 0 < ρ ∧
      D.away x = ρ • spiderRay (spiderSlope n k) ∧ SpiderScale η ρ ∧
      endPiece D C η x = fun u =>
        pt c + spiderRadius η (spiderSlope n k) ρ u • spiderRay (spiderSlope n k) := by
    intro x hx
    obtain ⟨c, w, hw, hc⟩ := hin x hx
    obtain ⟨k, ρ, hρ, haway, hkind, hfr, hup, hsp, hlift, hang⟩ := hleg x c w hc hw
    refine ⟨c, w, k, ρ, hc, hw, hkind, hfr, hρ, haway, hsp ▸ hfit.scale.2 x w hw, ?_⟩
    have hall : ∀ y : N.legs w, ∃ k', C.angle y.1 = spiderAngle (spiderSlope n k') := fun y => by
      obtain ⟨k', _, -, -, -, -, -, -, -, h'⟩ := hleg y.1 c w
        ((hgood.placed.joined y.1 x w y.2 hw).1.trans hc) y.2
      exact ⟨k', h'⟩
    choose k' hk' using hall
    have hslope : C.slope w x hw = spiderSlope n k := by
      rw [slope_eq_of_spiderAngle hadapt w k' hk' ⟨x, hw⟩]
      exact strictMono_spiderAngle.injective ((hk' ⟨x, hw⟩).symm.trans hang)
    funext u
    rw [endPiece_of_inr D C η hw, hup, hfr, hslope, hsp, hlift, hang, hc]
    simp [chartPoint, cross, spiderPoint, spiderTurn, spiderRay, Prod.ext_iff]
  have hlegs : ∀ c w, (∃ x, D.reading.pos x = pt c ∧ N.attach x = .inr w) → ∀ k, ∃ x ρ,
      D.reading.pos x = pt c ∧ N.attach x = .inr w ∧ 0 < ρ ∧
      D.away x = ρ • spiderRay (spiderSlope n k) ∧ SpiderScale η ρ := by
    rintro c w ⟨x₀, hc₀, hw₀⟩ k
    have hpos : ∀ y : N.legs w, D.reading.pos y.1 = pt c := fun y =>
      (hgood.placed.joined y.1 x₀ w y.2 hw₀).1.trans hc₀
    choose k' ρ hρ haway hkind hfr hup hsp hlift hang using
      fun y : N.legs w => hleg y.1 c w (hpos y) y.2
    have := slope_eq_of_spiderAngle hadapt w k' hang (C.legOrder w k)
    change spiderSlope n ((C.legOrder w).symm (C.legOrder w k)) = _ at this
    rw [Equiv.symm_apply_apply] at this
    refine ⟨(C.legOrder w k).1, ρ _, hpos _, (C.legOrder w k).2, hρ _, ?_,
      hsp _ ▸ hfit.scale.2 _ w (C.legOrder w k).2⟩
    rw [this]
    exact haway _
  -- times on the pieces
  have harm : ∀ {ρ : ℝ} (k : Fin n), SpiderScale η ρ →
      η ^ 2 * spiderArm (spiderSlope n k) < ρ * (2 * η) := fun {ρ} k h => by
    nlinarith [spiderArm_lt_three (spiderSlope_mem n k), h.reach, sq_nonneg η]
  have hunit : ∀ (b : Bool) {u : ℝ}, u ∈ Icc 0 (2 * η) → intoTime b u ∈ Icc (0 : ℝ) 1 := by
    intro b u hu
    cases b <;> simp [intoTime, endTime, outward] <;> constructor <;> linarith [hu.1, hu.2]
  -- where the cut points are
  have hcut : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ∀ c k, ∀ s : ℝ, 0 ≤ s →
      s < η ^ 2 * spiderArm (spiderSlope n k) →
      z.1 = pt c + s • spiderRay (spiderSlope n k) →
      ∃ x ρ u, SpiderScale η ρ ∧ D.away x = ρ • spiderRay (spiderSlope n k) ∧
        D.reading.pos x = pt c ∧ u ∈ Ico 0 (2 * η) ∧ ρ * u = s ∧
        z.1 = D.edge x.1 (intoTime x.2 u) := by
    intro z c k s hs hlt he
    obtain ⟨x₀, hx₀⟩ : pt c ∈ range D.reading.pos := by
      rw [hspec]
      exact (hpt.symm.subset (mem_range_self c)).1
    obtain ⟨-, w, hw, -⟩ := hin x₀ (hx₀ ▸ interior_subset (hint c))
    obtain ⟨x, ρ, hc, -, hρ, haway, hsc⟩ := hlegs c w ⟨x₀, hx₀, hw⟩ k
    have hu : s / ρ ∈ Ico 0 (2 * η) := ⟨div_nonneg hs hρ.le,
      (div_lt_iff₀ hρ).2 (by linarith [harm k hsc])⟩
    refine ⟨x, ρ, s / ρ, hsc, haway, hc, hu, mul_div_cancel₀ _ hρ.ne', ?_⟩
    rw [(hline x _ (Ico_subset_Icc_self hu)).1, haway, hc, smul_smul, he,
      div_mul_cancel₀ _ hρ.ne']
  have key : ∀ z, z ∈ resolvedPoints D C η ∧ z.1 ∈ B ↔
      (z ∈ cubeFrames W ∧ z.1 ∈ B) ∧ ∀ c k, ∀ s : ℝ, 0 ≤ s →
        s < η ^ 2 * spiderArm (spiderSlope n k) →
          z.1 ≠ pt c + s • spiderRay (spiderSlope n k) := by
    intro z
    constructor
    · rintro ⟨hz, hzB⟩
      rcases (hfit.mem_resolvedPoints_iff z).1 hz with ⟨i, s, hs, hp, hsf⟩ |
        ⟨j, s, hs, hp, hsf⟩ | ⟨x, u, hu, hp, hsf⟩
      · refine ⟨⟨(hframes z hzB).1 (Or.inl (mem_iUnion.2 ⟨i, s, hs, hp, hsf⟩)), hzB⟩, ?_⟩
        intro c k t ht htl he
        obtain ⟨y, -, u, -, -, -, hu, -, hzy⟩ := hcut z c k t ht htl he
        exact hgood.embedded.loop_edge i y.1 s hs _ (hunit _ (Ico_subset_Icc_self hu))
          (hp.symm.trans hzy)
      · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine ⟨⟨(hframes z hzB).1 (Or.inr (mem_iUnion.2 ⟨j, s, hs01, hp, hsf⟩)), hzB⟩, ?_⟩
        intro c k t ht htl he
        obtain ⟨y, -, u, -, -, -, hu, -, hzy⟩ := hcut z c k t ht htl he
        rcases hgood.embedded.edge_injective j y.1 s hs01 _ (hunit _ (Ico_subset_Icc_self hu))
          (hp.symm.trans hzy) with ⟨-, hse⟩ | ⟨e', -, -, he', -⟩
        · cases hb : y.2 <;> simp [hb, intoTime, endTime, outward] at hse <;>
            linarith [hs.1, hs.2, hu.2]
        · cases e' <;> simp [endTime] at he' <;> linarith [hs.1, hs.2]
      · by_cases hxB : D.reading.pos x ∈ B
        swap
        · exfalso
          rcases le_or_gt 0 u with hu0 | hu0
          · have hm := (hpiece x u ⟨hu0, hu.2.le⟩).1
            simp only [hUdef, if_neg hxB] at hm
            exact hm (hp ▸ hzB)
          · cases hxi : N.attach x with
            | inr c =>
              have h0 : startTime D x = 0 := by simp [startTime, hxi]
              linarith [hu.1]
            | inl i =>
              have hlev := hlevel _ hzB
              rw [hp, endPiece_of_inl D C η hxi] at hlev
              simp only [collarPoint] at hlev
              nlinarith [hfit.away_neg hxi]
        obtain ⟨c, w, k, ρ, hc, hw, -, hfr, hρ, haway, hsc, hpc⟩ := hend x hxB
        have hu0 : 0 ≤ u := by
          have h0 : startTime D x = 0 := by simp [startTime, hw]
          linarith [hu.1]
        have hmono := strictMono_spiderRadius (ρ := ρ) hsc (spiderSlope_mem n k)
        set R₀ := spiderRadius η (spiderSlope n k) ρ u with hR₀
        have hR0 : η ^ 2 * spiderArm (spiderSlope n k) ≤ R₀ := by
          rw [← spiderRadius_zero (ρ := ρ) hη0]
          exact hmono.monotone hu0
        have hR1 : R₀ < ρ * (2 * η) := by
          refine (hmono hu.2).trans_eq ?_
          simp [spiderRadius, smoothStep_of_ge hη0 (show η ≤ 2 * η by linarith)]
        have hu' : R₀ / ρ ∈ Ico 0 (2 * η) :=
          ⟨div_nonneg ((spiderRadius_pos hsc (spiderSlope_mem n k) hu0).le) hρ.le,
            (div_lt_iff₀ hρ).2 (by linarith)⟩
        have hze : z.1 = D.edge x.1 (intoTime x.2 (R₀ / ρ)) := by
          rw [hp, hpc, (hline x _ (Ico_subset_Icc_self hu')).1, haway, hc, smul_smul,
            div_mul_cancel₀ _ hρ.ne']
        have hzs : z ∈ D.reading.framedPoints := by
          refine Or.inr (mem_iUnion.2 ⟨x.1, _, hunit _ (Ico_subset_Icc_self hu'), hze, ?_⟩)
          simp only [Drawing.reading]
          rw [hvel x _ hu', (hline x _ (Ico_subset_Icc_self hu')).2]
          rw [endPieceFraming_of_inr D hw, hpc,
            (((hasDerivAt_spiderRadius η _ ρ u).smul_const _).const_add _).deriv] at hsf
          refine SameFrame.trans ?_ hsf
          have hvx : D.reading.vel x = ρ • (-outward x.2) • spiderRay (spiderSlope n k) := by
            rw [smul_comm, ← haway, Drawing.away, smul_smul, neg_mul_neg, outward_mul_self,
              one_smul]
          rw [hvx, smul_comm (-outward x.2)]
          exact sameFrame_smul_smul hρ (deriv_spiderRadius_pos hsc (spiderSlope_mem n k) u) _ _
        refine ⟨⟨(hframes z hzB).1 hzs, hzB⟩, fun c' k' t ht htl he => ?_⟩
        obtain ⟨y, ρ', u'', hsc', haway', hcy, hu'', hR, hzy⟩ := hcut z c' k' t ht htl he
        rcases hgood.embedded.edge_injective x.1 y.1 _ (hunit _ (Ico_subset_Icc_self hu'))
            _ (hunit _ (Ico_subset_Icc_self hu'')) (hze.symm.trans hzy) with
          ⟨hje, hse⟩ | ⟨e, -, -, he', -⟩
        · obtain ⟨hbe, hue⟩ := intoTime_inj (u := R₀ / ρ) ⟨hu'.1, by linarith [hu'.2]⟩
            ⟨hu''.1, by linarith [hu''.2]⟩ hse
          obtain rfl : x = y := Prod.ext hje hbe
          have e : ρ • spiderRay (spiderSlope n k) = ρ' • spiderRay (spiderSlope n k') :=
            haway.symm.trans haway'
          rw [hc] at hcy
          obtain ⟨hk, hρρ⟩ := eq_of_smul_spiderRay_eq hρ hsc'.speed_pos e
          subst hk
          rw [← hρρ, mul_comm, ← hue, div_mul_cancel₀ _ hρ.ne'] at hR
          linarith
        · have hpos : 0 < R₀ / ρ :=
            div_pos (spiderRadius_pos hsc (spiderSlope_mem n k) hu0) hρ
          have hR00 := spiderRadius_pos hsc (spiderSlope_mem n k) hu0
          rw [← hR₀] at hR00
          rcases Bool.eq_false_or_eq_true x.2 with hb | hb <;> cases e <;>
            simp only [hb, intoTime_false, intoTime_true, endTime] at he' <;>
            linarith [hu'.2]
    · rintro ⟨⟨hz, hzB⟩, hnc⟩
      refine ⟨(hfit.mem_resolvedPoints_iff z).2 ?_, hzB⟩
      rcases (hframes z hzB).2 hz with hz' | hz'
      · exact Or.inl (mem_iUnion.1 hz')
      obtain ⟨j, s, hs, hp, hsf⟩ := mem_iUnion.1 hz'
      by_cases hmid : s ∈ Icc (2 * η) (1 - 2 * η)
      · exact Or.inr (Or.inl ⟨j, s, hmid, hp, hsf⟩)
      obtain ⟨b, hb⟩ : ∃ b, intoTime b s < 2 * η := by
        rcases lt_or_ge s (2 * η) with h0 | h0
        · exact ⟨false, by rwa [intoTime_false]⟩
        · exact ⟨true, by rw [intoTime_true]; linarith [not_le.1 fun h1 => hmid ⟨h0, h1⟩]⟩
      have hu : 0 ≤ intoTime b s := by
        cases b <;> simp [intoTime, endTime, outward] <;> linarith [hs.1, hs.2]
      have hp' : z.1 = D.edge j s := hp
      by_cases hxB : D.reading.pos (j, b) ∈ B
      swap
      · exfalso
        have hq := (hpiece (j, b) _ ⟨hu, hb.le⟩).2
        rw [intoTime_intoTime] at hq
        simp only [hUdef, if_neg hxB] at hq
        exact hq (hp' ▸ hzB)
      obtain ⟨c, w, k, ρ, hc, hw, -, hfr, hρ, haway, hsc, hpc⟩ := hend (j, b) hxB
      have hz1 : z.1 = pt c + (intoTime b s * ρ) • spiderRay (spiderSlope n k) := by
        have h := (hline (j, b) _ ⟨hu, hb.le⟩).1
        rw [intoTime_intoTime, haway, hc, smul_smul] at h
        exact hp'.trans h
      have hbase : η ^ 2 * spiderArm (spiderSlope n k) ≤ intoTime b s * ρ :=
        not_lt.1 fun hlt => hnc c k _ (mul_nonneg hu hρ.le) hlt hz1
      have hmono := strictMono_spiderRadius (ρ := ρ) hsc (spiderSlope_mem n k)
      have hrad : Continuous (spiderRadius η (spiderSlope n k) ρ) :=
        continuous_iff_continuousAt.2 fun t => (hasDerivAt_spiderRadius _ _ _ t).continuousAt
      have h2η : spiderRadius η (spiderSlope n k) ρ (2 * η) = ρ * (2 * η) := by
        simp [spiderRadius, smoothStep_of_ge hη0 (show η ≤ 2 * η by linarith)]
      obtain ⟨t, ht, hte⟩ := intermediate_value_Ico (by linarith : (0 : ℝ) ≤ 2 * η)
        hrad.continuousOn (show intoTime b s * ρ ∈ Ico (spiderRadius η (spiderSlope n k) ρ 0)
          (spiderRadius η (spiderSlope n k) ρ (2 * η)) from
          ⟨by rwa [spiderRadius_zero hη0], by rw [h2η]; nlinarith⟩)
      refine Or.inr (Or.inr ⟨(j, b), t, ⟨?_, ht.2⟩, ?_, ?_⟩)
      · have h0 : startTime D (j, b) = 0 := by simp [startTime, hw]
        exact h0.le.trans ht.1
      · rw [hz1, hpc]
        simp only [hte]
      · rw [endPieceFraming_of_inr D hw, hpc,
          (((hasDerivAt_spiderRadius η _ ρ t).smul_const _).const_add _).deriv]
        simp only [Drawing.reading] at hsf
        have hv' := hvel (j, b) (intoTime b s) ⟨hu, hb⟩
        have hf' := (hline (j, b) (intoTime b s) ⟨hu, hb.le⟩).2
        simp only [intoTime_intoTime] at hv' hf'
        rw [hv', hf'] at hsf
        refine SameFrame.trans ?_ hsf
        have hvx : D.reading.vel (j, b) = ρ • (-outward b) • spiderRay (spiderSlope n k) := by
          rw [smul_comm, ← haway, Drawing.away, smul_smul, neg_mul_neg, outward_mul_self,
            one_smul]
        rw [hvx, smul_comm (-outward b)]
        exact sameFrame_smul_smul (deriv_spiderRadius_pos hsc (spiderSlope_mem n k) t) hρ _ _
  -- the squares
  have hplaque : ∀ w : Fin N.vertices, vertexPos D w ∈ B → ∀ c, vertexPos D w = pt c →
      unitSquare.domRestrict (resolvedPlaque D C η w) =
          unitSquare.domRestrict (rayPlaque (pt c) η) ∧ N.kind w = kind c := by
    intro w hwB c hc
    obtain ⟨-, -, -, -, hkind, hfr, hup, -⟩ := hleg (N.legEquiv w 0).1 c w hc (N.legEquiv w 0).2
    refine ⟨funext fun q => ?_, hkind⟩
    show chartPoint (vertexPos D w) (C.up w) (vertexFrame D w) _ = rayPlaque (pt c) η q.1
    rw [hc, hup, show vertexFrame D w = _ from hfr]
    simp [chartPoint, cross, rayPlaque, Prod.ext_iff]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨hz, hzB⟩
    rw [strandFigure_eq_resolvedPoints v hT] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, (key w).1 ⟨hw, hzB⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw', hwB⟩ := (key w).2 hw
    exact ⟨strandFigure_eq_resolvedPoints v hT ▸ mem_image_of_mem _ hw', hwB⟩
  · rintro ⟨hq, hdis⟩
    rw [couponFigure_eq v hT] at hq
    obtain ⟨w, rfl⟩ := hq
    have hwB : vertexPos D w ∈ B := by
      by_contra hwB
      refine hdis (disjoint_left.2 ?_)
      rintro _ ⟨p, rfl⟩ hp
      have := hsquare w p p.2
      simp only [hUdef, vertexPos] at this hwB
      rw [if_neg hwB] at this
      exact this hp
    obtain ⟨c, -, -, hc⟩ := hin _ hwB
    obtain ⟨e1, e2⟩ := hplaque w hwB c hc
    exact ⟨c, (Prod.ext e1 (congrArg
      (fun b => Arrow.mk ((listPowIso n v (!b) n).hom ≫ vertexColour v (!b))) e2)).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ : pt c ∈ range D.reading.pos := by
      rw [hspec]
      exact (hpt.symm.subset (mem_range_self c)).1
    obtain ⟨-, w, hw, -⟩ := hin x (hx ▸ interior_subset (hint c))
    have hc : vertexPos D w = pt c := (pos_eq_vertexPos hgood.placed hw).1.symm.trans hx
    have hwB : vertexPos D w ∈ B := hc ▸ interior_subset (hint c)
    obtain ⟨e1, e2⟩ := hplaque w hwB c hc
    refine ⟨(couponFigure_eq v hT).symm ▸ ⟨w, ?_⟩, ?_⟩
    · exact Prod.ext e1 (congrArg
        (fun b => Arrow.mk ((listPowIso n v (!b) n).hom ≫ vertexColour v (!b))) e2)
    · have h00 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      have := hsquare w _ h00
      simp only [hUdef, vertexPos] at this hwB
      rw [if_pos hwB] at this
      exact not_disjoint_iff.2 ⟨_, ⟨⟨_, h00⟩, (congrFun e1 ⟨_, h00⟩).symm⟩,
        interior_subset this.1⟩

end Skein.SLnCounit

end
