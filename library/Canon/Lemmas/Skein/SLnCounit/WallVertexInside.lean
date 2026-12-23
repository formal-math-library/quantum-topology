/-
What a resolved drawing with a vertex next to the wall has in the box.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorSpiders
import Canon.Lemmas.Skein.SLnCounit.WallBoxPicture
import Canon.Lemmas.Skein.SLnCounit.WallVertexPart

/-!
# A resolved vertex next to the wall

Near the vertex the straightened legs are rays in the directions in which the legs of a coupon
leave its base.  A drawing with these legs in the box is therefore only cut by its resolution: up
to the level `1/2` the resolved drawing has in the box the legs below the square and the square,
coloured by the vertex.

## Main results

* `Skein.SLnCounit.isBoxPicture_vertexNearWall`: the picture in the box.
* `Skein.SLnCounit.Fits.vertex_inside`: the resolved drawing in the box.
-/

open CategoryTheory Set RibbonGraphB
open Skein.WebPicture (ModelVec strandPos)
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} {b : Bool} {r ρ : ℝ}

/-- The slope of a place on the base of a coupon is twice the slope of its straightened leg. -/
theorem spiderSlope_eq_two_mul (i : Fin n) :
    spiderSlope n i = 2 * (strandPos n i * (n / (4 * (n + 1)))) := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  rw [spiderSlope, strandPos]
  field_simp
  ring

/-- The direction of a first piece, in units of the size. -/
theorem spiderArm_smul_spiderRay (c : ℝ) : spiderArm c • spiderRay c = (0, c, -2) := by
  simp [spiderRay, spiderArm_mul_cos, spiderArm_mul_sin]

/-- **Near the vertex the straightened legs are rays.** -/
theorem vertexCurve_of_mem (r : ℝ) (i : Fin n) {x : ℝ} (hx : x ∈ Icc (3 / 4 : ℝ) (3 / 2)) :
    vertexCurve n r i x = wallVertex r +
      ((x - 1) * (r * spiderArm (spiderSlope n i) / 2)) • spiderRay (spiderSlope n i) := by
  rw [show (x - 1) * (r * spiderArm (spiderSlope n i) / 2) =
      (x - 1) * r / 2 * spiderArm (spiderSlope n i) by ring, mul_smul, spiderArm_smul_spiderRay,
    vertexCurve, legProfile, legFactor_mul_fan _ hx, wallVertex, spiderSlope_eq_two_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- Near the vertex the straightened legs have constant velocity. -/
theorem deriv_vertexCurve_of_mem (r : ℝ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (3 / 4 : ℝ) (3 / 2)) :
    deriv (vertexCurve n r i) x =
      (r * spiderArm (spiderSlope n i) / 2) • spiderRay (spiderSlope n i) := by
  refine HasDerivAt.deriv ?_
  refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem
    (Ioo_mem_nhds hx.1 hx.2) fun y hy => vertexCurve_of_mem r i (Ioo_subset_Icc_self hy))
  simpa using ((((hasDerivAt_id x).sub_const 1).mul_const
    (r * spiderArm (spiderSlope n i) / 2)).smul_const (spiderRay (spiderSlope n i))).const_add
      (wallVertex r)

/-- The straightened legs lie in the box. -/
theorem vertexCurve_mem_wallBox (hr : 0 < r) (hρ : 0 ≤ ρ) (i : Fin n) {x : ℝ}
    (hx : x ∈ Icc (1 : ℝ) (11 / 4)) : vertexCurve n r i x ∈ wallBox r ρ := by
  refine ⟨by simpa [vertexCurve] using mul_nonneg hr.le hρ, ?_,
    sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 hr.le) _⟩
  obtain ⟨h0, h1⟩ : 0 ≤ legProfile n x ∧ legProfile n x ≤ 1 := by
    rcases hx.1.eq_or_lt with rfl | h
    · simp [legProfile, WebPicture.fan]
    · exact ⟨(legProfile_mem i h).1.le, (legProfile_mem i h).2⟩
  simp only [vertexCurve, add_sub_cancel_left, abs_mul, abs_of_pos hr, abs_of_nonneg h0]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  nlinarith [WebPicture.abs_strandPos_lt_one i, abs_nonneg (strandPos n i)]

variable {φ : ModelVec → ModelVec}
  (hφ : ∀ z : ModelVec, |z.1 1| < 1 → z.2 = 0 →
    φ z = (!₂[z.1 0, legFactor (n / (4 * (n + 1))) (z.1 0) * z.1 1], 0) ∧
    ∀ w : ModelVec, fderiv ℝ φ z w =
      (!₂[w.1 0, deriv (legFactor (n / (4 * (n + 1)))) (z.1 0) * z.1 1 * w.1 0 +
        legFactor (n / (4 * (n + 1))) (z.1 0) * w.1 1], w.2))
include hφ

/-- **The straightened vertex is a picture in the box.** -/
theorem isBoxPicture_vertexNearWall (hr : 0 < r) (hρ : 0 ≤ ρ) :
    IsBoxPicture r ρ
      (wallFrame r φ '' (WebPicture.vertexNearWall n b ∩ pairsOver (standardWallBox ρ)))
      {wallVertex r} (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 where
  strictMono := fun i => i.elim0
  abs_lt := fun i => i.elim0
  vertices_subset := subset_rfl
  framing z hz := by
    rw [image_wallFrame_vertexNearWall b hr hρ hφ] at hz
    obtain ⟨i, t, -, -, hs⟩ := mem_iUnion.1 hz
    have hs' := hs
    obtain ⟨a, -, -, ha, -, ha', -⟩ := hs'
    exact hs.symm.trans ⟨a, 1, 0, ha, one_pos, ha', by simp⟩
  end_vel := fun i => i.elim0
  straight p hp := by
    obtain rfl : p = wallVertex r := by
      rcases hp with hp | ⟨i, -⟩
      · exact hp
      · exact i.elim0
    refine ⟨range fun i : Fin n => spiderRay (spiderSlope n i), finite_range _,
      fun ⟨i, hi⟩ => spiderRay_ne_zero _ hi, ?_⟩
    have h0 : (1 / 2 - 3 / 2 * r) < (wallVertex r).2.2 := by
      simp only [wallVertex]
      linarith
    filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually_const_lt h0]
      with q hq z hz hzq
    rw [image_wallFrame_vertexNearWall b hr hρ hφ] at hz
    obtain ⟨i, t, ht, hp, -⟩ := mem_iUnion.1 hz
    subst hzq
    rw [hp] at hq ⊢
    simp only [Function.comp_apply, vertexCurve] at hq
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [vertexCurve_of_mem r i ⟨by linarith [ht.1], by nlinarith⟩, add_sub_cancel_left]
    simp only [cross, spiderRay, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk_eq_zero]
    refine ⟨?_, ?_, ?_⟩ <;> ring

variable [NeZero n] {R : Type u} [CommRing R] (v : Rˣ) {N : Net n} {D : Drawing N} {C : Choice N}
  {η δ : ℝ} {rv : Fin N.vertices → ℝ}

/-- **The resolved drawing next to the wall.**  When a drawing has in the box the straightened
legs of one vertex, with the framing along the first coordinate, the vertical upward direction
and principal angles there, the resolved drawing has up to the level `1/2` in the box the legs
below the square, and of the squares that of the vertex, coloured by the vertex. -/
theorem Fits.vertex_inside (h : Fits D C η δ rv) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hη' : 4 * η ^ 2 ≤ r)
    (hframes : ∀ z, z.1 ∈ wallBox r ρ → (z ∈ D.reading.framedPoints ↔
      z ∈ wallFrame r φ '' (WebPicture.vertexNearWall n b ∩ pairsOver (standardWallBox ρ))))
    (hvert : ∀ x c, N.attach x = .inr c → D.reading.pos x ∈ wallBox r ρ →
      D.reading.pos x = wallVertex r ∧ D.reading.frame x = (1, 0, 0) ∧ C.up c = (0, 0, 1) ∧
        C.angle x = Complex.arg
          ⟨(chartCoord (C.up c) (D.reading.frame x) (D.away x)).1,
            (chartCoord (C.up c) (D.reading.frame x) (D.away x)).2.1⟩)
    (hex : ∃ c, vertexPos D c ∈ wallBox r ρ)
    (hnear : ∀ x c, N.attach x = .inr c → ∀ u ∈ Icc 0 (2 * η),
      (endPiece D C η x u ∈ wallBox r ρ ↔ D.reading.pos x ∈ wallBox r ρ) ∧
        (D.edge x.1 (intoTime x.2 u) ∈ wallBox r ρ ↔ D.reading.pos x ∈ wallBox r ρ))
    (hplaque : ∀ c, ∀ q ∈ unitSquare,
      resolvedPlaque D C η c q ∈ wallBox r ρ ↔ vertexPos D c ∈ wallBox r ρ)
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) :
    {z ∈ resolvedPoints D C η | z.1.2.2 ≤ 1 / 2 ∧ z.1 ∈ wallBox r ρ} =
      {z ∈ wallFrame r φ '' (WebPicture.vertexNearWall n b ∩ pairsOver (standardWallBox ρ)) |
        z.1.2.2 ≤ 1 / 2 - r - 2 * η ^ 2} ∧
    {p ∈ T.figure.2 | ∀ x, p.1 x ∈ wallBox r ρ} =
      {(unitSquare.domRestrict fun q : ℝ × ℝ =>
          ((1 / 2 : ℝ), 1 / 2 + η ^ 2 * (q.1 - 1 / 2), 1 / 2 - r + η ^ 2 * (q.2 - 2)),
        Arrow.mk ((listPowIso n v b n).hom ≫ vertexColour (R := R) v b))} := by
  have hη := h.pos
  have hm := h.margin
  have hm' := h.margin_le
  have hF := image_wallFrame_vertexNearWall (n := n) b hr hρ hφ
  obtain ⟨c₀, hc₀⟩ := hex
  have hpos : ∀ {x c}, N.attach x = .inr c → D.reading.pos x = vertexPos D c := fun hx =>
    (pos_eq_vertexPos h.good.placed hx).1
  have hv₀ : vertexPos D c₀ = wallVertex r :=
    (hvert _ c₀ (N.legEquiv c₀ 0).2 hc₀).1
  have huniq : ∀ c, vertexPos D c ∈ wallBox r ρ → c = c₀ := fun c hc => by
    by_contra hne
    have hball : ∀ c, vertexPos D c ∈ Metric.closedBall (vertexPos D c) (rv c) := fun c =>
      Metric.mem_closedBall_self (dist_nonneg.trans (Metric.mem_closedBall.1
        (h.plaque_mem c (0, 0) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)))
    have he : vertexPos D c = vertexPos D c₀ :=
      ((hvert _ c (N.legEquiv c 0).2 hc).1).trans hv₀.symm
    exact disjoint_left.1 (h.ball_disjoint c c₀ hne) (hball c) (he ▸ hball c₀)
  -- the legs
  have hleg : ∀ x, N.attach x = .inr c₀ → ∃ k l, 0 < l ∧ x.2 = !b ∧
      D.away x = l • spiderRay (spiderSlope n k) ∧ C.angle x = spiderAngle (spiderSlope n k) ∧
      legSpeed D C c₀ x = l ∧ legLift D C c₀ x = 0 := by
    intro x hx
    have hxB : D.reading.pos x ∈ wallBox r ρ := hpos hx ▸ hc₀
    obtain ⟨hp, hfr, hup, hang⟩ := hvert x c₀ hx hxB
    have hne : D.away x ≠ 0 := fun e => by
      have := h.adapted.speed_pos x c₀ hx
      simp [legSpeed, chartCoord, e, det3] at this
    set u := min η (r / (4 * (|(D.away x).2.2| + 1)))
    have hu0 : 0 < u := lt_min hη (by positivity)
    have huη : u ≤ η := min_le_left _ _
    have hu : u ∈ Icc 0 (2 * η) := ⟨hu0.le, by linarith⟩
    have hsmall : u * |(D.away x).2.2| < r / 2 := by
      have h1 : u * (4 * (|(D.away x).2.2| + 1)) ≤ r :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith [abs_nonneg (D.away x).2.2]
    have hI : intoTime x.2 u ∈ Icc (0 : ℝ) 1 := by
      cases x.2 <;> simp [intoTime, endTime, outward] <;> constructor <;> linarith [hu.2]
    have hmem := (hframes _ ((hnear x c₀ hx u hu).2.2 hxB)).1
      (D.reading.edge_mem_framedPoints x.1 hI (SameFrame.refl _ _))
    rw [hF] at hmem
    obtain ⟨k, t, ht, hpt, a, _, _, ha, _, hvel, -⟩ := mem_iUnion.1 hmem
    simp only [Drawing.reading] at hpt hvel
    rw [h.edge_intoTime_eq x ⟨hu.1, by linarith [hu.2]⟩, hp] at hpt
    have ht' : t < 3 / 2 := by
      have e : -(r * (t - 1)) = u * (D.away x).2.2 := by
        have := congrArg (fun p => p.2.2) hpt
        simp [wallVertex, vertexCurve] at this
        linarith
      have := (abs_le.1 (le_of_eq (abs_mul u (D.away x).2.2))).1
      rw [abs_of_pos hu0] at this
      nlinarith
    have ht34 : t ∈ Ioo (3 / 4 : ℝ) (3 / 2) := ⟨by linarith [ht.1], ht'⟩
    rw [vertexCurve_of_mem r k (Ioo_subset_Icc_self ht34), add_right_inj] at hpt
    rw [h.deriv_edge_intoTime x hu.1 (by linarith),
      deriv_vertexCurve_of_mem r k ht34, smul_smul, smul_smul] at hvel
    set A := r * spiderArm (spiderSlope n k) / 2
    have hA : 0 < A := by
      have := spiderArm_pos (spiderSlope n k)
      positivity
    have haway : D.away x = ((t - 1) * A / u) • spiderRay (spiderSlope n k) := by
      rw [div_eq_inv_mul, mul_smul, ← hpt, inv_smul_smul₀ hu0.ne']
    have hl : 0 < (t - 1) * A / u := by
      refine div_pos (mul_pos (sub_pos.2 (lt_of_le_of_ne ht.1 fun e => hne ?_)) hA) hu0
      rw [haway, ← e]
      simp
    have hsp : legSpeed D C c₀ x = (t - 1) * A / u := by
      rw [legSpeed, hup, hfr, chartCoord_vertical, haway]
      simp only [spiderRay, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hl.le]
    refine ⟨k, _, hl, ?_, haway, ?_, hsp, ?_⟩
    · have key : -outward x.2 * ((t - 1) * A / u) = a * outward b * A :=
        smul_left_injective ℝ (spiderRay_ne_zero (spiderSlope n k)) (by
          show _ • spiderRay (spiderSlope n k) = _ • spiderRay (spiderSlope n k)
          rw [← hvel, haway, smul_smul])
      have hpa : 0 < a * A := mul_pos ha hA
      revert key
      cases x.2 <;> cases b <;> simp [outward] <;> intro key <;> linarith
    · rw [hang, hup, hfr, chartCoord_vertical, haway]
      simp only [spiderRay, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      convert Complex.arg_mul_cos_add_sin_mul_I hl
        (spiderAngle_mem_Ioc (spiderSlope n k)) using 2
      refine Complex.ext ?_ ?_ <;>
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
          Complex.sin_ofReal_im]
    · rw [legLift, hup, hfr, chartCoord_vertical, haway]
      simp [spiderRay]
  choose! k l hl hside haway hang hspeed hlift using hleg
  have hslope : ∀ x (hx : N.attach x = .inr c₀), C.slope c₀ x hx = spiderSlope n (k x) :=
    fun x hx => slope_eq_of_spiderAngle h.adapted c₀ (fun y => k y.1) (fun y => hang y.1 y.2)
      ⟨x, hx⟩
  have hstraight : ∀ x (hx : N.attach x = .inr c₀), IsStraightLeg D C x c₀ hx := fun x hx =>
    ⟨hlift x hx, by rw [hang x hx, hslope x hx]⟩
  -- the levels on the legs
  have hlevel : ∀ x (hx : N.attach x = .inr c₀), ∀ u ∈ Icc 0 (2 * η),
      (D.edge x.1 (intoTime x.2 u)).2.2 =
        1 / 2 - r - 2 * (u * l x) / spiderArm (spiderSlope n (k x)) := by
    intro x hx u hu
    have harm := (spiderArm_pos (spiderSlope n (k x))).ne'
    have e := congrArg (fun p => p.2.2) (spiderArm_smul_spiderRay (spiderSlope n (k x)))
    simp only [Prod.smul_snd, smul_eq_mul] at e
    rw [h.edge_intoTime_eq x ⟨hu.1, by linarith [hu.2]⟩, hpos hx, hv₀, haway x hx]
    simp only [wallVertex, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination 2 * u * l x * e
  have hray : ∀ x (hx : N.attach x = .inr c₀),
      rayTime η (C.slope c₀ x hx) (legSpeed D C c₀ x) 0 =
        η ^ 2 * spiderArm (spiderSlope n (k x)) / l x := fun x hx => by
    rw [rayTime, hspeed x hx, hslope x hx, spiderRadius_zero hη]
  constructor
  · ext z
    simp only [mem_ofPred_eq]
    have hlegs : z.1 ∈ wallBox r ρ → ∀ x c (hx : N.attach x = .inr c),
        IsStraightLeg D C x c hx ∨ ∀ u ∈ Icc 0 (2 * η),
          z.1 ≠ endPiece D C η x u ∧ z.1 ≠ D.edge x.1 (intoTime x.2 u) := fun hzB x c hx => by
      by_cases hxB : D.reading.pos x ∈ wallBox r ρ
      · obtain rfl : c = c₀ := huniq c (hpos hx ▸ hxB)
        exact Or.inl (hstraight x hx)
      · exact Or.inr fun u hu => ⟨fun e => hxB ((hnear x c hx u hu).1.1 (e ▸ hzB)),
          fun e => hxB ((hnear x c hx u hu).2.1 (e ▸ hzB))⟩
    constructor
    · rintro ⟨hz, hz2, hzB⟩
      obtain ⟨hzD, hmin⟩ := (h.mem_resolvedPoints_iff_framedPoints hz2 (hlegs hzB)).1 hz
      have hzF := (hframes z hzB).1 hzD
      refine ⟨hzF, not_lt.1 fun hlt => ?_⟩
      rw [hF] at hzF
      obtain ⟨i, t, ht, hp, -⟩ := mem_iUnion.1 hzF
      have hlt' : 1 / 2 - r - 2 * η ^ 2 < 1 / 2 - r * t := by rwa [hp] at hlt
      have ht' : t ∈ Icc (3 / 4 : ℝ) (3 / 2) := ⟨by linarith [ht.1], by nlinarith⟩
      set x := (C.legOrder c₀ i).1 with hxdef
      have hx : N.attach x = .inr c₀ := (C.legOrder c₀ i).2
      have hk : spiderSlope n (k x) = spiderSlope n i := by
        rw [← hslope x hx]
        exact congrArg (spiderSlope n) ((C.legOrder c₀).symm_apply_apply i)
      set c := spiderSlope n i
      set u := (t - 1) * (r * spiderArm c / 2) / l x with hu
      have hu0 : 0 ≤ u :=
        div_nonneg (mul_nonneg (sub_nonneg.2 ht.1) (by have := spiderArm_pos c; positivity))
          (hl x hx).le
      have hu1 : u < rayTime η (C.slope c₀ x hx) (legSpeed D C c₀ x) 0 := by
        rw [hray x hx, hk, hu]
        refine div_lt_div_of_pos_right ?_ (hl x hx)
        nlinarith [spiderArm_pos c]
      have hu2 : u < 2 * η := hu1.trans (h.rayTime_spec hx).2.1
      refine not_le.2 hu1 (hmin x c₀ hx (hstraight x hx) u ⟨hu0, hu2⟩ ?_)
      rw [hp, vertexCurve_of_mem r i ht', h.edge_intoTime_eq x ⟨hu0, by linarith⟩, hpos hx, hv₀,
        haway x hx, hk, smul_smul, hu, div_mul_cancel₀ _ (hl x hx).ne']
    · rintro ⟨hzF, hz⟩
      have hz2 : z.1.2.2 ≤ 1 / 2 := by nlinarith [sq_nonneg η]
      have hzB : z.1 ∈ wallBox r ρ := by
        rw [hF] at hzF
        obtain ⟨i, t, ht, hp, -⟩ := mem_iUnion.1 hzF
        exact hp ▸ vertexCurve_mem_wallBox hr hρ i ht
      refine ⟨(h.mem_resolvedPoints_iff_framedPoints hz2 (hlegs hzB)).2
        ⟨(hframes z hzB).2 hzF, fun x c hx _ u hu he => ?_⟩, hz2, hzB⟩
      obtain rfl : c = c₀ :=
        huniq c (hpos hx ▸ (hnear x c hx u (Ico_subset_Icc_self hu)).2.1 (he ▸ hzB))
      rw [hray x hx, div_le_iff₀ (hl x hx)]
      rw [he, hlevel x hx u (Ico_subset_Icc_self hu)] at hz
      have h2 : 2 * η ^ 2 ≤ 2 * (u * l x) / spiderArm (spiderSlope n (k x)) := by linarith
      rw [le_div_iff₀ (spiderArm_pos _)] at h2
      linarith
  · obtain ⟨-, hfr, hup, -⟩ := hvert _ c₀ (N.legEquiv c₀ 0).2 hc₀
    have hkind : (!N.kind c₀) = b := by
      have hx := (N.legEquiv c₀ 0).2
      rw [← N.side_eq _ c₀ hx, hside _ hx, Bool.not_not]
    have hsquare : unitSquare.domRestrict (resolvedPlaque D C η c₀) =
        unitSquare.domRestrict fun q : ℝ × ℝ =>
          ((1 / 2 : ℝ), 1 / 2 + η ^ 2 * (q.1 - 1 / 2), 1 / 2 - r + η ^ 2 * (q.2 - 2)) := by
      funext q
      show chartPoint (vertexPos D c₀) (C.up c₀) (vertexFrame D c₀) _ = _
      rw [hv₀, hup, show vertexFrame D c₀ = _ from hfr]
      simp [chartPoint, cross, wallVertex, Set.domRestrict]
    have hcoupon : (unitSquare.domRestrict (resolvedPlaque D C η c₀),
        Arrow.mk ((listPowIso n v (!N.kind c₀) n).hom ≫ vertexColour (R := R) v (!N.kind c₀))) =
        (unitSquare.domRestrict fun q : ℝ × ℝ =>
          ((1 / 2 : ℝ), 1 / 2 + η ^ 2 * (q.1 - 1 / 2), 1 / 2 - r + η ^ 2 * (q.2 - 2)),
          Arrow.mk ((listPowIso n v b n).hom ≫ vertexColour (R := R) v b)) :=
      Prod.ext hsquare (congrArg (fun b =>
        Arrow.mk ((listPowIso n v b n).hom ≫ vertexColour (R := R) v b)) hkind)
    rw [couponFigure_eq v hT]
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨⟨c, rfl⟩, hall⟩
      have h00 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      obtain rfl : c = c₀ := huniq c ((hplaque c _ h00).1 (hall ⟨_, h00⟩))
      exact hcoupon
    · rintro rfl
      refine ⟨⟨c₀, hcoupon⟩, fun q => ?_⟩
      show (unitSquare.domRestrict fun q : ℝ × ℝ =>
        ((1 / 2 : ℝ), 1 / 2 + η ^ 2 * (q.1 - 1 / 2), 1 / 2 - r + η ^ 2 * (q.2 - 2))) q ∈ _
      rw [← congrFun hsquare q]
      exact (hplaque c₀ q.1 q.2).2 hc₀

end Skein.SLnCounit

end
