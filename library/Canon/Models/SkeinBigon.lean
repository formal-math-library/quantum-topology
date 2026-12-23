import Canon.Skein.Surfaces
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Canon.Models.SkeinBigon

open Canon.Skein Set Topology unitInterval
open scoped Real

/-- The radial retraction is the identity on the closed unit disc. -/
theorem coe_toDisc_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1) : (toDisc z : ℂ) = z := by
  simp [toDisc, max_eq_left h]

/-- The radial retraction onto the disc is continuous. -/
theorem continuous_toDisc : Continuous toDisc :=
  Continuous.subtype_mk (continuous_id.div (Complex.continuous_ofReal.comp
    (continuous_const.max continuous_norm)) fun z =>
      Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖)).ne') _

/-- The radial retraction fixes the points of the disc. -/
theorem toDisc_coe (x : Disc) : toDisc x = x :=
  Subtype.ext (coe_toDisc_of_norm_le (mem_closedBall_zero_iff.1 x.2))

/-- An interior point of the polygon is identified with nothing else. -/
theorem eq_of_mk_eq_mk {a b : Disc} (ha : ‖(a : ℂ)‖ < 1)
    (h : (Quotient.mk _ a : ClosedSurface 0) = Quotient.mk _ b) : a = b := by
  have h' : polygonCode 0 a = polygonCode 0 b := Quotient.exact h
  unfold polygonCode at h'
  rw [if_pos ha] at h'
  split_ifs at h' with hb
  exact Subtype.ext (Sum.inl.inj h')

/-- The sphere's chart near its centre: the identity on `‖z‖ ≤ 3/4`, fading to `0`. -/
noncomputable def flatFun (x : Disc) : ℂ := (x : ℂ) * ((min 1 (4 - 4 * ‖(x : ℂ)‖) : ℝ) : ℂ)

/-- The chart takes the same value at identified points of the polygon. -/
theorem flatFun_eq (a b : Disc) (h : (Quotient.mk _ a : ClosedSurface 0) = Quotient.mk _ b) :
    flatFun a = flatFun b := by
  by_cases ha : ‖(a : ℂ)‖ < 1
  · rw [eq_of_mk_eq_mk ha h]
  by_cases hb : ‖(b : ℂ)‖ < 1
  · rw [eq_of_mk_eq_mk hb h.symm]
  have ha1 : ‖(a : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 a.2) (not_lt.1 ha)
  have hb1 : ‖(b : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 b.2) (not_lt.1 hb)
  have h0 : min (1 : ℝ) (4 - 4 * 1) = 0 := by rw [min_eq_right (by norm_num)]; norm_num
  simp only [flatFun, ha1, hb1, h0, Complex.ofReal_zero, mul_zero]

/-- The chart on the sphere. -/
noncomputable def flat : C(ClosedSurface 0, ℂ) :=
  ⟨Quotient.lift flatFun fun a b h => flatFun_eq a b (Quotient.sound h),
    Continuous.quotient_lift (continuous_subtype_val.mul (Complex.continuous_ofReal.comp
      (continuous_const.min (continuous_const.sub (continuous_const.mul
        (continuous_norm.comp continuous_subtype_val)))))) _⟩

/-- The chart is the identity near the centre. -/
theorem flat_mk {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) : flat (Quotient.mk _ (toDisc z)) = z := by
  change flatFun (toDisc z) = z
  rw [flatFun, coe_toDisc_of_norm_le (by linarith), min_eq_left (by linarith)]; simp

/-- The round hole `z ↦ [z / 2]`. -/
noncomputable def hole (z : Disc) : ClosedSurface 0 :=
  Quotient.mk _ (toDisc (((1 / 2 : ℝ) : ℂ) * z))

/-- The hole has radius at most `1/2`. -/
theorem norm_half_mul (z : Disc) : ‖((1 / 2 : ℝ) : ℂ) * z‖ ≤ 1 / 2 := by
  rw [norm_mul, Complex.norm_real]
  have := mem_closedBall_zero_iff.1 z.2
  norm_num; linarith

/-- The hole is an embedded disc (the chart inverts it). -/
theorem isEmbedding_hole : IsEmbedding hole := by
  refine Function.LeftInverse.isEmbedding (f := fun x => toDisc (2 * flat x)) (g := hole)
    (fun z => ?_) (continuous_toDisc.comp (continuous_const.mul flat.continuous))
    (continuous_quotient_mk'.comp (continuous_toDisc.comp
      (continuous_const.mul continuous_subtype_val)))
  change toDisc (2 * flat (hole z)) = z
  rw [hole, flat_mk ((norm_half_mul z).trans (by norm_num)), ← mul_assoc]
  norm_num [toDisc_coe]

/-- A point of the hole read in the chart. -/
theorem hole_eq_mk {z : Disc} {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) (h : hole z = Quotient.mk _ (toDisc w)) :
    ((1 / 2 : ℝ) : ℂ) * z = w := by
  have := congrArg flat h
  rwa [hole, flat_mk ((norm_half_mul z).trans (by norm_num)), flat_mk hw] at this

/-- The disc `D²`: the sphere minus the open round disc of radius `1/2` about the centre. -/
noncomputable def discSurf : BorderedSurface where
  genus := 0
  holes := 1
  hole _ := hole
  isEmbedding_hole _ := isEmbedding_hole
  pairwise_disjoint_hole i j h := absurd (Subsingleton.elim i j) h

/-- The height `0` of the track `[−1, 1]`. -/
noncomputable def tZero : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩

/-- The scale `λ(u) = 1 + u/4`. -/
noncomputable def lam (u : Icc (-1 : ℝ) 1) : ℝ := 1 + (u : ℝ) / 4

/-- The centred parameter `t - 1/2`. -/
noncomputable def sc (t : I) : ℝ := (t : ℝ) - 1 / 2

/-- The radius. -/
noncomputable def rad (t : I) (u : Icc (-1 : ℝ) 1) : ℝ := 1 / 2 + lam u * (1 / 4 - sc t ^ 2) / 4

/-- The angle. -/
noncomputable def ang (t : I) (u : Icc (-1 : ℝ) 1) : ℝ := π / 2 + π * (lam u * sc t)

/-- The ribbon's thickening, as a point of `ℂ`. -/
noncomputable def ribbonPt (t : I) (u : Icc (-1 : ℝ) 1) : ℂ :=
  (rad t u : ℂ) * Circle.exp (ang t u)

/-- Bounds on the scale. -/
theorem lam_bounds (u : Icc (-1 : ℝ) 1) : 3 / 4 ≤ lam u ∧ lam u ≤ 5 / 4 := by
  have := u.2; simp only [mem_Icc] at this
  constructor <;> simp only [lam] <;> linarith

/-- Bounds on the centred parameter. -/
theorem sc_bounds (t : I) : -(1 / 2) ≤ sc t ∧ sc t ≤ 1 / 2 := by
  have := unitInterval.nonneg t; have := unitInterval.le_one t
  constructor <;> simp only [sc] <;> linarith

/-- Bounds on the radius. -/
theorem rad_bounds (t : I) (u : Icc (-1 : ℝ) 1) : 1 / 2 ≤ rad t u ∧ rad t u ≤ 5 / 8 := by
  obtain ⟨l1, l2⟩ := lam_bounds u; obtain ⟨s1, s2⟩ := sc_bounds t
  have q : 0 ≤ 1 / 4 - sc t ^ 2 := by nlinarith
  constructor <;> simp only [rad] <;> nlinarith [mul_nonneg (by linarith : 0 ≤ lam u) q]

/-- The ribbon point lies at distance `rad` from the centre. -/
theorem norm_ribbonPt (t : I) (u : Icc (-1 : ℝ) 1) : ‖ribbonPt t u‖ = rad t u := by
  rw [ribbonPt, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [(rad_bounds t u).1])]

/-- The ribbon's thickening is continuous. -/
theorem continuous_ribbonPt :
    Continuous fun x : I × Icc (-1 : ℝ) 1 => ribbonPt x.1 x.2 := by
  unfold ribbonPt rad ang lam sc; fun_prop

/-- The ribbon's thickening is injective. -/
theorem ribbonPt_injective {t t' : I} {u u' : Icc (-1 : ℝ) 1}
    (h : ribbonPt t u = ribbonPt t' u') : t = t' ∧ u = u' := by
  have hr : rad t u = rad t' u' := by
    have := congrArg norm h; rwa [norm_ribbonPt, norm_ribbonPt] at this
  have he : Circle.exp (ang t u) = Circle.exp (ang t' u') := by
    rw [ribbonPt, ribbonPt, hr] at h
    exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
      (by linarith [(rad_bounds t' u').1])) h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  obtain ⟨l1, l2⟩ := lam_bounds u; obtain ⟨s1, s2⟩ := sc_bounds t
  obtain ⟨l1', l2'⟩ := lam_bounds u'; obtain ⟨s1', s2'⟩ := sc_bounds t'
  have hpi := Real.pi_pos
  have hd : lam u * sc t - lam u' * sc t' = 2 * m := by
    simp only [ang] at hm
    have : π * (lam u * sc t - lam u' * sc t' - 2 * m) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hm0 : m = 0 := by
    have a1 : (m : ℝ) < 1 := by nlinarith
    have a2 : (-1 : ℝ) < m := by nlinarith
    have b1 : m < 1 := by exact_mod_cast a1
    have b2 : (-1 : ℤ) < m := by exact_mod_cast a2
    omega
  rw [hm0] at hd; push_cast at hd
  have e1 : lam u * sc t = lam u' * sc t' := by linarith
  have e2 : lam u * (1 / 4 - sc t ^ 2) = lam u' * (1 / 4 - sc t' ^ 2) := by
    simp only [rad] at hr; linarith
  have key : (lam u - lam u') * (lam u * lam u' / 4 + (lam u * sc t) ^ 2) = 0 := by
    linear_combination (lam u * lam u') * e2 + lam u * (lam u * sc t + lam u' * sc t') * e1
  have hl : lam u = lam u' := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · nlinarith
  have hs : sc t = sc t' := by
    rw [hl] at e1; exact mul_left_cancel₀ (by linarith) e1
  refine ⟨Subtype.ext (by simp only [sc] at hs; linarith),
    Subtype.ext (by simp only [lam] at hl; linarith)⟩

/-- The ribbon lies in the chart's flat part. -/
theorem norm_ribbonPt_le (t : I) (u : Icc (-1 : ℝ) 1) : ‖ribbonPt t u‖ ≤ 3 / 4 := by
  rw [norm_ribbonPt]; linarith [(rad_bounds t u).2]

/-- The point `[ribbonPt t u]` of `D²`. -/
noncomputable def cpt (t : I) (u : Icc (-1 : ℝ) 1) : discSurf.Carrier :=
  ⟨Quotient.mk _ (toDisc (ribbonPt t u)), fun _ z hz h => by
    have e := hole_eq_mk (norm_ribbonPt_le t u) h
    have := congrArg norm e
    rw [norm_mul, Complex.norm_real, norm_ribbonPt] at this
    norm_num at this
    linarith [(rad_bounds t u).1]⟩

/-- The points `cpt` depend continuously on `(t, u)`. -/
theorem continuous_cpt : Continuous fun x : I × Icc (-1 : ℝ) 1 => cpt x.1 x.2 :=
  Continuous.subtype_mk (continuous_quotient_mk'.comp
    (continuous_toDisc.comp continuous_ribbonPt)) _

/-- The chart reads `cpt t u` as `ribbonPt t u`. -/
theorem flat_cpt (t : I) (u : Icc (-1 : ℝ) 1) : flat (cpt t u).1 = ribbonPt t u :=
  flat_mk (norm_ribbonPt_le t u)

/-- At radius `1/2` the point `cpt t u` lies on `∂D²`. -/
theorem cpt_mem_boundary {t : I} {u : Icc (-1 : ℝ) 1} (h : rad t u = 1 / 2) :
    cpt t u ∈ discSurf.boundary := by
  have hn : ‖2 * ribbonPt t u‖ = 1 := by rw [norm_mul, norm_ribbonPt, h]; norm_num
  refine ⟨⟨0, Nat.zero_lt_one⟩, toDisc (2 * ribbonPt t u),
    by rw [coe_toDisc_of_norm_le hn.le, hn], ?_⟩
  change hole _ = _
  rw [hole, coe_toDisc_of_norm_le hn.le, ← mul_assoc]
  norm_num
  rfl

/-- Beyond radius `1/2` the point `cpt t u` lies off `∂D²`. -/
theorem cpt_not_mem_boundary {t : I} {u : Icc (-1 : ℝ) 1} (h : 1 / 2 < rad t u) :
    cpt t u ∉ discSurf.boundary := by
  rintro ⟨i, z, hz, e⟩
  have e' := hole_eq_mk (norm_ribbonPt_le t u) e
  have := congrArg norm e'
  rw [norm_mul, Complex.norm_real, norm_ribbonPt, hz] at this
  norm_num at this; linarith

/-- The radius along the core `u = 0`. -/
theorem rad_tZero (t : I) : rad t tZero = 1 / 2 + (t : ℝ) * (1 - t) / 4 := by
  simp only [rad, lam, sc, tZero]; ring

/-- `w ↦ w/2` on the track. -/
noncomputable def halfW (w : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨(w : ℝ) / 2, by
    have := w.2; simp only [mem_Icc] at this ⊢; constructor <;> linarith⟩

/-- `w ↦ w/2` is continuous. -/
theorem continuous_halfW : Continuous halfW := Continuous.subtype_mk (by fun_prop) _

/-- `w ↦ w/2` is injective. -/
theorem halfW_injective : Function.Injective halfW := fun a b h => by
  have := congrArg Subtype.val h; simp only [halfW] at this; exact Subtype.ext (by linarith)

/-- The two marks of the bigon, the ends of its arc. -/
noncomputable def markPair : Finset discSurf.Carrier := by
  classical exact {cpt 0 tZero, cpt 1 tZero}

/-- The two marks, read off. -/
theorem mem_markPair {c : discSurf.Carrier} :
    c ∈ markPair ↔ c = cpt 0 tZero ∨ c = cpt 1 tZero := by
  classical
  unfold markPair
  convert Finset.mem_insert (s := {cpt 1 tZero}) using 2
  rw [Finset.mem_singleton]

/-- The two marks lie on `∂D²`. -/
theorem markPair_subset_boundary : ∀ x ∈ markPair, x ∈ discSurf.boundary := fun x hx => by
  rcases mem_markPair.1 hx with rfl | rfl <;> exact cpt_mem_boundary (by rw [rad_tZero]; simp)

/-- The two marks are distinct. -/
theorem cpt_zero_ne_cpt_one : cpt 0 tZero ≠ cpt 1 tZero := fun h => by
  have := congrArg (fun c : discSurf.Carrier => flat c.1) h
  simp only [flat_cpt] at this
  have h01 := (ribbonPt_injective this).1
  exact zero_ne_one h01

/-- The chart of `D² × [−1, 1]`. -/
noncomputable def rho (p : discSurf.Carrier × Icc (-1 : ℝ) 1) : ℂ × Icc (-1 : ℝ) 1 :=
  (flat p.1.1, p.2)

/-- The chart of `D² × [−1, 1]` is continuous. -/
theorem continuous_rho : Continuous rho :=
  (flat.continuous.comp ((continuous_subtype_val (p := fun x : ClosedSurface 0 =>
    ∀ i (z : Disc), ‖(z : ℂ)‖ < 1 → discSurf.hole i z ≠ x)).comp
      (continuous_fst (X := discSurf.Carrier) (Y := Icc (-1 : ℝ) 1)))).prodMk continuous_snd

/-- The thickened arc ribbon `(t, w, u) ↦ ([ribbonPt t u], w/2)`. -/
noncomputable def thick : C(Fin 1 × I × Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1,
    discSurf.Carrier × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (cpt x.2.1 x.2.2.2, halfW x.2.2.1),
    (continuous_cpt.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_halfW.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))⟩

/-- The arc ribbon `(t, w) ↦ ([ribbonPt t 0], w/2)`. -/
noncomputable def bigonArc : C(Fin 1 × I × Icc (-1 : ℝ) 1, discSurf.Carrier × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (cpt x.2.1 tZero, halfW x.2.2),
    (continuous_cpt.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)).prodMk
      (continuous_halfW.comp (continuous_snd.comp continuous_snd))⟩

/-- The thickened arc ribbon is embedded. -/
theorem isEmbedding_thick : IsEmbedding thick := by
  refine IsEmbedding.of_comp thick.continuous continuous_rho
    ((Continuous.isClosedEmbedding (continuous_rho.comp thick.continuous) ?_).isEmbedding)
  rintro ⟨i, t, w, u⟩ ⟨i', t', w', u'⟩ h
  simp only [Function.comp_apply, rho, thick, ContinuousMap.coe_mk, flat_cpt,
    Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := ribbonPt_injective h.1
  rw [halfW_injective h.2, Subsingleton.elim i i']

/-- The arc ribbon is embedded. -/
theorem isEmbedding_bigonArc : IsEmbedding bigonArc := by
  refine IsEmbedding.of_comp bigonArc.continuous continuous_rho
    ((Continuous.isClosedEmbedding (continuous_rho.comp bigonArc.continuous) ?_).isEmbedding)
  rintro ⟨i, t, w⟩ ⟨i', t', w'⟩ h
  have h1 : flat (cpt t tZero).1 = flat (cpt t' tZero).1 := congrArg Prod.fst h
  have h2 : halfW w = halfW w' := congrArg Prod.snd h
  rw [flat_cpt, flat_cpt] at h1
  obtain ⟨rfl, -⟩ := ribbonPt_injective h1
  rw [halfW_injective h2, Subsingleton.elim i i']

/-- The ends of the arc ribbon are exactly the bands `marks × [−1/2, 1/2]`. -/
theorem bigonArc_ends : bigonArc '' {x | x.2.1 = 0 ∨ x.2.1 = 1} =
    {p : discSurf.Carrier × Icc (-1 : ℝ) 1 | p.1 ∈ markPair ∧ |(p.2 : ℝ)| ≤ 1 / 2} := by
  ext ⟨c, v⟩
  simp only [mem_image, mem_ofPred_eq]
  rw [mem_markPair]
  constructor
  · rintro ⟨⟨i, t, w⟩, ht, h⟩
    simp only [bigonArc] at h
    obtain ⟨rfl, rfl⟩ := h
    have := w.2; simp only [mem_Icc] at this
    refine ⟨?_, abs_le.2 ⟨by simp only [halfW]; linarith, by simp only [halfW]; linarith⟩⟩
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨hc, hv⟩
    obtain ⟨hv1, hv2⟩ := abs_le.1 hv
    let w : Icc (-1 : ℝ) 1 := ⟨2 * v, by simp only [mem_Icc]; constructor <;> linarith⟩
    have hw : halfW w = v := Subtype.ext (by simp only [halfW, w]; ring)
    rcases hc with rfl | rfl
    · exact ⟨(0, 0, w), Or.inl rfl, by rw [← hw]; rfl⟩
    · exact ⟨(0, 1, w), Or.inr rfl, by rw [← hw]; rfl⟩

/-- Off its ends the arc ribbon lies in the interior of `D² × [−1, 1]`. -/
theorem bigonArc_interior (x : Fin 1 × I × Icc (-1 : ℝ) 1) (h0 : x.2.1 ≠ 0) (h1 : x.2.1 ≠ 1) :
    bigonArc x ∉ {p : discSurf.Carrier × Icc (-1 : ℝ) 1 |
      p.1 ∈ discSurf.boundary ∨ (p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1} := by
  obtain ⟨i, t, w⟩ := x
  rintro hb
  have := w.2; simp only [mem_Icc] at this
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne (unitInterval.nonneg t)
    (fun h => h0 (Subtype.ext h.symm))
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one t)
    (fun h => h1 (Subtype.ext h))
  rcases hb with hb | hb | hb
  · exact cpt_not_mem_boundary (by rw [rad_tZero]; nlinarith) hb
  · change (w : ℝ) / 2 = -1 at hb; linarith
  · change (w : ℝ) / 2 = 1 at hb; linarith

/-- The arc ribbon is the slice `u = 0` of the embedded cube `thick`. -/
theorem bigonArc_tame : ∃ T : C(Fin 1 × I × Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1,
    discSurf.Carrier × Icc (-1 : ℝ) 1), IsEmbedding T ∧
    ∀ x (u : Icc (-1 : ℝ) 1), (u : ℝ) = 0 → T (x.1, x.2.1, x.2.2, u) = bigonArc x :=
  ⟨thick, isEmbedding_thick, fun x u hu => by
    obtain rfl : u = tZero := Subtype.ext hu
    rfl⟩

/-- The core of the arc starts at the first mark and ends at the second, at height `0`. -/
theorem bigonArc_core_ends :
    bigonArc (0, 0, tZero) = (cpt 0 tZero, tZero) ∧
      bigonArc (0, 1, tZero) = (cpt 1 tZero, tZero) :=
  ⟨Prod.ext rfl (Subtype.ext (by simp [bigonArc, halfW, tZero])),
    Prod.ext rfl (Subtype.ext (by simp [bigonArc, halfW, tZero]))⟩

/-- The radius `(13 + t)/20 ∈ [13/20, 7/10]` of the annulus about the hole. -/
noncomputable def loopRad (t : I) : ℝ := (13 + (t : ℝ)) / 20

/-- Bounds on the annulus's radius. -/
theorem loopRad_bounds (t : I) : 13 / 20 ≤ loopRad t ∧ loopRad t ≤ 7 / 10 := by
  have := unitInterval.nonneg t; have := unitInterval.le_one t
  constructor <;> simp only [loopRad] <;> linarith

/-- The annulus `(z, t) ↦ loopRad t · z` in `ℂ`. -/
noncomputable def loopPt (z : Circle) (t : I) : ℂ := (loopRad t : ℂ) * z

/-- The annulus point lies at distance `loopRad t` from the centre. -/
theorem norm_loopPt (z : Circle) (t : I) : ‖loopPt z t‖ = loopRad t := by
  rw [loopPt, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [(loopRad_bounds t).1])]

/-- The annulus lies in the chart's flat part. -/
theorem norm_loopPt_le (z : Circle) (t : I) : ‖loopPt z t‖ ≤ 3 / 4 := by
  rw [norm_loopPt]; linarith [(loopRad_bounds t).2]

/-- The annulus in `ℂ` is injective. -/
theorem loopPt_injective {z z' : Circle} {t t' : I} (h : loopPt z t = loopPt z' t') :
    z = z' ∧ t = t' := by
  have hn := congrArg norm h
  rw [norm_loopPt, norm_loopPt] at hn
  have ht : t = t' := Subtype.ext (by simp only [loopRad] at hn; linarith)
  subst ht
  refine ⟨Circle.ext (mul_left_cancel₀ ?_ h), rfl⟩
  exact Complex.ofReal_ne_zero.2 (by linarith [(loopRad_bounds t).1])

/-- The point `[loopPt z t]` of `D²`. -/
noncomputable def lpt (z : Circle) (t : I) : discSurf.Carrier :=
  ⟨Quotient.mk _ (toDisc (loopPt z t)), fun _ w hw h => by
    have e := hole_eq_mk (norm_loopPt_le z t) h
    have := congrArg norm e
    rw [norm_mul, Complex.norm_real, norm_loopPt] at this
    norm_num at this
    linarith [(loopRad_bounds t).1]⟩

/-- The points `lpt` depend continuously on `(z, t)`. -/
theorem continuous_lpt : Continuous fun x : Circle × I => lpt x.1 x.2 :=
  Continuous.subtype_mk (continuous_quotient_mk'.comp (continuous_toDisc.comp
    (by unfold loopPt loopRad; fun_prop))) _

/-- The chart reads `lpt z t` as `loopPt z t`. -/
theorem flat_lpt (z : Circle) (t : I) : flat (lpt z t).1 = loopPt z t :=
  flat_mk (norm_loopPt_le z t)

/-- The annulus lies off `∂D²`. -/
theorem lpt_not_mem_boundary (z : Circle) (t : I) : lpt z t ∉ discSurf.boundary := by
  rintro ⟨i, w, hw, e⟩
  have e' := hole_eq_mk (norm_loopPt_le z t) e
  have := congrArg norm e'
  rw [norm_mul, Complex.norm_real, norm_loopPt, hw] at this
  norm_num at this; linarith [(loopRad_bounds t).1]

/-- The height `3/4 + u/8 ∈ [5/8, 7/8]` of the annulus's thickening. -/
noncomputable def loopH (u : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨3 / 4 + (u : ℝ) / 8, by
    have := u.2; simp only [mem_Icc] at this ⊢; constructor <;> linarith⟩

/-- The height map is continuous. -/
theorem continuous_loopH : Continuous loopH := Continuous.subtype_mk (by fun_prop) _

/-- The height map is injective. -/
theorem loopH_injective : Function.Injective loopH := fun a b h => by
  have := congrArg Subtype.val h; simp only [loopH] at this; exact Subtype.ext (by linarith)

/-- The heights of the thickening lie in `[5/8, 7/8]`. -/
theorem loopH_bounds (u : Icc (-1 : ℝ) 1) :
    5 / 8 ≤ (loopH u : ℝ) ∧ (loopH u : ℝ) ≤ 7 / 8 := by
  have := u.2; simp only [mem_Icc] at this
  constructor <;> simp only [loopH] <;> linarith

/-- The thickened annulus `(z, t, u) ↦ ([loopPt z t], 3/4 + u/8)`: a solid torus. -/
noncomputable def loopThick : C(Fin 1 × Circle × I × Icc (-1 : ℝ) 1,
    discSurf.Carrier × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (lpt x.2.1 x.2.2.1, loopH x.2.2.2),
    (continuous_lpt.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_loopH.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))⟩

/-- The annulus `(z, t) ↦ ([loopPt z t], 3/4)`. -/
noncomputable def loopRibbon : C(Fin 1 × Circle × I, discSurf.Carrier × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (lpt x.2.1 x.2.2, loopH tZero),
    (continuous_lpt.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))).prodMk continuous_const⟩

/-- The solid torus is embedded. -/
theorem isEmbedding_loopThick : IsEmbedding loopThick := by
  refine IsEmbedding.of_comp loopThick.continuous continuous_rho
    ((Continuous.isClosedEmbedding (continuous_rho.comp loopThick.continuous) ?_).isEmbedding)
  rintro ⟨i, z, t, u⟩ ⟨i', z', t', u'⟩ h
  have h1 : flat (lpt z t).1 = flat (lpt z' t').1 := congrArg Prod.fst h
  have h2 : loopH u = loopH u' := congrArg Prod.snd h
  rw [flat_lpt, flat_lpt] at h1
  obtain ⟨rfl, rfl⟩ := loopPt_injective h1
  rw [loopH_injective h2, Subsingleton.elim i i']

/-- The annulus is embedded. -/
theorem isEmbedding_loopRibbon : IsEmbedding loopRibbon := by
  refine IsEmbedding.of_comp loopRibbon.continuous continuous_rho
    ((Continuous.isClosedEmbedding (continuous_rho.comp loopRibbon.continuous) ?_).isEmbedding)
  rintro ⟨i, z, t⟩ ⟨i', z', t'⟩ h
  have h1 : flat (lpt z t).1 = flat (lpt z' t').1 := congrArg Prod.fst h
  rw [flat_lpt, flat_lpt] at h1
  obtain ⟨rfl, rfl⟩ := loopPt_injective h1
  rw [Subsingleton.elim i i']

/-- The annulus lies in the interior of `D² × [−1, 1]`. -/
theorem loopRibbon_notMem (x : Fin 1 × Circle × I) :
    loopRibbon x ∉ {p : discSurf.Carrier × Icc (-1 : ℝ) 1 |
      p.1 ∈ discSurf.boundary ∨ (p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1} := by
  have hb := loopH_bounds tZero
  rintro (hx | hx | hx)
  · exact lpt_not_mem_boundary _ _ hx
  · change (loopH tZero : ℝ) = -1 at hx; linarith
  · change (loopH tZero : ℝ) = 1 at hx; linarith

/-- The annulus is the slice `u = 0` of the embedded solid torus `loopThick`. -/
theorem loopRibbon_tame : ∃ T : C(Fin 1 × Circle × I × Icc (-1 : ℝ) 1,
    discSurf.Carrier × Icc (-1 : ℝ) 1), IsEmbedding T ∧
    ∀ x (u : Icc (-1 : ℝ) 1), (u : ℝ) = 0 → T (x.1, x.2.1, x.2.2, u) = loopRibbon x :=
  ⟨loopThick, isEmbedding_loopThick, fun x u hu => by
    obtain rfl : u = tZero := Subtype.ext hu
    rfl⟩

/-- The arc (heights `≤ 1/2`) misses the annulus (height `3/4`). -/
theorem disjoint_bigonArc_loopRibbon : Disjoint (range bigonArc) (range loopRibbon) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨i, t, w⟩, rfl⟩ ⟨⟨i', z, t'⟩, h⟩
  have h2 : loopH tZero = halfW w := congrArg Prod.snd h
  have hw := w.2; simp only [mem_Icc] at hw
  have h2' : 3 / 4 + (0 : ℝ) / 8 = (w : ℝ) / 2 := congrArg Subtype.val h2
  linarith

/-- The centres `−2/5` (hole `0`) and `2/5` (hole `1`) of the two holes of the annulus. -/
noncomputable def cen (i : Fin 2) : ℝ := if (i : ℕ) = 0 then -(2 / 5) else 2 / 5

/-- Both centres lie at distance `2/5` from the centre of the sphere's chart. -/
theorem abs_cen (i : Fin 2) : |cen i| = 2 / 5 := by
  unfold cen; split_ifs
  · rw [abs_neg, abs_of_pos (by norm_num)]
  · rw [abs_of_pos (by norm_num)]

/-- Distinct centres lie `4/5` apart. -/
theorem abs_cen_sub {i j : Fin 2} (h : i ≠ j) : |cen i - cen j| = 4 / 5 := by
  have hi := i.2; have hj := j.2
  have hij : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  unfold cen
  split_ifs with h1 h2 h2
  · omega
  · rw [abs_of_neg (by norm_num)]; norm_num
  · rw [abs_of_pos (by norm_num)]; norm_num
  · omega

/-- The round hole of radius `3/20` about `c`: `z ↦ [c + 3z/20]`. -/
noncomputable def annHole (c : ℝ) (z : Disc) : ClosedSurface 0 :=
  Quotient.mk _ (toDisc ((c : ℂ) + ((3 / 20 : ℝ) : ℂ) * z))

/-- The hole lies in the chart's flat part. -/
theorem norm_annHole_pt {c : ℝ} (hc : |c| ≤ 2 / 5) (z : Disc) :
    ‖(c : ℂ) + ((3 / 20 : ℝ) : ℂ) * z‖ ≤ 3 / 4 := by
  have h1 := norm_add_le (c : ℂ) (((3 / 20 : ℝ) : ℂ) * z)
  have hz := mem_closedBall_zero_iff.1 z.2
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20)] at h1
  nlinarith

/-- A point of the hole read in the chart. -/
theorem annHole_eq_mk {c : ℝ} (hc : |c| ≤ 2 / 5) {z : Disc} {w : ℂ} (hw : ‖w‖ ≤ 3 / 4)
    (h : annHole c z = Quotient.mk _ (toDisc w)) : (c : ℂ) + ((3 / 20 : ℝ) : ℂ) * z = w := by
  have := congrArg flat h
  rwa [annHole, flat_mk (norm_annHole_pt hc z), flat_mk hw] at this

/-- The hole is an embedded disc (the chart inverts it). -/
theorem isEmbedding_annHole {c : ℝ} (hc : |c| ≤ 2 / 5) : IsEmbedding (annHole c) := by
  refine Function.LeftInverse.isEmbedding
    (f := fun x => toDisc ((flat x - c) * ((20 / 3 : ℝ) : ℂ))) (g := annHole c)
    (fun z => ?_) (continuous_toDisc.comp ((flat.continuous.sub continuous_const).mul
      continuous_const))
    (continuous_quotient_mk'.comp (continuous_toDisc.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))))
  change toDisc ((flat (annHole c z) - c) * ((20 / 3 : ℝ) : ℂ)) = z
  rw [annHole, flat_mk (norm_annHole_pt hc z), add_sub_cancel_left, mul_comm, ← mul_assoc,
    ← Complex.ofReal_mul]
  norm_num [toDisc_coe]

/-- The annulus `A`: the sphere minus the open round discs of radius `3/20` about `±2/5`. -/
noncomputable def annSurf : BorderedSurface where
  genus := 0
  holes := 2
  hole i := annHole (cen i)
  isEmbedding_hole i := isEmbedding_annHole (abs_cen i).le
  pairwise_disjoint_hole i j h := by
    show Disjoint (range (annHole (cen i))) (range (annHole (cen j)))
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨z', h'⟩
    have e := annHole_eq_mk (c := cen j) (abs_cen j).le (norm_annHole_pt (abs_cen i).le z) h'
    have e2 : (cen i : ℂ) - cen j = ((3 / 20 : ℝ) : ℂ) * ((z' : ℂ) - z) := by
      linear_combination -e
    have hn := congrArg norm e2
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_cen_sub h, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20)] at hn
    have h1 := norm_sub_le (z' : ℂ) z
    have h2 := mem_closedBall_zero_iff.1 z.2
    have h3 := mem_closedBall_zero_iff.1 z'.2
    linarith

/-- The point `[w]` of `A`, for `w` in the chart's flat part and off both open holes. -/
noncomputable def apt (w : ℂ) (hw : ‖w‖ ≤ 3 / 4) (hout : ∀ i, 3 / 20 ≤ ‖w - cen i‖) :
    annSurf.Carrier :=
  ⟨Quotient.mk _ (toDisc w), fun i z hz h => by
    have e := annHole_eq_mk (c := cen i) (abs_cen i).le hw h
    have := hout i
    rw [← e, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20)] at this
    nlinarith⟩

/-- The chart reads `apt w` as `w`. -/
theorem flat_apt {w : ℂ} (hw : ‖w‖ ≤ 3 / 4) (hout : ∀ i, 3 / 20 ≤ ‖w - cen i‖) :
    flat (apt w hw hout).1 = w :=
  flat_mk hw

/-- A point of `A` farther than `3/20` from both centres lies off `∂A`. -/
theorem apt_not_mem_boundary {w : ℂ} {hw : ‖w‖ ≤ 3 / 4} {hout : ∀ i, 3 / 20 ≤ ‖w - cen i‖}
    (h : ∀ i, 3 / 20 < ‖w - cen i‖) : apt w hw hout ∉ annSurf.boundary := by
  rintro ⟨i, z, hz, e⟩
  have e' := annHole_eq_mk (c := cen i) (abs_cen i).le hw e
  have := h i
  rw [← e', add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3 / 20), hz] at this
  norm_num at this

/-- A point `c_i + 3z/20`, `‖z‖ = 1`, lies on `∂A`. -/
theorem apt_mem_boundary {w : ℂ} {hw : ‖w‖ ≤ 3 / 4} {hout : ∀ i, 3 / 20 ≤ ‖w - cen i‖}
    (i : Fin 2) (z : Disc) (hz : ‖(z : ℂ)‖ = 1) (hwz : w = (cen i : ℂ) + ((3 / 20 : ℝ) : ℂ) * z) :
    apt w hw hout ∈ annSurf.boundary :=
  ⟨i, z, hz, by show annHole (cen i) z = Quotient.mk _ (toDisc w); rw [hwz]; rfl⟩

/-- The chart of `A × [−1, 1]`. -/
noncomputable def rhoA (p : annSurf.Carrier × Icc (-1 : ℝ) 1) : ℂ × Icc (-1 : ℝ) 1 :=
  (flat p.1.1, p.2)

/-- The chart of `A × [−1, 1]` is continuous. -/
theorem continuous_rhoA : Continuous rhoA :=
  (flat.continuous.comp ((continuous_subtype_val (p := fun x : ClosedSurface 0 =>
    ∀ i (z : Disc), ‖(z : ℂ)‖ < 1 → annSurf.hole i z ≠ x)).comp
      (continuous_fst (X := annSurf.Carrier) (Y := Icc (-1 : ℝ) 1)))).prodMk continuous_snd

/-- The thickened segment `(t, u) ↦ (−1/4 + t/2) + (u/10) i`. -/
noncomputable def segPt (t : I) (u : Icc (-1 : ℝ) 1) : ℂ :=
  ((-(1 / 4) + (t : ℝ) / 2 : ℝ) : ℂ) + (((u : ℝ) / 10 : ℝ) : ℂ) * Complex.I

/-- The real part of the segment. -/
theorem re_segPt (t : I) (u : Icc (-1 : ℝ) 1) : (segPt t u).re = -(1 / 4) + (t : ℝ) / 2 := by
  simp [segPt]

/-- The imaginary part of the segment. -/
theorem im_segPt (t : I) (u : Icc (-1 : ℝ) 1) : (segPt t u).im = (u : ℝ) / 10 := by
  simp [segPt]

/-- The segment lies in the chart's flat part. -/
theorem norm_segPt_le (t : I) (u : Icc (-1 : ℝ) 1) : ‖segPt t u‖ ≤ 3 / 4 := by
  have h := Complex.norm_le_abs_re_add_abs_im (segPt t u)
  rw [re_segPt, im_segPt] at h
  have ht0 := unitInterval.nonneg t; have ht1 := unitInterval.le_one t
  have hu := u.2; simp only [mem_Icc] at hu
  have a1 : |-(1 / 4) + (t : ℝ) / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |(u : ℝ) / 10| ≤ 1 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- The distance from the segment to a centre is at least the distance of real parts. -/
theorem abs_re_segPt_sub_le (t : I) (u : Icc (-1 : ℝ) 1) (i : Fin 2) :
    |-(1 / 4) + (t : ℝ) / 2 - cen i| ≤ ‖segPt t u - cen i‖ := by
  have h := Complex.abs_re_le_norm (segPt t u - cen i)
  rwa [Complex.sub_re, re_segPt, Complex.ofReal_re] at h

/-- The segment lies off both open holes. -/
theorem segPt_out (t : I) (u : Icc (-1 : ℝ) 1) (i : Fin 2) : 3 / 20 ≤ ‖segPt t u - cen i‖ := by
  refine le_trans ?_ (abs_re_segPt_sub_le t u i)
  have ht0 := unitInterval.nonneg t; have ht1 := unitInterval.le_one t
  unfold cen; split_ifs
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))

/-- Off its ends the segment lies off both closed holes. -/
theorem segPt_out_strict {t : I} (u : Icc (-1 : ℝ) 1) (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1)
    (i : Fin 2) : 3 / 20 < ‖segPt t u - cen i‖ := by
  refine lt_of_lt_of_le ?_ (abs_re_segPt_sub_le t u i)
  unfold cen; split_ifs
  · exact lt_abs.2 (Or.inl (by linarith))
  · exact lt_abs.2 (Or.inr (by linarith))

/-- The segment in `ℂ` is injective. -/
theorem segPt_injective {t t' : I} {u u' : Icc (-1 : ℝ) 1} (h : segPt t u = segPt t' u') :
    t = t' ∧ u = u' := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [re_segPt, re_segPt] at hre
  rw [im_segPt, im_segPt] at him
  exact ⟨Subtype.ext (by linarith), Subtype.ext (by linarith)⟩

/-- The point `[segPt t u]` of `A`. -/
noncomputable def segA (t : I) (u : Icc (-1 : ℝ) 1) : annSurf.Carrier :=
  apt (segPt t u) (norm_segPt_le t u) (segPt_out t u)

/-- The points `segA` depend continuously on `(t, u)`. -/
theorem continuous_segA : Continuous fun x : I × Icc (-1 : ℝ) 1 => segA x.1 x.2 :=
  Continuous.subtype_mk (continuous_quotient_mk'.comp (continuous_toDisc.comp
    (by unfold segPt; fun_prop))) _

/-- The chart reads `segA t u` as `segPt t u`. -/
theorem flat_segA (t : I) (u : Icc (-1 : ℝ) 1) : flat (segA t u).1 = segPt t u :=
  flat_mk (norm_segPt_le t u)

/-- The mark `P₁ = [−1/4]` on the circle of hole `0`. -/
theorem segA_zero_mem_boundary : segA 0 tZero ∈ annSurf.boundary :=
  apt_mem_boundary 0 ⟨1, by simp⟩ (by simp) (Complex.ext (by simp [segPt, cen, tZero]; norm_num)
    (by simp [segPt, tZero]))

/-- The mark `P₂ = [1/4]` on the circle of hole `1`. -/
theorem segA_one_mem_boundary : segA 1 tZero ∈ annSurf.boundary :=
  apt_mem_boundary 1 ⟨-1, by simp⟩ (by simp) (Complex.ext (by simp [segPt, cen, tZero]; norm_num)
    (by simp [segPt, tZero]))

/-- The two marks of `A_io`, the ends of the arc `e`. -/
noncomputable def annMarks : Finset annSurf.Carrier := by
  classical exact {segA 0 tZero, segA 1 tZero}

/-- The two marks, read off. -/
theorem mem_annMarks {c : annSurf.Carrier} :
    c ∈ annMarks ↔ c = segA 0 tZero ∨ c = segA 1 tZero := by
  classical
  unfold annMarks
  convert Finset.mem_insert (s := {segA 1 tZero}) using 2
  rw [Finset.mem_singleton]

/-- The two marks lie on `∂A`. -/
theorem annMarks_subset_boundary : ∀ x ∈ annMarks, x ∈ annSurf.boundary := fun x hx => by
  rcases mem_annMarks.1 hx with rfl | rfl
  · exact segA_zero_mem_boundary
  · exact segA_one_mem_boundary

/-- The two marks are distinct. -/
theorem segA_zero_ne_segA_one : segA 0 tZero ≠ segA 1 tZero := fun h => by
  have := congrArg (fun c : annSurf.Carrier => flat c.1) h
  simp only [flat_segA] at this
  exact zero_ne_one (segPt_injective this).1

/-- The first mark lies on the circle of hole `0`, the second on that of hole `1`; the holes are
disjoint by `pairwise_disjoint_hole`. -/
theorem segA_mem_hole_circle :
    (segA 0 tZero).1 = annSurf.hole (0 : Fin 2) ⟨1, by simp⟩ ∧
      (segA 1 tZero).1 = annSurf.hole (1 : Fin 2) ⟨-1, by simp⟩ := by
  refine ⟨?_, ?_⟩
  · show Quotient.mk _ (toDisc (segPt 0 tZero)) = annHole (cen 0) _
    rw [annHole]; congr 2
    exact Complex.ext (by simp [segPt, cen, tZero]; norm_num) (by simp [segPt, tZero])
  · show Quotient.mk _ (toDisc (segPt 1 tZero)) = annHole (cen 1) _
    rw [annHole]; congr 2
    exact Complex.ext (by simp [segPt, cen, tZero]; norm_num) (by simp [segPt, tZero])

/-- The thickened arc ribbon `(t, w, u) ↦ ([segPt t u], w/2)`. -/
noncomputable def eThick : C(Fin 1 × I × Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1,
    annSurf.Carrier × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (segA x.2.1 x.2.2.2, halfW x.2.2.1),
    (continuous_segA.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_halfW.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))⟩

/-- The arc ribbon of `e`: `(t, w) ↦ ([segPt t 0], w/2)`. -/
noncomputable def eArc : C(Fin 1 × I × Icc (-1 : ℝ) 1, annSurf.Carrier × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (segA x.2.1 tZero, halfW x.2.2),
    (continuous_segA.comp ((continuous_fst.comp continuous_snd).prodMk continuous_const)).prodMk
      (continuous_halfW.comp (continuous_snd.comp continuous_snd))⟩

/-- The thickened arc ribbon is embedded. -/
theorem isEmbedding_eThick : IsEmbedding eThick := by
  refine IsEmbedding.of_comp eThick.continuous continuous_rhoA
    ((Continuous.isClosedEmbedding (continuous_rhoA.comp eThick.continuous) ?_).isEmbedding)
  rintro ⟨i, t, w, u⟩ ⟨i', t', w', u'⟩ h
  have h1 : flat (segA t u).1 = flat (segA t' u').1 := congrArg Prod.fst h
  have h2 : halfW w = halfW w' := congrArg Prod.snd h
  rw [flat_segA, flat_segA] at h1
  obtain ⟨rfl, rfl⟩ := segPt_injective h1
  rw [halfW_injective h2, Subsingleton.elim i i']

/-- The arc ribbon of `e` is embedded. -/
theorem isEmbedding_eArc : IsEmbedding eArc := by
  refine IsEmbedding.of_comp eArc.continuous continuous_rhoA
    ((Continuous.isClosedEmbedding (continuous_rhoA.comp eArc.continuous) ?_).isEmbedding)
  rintro ⟨i, t, w⟩ ⟨i', t', w'⟩ h
  have h1 : flat (segA t tZero).1 = flat (segA t' tZero).1 := congrArg Prod.fst h
  have h2 : halfW w = halfW w' := congrArg Prod.snd h
  rw [flat_segA, flat_segA] at h1
  obtain ⟨rfl, -⟩ := segPt_injective h1
  rw [halfW_injective h2, Subsingleton.elim i i']

/-- The ends of `e` are exactly the bands `marks × [−1/2, 1/2]`. -/
theorem eArc_ends : eArc '' {x | x.2.1 = 0 ∨ x.2.1 = 1} =
    {p : annSurf.Carrier × Icc (-1 : ℝ) 1 | p.1 ∈ annMarks ∧ |(p.2 : ℝ)| ≤ 1 / 2} := by
  ext ⟨c, v⟩
  simp only [mem_image, mem_ofPred_eq]
  rw [mem_annMarks]
  constructor
  · rintro ⟨⟨i, t, w⟩, ht, h⟩
    simp only [eArc] at h
    obtain ⟨rfl, rfl⟩ := h
    have := w.2; simp only [mem_Icc] at this
    refine ⟨?_, abs_le.2 ⟨by simp only [halfW]; linarith, by simp only [halfW]; linarith⟩⟩
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨hc, hv⟩
    obtain ⟨hv1, hv2⟩ := abs_le.1 hv
    let w : Icc (-1 : ℝ) 1 := ⟨2 * v, by simp only [mem_Icc]; constructor <;> linarith⟩
    have hw : halfW w = v := Subtype.ext (by simp only [halfW, w]; ring)
    rcases hc with rfl | rfl
    · exact ⟨(0, 0, w), Or.inl rfl, by rw [← hw]; rfl⟩
    · exact ⟨(0, 1, w), Or.inr rfl, by rw [← hw]; rfl⟩

/-- The core of `e` starts at the first mark and ends at the second, at height `0`. -/
theorem eArc_core_ends :
    eArc (0, 0, tZero) = (segA 0 tZero, tZero) ∧ eArc (0, 1, tZero) = (segA 1 tZero, tZero) :=
  ⟨Prod.ext rfl (Subtype.ext (by simp [eArc, halfW, tZero])),
    Prod.ext rfl (Subtype.ext (by simp [eArc, halfW, tZero]))⟩

/-- Off its ends `e` lies in the interior of `A × [−1, 1]`. -/
theorem eArc_interior (x : Fin 1 × I × Icc (-1 : ℝ) 1) (h0 : x.2.1 ≠ 0) (h1 : x.2.1 ≠ 1) :
    eArc x ∉ {p : annSurf.Carrier × Icc (-1 : ℝ) 1 |
      p.1 ∈ annSurf.boundary ∨ (p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1} := by
  obtain ⟨i, t, w⟩ := x
  rintro hb
  have := w.2; simp only [mem_Icc] at this
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne (unitInterval.nonneg t)
    (fun h => h0 (Subtype.ext h.symm))
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one t)
    (fun h => h1 (Subtype.ext h))
  rcases hb with hb | hb | hb
  · exact apt_not_mem_boundary (hw := norm_segPt_le t tZero) (hout := segPt_out t tZero)
      (segPt_out_strict tZero ht0 ht1) hb
  · change (w : ℝ) / 2 = -1 at hb; linarith
  · change (w : ℝ) / 2 = 1 at hb; linarith

/-- The arc ribbon of `e` is the slice `u = 0` of the embedded cube `eThick`. -/
theorem eArc_tame : ∃ T : C(Fin 1 × I × Icc (-1 : ℝ) 1 × Icc (-1 : ℝ) 1,
    annSurf.Carrier × Icc (-1 : ℝ) 1), IsEmbedding T ∧
    ∀ x (u : Icc (-1 : ℝ) 1), (u : ℝ) = 0 → T (x.1, x.2.1, x.2.2, u) = eArc x :=
  ⟨eThick, isEmbedding_eThick, fun x u hu => by
    obtain rfl : u = tZero := Subtype.ext hu
    rfl⟩

/-- The radius `1/5 + t/20 ∈ [1/5, 1/4]`. -/
noncomputable def zRad (t : I) : ℝ := 1 / 5 + (t : ℝ) / 20

/-- Bounds on the radius. -/
theorem zRad_bounds (t : I) : 1 / 5 ≤ zRad t ∧ zRad t ≤ 1 / 4 := by
  have := unitInterval.nonneg t; have := unitInterval.le_one t
  constructor <;> simp only [zRad] <;> linarith

/-- The annulus about hole `0`: `(z, t) ↦ −2/5 + zRad t · z`. -/
noncomputable def zPt (z : Circle) (t : I) : ℂ := ((-(2 / 5) : ℝ) : ℂ) + (zRad t : ℂ) * z

/-- The norm of `zRad t · z`. -/
theorem norm_zRad_mul (z : Circle) (t : I) : ‖(zRad t : ℂ) * z‖ = zRad t := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [(zRad_bounds t).1])]

/-- The annulus lies in the chart's flat part. -/
theorem norm_zPt_le (z : Circle) (t : I) : ‖zPt z t‖ ≤ 3 / 4 := by
  have h := norm_add_le ((-(2 / 5) : ℝ) : ℂ) ((zRad t : ℂ) * z)
  rw [norm_zRad_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)] at h
  unfold zPt; linarith [(zRad_bounds t).2]

/-- The annulus lies off both closed holes. -/
theorem zPt_out (z : Circle) (t : I) (i : Fin 2) : 3 / 20 < ‖zPt z t - cen i‖ := by
  have hb := zRad_bounds t
  unfold cen; split_ifs
  · rw [zPt, add_sub_cancel_left, norm_zRad_mul]; linarith
  · have h := norm_sub_le (zPt z t - ((2 / 5 : ℝ) : ℂ)) ((zRad t : ℂ) * z)
    have e : zPt z t - ((2 / 5 : ℝ) : ℂ) - (zRad t : ℂ) * z = ((-(4 / 5) : ℝ) : ℂ) := by
      rw [zPt]; push_cast; ring
    rw [e, norm_zRad_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at h
    linarith

/-- The annulus in `ℂ` is injective. -/
theorem zPt_injective {z z' : Circle} {t t' : I} (h : zPt z t = zPt z' t') : z = z' ∧ t = t' := by
  have h' := add_left_cancel h
  have hn := congrArg norm h'
  rw [norm_zRad_mul, norm_zRad_mul] at hn
  have ht : t = t' := Subtype.ext (by simp only [zRad] at hn; linarith)
  subst ht
  refine ⟨Circle.ext (mul_left_cancel₀ ?_ h'), rfl⟩
  exact Complex.ofReal_ne_zero.2 (by linarith [(zRad_bounds t).1])

/-- The point `[zPt z t]` of `A`. -/
noncomputable def zA (z : Circle) (t : I) : annSurf.Carrier :=
  apt (zPt z t) (norm_zPt_le z t) fun i => (zPt_out z t i).le

/-- The points `zA` depend continuously on `(z, t)`. -/
theorem continuous_zA : Continuous fun x : Circle × I => zA x.1 x.2 :=
  Continuous.subtype_mk (continuous_quotient_mk'.comp (continuous_toDisc.comp
    (by unfold zPt zRad; fun_prop))) _

/-- The chart reads `zA z t` as `zPt z t`. -/
theorem flat_zA (z : Circle) (t : I) : flat (zA z t).1 = zPt z t :=
  flat_mk (norm_zPt_le z t)

/-- The thickened core `(z, t, u) ↦ ([zPt z t], 3/4 + u/8)`: a solid torus. -/
noncomputable def zThick : C(Fin 1 × Circle × I × Icc (-1 : ℝ) 1,
    annSurf.Carrier × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (zA x.2.1 x.2.2.1, loopH x.2.2.2),
    (continuous_zA.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_loopH.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))⟩

/-- The core ribbon `(z, t) ↦ ([zPt z t], 3/4)`. -/
noncomputable def zRibbon : C(Fin 1 × Circle × I, annSurf.Carrier × Icc (-1 : ℝ) 1) :=
  ⟨fun x => (zA x.2.1 x.2.2, loopH tZero),
    (continuous_zA.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_snd))).prodMk continuous_const⟩

/-- The solid torus is embedded. -/
theorem isEmbedding_zThick : IsEmbedding zThick := by
  refine IsEmbedding.of_comp zThick.continuous continuous_rhoA
    ((Continuous.isClosedEmbedding (continuous_rhoA.comp zThick.continuous) ?_).isEmbedding)
  rintro ⟨i, z, t, u⟩ ⟨i', z', t', u'⟩ h
  have h1 : flat (zA z t).1 = flat (zA z' t').1 := congrArg Prod.fst h
  have h2 : loopH u = loopH u' := congrArg Prod.snd h
  rw [flat_zA, flat_zA] at h1
  obtain ⟨rfl, rfl⟩ := zPt_injective h1
  rw [loopH_injective h2, Subsingleton.elim i i']

/-- The core ribbon is embedded. -/
theorem isEmbedding_zRibbon : IsEmbedding zRibbon := by
  refine IsEmbedding.of_comp zRibbon.continuous continuous_rhoA
    ((Continuous.isClosedEmbedding (continuous_rhoA.comp zRibbon.continuous) ?_).isEmbedding)
  rintro ⟨i, z, t⟩ ⟨i', z', t'⟩ h
  have h1 : flat (zA z t).1 = flat (zA z' t').1 := congrArg Prod.fst h
  rw [flat_zA, flat_zA] at h1
  obtain ⟨rfl, rfl⟩ := zPt_injective h1
  rw [Subsingleton.elim i i']

/-- The core ribbon lies in the interior of `A × [−1, 1]`. -/
theorem zRibbon_notMem (x : Fin 1 × Circle × I) :
    zRibbon x ∉ {p : annSurf.Carrier × Icc (-1 : ℝ) 1 |
      p.1 ∈ annSurf.boundary ∨ (p.2 : ℝ) = -1 ∨ (p.2 : ℝ) = 1} := by
  have hb := loopH_bounds tZero
  rintro (hx | hx | hx)
  · exact apt_not_mem_boundary (hw := norm_zPt_le _ _) (hout := fun i => (zPt_out _ _ i).le)
      (zPt_out _ _) hx
  · change (loopH tZero : ℝ) = -1 at hx; linarith
  · change (loopH tZero : ℝ) = 1 at hx; linarith

/-- The core ribbon is the slice `u = 0` of the embedded solid torus `zThick`. -/
theorem zRibbon_tame : ∃ T : C(Fin 1 × Circle × I × Icc (-1 : ℝ) 1,
    annSurf.Carrier × Icc (-1 : ℝ) 1), IsEmbedding T ∧
    ∀ x (u : Icc (-1 : ℝ) 1), (u : ℝ) = 0 → T (x.1, x.2.1, x.2.2, u) = zRibbon x :=
  ⟨zThick, isEmbedding_zThick, fun x u hu => by
    obtain rfl : u = tZero := Subtype.ext hu
    rfl⟩

/-- `z` lies above `e`: the arc (heights `≤ 1/2`) misses the core (height `3/4`). -/
theorem disjoint_eArc_zRibbon : Disjoint (range eArc) (range zRibbon) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨i, t, w⟩, rfl⟩ ⟨⟨i', z, t'⟩, h⟩
  have h2 : loopH tZero = halfW w := congrArg Prod.snd h
  have hw := w.2; simp only [mem_Icc] at hw
  have h2' : 3 / 4 + (0 : ℝ) / 8 = (w : ℝ) / 2 := congrArg Subtype.val h2
  linarith

/-- In the plane picture `z` crosses over `e`: the point `−7/40` lies on both
projections. -/
theorem zPt_crosses_segPt :
    zPt 1 ⟨1 / 2, by norm_num, by norm_num⟩ = segPt ⟨3 / 20, by norm_num, by norm_num⟩ tZero := by
  apply Complex.ext <;> simp [zPt, zRad, segPt, tZero]; norm_num

end Canon.Models.SkeinBigon
