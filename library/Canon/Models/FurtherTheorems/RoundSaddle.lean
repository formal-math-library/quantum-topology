/-
A saddle that cuts the round circle into two circles.
-/
import Canon.Lemmas.CurveDiagram.ConvexDisc
import Canon.Lemmas.Khovanov.MorseMove
import Canon.QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth

/-!
# The round circle is cut into two

The round circle meets the rectangle `band` in an upper and a lower arc.  A saddle over it joins the
four ends the other way, by an arc on the right and one on the left, and leaves two circles.  Each of
them is the round circle with its abscissa bent by an increasing function, so that it agrees with the
round circle, times and all, outside the rectangle.

## Main results

* `Khovanov.RoundSaddle.isMorseMove`: the move from the round circle to the two circles is a Morse
  move of index `1`.
-/

open Set Real Khovanov
open scoped ContDiff
open QT.Witnesses.Topology.Knot.Khovanov.Cobordism.Birth

noncomputable section

namespace Khovanov.RoundSaddle

/-- An increasing function that is the identity from `1 / 3` on and positive on `[-1, 1]`. -/
def bend (x : ℝ) : ℝ := (x + 2) / 16 + smoothTransition (12 * x - 3) * ((15 * x - 2) / 16)

theorem bend_eq {x : ℝ} (h : 1 / 3 ≤ x) : bend x = x := by
  rw [bend, smoothTransition.one_of_one_le (by linarith)]
  ring

theorem monotone_aux : Monotone fun x : ℝ => smoothTransition (12 * x - 3) * ((15 * x - 2) / 16) := by
  intro x y h
  rcases le_total (12 * x - 3) 0 with hx | hx
  · simp only [smoothTransition.zero_of_nonpos hx, zero_mul]
    rcases le_total (12 * y - 3) 0 with hy | hy
    · simp [smoothTransition.zero_of_nonpos hy]
    · exact mul_nonneg (smoothTransition.nonneg _) (by linarith)
  · exact mul_le_mul (smoothTransition.monotone (by linarith)) (by linarith) (by linarith)
      (smoothTransition.nonneg _)

theorem strictMono_bend : StrictMono bend := fun x y h => by
  have := monotone_aux h.le
  simp only at this
  unfold bend
  linarith

theorem bend_pos {x : ℝ} (h : -1 ≤ x) : 0 < bend x :=
  lt_of_lt_of_le (by rw [bend, smoothTransition.zero_of_nonpos (by norm_num)]; norm_num)
    (strictMono_bend.monotone h)

theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  unfold bend
  fun_prop

theorem deriv_bend_ne_zero (x : ℝ) : deriv bend x ≠ 0 := by
  have hd : Differentiable ℝ fun x : ℝ => smoothTransition (12 * x - 3) * ((15 * x - 2) / 16) := by
    have : ContDiff ℝ 1 fun x : ℝ => smoothTransition (12 * x - 3) * ((15 * x - 2) / 16) := by
      fun_prop
    exact this.differentiable one_ne_zero
  have h : HasDerivAt bend (1 / 16 +
      deriv (fun x : ℝ => smoothTransition (12 * x - 3) * ((15 * x - 2) / 16)) x) x :=
    (((hasDerivAt_id' x).add_const 2).div_const 16).add (hd x).hasDerivAt
  rw [h.deriv]
  have := monotone_aux.deriv_nonneg (x := x)
  positivity

/-- The signs of the right and of the left circle. -/
def side (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem side_sq (i : Fin 2) : side i * side i = 1 := by unfold side; split <;> norm_num

/-- The right and the left one of two circles into which the round one is cut. -/
def half (i : Fin 2) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((side i * bend (side i * cos (2 * π * t)), sin (2 * π * t)), 0)

theorem side_mul_cos (i : Fin 2) (t : ℝ) : -1 ≤ side i * cos (2 * π * t) := by
  unfold side
  split <;> linarith [neg_one_le_cos (2 * π * t), cos_le_one (2 * π * t)]

theorem half_inj {i j : Fin 2} {s t : ℝ} (h : (half i s).1 = (half j t).1) :
    i = j ∧ ∃ k : ℤ, t = s + k := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [half] at h1 h2
  have hs := bend_pos (side_mul_cos i s)
  have ht := bend_pos (side_mul_cos j t)
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp [side] at h1 hs ht ⊢ <;> linarith
  subst hij
  have h0 : side i ≠ 0 := fun h => by simpa [h] using side_sq i
  exact ⟨rfl, exists_int_of_sin_cos h2
    (mul_left_cancel₀ h0 (strictMono_bend.injective (mul_left_cancel₀ h0 h1)))⟩

theorem contDiff_half (i : Fin 2) : ContDiff ℝ ∞ (half i) := by
  have := contDiff_bend
  unfold half
  fun_prop

theorem hasDerivAt_half (i : Fin 2) (t : ℝ) : HasDerivAt (fun t => (half i t).1)
    (side i * (deriv bend (side i * cos (2 * π * t)) * (side i * (-sin (2 * π * t) * (2 * π)))),
      cos (2 * π * t) * (2 * π)) t := by
  have h1 := (hasDerivAt_angle t).cos.const_mul (side i)
  have h2 := ((contDiff_bend.differentiable (by simp)) (side i * cos (2 * π * t))).hasDerivAt
  exact ((h2.comp t h1).const_mul (side i)).prodMk (hasDerivAt_angle t).sin

/-- Two circles: the round one after a saddle along a horizontal band. -/
def twoCircles : PlaneDiagram where
  n := 2
  toFun := half
  smooth := contDiff_half
  periodic i t := by simp only [half, angle_add_one, cos_add_two_pi, sin_add_two_pi]
  eq i j s t h := half_inj (congrArg Prod.fst h)
  deriv_ne_zero i t := by
    rw [(hasDerivAt_half i t).deriv]
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have h0 : side i ≠ 0 := fun h => by simpa [h] using side_sq i
    simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, h0, deriv_bend_ne_zero, neg_eq_zero,
      pi_ne_zero, two_ne_zero, false_or, or_false] at h1 h2
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h1, h2] at this
    norm_num at this
  no_triple i j k s t u h _ := Or.inl (Prod.ext h rfl)
  transverse i j s t h h' := (h' (Prod.ext h rfl)).elim
  finite := Set.finite_empty.subset fun _ ⟨_, _, s, t, hs, ht, hne⟩ =>
    hne (Prod.ext (hs.trans ht.symm) rfl)

theorem twoCircles_crossings : twoCircles.crossings = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, _, hs, ht, hne⟩ =>
    hne (Prod.ext (hs.trans ht.symm) rfl)

/-- The rectangle over which the saddle is. -/
def band : Set (ℝ × ℝ) := Icc (-1 / 2) (1 / 2) ×ˢ Icc (-2) 2

theorem interior_band : interior band = Ioo (-1 / 2) (1 / 2) ×ˢ Ioo (-2) 2 := by
  rw [band, interior_prod_eq, interior_Icc, interior_Icc]

theorem isCompact_band : IsCompact band := isCompact_Icc.prod isCompact_Icc

theorem isClosedDisc_band : CurveDiagram.IsClosedDisc (ℝ × ℝ) band := by
  let E : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hc : Convex ℝ (E ⁻¹' band) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage E.toLinearEquiv.toLinearMap
  have hi : (interior (E ⁻¹' band)).Nonempty := by
    refine ⟨0, ?_⟩
    have h : E.toHomeomorph ⁻¹' interior band = interior (E.toHomeomorph ⁻¹' band) :=
      E.toHomeomorph.preimage_interior band
    refine h.subset ?_
    change E 0 ∈ interior band
    rw [map_zero, interior_band]
    norm_num
  obtain ⟨e, he, hr, -⟩ := CurveDiagram.exists_isEmbedding_range_eq_of_convex hc
    (E.toHomeomorph.isCompact_preimage.2 isCompact_band) hi
  refine ⟨fun z => E (e z), E.toHomeomorph.isEmbedding.comp he, ?_⟩
  rw [range_comp' E e, hr, image_preimage_eq _ E.surjective]

/-- The right circle is the round one as far as it is to the right of `1 / 3`, and the left circle as
far as it is to the left of `-1 / 3`. -/
theorem half_eq {i : Fin 2} {t : ℝ} (h : 1 / 3 ≤ side i * cos (2 * π * t)) :
    half i t = roundFun t := by
  rw [half, bend_eq h, ← mul_assoc, side_sq, one_mul, roundFun]

theorem roundFun_mem_interior {t : ℝ} :
    (roundFun t).1 ∈ interior band ↔ -1 / 2 < cos (2 * π * t) ∧ cos (2 * π * t) < 1 / 2 := by
  rw [interior_band, mem_prod]
  refine and_iff_left ⟨?_, ?_⟩ <;> simp only [roundFun] <;>
    linarith [neg_one_le_sin (2 * π * t), sin_le_one (2 * π * t)]

theorem roundFun_mem_band {t : ℝ} :
    (roundFun t).1 ∈ band ↔ -1 / 2 ≤ cos (2 * π * t) ∧ cos (2 * π * t) ≤ 1 / 2 := by
  rw [band, mem_prod]
  refine and_iff_left ⟨?_, ?_⟩ <;> simp only [roundFun] <;>
    linarith [neg_one_le_sin (2 * π * t), sin_le_one (2 * π * t)]

theorem half_mem_interior {i : Fin 2} {t : ℝ} :
    (half i t).1 ∈ interior band ↔ side i * cos (2 * π * t) < 1 / 2 := by
  have h1 : bend (side i * cos (2 * π * t)) < 1 / 2 ↔ side i * cos (2 * π * t) < 1 / 2 := by
    have := strictMono_bend.lt_iff_lt (a := side i * cos (2 * π * t)) (b := 1 / 2)
    rwa [bend_eq (x := 1 / 2) (by norm_num)] at this
  have h2 := bend_pos (side_mul_cos i t)
  rw [interior_band, mem_prod, and_iff_left ⟨by simp only [half]; linarith [neg_one_le_sin (2 * π * t)],
    by simp only [half]; linarith [sin_le_one (2 * π * t)]⟩, ← h1]
  simp only [half, mem_Ioo]
  rcases (by unfold side; split <;> simp : side i = 1 ∨ side i = -1) with h | h <;> rw [h] at h2 ⊢ <;>
    constructor <;> intro h' <;> (try constructor) <;> linarith

theorem half_mem_band {i : Fin 2} {t : ℝ} :
    (half i t).1 ∈ band ↔ side i * cos (2 * π * t) ≤ 1 / 2 := by
  have h1 : bend (side i * cos (2 * π * t)) ≤ 1 / 2 ↔ side i * cos (2 * π * t) ≤ 1 / 2 := by
    have := strictMono_bend.le_iff_le (a := side i * cos (2 * π * t)) (b := 1 / 2)
    rwa [bend_eq (x := 1 / 2) (by norm_num)] at this
  have h2 := bend_pos (side_mul_cos i t)
  rw [band, mem_prod, and_iff_left ⟨by simp only [half]; linarith [neg_one_le_sin (2 * π * t)],
    by simp only [half]; linarith [sin_le_one (2 * π * t)]⟩, ← h1]
  simp only [half, mem_Icc]
  rcases (by unfold side; split <;> simp : side i = 1 ∨ side i = -1) with h | h <;> rw [h] at h2 ⊢ <;>
    constructor <;> intro h' <;> (try constructor) <;> linarith

theorem cos_le_iff {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    (cos (2 * π * t) ≤ 1 / 2 ↔ t ∈ Icc (1 / 6 : ℝ) (5 / 6)) ∧
      (cos (2 * π * t) < 1 / 2 ↔ t ∈ Ioo (1 / 6 : ℝ) (5 / 6)) := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      (cos (2 * π * t) ≤ 1 / 2 ↔ 1 / 6 ≤ t) ∧ (cos (2 * π * t) < 1 / 2 ↔ 1 / 6 < t) := by
    intro t h0 h1
    have ha : 2 * π * t ∈ Icc 0 π := ⟨by positivity, by nlinarith [pi_pos]⟩
    have hb : π / 3 ∈ Icc 0 π := ⟨by positivity, by linarith [pi_pos]⟩
    rw [← cos_pi_div_three, strictAntiOn_cos.le_iff_ge ha hb, strictAntiOn_cos.lt_iff_gt ha hb,
      show π / 3 = 2 * π * (1 / 6) by ring]
    exact ⟨mul_le_mul_iff_right₀ two_pi_pos, mul_lt_mul_iff_right₀ two_pi_pos⟩
  rcases le_total t (1 / 2) with h' | h'
  · rw [(key t h.1 h').1, (key t h.1 h').2]
    exact ⟨(and_iff_left (by linarith)).symm, (and_iff_left (by linarith)).symm⟩
  · have := key (1 - t) (by linarith [h.2]) (by linarith)
    rw [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, cos_two_pi_sub] at this
    rw [this.1, this.2]
    exact ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩,
      ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩⟩

theorem le_cos_iff {t : ℝ} (h : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (-1 / 2 ≤ cos (2 * π * t) ↔ t ∈ Icc (-1 / 3 : ℝ) (1 / 3)) ∧
      (-1 / 2 < cos (2 * π * t) ↔ t ∈ Ioo (-1 / 3 : ℝ) (1 / 3)) := by
  have := cos_le_iff (t := t + 1 / 2) ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, cos_add_pi] at this
  constructor <;> constructor <;> intro h <;> (try constructor)
  all_goals first
    | linarith [(this.1.1 (by linarith)).1, (this.1.1 (by linarith)).2]
    | linarith [(this.2.1 (by linarith)).1, (this.2.1 (by linarith)).2]
    | linarith [this.1.2 ⟨by linarith [h.1], by linarith [h.2]⟩]
    | linarith [this.2.2 ⟨by linarith [h.1], by linarith [h.2]⟩]

theorem roundUnknot_mem_link {x : (ℝ × ℝ) × ℝ} : x ∈ roundUnknot.link ↔ ∃ t, roundFun t = x := by
  rw [PlaneDiagram.link, mem_iUnion]
  exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨(0 : Fin 1), t, h⟩⟩

theorem twoCircles_mem_link {x : (ℝ × ℝ) × ℝ} : x ∈ twoCircles.link ↔ ∃ i t, half i t = x :=
  mem_iUnion

theorem exists_half_eq {t : ℝ} (h : (roundFun t).1 ∉ interior band) : ∃ i, half i t = roundFun t := by
  rw [roundFun_mem_interior, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · exact ⟨1, half_eq (by simp only [side]; norm_num; linarith)⟩
  · exact ⟨0, half_eq (by simp only [side]; norm_num; linarith)⟩

theorem half_eq_of_notMem {i : Fin 2} {t : ℝ} (h : (half i t).1 ∉ interior band) :
    half i t = roundFun t := by
  rw [half_mem_interior, not_lt] at h
  exact half_eq (by linarith)

/-- Off the band the round circle and the two circles are the same link with the same directions. -/
theorem off_band : {x ∈ roundUnknot.link | x.1 ∉ interior band ∧
      roundUnknot.SameDirectionAt twoCircles x} =
    {x ∈ twoCircles.link | x.1 ∉ interior band} := by
  ext x
  simp only [mem_ofPred_eq, roundUnknot_mem_link, twoCircles_mem_link]
  constructor
  · rintro ⟨⟨t, rfl⟩, h, -⟩
    obtain ⟨i, hi⟩ := exists_half_eq h
    exact ⟨⟨i, t, hi⟩, h⟩
  · rintro ⟨⟨i, t, rfl⟩, h⟩
    refine ⟨⟨t, (half_eq_of_notMem h).symm⟩, h, ?_⟩
    intro i' (j : Fin 2) s t' h1 h2
    have h1 : roundFun s = half i t := h1
    have h2 : half j t' = half i t := h2
    rw [← h2, half_mem_interior, not_lt] at h
    have e : half j =ᶠ[nhds t'] roundFun := by
      have : Continuous fun t => side j * cos (2 * π * t) := by fun_prop
      filter_upwards [this.continuousAt.eventually (lt_mem_nhds (show 1 / 3 < _ by linarith))]
        with u hu using half_eq hu.le
    refine ⟨1, one_pos, ?_⟩
    have e1 : twoCircles.velocity j t' = deriv (fun t => (roundFun t).1) t' :=
      (e.fun_comp Prod.fst).deriv_eq
    have e2 : roundUnknot.velocity i' s = deriv (fun t => (roundFun t).1) s := rfl
    have h3 : roundFun s = roundFun t' := by rw [h1, ← h2, e.eq_of_nhds]
    have hc : cos (2 * π * s) = cos (2 * π * t') := congrArg (·.1.1) h3
    have hs : sin (2 * π * s) = sin (2 * π * t') := congrArg (·.1.2) h3
    rw [e1, e2, round_velocity, round_velocity, hc, hs, one_smul]

/-- The four points in which the circles meet the rim of the band. -/
def rim : Set (ℝ × ℝ) := {1 / 2, -(1 / 2)} ×ˢ {√3 / 2, -(√3 / 2)}

theorem ncard_rim : rim.ncard = 4 := by
  have : (√3 : ℝ) ≠ 0 := by positivity
  rw [rim, ncard_prod, ncard_pair (by norm_num), ncard_pair (by intro h; apply this; linarith)]

theorem sin_sq_of_cos {t : ℝ} (h : cos (2 * π * t) = 1 / 2 ∨ cos (2 * π * t) = -(1 / 2)) :
    sin (2 * π * t) = √3 / 2 ∨ sin (2 * π * t) = -(√3 / 2) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, div_pow, sq_sqrt (by norm_num)]
  have := sin_sq_add_cos_sq (2 * π * t)
  rcases h with h | h <;> rw [h] at this <;> linarith

theorem round_frontier : roundUnknot.image ∩ frontier band = rim := by
  have hfr : frontier band = band \ interior band := isCompact_band.isClosed.frontier_eq
  rw [hfr, roundUnknot_image]
  ext p
  constructor
  · rintro ⟨⟨t, rfl⟩, h1, h2⟩
    rw [roundFun_mem_band] at h1
    rw [roundFun_mem_interior, not_and_or, not_lt, not_lt] at h2
    have hc : cos (2 * π * t) = 1 / 2 ∨ cos (2 * π * t) = -(1 / 2) :=
      h2.symm.imp (fun h => le_antisymm h1.2 h) fun h => by linarith [h1.1]
    exact ⟨hc, sin_sq_of_cos hc⟩
  · rintro ⟨h1, h2⟩
    have hp : (p, (0 : ℝ)) ∈ unitCircle := by
      refine ⟨?_, rfl⟩
      have h1' : p.1 ^ 2 = (1 / 2) ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.2 h1
      have h2' : p.2 ^ 2 = (√3 / 2) ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.2 h2
      rw [div_pow, sq_sqrt (by norm_num)] at h2'
      simp only
      rw [h1', h2']
      norm_num
    obtain ⟨t, ht⟩ := exists_roundFun hp
    obtain rfl : (roundFun t).1 = p := congrArg Prod.fst ht
    refine ⟨⟨t, rfl⟩, roundFun_mem_band.2 ?_, fun h => ?_⟩
    · rcases h1 with h | h <;> simp only [roundFun] at h <;> rw [h] <;> norm_num
    · rw [roundFun_mem_interior] at h
      rcases h1 with h' | h' <;> simp only [roundFun] at h' <;> rw [h'] at h <;> norm_num at h

theorem two_frontier : twoCircles.image ∩ frontier band = rim := by
  rw [← round_frontier, roundUnknot_image]
  ext p
  refine and_congr_left fun h => ⟨fun hp => ?_, ?_⟩
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨t, congrArg Prod.fst (half_eq_of_notMem h.2).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨i, hi⟩ := exists_half_eq h.2
    exact mem_iUnion.2 ⟨i, t, congrArg Prod.fst hi⟩

/-- Less than a period of a circle without crossings is a simple arc. -/
theorem injOn_arc {D : PlaneDiagram} (hD : D.crossings = ∅) (i : Fin D.n) {a b : ℝ} (h : b < a + 1) :
    InjOn (fun t => (D.toFun i t).1) (Icc a b) := by
  intro s hs t ht e
  have e' : D.toFun i s = D.toFun i t := by
    by_contra hne
    exact (hD ▸ ⟨i, i, s, t, rfl, e.symm, hne⟩ : (D.toFun i s).1 ∈ (∅ : Set (ℝ × ℝ)))
  obtain ⟨-, k, rfl⟩ := D.eq _ _ _ _ e'
  have h1 : (k : ℝ) < 1 := by linarith [hs.1, ht.2]
  have h2 : (-1 : ℝ) < k := by linarith [hs.2, ht.1]
  have : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast h1
    have h2 : -1 < k := by exact_mod_cast h2
    omega
  simp [this]

theorem mem_frontier_band {p : ℝ × ℝ} : p ∈ frontier band ↔ p ∈ band ∧ p ∉ interior band := by
  rw [isCompact_band.isClosed.frontier_eq, mem_sdiff]

theorem round_arc {a b : ℝ} (hab : a < b) (h : b < a + 1)
    (ha : cos (2 * π * a) = 1 / 2 ∨ cos (2 * π * a) = -1 / 2)
    (hb : cos (2 * π * b) = 1 / 2 ∨ cos (2 * π * b) = -1 / 2)
    (hi : ∀ t ∈ Ioo a b, -1 / 2 < cos (2 * π * t) ∧ cos (2 * π * t) < 1 / 2) :
    roundUnknot.IsArcIn band (0 : Fin 1) a b := by
  have key : ∀ t, cos (2 * π * t) = 1 / 2 ∨ cos (2 * π * t) = -1 / 2 →
      (roundFun t).1 ∈ frontier band := fun t ht => by
    rw [mem_frontier_band, roundFun_mem_band, roundFun_mem_interior]
    rcases ht with h | h <;> rw [h] <;> norm_num
  exact ⟨hab, h, key a ha, key b hb, fun t ht => roundFun_mem_interior.2 (hi t ht),
    injOn_arc roundUnknot_crossings _ h⟩

theorem two_arc {i : Fin 2} {a b : ℝ} (hab : a < b) (h : b < a + 1)
    (ha : side i * cos (2 * π * a) = 1 / 2) (hb : side i * cos (2 * π * b) = 1 / 2)
    (hi : ∀ t ∈ Ioo a b, side i * cos (2 * π * t) < 1 / 2) :
    twoCircles.IsArcIn band i a b := by
  have key : ∀ t, side i * cos (2 * π * t) = 1 / 2 → (half i t).1 ∈ frontier band := fun t ht => by
    rw [mem_frontier_band, half_mem_band, half_mem_interior, ht]
    norm_num
  exact ⟨hab, h, key a ha, key b hb, fun t ht => half_mem_interior.2 (hi t ht),
    injOn_arc twoCircles_crossings _ h⟩

theorem cos_sixth : cos (2 * π * (1 / 6)) = 1 / 2 := by
  rw [← cos_pi_div_three]; congr 1; ring

theorem cos_third : cos (2 * π * (1 / 3)) = -1 / 2 := by
  rw [show 2 * π * (1 / 3) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num

theorem cos_two_thirds : cos (2 * π * (2 / 3)) = -1 / 2 := by
  rw [show 2 * π * (2 / 3) = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; norm_num

theorem cos_five_sixths : cos (2 * π * (5 / 6)) = 1 / 2 := by
  rw [show 2 * π * (5 / 6) = 2 * π - π / 3 by ring, cos_two_pi_sub, cos_pi_div_three]

theorem cos_neg_third : cos (2 * π * (-1 / 3)) = -1 / 2 := by
  rw [← cos_third, ← cos_neg]; congr 1; ring

theorem exists_shift (t u : ℝ) : ∃ m : ℤ, t + m ∈ Icc u (u + 1) :=
  ⟨-⌊t - u⌋, by
    push_cast
    constructor <;> linarith [Int.floor_le (t - u), Int.lt_floor_add_one (t - u)]⟩

theorem cos_add_int (t : ℝ) (m : ℤ) : cos (2 * π * (t + m)) = cos (2 * π * t) := by
  rw [mul_add, mul_comm (2 * π) (m : ℝ), cos_add_int_mul_two_pi]

theorem arc_mem {D : PlaneDiagram} {i : Fin D.n} {a b t : ℝ} (h : D.IsArcIn band i a b)
    (ht : t ∈ Icc a b) : (D.toFun i t).1 ∈ band := by
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · exact (mem_frontier_band.1 h.2.2.1).1
  · rcases eq_or_lt_of_le ht.2 with rfl | h2
    · exact (mem_frontier_band.1 h.2.2.2.1).1
    · exact interior_subset (h.2.2.2.2.1 t ⟨h1, h2⟩)

theorem round_arcs (k : Fin 2) :
    roundUnknot.IsArcIn band (0 : Fin 1) (![1 / 6, 2 / 3] k) (![1 / 3, 5 / 6] k) := by
  fin_cases k
  · refine round_arc (by norm_num) (by norm_num) (.inl cos_sixth) (.inr cos_third) fun t ht => ?_
    have ht : t ∈ Ioo (1 / 6 : ℝ) (1 / 3) := ht
    exact ⟨(le_cos_iff ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ⟨by linarith [ht.1], ht.2⟩,
      (cos_le_iff ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ⟨ht.1, by linarith [ht.2]⟩⟩
  · refine round_arc (by norm_num) (by norm_num) (.inr cos_two_thirds) (.inl cos_five_sixths)
      fun t ht => ?_
    have ht : t ∈ Ioo (2 / 3 : ℝ) (5 / 6) := ht
    refine ⟨?_, (cos_le_iff ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ⟨by linarith [ht.1], ht.2⟩⟩
    rw [← cos_add_int t (-1)]
    push_cast
    exact (le_cos_iff ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2
      ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem two_arcs (k : Fin 2) :
    twoCircles.IsArcIn band k (![1 / 6, -1 / 3] k) (![5 / 6, 1 / 3] k) := by
  fin_cases k
  · refine two_arc (i := 0) (by norm_num) (by norm_num) ?_ ?_ fun t ht => ?_
    · simpa [side] using cos_sixth
    · simpa [side] using cos_five_sixths
    · have ht : t ∈ Ioo (1 / 6 : ℝ) (5 / 6) := ht
      simpa [side] using (cos_le_iff ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ht
  · refine two_arc (i := 1) (by norm_num) (by norm_num) ?_ ?_ fun t ht => ?_
    · have := cos_neg_third
      simp only [side]
      norm_num at this ⊢
      linarith
    · have := cos_third
      simp only [side]
      norm_num at this ⊢
      linarith
    · have ht : t ∈ Ioo (-1 / 3 : ℝ) (1 / 3) := ht
      have := (le_cos_iff ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.2 ht
      simp only [side]
      norm_num
      linarith

/-- Cutting the round circle along a band is a saddle. -/
theorem isMorseMove : roundUnknot.IsMorseMove 1 band twoCircles := by
  refine ⟨isClosedDisc_band, by rw [roundUnknot_crossings, empty_inter],
    by rw [twoCircles_crossings, empty_inter], off_band,
    ![roundFun (1 / 6), roundFun (2 / 3)], ![roundFun (1 / 3), roundFun (5 / 6)],
    ⟨round_frontier ▸ ncard_rim, fun _ => (0 : Fin 1), ![1 / 6, 2 / 3], ![1 / 3, 5 / 6],
      Subset.antisymm ?_ ?_, fun k => ⟨round_arcs k, ?_⟩⟩,
    ⟨two_frontier ▸ ncard_rim, (id : Fin 2 → Fin 2), ![1 / 6, -1 / 3], ![5 / 6, 1 / 3],
      Subset.antisymm ?_ ?_, fun k => ⟨two_arcs k, ?_⟩⟩⟩
  · rw [roundUnknot_image]
    rintro _ ⟨⟨t, rfl⟩, h⟩
    rw [mem_iUnion, Fin.exists_fin_two]
    obtain ⟨m, hm⟩ := exists_shift t 0
    rw [zero_add] at hm
    have e : (roundFun (t + m)).1 = (roundFun t).1 :=
      congrArg Prod.fst (MorseMove.toFun_add_int roundUnknot (0 : Fin 1) t m)
    simp only at h ⊢
    rw [← e] at h ⊢
    rw [roundFun_mem_band] at h
    have h1 := (cos_le_iff hm).1.1 h.2
    rcases le_total (t + m) (1 / 2) with h' | h'
    · exact Or.inl ⟨t + m, ⟨h1.1, ((le_cos_iff ⟨by linarith [h1.1], h'⟩).1.1 h.1).2⟩, rfl⟩
    · have := (le_cos_iff (t := t + m + (-1 : ℤ)) ⟨by push_cast; linarith,
        by push_cast; linarith [h1.2]⟩).1.1 (by rw [cos_add_int]; exact h.1)
      push_cast at this
      have h2 : 2 / 3 ≤ t + m := by linarith [this.1]
      exact Or.inr ⟨t + m, ⟨h2, h1.2⟩, rfl⟩
  · refine iUnion_subset fun k => ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨mem_iUnion.2 ⟨(0 : Fin 1), t, rfl⟩, arc_mem (round_arcs k) ht⟩
  · fin_cases k <;> exact ⟨rfl, rfl⟩
  · rintro _ ⟨hp, h⟩
    obtain ⟨(i : Fin 2), t, rfl⟩ := mem_iUnion.1 hp
    have h : (half i t).1 ∈ band := h
    rw [half_mem_band] at h
    refine mem_iUnion.2 ⟨i, ?_⟩
    fin_cases i
    · obtain ⟨m, hm⟩ := exists_shift t 0
      rw [zero_add] at hm
      refine ⟨t + m, (cos_le_iff hm).1.1 (by simpa [side, cos_add_int] using h), ?_⟩
      exact congrArg Prod.fst (MorseMove.toFun_add_int twoCircles (0 : Fin 2) t m)
    · obtain ⟨m, hm⟩ := exists_shift t (-1 / 2)
      refine ⟨t + m, (le_cos_iff ⟨hm.1, by linarith [hm.2]⟩).1.1 ?_, ?_⟩
      · rw [cos_add_int]
        simp only [side] at h
        norm_num at h
        linarith
      · exact congrArg Prod.fst (MorseMove.toFun_add_int twoCircles (1 : Fin 2) t m)
  · refine iUnion_subset fun k => ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨mem_iUnion.2 ⟨k, t, rfl⟩, arc_mem (two_arcs k) ht⟩
  · have e : roundFun (-1 / 3) = roundFun (2 / 3) := by
      have := MorseMove.toFun_add_int roundUnknot (0 : Fin 1) (-1 / 3) 1
      rw [show (-1 / 3 : ℝ) + (1 : ℤ) = 2 / 3 by norm_num] at this
      exact this.symm
    have e0 : half 0 (1 / 6) = roundFun (1 / 6) :=
      half_eq (by rw [cos_sixth]; norm_num [side])
    have e1 : half 0 (5 / 6) = roundFun (5 / 6) :=
      half_eq (by rw [cos_five_sixths]; norm_num [side])
    have e2 : half 1 (-1 / 3) = roundFun (-1 / 3) :=
      half_eq (by rw [cos_neg_third]; norm_num [side])
    have e3 : half 1 (1 / 3) = roundFun (1 / 3) :=
      half_eq (by rw [cos_third]; norm_num [side])
    fin_cases k
    exacts [⟨e0, e1⟩, ⟨e2.trans e, e3⟩]

end Khovanov.RoundSaddle
