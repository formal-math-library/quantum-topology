/-
The band between the knot before a pass and a parallel of the core.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.PassPath
import Canon.Kirby.HandleSlide
import Canon.Lemmas.Kirby.BandSumChart

/-!
# The band of a pass

A band in the solid torus of a pass joins the middle half of the meridian arc to an arc of the
parallel at depth `1`.  The banded knot of `PassPath` is a band sum of the knot and the parallel
along it, and runs along both in their directions.

## Main statements

* `SkeinStructure.NullType.PassArc.isBandSum_banded`: the banded knot is a band sum.
* `SkeinStructure.NullType.PassArc.codirected_banded_knot`,
  `SkeinStructure.NullType.PassArc.codirected_banded_parallel`: the directions.
-/

open Real Metric Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType.PassArc

/-- Space of dimension four. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere in it. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {ι : Type*} {κ : ι → ℝ × ℂ → S3} {K K' : Knot.Link (𝓡 3) S3 1} (A : PassArc κ K K')

/-- The coordinates of the band. -/
def bandCoord (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (A.angle - A.sign * (2 * π / 3) * (p.1 * (2 * p.2 - 1)), p.1,
    A.dir + A.len / 2 + A.len / 4 * ((1 - p.1) * (2 * p.2 - 1)))

/-- The band. -/
def band (p : ℝ × ℝ) : S3 := passTube κ A.tube A.radius (A.bandCoord p)

/-- The parallel, run through in the sense of the turn. -/
def parallelCurve (t : ℝ) : S3 :=
  passTube κ A.tube A.radius (A.sign * t, 1, A.dir + A.len / 2)

/-- The sign squares to one. -/
theorem sign_mul_self : A.sign * A.sign = 1 := by
  rcases A.sign_eq with h | h <;> rw [h] <;> norm_num

/-- The place with parameter `v` has parameter `v`. -/
theorem param_place (v : ℝ) : A.param (A.start + (A.stop - A.start) * v) = v := by
  rw [param, add_sub_cancel_left, mul_div_cancel_left₀ _ A.width_pos.ne']

/-- Parameters in `[0, 1]` give places in the interval. -/
theorem place_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    A.start + (A.stop - A.start) * v ∈ Icc A.start A.stop :=
  ⟨le_add_of_nonneg_right (mul_nonneg A.width_pos.le hv.1),
    by nlinarith [mul_le_mul_of_nonneg_left hv.2 A.width_pos.le]⟩

/-- A place in the interval is its own representative modulo the period. -/
theorem toIcoMod_of_mem {t : ℝ} (h : t ∈ Icc A.start A.stop) :
    toIcoMod two_pi_pos A.start t = t :=
  (toIcoMod_eq_self two_pi_pos).2 ⟨h.1, h.2.trans_lt A.stop_lt⟩

/-- A point of the solid torus of nonnegative depth on the knot has depth zero. -/
theorem depth_eq_zero_of_eq_knot {q : ℝ × ℝ × ℝ} {t : ℝ} (hq : 0 ≤ q.2.1)
    (h : passTube κ A.tube A.radius q = K 0 t) :
    q.2.1 = 0 ∧ toIcoMod two_pi_pos A.start t ∈ Icc A.start A.stop := by
  obtain ⟨τ, s, α⟩ := q
  have hm := toIcoMod_mem_Ico two_pi_pos A.start t
  rw [← apply_toIcoMod K A.start] at h
  rcases le_or_gt (toIcoMod two_pi_pos A.start t) A.stop with hb | hb
  · rw [← A.meridian_eq ⟨hm.1, hb⟩, meridian] at h
    exact ⟨((passTube_eq_iff A.framed _ A.radius_pos A.radius_lt).1 h).2.1, hm.1, hb⟩
  · exact absurd (h ▸ passTube_mem_image κ A.tube A.radius_pos A.radius_lt hq)
      (A.off_tubes _ ⟨hb, hm.2⟩ _)

/-- The side `0` of the band runs along the meridian. -/
theorem band_zero (t : ℝ) :
    A.band (0, t) = A.meridian (A.start + (A.stop - A.start) * (1 / 4 + t / 2)) := by
  rw [band, meridian, A.param_place]
  congr 1
  simp only [bandCoord, Prod.mk.injEq]
  exact ⟨by ring, trivial, by ring⟩

/-- The side `1` of the band runs along the parallel. -/
theorem band_one (t : ℝ) :
    A.band (1, t) = A.parallelCurve (A.sign * A.angle - 2 * π / 3 * (2 * t - 1)) := by
  rw [band, parallelCurve]
  congr 1
  simp only [bandCoord, Prod.mk.injEq]
  refine ⟨?_, trivial, by ring⟩
  linear_combination -A.angle * A.sign_mul_self

/-- The parallel has period `2π`. -/
theorem parallelCurve_periodic : Function.Periodic A.parallelCurve (2 * π) := fun t => by
  obtain ⟨j, hj⟩ := A.sign_mul_int 1
  rw [parallelCurve, parallelCurve, passTube_eq_iff A.framed _ A.radius_pos A.radius_lt]
  exact ⟨⟨j, by push_cast at hj; linarith⟩, rfl, 0, by simp⟩

/-- The middle third of the banded arc lies on the parallel. -/
theorem arcAt_middle {t : ℝ} (h : 2 * A.param t - 1 / 2 ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    A.arcAt 1 t = A.parallelCurve (A.sign * A.angle + 2 * π * (2 * A.param t - 1 / 2)) := by
  rw [arcAt, parallelCurve, coord]
  congr 1
  simp only [passTurnAt, passAngleAt, passTurn_of_mem h, passAngle_of_mem h,
    passDepth_eq_one_iff.2 h, Prod.mk.injEq]
  exact ⟨by linear_combination -A.angle * A.sign_mul_self, by ring, by ring⟩

/-- The banded arc has depth zero only in its outer quarters. -/
theorem depth_arc_eq_zero {t : ℝ} (h : passDepth (2 * A.param t - 1 / 2) = 0) :
    A.param t ≤ 1 / 4 ∨ 3 / 4 ≤ A.param t :=
  (passDepth_eq_zero_iff.1 h).imp (fun h => by linarith) fun h => by linarith

/-- Where the banded knot meets the knot it has the same parameter and is outside the middle. -/
theorem banded_eq_knot {s t : ℝ} (h : A.curve 1 s = K 0 t) :
    A.curve 1 s = K 0 s ∧ (A.stop < toIcoMod two_pi_pos A.start s ∨
      (A.param (toIcoMod two_pi_pos A.start s) ≤ 1 / 4 ∨
        3 / 4 ≤ A.param (toIcoMod two_pi_pos A.start s))) := by
  have hm := toIcoMod_mem_Ico two_pi_pos A.start s
  rcases le_or_gt (toIcoMod two_pi_pos A.start s) A.stop with hb | hb
  · rw [A.curve_of_mem hb] at h ⊢
    have h0 := (A.depth_eq_zero_of_eq_knot (mul_nonneg zero_le_one (passDepth_mem _).1) h).1
    have ho := A.depth_arc_eq_zero ((one_mul _).symm.trans h0)
    refine ⟨?_, Or.inr ho⟩
    rw [A.arcAt_eq_meridian (Or.inr (Or.inr ⟨rfl, ho⟩)), A.meridian_eq ⟨hm.1, hb⟩,
      apply_toIcoMod]
  · exact ⟨A.curve_of_notMem hb, Or.inl hb⟩

/-- Where the banded knot meets the parallel it is in the middle third. -/
theorem banded_eq_parallel {s t : ℝ} (h : A.curve 1 s = A.parallelCurve t) :
    toIcoMod two_pi_pos A.start s ∈ Ioo A.start A.stop ∧
      2 * A.param (toIcoMod two_pi_pos A.start s) - 1 / 2 ∈ Icc (1 / 3 : ℝ) (2 / 3) := by
  have hm := toIcoMod_mem_Ico two_pi_pos A.start s
  rcases le_or_gt (toIcoMod two_pi_pos A.start s) A.stop with hb | hb
  · rw [A.curve_of_mem hb, arcAt, coord, parallelCurve] at h
    have hD := ((passTube_eq_iff A.framed _ A.radius_pos A.radius_lt).1 h).2.1
    rw [one_mul, passDepth_eq_one_iff] at hD
    refine ⟨⟨lt_of_le_of_ne hm.1 fun e => ?_, lt_of_le_of_ne hb fun e => ?_⟩, hD⟩
    · rw [← e, param, sub_self, zero_div] at hD
      linarith [hD.1]
    · rw [e, param, div_self A.width_pos.ne'] at hD
      linarith [hD.2]
  · rw [A.curve_of_notMem hb] at h
    exact absurd (A.depth_eq_zero_of_eq_knot (q := (A.sign * t, 1, _)) zero_le_one h.symm).1
      one_ne_zero

/-- The coordinates of the band are smooth. -/
theorem contDiff_bandCoord : ContDiff ℝ ∞ A.bandCoord :=
  (contDiff_const.sub (contDiff_const.mul (contDiff_fst.mul
    ((contDiff_const.mul contDiff_snd).sub contDiff_const)))).prodMk
    (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul
      ((contDiff_const.sub contDiff_fst).mul
        ((contDiff_const.mul contDiff_snd).sub contDiff_const)))))

/-- The band is smooth in `ℝ⁴`. -/
theorem contDiff_coe_band : ContDiff ℝ ∞ fun p => (A.band p : E4) :=
  (contDiff_coe_passTube A.framed A.tube A.radius_pos A.radius_lt).comp A.contDiff_bandCoord

/-- The band is smooth. -/
theorem contMDiff_band : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ A.band := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (contMDiff_iff_contDiff.2 A.contDiff_coe_band)
    fun p => (A.band p).2

/-- The coordinates of the band are immersed. -/
theorem fderiv_bandCoord_injective {p : ℝ × ℝ} :
    Function.Injective (fderiv ℝ A.bandCoord p) := by
  have hy : HasFDerivAt (fun p : ℝ × ℝ => 2 * p.2 - 1)
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd.const_mul (2 : ℝ)).sub_const 1
  have hd : HasFDerivAt A.bandCoord _ p :=
    (((hasFDerivAt_fst.mul hy).const_mul (A.sign * (2 * π / 3))).const_sub A.angle).prodMk
      (hasFDerivAt_fst.prodMk ((((hasFDerivAt_fst.const_sub 1).mul hy).const_mul
        (A.len / 4)).const_add (A.dir + A.len / 2)))
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨v, w⟩ hv
  rw [hd.fderiv] at hv
  simp at hv
  obtain ⟨h1, h2, h3⟩ := hv
  subst h2
  have hw : w = 0 := by
    simp at h1 h3
    rcases A.sign_eq with e | e <;> simp [e] at h1 <;>
      (rcases h1 with h1 | h1; · simpa [h1, A.len_ne] using h3)
    all_goals exact h1
  simp [hw]

/-- A multiple of the period smaller than the period is zero. -/
theorem eq_of_abs_lt {k : ℤ} {x : ℝ} (h : x = k * (2 * π)) (hx : |x| < 2 * π) : x = 0 := by
  rw [h, abs_mul, abs_of_pos two_pi_pos] at hx
  have : k = 0 := Int.abs_lt_one_iff.1
    (by exact_mod_cast lt_of_mul_lt_mul_right (hx.trans_eq (one_mul _).symm) two_pi_pos.le)
  simp [h, this]

/-- The band is injective on the square. -/
theorem injOn_band : InjOn A.band (Icc 0 1) := by
  rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' h
  obtain ⟨⟨hs, hs'⟩, ht, ht'⟩ := Kirby.mem_unitSquare.1 hst
  obtain ⟨-, hu, hu'⟩ := Kirby.mem_unitSquare.1 hst'
  obtain ⟨⟨j, hj⟩, h2, k, hk⟩ := (passTube_eq_iff A.framed _ A.radius_pos A.radius_lt).1 h
  dsimp only at h2 hj hk hs hs' ht ht' hu hu'
  subst h2
  have e1 : A.len * ((1 - s) * (t - t')) = 0 := by
    have e : A.len / 2 * ((1 - s) * (t - t')) = k * (2 * π) := by linear_combination hk
    have hb : |A.len / 2 * ((1 - s) * (t - t'))| < 2 * π := by
      rw [abs_mul, abs_mul, abs_div, abs_two]
      calc |A.len| / 2 * (|1 - s| * |t - t'|) ≤ |A.len| / 2 * (1 * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one)
              (div_nonneg (abs_nonneg _) two_pos.le)
            · exact abs_le.2 ⟨by linarith, by linarith⟩
            · exact abs_le.2 ⟨by linarith, by linarith⟩
        _ < _ := by linarith [A.abs_len, pi_pos]
    linarith [eq_of_abs_lt e hb]
  have e2 : s * (t - t') = 0 := by
    have e : -A.sign * (4 * π / 3) * (s * (t - t')) = j * (2 * π) := by linear_combination hj
    have hb : |-A.sign * (4 * π / 3) * (s * (t - t'))| < 2 * π := by
      have hsg : |-A.sign * (4 * π / 3)| = 4 * π / 3 := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 * π / 3)]
        rcases A.sign_eq with e | e <;> simp [e]
      rw [abs_mul, hsg, abs_mul]
      calc 4 * π / 3 * (|s| * |t - t'|) ≤ 4 * π / 3 * (1 * 1) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one)
              (by positivity)
            · exact abs_le.2 ⟨by linarith, by linarith⟩
            · exact abs_le.2 ⟨by linarith, by linarith⟩
        _ < _ := by linarith [pi_pos]
    have e0 := eq_of_abs_lt e hb
    rcases A.sign_eq with e' | e' <;> rw [e'] at e0 <;> simpa [pi_ne_zero] using e0
  have e3 := (mul_eq_zero.1 e1).resolve_left A.len_ne
  have : t = t' := by nlinarith
  rw [this]

/-- The band meets the knot in its side `0` alone. -/
theorem band_mem_knot_iff {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    A.band p ∈ K.carrier ↔ p.1 = 0 := by
  obtain ⟨s, t⟩ := p
  obtain ⟨⟨hs, -⟩, ht, ht'⟩ := Kirby.mem_unitSquare.1 hp
  dsimp only at hs ht ht' ⊢
  refine ⟨fun h => ?_, ?_⟩
  · rw [Kirby.carrier_knot] at h
    obtain ⟨τ, hτ⟩ := h
    exact (A.depth_eq_zero_of_eq_knot (q := A.bandCoord (s, t)) hs hτ.symm).1
  · rintro rfl
    rw [A.band_zero, A.meridian_eq (A.place_mem ⟨by linarith, by linarith⟩)]
    exact Kirby.knot_mem_carrier K _

variable {P : Knot.Link (𝓡 3) S3 1}

/-- The band meets the parallel in its side `1` alone. -/
theorem band_mem_parallel_iff (hP : ∀ t, P 0 t = A.parallelCurve t) {p : ℝ × ℝ} :
    A.band p ∈ P.carrier ↔ p.1 = 1 := by
  obtain ⟨s, t⟩ := p
  dsimp only
  refine ⟨fun h => ?_, ?_⟩
  · rw [Kirby.carrier_knot] at h
    obtain ⟨τ, hτ⟩ := h
    rw [hP, parallelCurve, band, bandCoord] at hτ
    exact ((passTube_eq_iff A.framed _ A.radius_pos A.radius_lt).1 hτ).2.1.symm
  · rintro rfl
    rw [A.band_one, ← hP]
    exact Kirby.knot_mem_carrier P _

/-- The band joins the knot and the parallel. -/
theorem isBand_band (hP : ∀ t, P 0 t = A.parallelCurve t) : Kirby.IsBand A.band K P := by
  refine ⟨A.contMDiff_band, A.injOn_band, fun p _ => ?_, fun p hp => A.band_mem_knot_iff hp,
    fun p _ => A.band_mem_parallel_iff hP⟩
  refine mfderiv_injective_of_fderiv_coe (A.contMDiff_band.mdifferentiableAt (by simp)) ?_
  rw [show (fun q => (A.band q : E4)) = (fun q => (passTube κ A.tube A.radius q : E4)) ∘
      A.bandCoord from rfl,
    fderiv_comp p ((contDiff_coe_passTube A.framed A.tube A.radius_pos A.radius_lt).differentiable
      (by simp) _) (A.contDiff_bandCoord.differentiable (by simp) p)]
  exact (fderiv_coe_passTube_injective A.framed A.tube A.radius_pos A.radius_lt _).comp
    A.fderiv_bandCoord_injective

/-- The knot misses the parallel. -/
theorem disjoint_knot_parallel (hP : ∀ t, P 0 t = A.parallelCurve t) :
    Disjoint K.carrier P.carrier := by
  rw [disjoint_left]
  intro z hz hz'
  rw [Kirby.carrier_knot] at hz hz'
  obtain ⟨s, rfl⟩ := hz
  obtain ⟨t, ht⟩ := hz'
  exact one_ne_zero (A.depth_eq_zero_of_eq_knot (q := (A.sign * t, 1, _)) zero_le_one
    ((hP t).symm.trans ht)).1

/-- Inside the band the banded arc is in the band. -/
theorem arcAt_mem_band {t : ℝ}
    (h : 2 * A.param t - 1 / 2 ∈ Icc (0 : ℝ) (1 / 3) ∪ Icc (2 / 3 : ℝ) 1) :
    A.arcAt 1 t ∈ A.band '' Icc 0 1 := by
  obtain ⟨y, hy, k, e1, e2⟩ := exists_mem_band h
  have hD := passDepth_mem (2 * A.param t - 1 / 2)
  obtain ⟨j, hj⟩ := A.sign_mul_int k
  refine ⟨(passDepth (2 * A.param t - 1 / 2), (y + 1) / 2), Kirby.mem_unitSquare.2
    ⟨hD, by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  rw [band, bandCoord, arcAt, coord, passTube_eq_iff A.framed _ A.radius_pos A.radius_lt]
  simp only [passTurnAt, passAngleAt]
  exact ⟨⟨-j, by push_cast; rw [e2]; linear_combination -hj⟩, (one_mul _).symm, 0,
    by push_cast; rw [e1]; ring⟩

/-- **The banded knot is a band sum of the knot and the parallel.** -/
theorem isBandSum_banded (hP : ∀ t, P 0 t = A.parallelCurve t) :
    Kirby.IsBandSum A.band K P A.banded := by
  have hcar : A.banded.carrier = range (A.curve 1) := Kirby.carrier_knot A.banded
  refine ⟨A.isBand_band hP, A.disjoint_knot_parallel hP, ?_, ?_, ?_, ?_⟩
  · rw [hcar]
    rintro _ ⟨t, rfl⟩
    have hm := toIcoMod_mem_Ico two_pi_pos A.start t
    rcases le_or_gt (toIcoMod two_pi_pos A.start t) A.stop with hb | hb
    swap
    · rw [A.curve_of_notMem hb]
      exact Or.inl (Or.inl (Kirby.knot_mem_carrier K t))
    rw [A.curve_of_mem hb]
    set τ := toIcoMod two_pi_pos A.start t
    by_cases ho : A.param τ ≤ 1 / 4 ∨ 3 / 4 ≤ A.param τ
    · rw [A.arcAt_eq_meridian (Or.inr (Or.inr ⟨rfl, ho⟩)), A.meridian_eq ⟨hm.1, hb⟩]
      exact Or.inl (Or.inl (Kirby.knot_mem_carrier K τ))
    rw [not_or, not_le, not_le] at ho
    by_cases hmid : 2 * A.param τ - 1 / 2 ∈ Icc (1 / 3 : ℝ) (2 / 3)
    · rw [A.arcAt_middle hmid, ← hP]
      exact Or.inr (Kirby.knot_mem_carrier P _)
    · refine Or.inl (Or.inr (A.arcAt_mem_band ?_))
      rw [mem_Icc, not_and_or, not_le, not_le] at hmid
      exact hmid.imp (fun h => ⟨by linarith [ho.1], h.le⟩) fun h => ⟨h.le, by linarith [ho.2]⟩
  · rw [hcar, Kirby.carrier_knot]
    rintro _ ⟨⟨t, rfl⟩, hne⟩
    have hm := toIcoMod_mem_Ico two_pi_pos A.start t
    refine ⟨t, ?_⟩
    rcases le_or_gt (toIcoMod two_pi_pos A.start t) A.stop with hb | hb
    swap
    · exact A.curve_of_notMem hb
    rw [A.curve_of_mem hb]
    set τ := toIcoMod two_pi_pos A.start t with hτ
    by_cases ho : A.param τ ≤ 1 / 4 ∨ 3 / 4 ≤ A.param τ
    · rw [A.arcAt_eq_meridian (Or.inr (Or.inr ⟨rfl, ho⟩)), A.meridian_eq ⟨hm.1, hb⟩, hτ,
        apply_toIcoMod]
    rw [not_or, not_le, not_le] at ho
    refine absurd ⟨(0, 2 * A.param τ - 1 / 2), ⟨rfl, by linarith [ho.1], by linarith [ho.2]⟩, ?_⟩
      hne
    have e : A.start + (A.stop - A.start) * A.param τ = τ := by
      rw [param, mul_div_cancel₀ _ A.width_pos.ne']
      ring
    rw [A.band_zero, show 1 / 4 + (2 * A.param τ - 1 / 2) / 2 = A.param τ by ring, e,
      A.meridian_eq ⟨hm.1, hb⟩, hτ, apply_toIcoMod]
  · rw [hcar, Kirby.carrier_knot]
    rintro _ ⟨⟨t, rfl⟩, hne⟩
    rw [hP]
    set c := (t - A.sign * A.angle) / (2 * π) with hc
    set w := toIcoMod one_pos 0 c with hw
    have hwm := toIcoMod_mem_Ico one_pos 0 c
    rw [← hw, zero_add] at hwm
    have ht : t = A.sign * A.angle + 2 * π * w + toIcoDiv one_pos 0 c • (2 * π) := by
      have e := toIcoMod_add_toIcoDiv_zsmul one_pos 0 c
      rw [← hw, zsmul_eq_mul, mul_one] at e
      rw [zsmul_eq_mul]
      have e' : c * (2 * π) = t - A.sign * A.angle := div_mul_cancel₀ _ two_pi_pos.ne'
      linear_combination -e' - (2 * π) * e
    rw [ht, A.parallelCurve_periodic.zsmul (toIcoDiv one_pos 0 c)]
    by_cases hmid : w ∈ Icc (1 / 3 : ℝ) (2 / 3)
    · have hv : (w + 1 / 2) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
      refine ⟨A.start + (A.stop - A.start) * ((w + 1 / 2) / 2), ?_⟩
      have hτ := A.toIcoMod_of_mem (A.place_mem hv)
      rw [A.curve_of_mem (hτ.trans_le (A.place_mem hv).2), hτ, A.arcAt_middle]
      · rw [A.param_place]
        ring_nf
      · rw [A.param_place]
        exact ⟨by linarith [hmid.1], by linarith [hmid.2]⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hmid
    refine absurd ?_ hne
    rw [hP, ht, A.parallelCurve_periodic.zsmul (toIcoDiv one_pos 0 c)]
    rcases hmid with h | h
    · refine ⟨(1, (1 - 3 * w) / 2), ⟨rfl, by linarith, by linarith [hwm.1]⟩, ?_⟩
      rw [A.band_one]
      congr 1
      ring
    · refine ⟨(1, (4 - 3 * w) / 2), ⟨rfl, by linarith [hwm.2], by linarith⟩, ?_⟩
      rw [A.band_one, ← A.parallelCurve_periodic]
      congr 1
      ring
  · rw [hcar, disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨⟨s, y⟩, ⟨hs, hy⟩, he⟩
    dsimp only at hs hy
    rcases hs with rfl | rfl
    · have hv : 1 / 4 + y / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      set τ := A.start + (A.stop - A.start) * (1 / 4 + y / 2) with hτ
      rw [A.band_zero, A.meridian_eq (A.place_mem hv), ← hτ] at he
      obtain ⟨h1, h2⟩ := A.banded_eq_knot he.symm
      obtain ⟨k, hk⟩ := (K.injective (he.trans h1)).2
      have e : toIcoMod two_pi_pos A.start t = τ := by
        refine (toIcoMod_eq_iff two_pi_pos).2 ⟨⟨(A.place_mem hv).1,
          (A.place_mem hv).2.trans_lt A.stop_lt⟩, -k, ?_⟩
        rw [zsmul_eq_mul]
        push_cast
        linarith
      rw [e, A.param_place] at h2
      rcases h2 with h2 | h2 | h2
      · linarith [(A.place_mem hv).2, hτ]
      · linarith [hy.1]
      · linarith [hy.2]
    · rw [A.band_one] at he
      obtain ⟨h1, h2⟩ := A.banded_eq_parallel he.symm
      rw [A.curve_of_mem h1.2.le, A.arcAt_middle h2, parallelCurve, parallelCurve] at he
      obtain ⟨⟨j, hj⟩, -⟩ := (passTube_eq_iff A.framed _ A.radius_pos A.radius_lt).1 he
      set w := 2 * A.param (toIcoMod two_pi_pos A.start t) - 1 / 2
      obtain ⟨i, hi⟩ : ∃ i : ℤ, 2 * π * (w + (2 * y - 1) / 3) = i * (2 * π) := by
        rcases A.sign_eq with e | e <;> rw [e] at hj
        · exact ⟨-j, by push_cast; linear_combination -hj⟩
        · exact ⟨j, by linear_combination hj⟩
      have h0 := eq_of_abs_lt hi (by
        rw [abs_mul, abs_of_pos two_pi_pos]
        refine mul_lt_of_lt_one_right two_pi_pos ?_
        rw [abs_lt]
        constructor <;> linarith [h2.1, h2.2, hy.1, hy.2])
      have := (mul_eq_zero.1 h0).resolve_left two_pi_pos.ne'
      linarith [h2.1, hy.1]

/-- A periodic curve has periodic velocity. -/
theorem deriv_periodic {f : ℝ → E4} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := fun x => by
  rw [← deriv_comp_add_const f c x]
  exact congrArg (fun g => deriv g x) (funext hf)

/-- **The banded knot runs along the knot in its direction.** -/
theorem codirected_banded_knot : Kirby.Codirected A.banded K := by
  intro s t hst
  obtain ⟨h1, h2⟩ := A.banded_eq_knot hst
  obtain ⟨k, hk⟩ := (K.injective (h1.symm.trans hst)).2
  refine ⟨1, one_pos, mfderiv_eq_smul_of_deriv_coe ((A.banded.contMDiff 0).mdifferentiableAt
    (by simp)) ((K.contMDiff 0).mdifferentiableAt (by simp)) hst ?_⟩
  rw [one_smul]
  refine (A.deriv_coe_curve_eq (A.deriv_diff_eq_zero ?_)).trans ?_
  · rcases h2 with h2 | h2
    exacts [Or.inr (Or.inl h2.le), Or.inr (Or.inr ⟨rfl, h2⟩)]
  · rw [show s = t + (k : ℤ) * (2 * π) by linarith]
    exact (deriv_periodic (fun x => congrArg Subtype.val (K.periodic 0 x))).int_mul k t

/-- **The banded knot runs along the parallel in its direction.** -/
theorem codirected_banded_parallel (hP : ∀ t, P 0 t = A.parallelCurve t) :
    Kirby.Codirected A.banded P := by
  intro s t hst
  have hst' : A.curve 1 s = A.parallelCurve t := hst.trans (hP t)
  obtain ⟨h1, h2⟩ := A.banded_eq_parallel hst'
  set k := toIcoDiv two_pi_pos A.start s
  set τ := toIcoMod two_pi_pos A.start s with hτ
  set t₀ := A.sign * A.angle + 2 * π * (2 * A.param τ - 1 / 2)
  refine ⟨4 * π / (A.stop - A.start), div_pos (by positivity) A.width_pos,
    mfderiv_eq_smul_of_deriv_coe ((A.banded.contMDiff 0).mdifferentiableAt (by simp))
      ((P.contMDiff 0).mdifferentiableAt (by simp)) hst ?_⟩
  set F := fun q => (passTube κ A.tube A.radius q : E4)
  have hF : ∀ q, HasFDerivAt F (fderiv ℝ F q) q := fun q =>
    ((contDiff_coe_passTube A.framed A.tube A.radius_pos A.radius_lt).differentiable
      (by simp) q).hasFDerivAt
  set w := 2 * A.param τ - 1 / 2
  have hwd : HasDerivAt (fun v : ℝ => 2 * v - 1 / 2) 2 (A.param τ) := by
    simpa using ((hasDerivAt_id (A.param τ)).const_mul 2).sub_const (1 / 2)
  have hc : HasDerivAt (A.coord 1) ((4 * π * A.sign, 0, 0) : ℝ × ℝ × ℝ) (A.param τ) := by
    have ht := (((contDiff_passTurn.differentiable (by simp) w).hasDerivAt.comp (A.param τ)
      hwd).const_mul (A.sign * (2 * π))).const_add A.angle
    have hd := ((contDiff_passDepth.differentiable (by simp) w).hasDerivAt.comp (A.param τ) hwd)
    have ha := (((((contDiff_passAngle.differentiable (by simp) w).hasDerivAt.comp (A.param τ)
      hwd).div_const 2).const_add (1 / 4)).const_mul A.len).const_add A.dir
    rw [deriv_passTurn_of_depth.2 h2] at ht
    rw [deriv_passDepth_eq_zero (Or.inr (passDepth_eq_one_iff.2 h2))] at hd
    rw [deriv_passAngle_of_depth.2 h2] at ha
    exact ((ht.prodMk (hd.prodMk ha)).congr_of_eventuallyEq (Eventually.of_forall fun v => by
      simp [coord, passTurnAt, passAngleAt])).congr_deriv
        (by simp only [zero_mul, zero_div, mul_zero, one_mul, Prod.mk.injEq, and_true]
            ring)
  have hL : HasDerivAt (fun u => (A.curve 1 u : E4))
      (fderiv ℝ F (A.coord 1 (A.param τ))
        ((1 / (A.stop - A.start)) • ((4 * π * A.sign, 0, 0) : ℝ × ℝ × ℝ))) s := by
    have hp : HasDerivAt (fun u => A.param (u - k • (2 * π))) (1 / (A.stop - A.start)) s := by
      have h := (A.deriv_param (s - k • (2 * π))).comp s
        ((hasDerivAt_id' s).sub_const (k • (2 * π)))
      exact h.congr_deriv (mul_one _)
    have hc' : HasDerivAt (A.coord 1) ((4 * π * A.sign, 0, 0) : ℝ × ℝ × ℝ)
        (A.param (s - k • (2 * π))) := hc
    exact ((hF _).comp_hasDerivAt s (hc'.scomp s hp)).congr_of_eventuallyEq
      ((A.eventually_curve_eq h1).fun_comp Subtype.val)
  have hR : HasDerivAt (fun u => (P 0 u : E4))
      (fderiv ℝ F (A.coord 1 (A.param τ)) ((A.sign, 0, 0) : ℝ × ℝ × ℝ)) t₀ := by
    have hl : HasDerivAt (fun u : ℝ => ((A.sign * u, 1, A.dir + A.len / 2) : ℝ × ℝ × ℝ))
        (A.sign, 0, 0) t₀ :=
      ((hasDerivAt_id' t₀).const_mul A.sign |>.congr_deriv (mul_one _)).prodMk
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
    have he : A.coord 1 (A.param τ) = (A.sign * t₀, 1, A.dir + A.len / 2) := by
      simp only [coord, passTurnAt, passAngleAt, passTurn_of_mem h2, passAngle_of_mem h2,
        passDepth_eq_one_iff.2 h2, Prod.mk.injEq, w, t₀]
      exact ⟨by linear_combination -A.angle * A.sign_mul_self, by ring, by ring⟩
    rw [he]
    exact ((hF _).comp_hasDerivAt t₀ hl).congr_of_eventuallyEq
      (Eventually.of_forall fun u => congrArg Subtype.val (hP u))
  obtain ⟨j, hj⟩ : ∃ j : ℤ, t = t₀ + j * (2 * π) := by
    have he : P 0 t = P 0 t₀ := by
      rw [hP, hP, ← hst', A.curve_of_mem h1.2.le, A.arcAt_middle h2]
    obtain ⟨j, hj⟩ := (P.injective he).2
    exact ⟨j, by linarith⟩
  have hPp : deriv (fun u => (P 0 u : E4)) t = deriv (fun u => (P 0 u : E4)) t₀ := by
    rw [hj]
    exact (deriv_periodic (fun x => congrArg Subtype.val (P.periodic 0 x))).int_mul j t₀
  rw [hPp, hR.deriv]
  refine hL.deriv.trans ?_
  rw [← map_smul]
  congr 1
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, and_true]
  ring

end SkeinStructure.NullType.PassArc

end
