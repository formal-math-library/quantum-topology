import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.CrossRatio
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Isosceles
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Walls

/-!
# The volume of an ideal tetrahedron with acute angles

The part of hyperbolic space above the unit sphere and over the triangle with vertices `0` and
`exp (± θ i)` has measure `Λ(θ)`. An ideal tetrahedron over an acute triangle is cut into three
such parts by the vertical planes through the circumcentre, so its measure is the sum of the
Lobachevsky functions of its dihedral angles.

## Main results

* `Canon.UpperHalfSpace3.hyperbolicMeasure_sector`
* `Canon.IdealTetrahedron.hyperbolicMeasure_cell_of_crossRatio`
-/

noncomputable section

open MeasureTheory Set Real Matrix
open scoped ENNReal MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

/-- The points above the unit sphere over the triangle with vertices `0` and `exp (± θ i)`. -/
def sector (θ : ℝ) : Set UpperHalfSpace3 :=
  {p | p.base.re ∈ Ioo 0 (cos θ) ∧
    p.base.im ∈ Ioo (-(p.base.re * tan θ)) (p.base.re * tan θ) ∧
    1 < p.base.re ^ 2 + p.base.im ^ 2 + p.height ^ 2}

theorem measurableSet_sector (θ : ℝ) : MeasurableSet (sector θ) := by
  have hr : Measurable fun P : UpperHalfSpace3 => P.base.re :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean).measurable
  have hi : Measurable fun P : UpperHalfSpace3 => P.base.im :=
    ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_toEuclidean).measurable
  have hh : Measurable fun P : UpperHalfSpace3 => P.height := continuous_height.measurable
  exact (hr measurableSet_Ioo).inter ((MeasurableSet.inter
    (measurableSet_lt (by fun_prop) hi) (measurableSet_lt hi (by fun_prop))).inter
    (measurableSet_lt measurable_const (((hr.pow_const 2).add (hi.pow_const 2)).add
    (hh.pow_const 2))))

/-- The antiderivative of the last integral in the volume of a sector. -/
theorem hasDerivAt_sector_primitive {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) {x : ℝ}
    (hx : x ∈ Ioo 0 (cos θ)) :
    HasDerivAt (fun x => (lobachevsky (arccos x + θ) - lobachevsky (arccos x - θ)) / 2)
      ((log (√(1 - x ^ 2) + x * tan θ) - log (√(1 - x ^ 2) - x * tan θ)) /
        (2 * √(1 - x ^ 2))) x ∧
      x * tan θ < √(1 - x ^ 2) := by
  set h := arccos x with hh
  have hx1 : x < 1 := hx.2.trans_le (cos_le_one _)
  have hx0 : -1 < x := by linarith [hx.1]
  have hlo : θ < h := by
    have := strictAntiOn_arccos ⟨hx0.le, hx1.le⟩ ⟨neg_one_le_cos _, cos_le_one _⟩ hx.2
    rwa [arccos_cos hθ.1.le (by linarith [hθ.2, pi_pos])] at this
  have hhi : h < π / 2 := arccos_lt_pi_div_two.2 hx.1
  have hθc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hp : 0 < sin (h + θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hm : 0 < sin (h - θ) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [hθ.1, pi_pos])
  have hs : √(1 - x ^ 2) = sin h := (sin_arccos x).symm
  have hc : cos h = x := cos_arccos hx0.le hx1.le
  have eP : √(1 - x ^ 2) + x * tan θ = 2 * sin (h + θ) / (2 * cos θ) := by
    rw [hs, sin_add, hc, tan_eq_sin_div_cos]
    field_simp
  have eM : √(1 - x ^ 2) - x * tan θ = 2 * sin (h - θ) / (2 * cos θ) := by
    rw [hs, sin_sub, hc, tan_eq_sin_div_cos]
    field_simp
  refine ⟨?_, by linarith [eM, div_pos (mul_pos two_pos hm) (mul_pos two_pos hθc)]⟩
  have ha := hasDerivAt_arccos hx0.ne' hx1.ne
  have d₁ := (hasDerivAt_lobachevsky_of_sin_ne_zero (θ := h + θ) hp.ne').comp x (ha.add_const θ)
  have d₂ := (hasDerivAt_lobachevsky_of_sin_ne_zero (θ := h - θ) hm.ne').comp x (ha.sub_const θ)
  refine ((d₁.sub d₂).div_const 2).congr_deriv ?_
  rw [eP, eM, log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp
  ring

/-- The part over the triangle `0`, `exp (± θ i)` has measure `Λ(θ)`. -/
theorem hyperbolicMeasure_sector {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    hyperbolicMeasure (sector θ) = ENNReal.ofReal (lobachevsky θ) := by
  set b : ℝ → ℝ := fun x => x * tan θ with hb
  set e := cos θ with he
  have he0 : 0 < e := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  set D : Set (ℝ × ℝ) := {x | x.1 ∈ Ioo 0 e ∧ x.2 ∈ Ioo (-b x.1) (b x.1)} with hD
  have hDm : MeasurableSet D := by
    refine (measurable_fst measurableSet_Ioo).inter ?_
    exact (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  have hlt : ∀ x ∈ Ioo (0 : ℝ) e, 0 ≤ b x ∧ b x < √(1 - x ^ 2) ∧ 0 < 1 - x ^ 2 :=
    fun x hx => ⟨mul_nonneg hx.1.le (tan_nonneg_of_nonneg_of_le_pi_div_two hθ.1.le hθ.2.le),
      (hasDerivAt_sector_primitive hθ hx).2, by nlinarith [hx.1, hx.2, cos_le_one θ]⟩
  have hset : sector θ = {p : UpperHalfSpace3 | (p.base.re, p.base.im) ∈ D ∧
      1 - p.base.re ^ 2 - p.base.im ^ 2 < p.height ^ 2} := by
    ext p
    simp only [sector, hD, hb, he, mem_ofPred_eq, and_assoc]
    exact and_congr_right' (and_congr_right' ⟨fun h => by linarith, fun h => by linarith⟩)
  rw [hset, hyperbolicMeasure_above (f := fun x => 1 - x.1 ^ 2 - x.2 ^ 2) hDm (by fun_prop)
    fun x hx => by
      obtain ⟨h0, h1, h2⟩ := hlt x.1 hx.1
      have hy : |x.2| < √(1 - x.1 ^ 2) := (abs_lt.2 ⟨hx.2.1, hx.2.2⟩).trans h1
      have : |x.2| ^ 2 < √(1 - x.1 ^ 2) ^ 2 := pow_lt_pow_left₀ hy (abs_nonneg _) two_ne_zero
      rw [sq_abs, sq_sqrt h2.le] at this
      linarith]
  rw [← lintegral_indicator hDm, Measure.volume_eq_prod,
    lintegral_prod _ ((by fun_prop : Measurable _).indicator hDm).aemeasurable]
  set F : ℝ → ℝ := fun x => (log (√(1 - x ^ 2) + b x) - log (√(1 - x ^ 2) - b x)) /
    (2 * √(1 - x ^ 2))
  have hinner : ∀ x, ∫⁻ y, D.indicator
      (fun x : ℝ × ℝ => ENNReal.ofReal (2 * (1 - x.1 ^ 2 - x.2 ^ 2))⁻¹) (x, y) =
      (Ioo (0 : ℝ) e).indicator (fun x => ENNReal.ofReal (F x)) x := by
    intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) e
    · obtain ⟨h0, h1, h2⟩ := hlt x hx
      rw [Set.indicator_of_mem hx, ← lintegral_Ioo_inv_two_mul_sub_sq h0 h1,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ioo (-b x) (b x)
      · rw [Set.indicator_of_mem (show (x, y) ∈ D from ⟨hx, hy⟩), Set.indicator_of_mem hy,
          sq_sqrt h2.le]
      · rw [Set.indicator_of_notMem (fun h : (x, y) ∈ D => hy h.2), Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hx]
      exact lintegral_eq_zero_of_ae_eq_zero
        (.of_forall fun y => Set.indicator_of_notMem (fun h => hx h.1) _)
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo]
  set Φ : ℝ → ℝ := fun x => (lobachevsky (arccos x + θ) - lobachevsky (arccos x - θ)) / 2
  have hLc : Continuous lobachevsky :=
    continuous_lobachevsky
  have hΦc : ContinuousOn Φ (Icc 0 e) := by
    have := continuous_arccos
    exact Continuous.continuousOn (by fun_prop)
  have hΦd : ∀ x ∈ Ioo (0 : ℝ) e, HasDerivAt Φ (F x) x := fun x hx =>
    (hasDerivAt_sector_primitive hθ hx).1
  have hFpos : ∀ x ∈ Ioo (0 : ℝ) e, 0 ≤ F x := by
    intro x hx
    obtain ⟨h0, h1, -⟩ := hlt x hx
    exact div_nonneg (sub_nonneg.2 (log_le_log (by linarith) (by linarith))) (by positivity)
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hΦc hΦd hFpos
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hFpos)), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le he0.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he0.le hΦc hΦd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le he0.le).2 hint)]
  congr 1
  have e1 : arccos e = θ := arccos_cos hθ.1.le (by linarith [hθ.2, pi_pos])
  simp only [Φ, e1, arccos_zero, sub_self, show lobachevsky 0 = 0 by simp [lobachevsky],
    show θ + θ = 2 * θ by ring, lobachevsky_two_mul, sub_zero]
  have h2 := lobachevsky_pi_sub (π / 2 - θ)
  rw [show π - (π / 2 - θ) = π / 2 + θ by ring] at h2
  rw [add_comm θ (π / 2)]
  linarith

/-- Vertical planes are null. -/
theorem hyperbolicMeasure_verticalPlane {d : ℂ} (hd : d ≠ 0) (c : ℝ) :
    hyperbolicMeasure {p : UpperHalfSpace3 | (p.base * conj d).im = c} = 0 := by
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    d.re • EuclideanSpace.proj (1 : Fin 3) - d.im • EuclideanSpace.proj (0 : Fin 3)
  have hw : L !₂[-d.im, d.re, 0] ≠ 0 := by
    simp [L]
    intro h
    exact hd (Complex.normSq_eq_zero.1 (by rw [Complex.normSq_apply]; linarith))
  have hset : {p : UpperHalfSpace3 | (p.base * conj d).im = c} =
      toEuclidean ⁻¹' {v | L v = c} := by
    ext p
    simp [L, toEuclidean]
    constructor <;> intro h <;> linarith
  rw [hset, hyperbolicMeasure_apply
    ((isClosed_eq L.continuous continuous_const).preimage continuous_toEuclidean).measurableSet]
  refine setLIntegral_measure_zero _ _
    (measure_mono_null ?_ (IdealTetrahedron.volume_level_eq_zero L hw c))
  rintro _ ⟨p, hp, rfl⟩
  exact hp

end Canon.UpperHalfSpace3

namespace Canon.IdealTetrahedron

open UpperHalfSpace3

variable {v : Fin 4 → Fin 2 → ℂ}

/-- Renumbering the vertices does not change the cell. -/
theorem cell_comp_perm (v : Fin 4 → Fin 2 → ℂ) (σ : Equiv.Perm (Fin 4)) :
    cell (v ∘ σ) = cell v := by
  have key : ∀ w : Fin 4 → ℝ, nullSum (v ∘ σ) w = nullSum v (w ∘ σ.symm) := fun w => by
    simp only [nullSum, Function.comp_apply]
    rw [← Equiv.sum_comp σ fun k => w (σ.symm k) • vecMulVec (v k) (star (v k))]
    simp
  ext P
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w ∘ σ.symm, fun k => hw _, congrArg formPoint (key w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w ∘ σ, fun k => hw _, congrArg formPoint ((key _).trans ?_)⟩
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- Moving the vertices by a special linear matrix and rescaling them does not change the measure
of the cell. -/
theorem hyperbolicMeasure_cell_smul_mulVec (hv : IsIndependent v) (g : SL(2, ℂ)) {c : Fin 4 → ℂ}
    (hc : ∀ k, c k ≠ 0) :
    hyperbolicMeasure (cell fun k => c k • ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v k)) =
      hyperbolicMeasure (cell v) := by
  have hcpos : ∀ k, 0 < Complex.normSq (c k) := fun k => Complex.normSq_pos.2 (hc k)
  have hpt : ∀ w : Fin 4 → ℝ, (∀ k, 0 < w k) →
      formPoint (nullSum (fun k => c k • ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v k)) w) =
        g • formPoint (nullSum v fun k => Complex.normSq (c k) * w k) := by
    intro w hw
    have hu : ∀ k, 0 < Complex.normSq (c k) * w k := fun k => mul_pos (hcpos k) (hw k)
    obtain ⟨h1, h2⟩ := nullSum_pos (fun k => (hu k).le) (hu 0) (hu 1)
      (sub_ne_zero.1 (vecDet_ne_zero hv (show (0 : Fin 4) ≠ 1 by decide)))
    rw [nullSum_smul_vectors, nullSum_mulVec, formPoint_congr g (isHermitian_nullSum _ _) h1 h2]
  have hset : cell (fun k => c k • ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v k)) =
      (fun x => g⁻¹ • x) ⁻¹' cell v := by
    ext P
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨_, fun k => mul_pos (hcpos k) (hw k), ?_⟩
      show _ = g⁻¹ • formPoint _
      rw [hpt w hw, inv_smul_smul]
    · rintro ⟨u, hu, hP⟩
      refine ⟨fun k => u k / Complex.normSq (c k), fun k => div_pos (hu k) (hcpos k), ?_⟩
      show formPoint _ = P
      rw [hpt _ fun k => div_pos (hu k) (hcpos k)]
      simp only [mul_div_cancel₀ _ (hcpos _).ne']
      rw [← smul_inv_smul g P]
      exact congrArg _ hP
  rw [hset]
  exact (measurePreserving_smul g⁻¹).measure_preimage (isOpen_cell hv).measurableSet.nullMeasurableSet

/-- The vertices on the unit circle of the triangle with angles `θ 1`, `θ 2`, `θ 0`. -/
def circleTriangle (θ : Fin 3 → ℝ) : Fin 3 → ℂ :=
  ![1, Complex.exp (2 * θ 0 * Complex.I), Complex.exp (-(2 * θ 2 * Complex.I))]

/-- The directions of the middles of the sides of `circleTriangle`. -/
def middle (θ : Fin 3 → ℝ) : Fin 3 → ℝ := ![θ 0, 2 * θ 0 + θ 1, -θ 2]

variable {θ : Fin 3 → ℝ}

/-- The ends of a side, seen from its middle. -/
theorem circleTriangle_eq (hsum : θ 0 + θ 1 + θ 2 = π) (j : Fin 3) :
    circleTriangle θ j = Complex.exp (middle θ j * Complex.I) * Complex.exp (-(θ j * Complex.I)) ∧
      circleTriangle θ (j + 1) =
        Complex.exp (middle θ j * Complex.I) * Complex.exp (θ j * Complex.I) := by
  have hs : (θ 0 : ℂ) + θ 1 + θ 2 = π := by exact_mod_cast hsum
  have h2 : Complex.exp (-(2 * θ 2 * Complex.I)) =
      Complex.exp ((2 * θ 0 + 2 * θ 1) * Complex.I) := by
    rw [← mul_one (Complex.exp (-(2 * θ 2 * Complex.I))), ← Complex.exp_two_pi_mul_I,
      ← Complex.exp_add]
    congr 1
    linear_combination (-2 * Complex.I) * hs
  fin_cases j <;> constructor <;>
    simp [circleTriangle, middle, ← Complex.exp_add] <;>
    first
      | (rw [h2]; congr 1; ring1)
      | (congr 1; ring1)

/-- The barycentre with weights `s`. -/
def bary (θ : Fin 3 → ℝ) (s : Fin 3 → ℝ) : ℂ := ∑ k, (s k : ℂ) * circleTriangle θ k

theorem normSq_circleTriangle (θ : Fin 3 → ℝ) (k : Fin 3) :
    Complex.normSq (circleTriangle θ k) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  fin_cases k <;>
    simp [circleTriangle, Complex.norm_exp]

/-- The area function of the triangle, twice. -/
def twiceArea (θ : Fin 3 → ℝ) : ℝ :=
  (conj (circleTriangle θ 1 - circleTriangle θ 0) *
    (circleTriangle θ 2 - circleTriangle θ 0)).im

theorem twiceArea_eq (hsum : θ 0 + θ 1 + θ 2 = π) :
    twiceArea θ = sin (2 * θ 0) + sin (2 * θ 1) + sin (2 * θ 2) := by
  have e : 2 * θ 1 = 2 * π - (2 * θ 0 + 2 * θ 2) := by linarith
  rw [e, sin_two_pi_sub, twiceArea]
  simp [circleTriangle, Complex.exp_re, Complex.exp_im, sin_add]
  ring

/-- The triangle has positive area. -/
theorem twiceArea_pos (hθ : ∀ j, θ j ∈ Ioo 0 π) (hsum : θ 0 + θ 1 + θ 2 = π) :
    0 < twiceArea θ := by
  have hs : ∀ j, 0 < sin (θ j) := fun j => sin_pos_of_pos_of_lt_pi (hθ j).1 (hθ j).2
  have e : twiceArea θ = 4 * sin (θ 0) * sin (θ 1) * sin (θ 2) := by
    rw [twiceArea_eq hsum, show θ 2 = π - (θ 0 + θ 1) by linarith, sin_two_mul, sin_two_mul,
      sin_two_mul, sin_pi_sub, cos_pi_sub, sin_add, cos_add]
    linear_combination (-2 * sin (θ 1) * cos (θ 1)) * sin_sq_add_cos_sq (θ 0) +
      (-2 * sin (θ 0) * cos (θ 0)) * sin_sq_add_cos_sq (θ 1)
  rw [e]
  exact mul_pos (mul_pos (mul_pos four_pos (hs 0)) (hs 1)) (hs 2)

/-- The barycentric weights of the circumcentre. -/
def centre (θ : Fin 3 → ℝ) (k : Fin 3) : ℝ := sin (2 * θ (k + 1)) / twiceArea θ

theorem sum_centre (hsum : θ 0 + θ 1 + θ 2 = π) (hA : twiceArea θ ≠ 0) :
    ∑ k, centre θ k = 1 ∧ bary θ (centre θ) = 0 := by
  refine ⟨?_, ?_⟩
  · simp [centre, Fin.sum_univ_three]
    field_simp
    rw [twiceArea_eq hsum]
    ring
  · have e : 2 * θ 1 = 2 * π - (2 * θ 0 + 2 * θ 2) := by linarith
    have e1 : sin (2 * θ 1) = -(sin (2 * θ 0) * cos (2 * θ 2) + cos (2 * θ 0) * sin (2 * θ 2)) := by
      rw [e, sin_two_pi_sub, sin_add]
    simp [bary, centre, Fin.sum_univ_three, -Complex.ofReal_sin]
    rw [e1]
    have hA' : (twiceArea θ : ℂ) ≠ 0 := by exact_mod_cast hA
    field_simp
    apply Complex.ext <;>
      simp [circleTriangle, Complex.exp_re, Complex.exp_im, -Complex.ofReal_sin,
        -Complex.ofReal_cos] <;> ring

theorem centre_props (hθ : ∀ j, θ j ∈ Ioo 0 (π / 2)) (hsum : θ 0 + θ 1 + θ 2 = π) :
    0 < twiceArea θ ∧ (∀ k, 0 < centre θ k) ∧ ∑ k, centre θ k = 1 ∧ bary θ (centre θ) = 0 := by
  have hs : ∀ j, 0 < sin (2 * θ j) := fun j =>
    sin_pos_of_pos_of_lt_pi (by linarith [(hθ j).1]) (by linarith [(hθ j).2])
  have hA : 0 < twiceArea θ := by rw [twiceArea_eq hsum]; linarith [hs 0, hs 1, hs 2]
  exact ⟨hA, fun k => div_pos (hs _) hA, sum_centre hsum hA.ne'⟩

/-- Barycentric weights are unique. -/
theorem weights_eq_of_bary (hA : twiceArea θ ≠ 0) {s s' : Fin 3 → ℝ}
    (hs : ∑ k, s k = ∑ k, s' k) (hb : bary θ s = bary θ s') : s = s' := by
  set q := circleTriangle θ
  simp [Fin.sum_univ_three] at hs
  have h : ((s 1 - s' 1 : ℝ) : ℂ) * (q 1 - q 0) + ((s 2 - s' 2 : ℝ) : ℂ) * (q 2 - q 0) = 0 := by
    have hs' : (s 0 : ℂ) + s 1 + s 2 = s' 0 + s' 1 + s' 2 := by exact_mod_cast hs
    simp only [bary, Fin.sum_univ_three] at hb
    push_cast
    linear_combination hb - q 0 * hs'
  have e2 := congrArg (fun z => (conj (q 1 - q 0) * z).im) h
  have e1 := congrArg (fun z => (conj (q 2 - q 0) * z).im) h
  simp only [mul_zero, Complex.zero_im] at e1 e2
  have k2 : (s 2 - s' 2) * twiceArea θ = 0 := by
    rw [← e2, twiceArea]
    simp
    ring
  have k1 : (s 1 - s' 1) * twiceArea θ = 0 := by
    rw [← neg_eq_zero, ← e1, twiceArea]
    simp
    ring
  have h2 := sub_eq_zero.1 ((mul_eq_zero.1 k2).resolve_right hA)
  have h1 := sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_right hA)
  funext k
  fin_cases k
  · show s 0 = s' 0
    linarith
  · exact h1
  · exact h2

/-- The cell over an inscribed triangle: the points over it above the unit sphere. -/
theorem mem_cell_circleTriangle_iff (P : UpperHalfSpace3) :
    P ∈ cell (finiteVertices (circleTriangle θ)) ↔
      ∃ s : Fin 3 → ℝ, (∀ k, 0 < s k) ∧ ∑ k, s k = 1 ∧ bary θ s = P.base ∧
        1 < Complex.normSq P.base + P.height ^ 2 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, h2⟩ := nullSum_finiteVertices_pos (circleTriangle θ) hw
    set M := nullSum (finiteVertices (circleTriangle θ)) w
    set C := w 1 + w 2 + w 3
    have hC : 0 < C := by linarith [hw 1, hw 2, hw 3]
    have hn : ∀ k, circleTriangle θ k * conj (circleTriangle θ k) = 1 := fun k => by
      rw [Complex.mul_conj, normSq_circleTriangle, Complex.ofReal_one]
    have e11 : M 1 1 = (C : ℂ) := by
      simp [M, C, nullSum_apply, finiteVertices, Fin.sum_univ_four]
    have e00 : M 0 0 = ((w 0 + C : ℝ) : ℂ) := by
      simp [M, C, nullSum_apply, finiteVertices, Fin.sum_univ_four, hn]
      ring
    have e01 : M 0 1 = bary θ ![w 1, w 2, w 3] := by
      simp [M, bary, nullSum_apply, finiteVertices, Fin.sum_univ_four, Fin.sum_univ_three]
    have e10 : M 1 0 = conj (M 0 1) := ((isHermitian_nullSum _ w).apply 1 0).symm
    have edet : M.det.re = (w 0 + C) * C - Complex.normSq (M 0 1) := by
      rw [det_fin_two, e00, e11, e10, Complex.mul_conj]
      simp
    have hbase := formPoint_base h1 h2
    have hh := formPoint_height h1 h2
    rw [e11, Complex.ofReal_re] at hbase hh
    refine ⟨fun k => ![w 1, w 2, w 3] k / C,
      fun k => div_pos (by fin_cases k <;> simp <;> exact hw _) hC,
      by simp [Fin.sum_univ_three, ← add_div]; exact div_self hC.ne', ?_, ?_⟩
    · rw [hbase, e01]
      simp [bary, Fin.sum_univ_three]
      ring
    · show 1 < _
      rw [hbase, hh, Complex.normSq_div, Complex.normSq_ofReal, div_pow, sq_sqrt h2.le, edet,
        ← sq, ← add_div, lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos (hw 0) hC]
  · rintro ⟨s, hs, hsum, hb, hsph⟩
    refine ⟨![Complex.normSq P.base + P.height ^ 2 - 1, s 0, s 1, s 2],
      fun k => by fin_cases k <;> simp [hs, hsph], formPoint_eq_of_eq_smul P.height_pos ?_⟩
    have ht : (P.height : ℂ) ≠ 0 := by exact_mod_cast P.height_pos.ne'
    rw [show P.height • P.toHermitian = (P.height : ℂ) • P.toHermitian from by ext a b; simp,
      toHermitian, smul_smul, mul_inv_cancel₀ ht, one_smul]
    have hn : ∀ k, circleTriangle θ k * conj (circleTriangle θ k) = 1 := fun k => by
      rw [Complex.mul_conj, normSq_circleTriangle, Complex.ofReal_one]
    simp [Fin.sum_univ_three] at hsum
    have hsum' : (s 0 : ℂ) + s 1 + s 2 = 1 := by exact_mod_cast hsum
    have hb' := congrArg conj hb
    simp [bary, Fin.sum_univ_three] at hb hb'
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [nullSum_apply, finiteVertices, Fin.sum_univ_four, hn, ← Complex.mul_conj] <;>
      first
        | linear_combination hsum'
        | linear_combination hb
        | linear_combination hb'

/-- The part above the unit sphere over the triangle with vertices `0` and `exp ((μ ± t) i)`. -/
def rotatedSector (μ t : ℝ) : Set UpperHalfSpace3 :=
  (fun P => dilationMatrix (Units.mk0 (Complex.exp (-(μ / 2 * Complex.I)))
    (Complex.exp_ne_zero _)) • P) ⁻¹' sector t

theorem measurableSet_rotatedSector (μ t : ℝ) : MeasurableSet (rotatedSector μ t) :=
  (measurePreserving_smul _).measurable (measurableSet_sector _)

theorem hyperbolicMeasure_rotatedSector (μ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    hyperbolicMeasure (rotatedSector μ t) = ENNReal.ofReal (lobachevsky t) :=
  ((measurePreserving_smul _).measure_preimage
    (measurableSet_sector _).nullMeasurableSet).trans (hyperbolicMeasure_sector ht)

/-- A rotated sector lies over the triangle with vertices `0` and the ends of its chord. -/
theorem mem_rotatedSector_iff {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) (μ : ℝ) (P : UpperHalfSpace3) :
    P ∈ rotatedSector μ t ↔ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧
      P.base = x * (Complex.exp (μ * Complex.I) * Complex.exp (-(t * Complex.I))) +
        y * (Complex.exp (μ * Complex.I) * Complex.exp (t * Complex.I)) ∧
      1 < Complex.normSq P.base + P.height ^ 2 := by
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  set m := Complex.exp (μ * Complex.I) with hm
  have hm0 : m ≠ 0 := Complex.exp_ne_zero _
  set a := Units.mk0 (Complex.exp (-(μ / 2 * Complex.I))) (Complex.exp_ne_zero _)
  have hbase : (dilationMatrix a • P).base = P.base / m := by
    rw [dilationMatrix_smul_base, Units.val_mk0, ← Complex.exp_nat_mul,
      div_eq_inv_mul (a := P.base), hm, ← Complex.exp_neg]
    congr 2
    push_cast
    ring
  have hheight : (dilationMatrix a • P).height = P.height := by
    rw [dilationMatrix_smul_height, Units.val_mk0, Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  have hnorm : (P.base / m).re ^ 2 + (P.base / m).im ^ 2 = Complex.normSq P.base := by
    rw [← div_one (Complex.normSq P.base), ← show Complex.normSq m = 1 by
        rw [hm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow],
      ← Complex.normSq_div, Complex.normSq_apply, sq, sq]
  have he : Complex.exp (t * Complex.I) = cos (t) + sin (t) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he' : Complex.exp (-(t * Complex.I)) = cos (t) - sin (t) * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  change dilationMatrix a • P ∈ sector (t) ↔ _
  simp only [sector, mem_ofPred_eq, mem_Ioo, hbase, hheight, hnorm]
  rw [he, he']
  set X := (P.base / m).re with hX
  set Y := (P.base / m).im with hY
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    rw [tan_eq_sin_div_cos] at h3 h4
    have h3' : 0 < X / cos (t) + Y / sin (t) := by
      have : 0 < (Y + X * (sin (t) / cos (t))) / sin (t) := div_pos (by linarith) hs
      field_simp at this ⊢
      linarith
    have h4' : 0 < X / cos (t) - Y / sin (t) := by
      have : 0 < (X * (sin (t) / cos (t)) - Y) / sin (t) := div_pos (by linarith) hs
      field_simp at this ⊢
      linarith
    refine ⟨(X / cos (t) - Y / sin (t)) / 2, (X / cos (t) + Y / sin (t)) / 2,
      by linarith, by linarith, ?_, ?_, h5⟩
    · rw [show (X / cos (t) - Y / sin (t)) / 2 + (X / cos (t) + Y / sin (t)) / 2 =
        X / cos (t) by ring, div_lt_one hc]
      exact h2
    · have e : P.base / m = (X : ℂ) + Y * Complex.I := (Complex.re_add_im _).symm
      rw [div_eq_iff hm0] at e
      rw [e]
      have hc' : (cos (t) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hs' : (sin (t) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]
      field_simp
      ring
  · rintro ⟨x, y, hx, hy, hxy, e, h5⟩
    have e' : P.base / m = (((x + y) * cos (t) : ℝ) : ℂ) +
        (((y - x) * sin (t) : ℝ) : ℂ) * Complex.I := by
      rw [div_eq_iff hm0, e]
      push_cast
      ring
    have eX : X = (x + y) * cos (t) := by
      simp [hX, e', -Complex.ofReal_cos, -Complex.ofReal_sin]
    have eY : Y = (y - x) * sin (t) := by
      simp [hY, e', -Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [eX, eY, tan_eq_sin_div_cos,
      show (x + y) * cos (t) * (sin (t) / cos (t)) = (x + y) * sin (t) by field_simp]
    exact ⟨⟨by positivity, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, h5⟩

/-- The part of the cell over the triangle of the centre and one side. -/
def piece (θ : Fin 3 → ℝ) (j : Fin 3) : Set UpperHalfSpace3 :=
  rotatedSector (middle θ j) (θ j)

/-- A piece consists of the points of the cell with the strictly smallest weight, relative to
that of the centre, at the vertex off its side. -/
theorem mem_piece_iff {j : Fin 3} (hθ : θ j ∈ Ioo 0 (π / 2)) (hsum : θ 0 + θ 1 + θ 2 = π)
    (P : UpperHalfSpace3) :
    P ∈ piece θ j ↔ ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x + y < 1 ∧
      P.base = x * circleTriangle θ j + y * circleTriangle θ (j + 1) ∧
      1 < Complex.normSq P.base + P.height ^ 2 := by
  obtain ⟨hj, hj'⟩ := circleTriangle_eq hsum j
  rw [hj, hj']
  exact mem_rotatedSector_iff hθ _ P

/-- The weights of a point of a piece. -/
theorem exists_weights_of_mem_piece (hθ : ∀ j, θ j ∈ Ioo 0 (π / 2))
    (hsum : θ 0 + θ 1 + θ 2 = π) {j : Fin 3} {P : UpperHalfSpace3} (hP : P ∈ piece θ j) :
    ∃ s : Fin 3 → ℝ, (∀ k, 0 < s k) ∧ ∑ k, s k = 1 ∧ bary θ s = P.base ∧
      1 < Complex.normSq P.base + P.height ^ 2 ∧
      s (j + 2) / centre θ (j + 2) < s j / centre θ j ∧
      s (j + 2) / centre θ (j + 2) < s (j + 1) / centre θ (j + 1) := by
  obtain ⟨x, y, hx, hy, hxy, e, h5⟩ := (mem_piece_iff (hθ j) hsum P).1 hP
  obtain ⟨-, hβ, hβ1, hβ0⟩ := centre_props hθ hsum
  set r := 1 - x - y
  have hr : 0 < r := by simp [r]; linarith
  refine ⟨fun k => r * centre θ k + ((if k = j then x else 0) + if k = j + 1 then y else 0),
    fun k => add_pos_of_pos_of_nonneg (mul_pos hr (hβ k))
      (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)), ?_, ?_, h5, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hβ1, Finset.sum_add_distrib]
    simp [r]
  · rw [e]
    simp only [bary, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    rw [show ∑ k, (centre θ k : ℂ) * circleTriangle θ k = 0 from hβ0]
    simp [ite_mul, apply_ite ((↑) : ℝ → ℂ)]
  · have hne : ∀ j : Fin 3, j + 2 ≠ j ∧ j + 2 ≠ j + 1 ∧ j ≠ j + 1 := by decide
    obtain ⟨n1, n2, n3⟩ := hne j
    simp only [n1, n2, n3, n3.symm, ↓reduceIte, add_zero, zero_add,
      mul_div_assoc, add_div, div_self (hβ _).ne', mul_one]
    exact ⟨by linarith [div_pos hx (hβ j)], by linarith [div_pos hy (hβ (j + 1))]⟩

/-- Different pieces are disjoint. -/
theorem disjoint_piece (hθ : ∀ j, θ j ∈ Ioo 0 (π / 2)) (hsum : θ 0 + θ 1 + θ 2 = π) :
    Pairwise fun i j => Disjoint (piece θ i) (piece θ j) := by
  refine fun i j hij => Set.disjoint_left.2 fun P hi hj => hij ?_
  obtain ⟨s, -, h1, hb, -, a1, a2⟩ := exists_weights_of_mem_piece hθ hsum hi
  obtain ⟨s', -, h1', hb', -, b1, b2⟩ := exists_weights_of_mem_piece hθ hsum hj
  obtain rfl := weights_eq_of_bary (centre_props hθ hsum).1.ne' (h1.trans h1'.symm)
    (hb.trans hb'.symm)
  have h3 : ∀ i j : Fin 3, j = i ∨ j + 2 = i ∨ j + 2 = i + 1 := by decide
  have h4 : ∀ i j : Fin 3, i = j ∨ i + 2 = j ∨ i + 2 = j + 1 := by decide
  rcases h3 i j with h | h | h
  · exact h.symm
  all_goals rcases h4 i j with h' | h' | h'
  all_goals first
    | exact h'
    | (rw [h] at b1 b2; rw [h'] at a1 a2; linarith)

/-- The cell is the union of the pieces up to three planes. -/
theorem cell_diff_pieces_subset (hθ : ∀ j, θ j ∈ Ioo 0 (π / 2)) (hsum : θ 0 + θ 1 + θ 2 = π) :
    cell (finiteVertices (circleTriangle θ)) \ ⋃ j, piece θ j ⊆
      ⋃ k, {P : UpperHalfSpace3 | (P.base * conj (circleTriangle θ k)).im = 0} := by
  rintro P ⟨hP, hnot⟩
  obtain ⟨s, hs, hs1, hb, h5⟩ := (mem_cell_circleTriangle_iff P).1 hP
  obtain ⟨-, hβ, hβ1, hβ0⟩ := centre_props hθ hsum
  simp only [mem_iUnion, not_exists] at hnot
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun k => s k / centre θ k)
    Finset.univ_nonempty
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, j + 2 = m := ⟨m + 1, by have := (by decide : ∀ m : Fin 3, m + 1 + 2 = m); exact this m⟩
  set r := s (j + 2) / centre θ (j + 2)
  have hr : 0 < r := div_pos (hs _) (hβ _)
  have hle : ∀ k, r * centre θ k ≤ s k := fun k => (le_div_iff₀ (hβ k)).1 (hm k (Finset.mem_univ k))
  have hcyc : ∀ (f : Fin 3 → ℂ), ∑ k, f k = f j + f (j + 1) + f (j + 2) := fun f => by
    rw [Fin.sum_univ_three]; fin_cases j <;> simp <;> ring
  have hcycR : ∀ (f : Fin 3 → ℝ), ∑ k, f k = f j + f (j + 1) + f (j + 2) := fun f => by
    rw [Fin.sum_univ_three]; fin_cases j <;> simp <;> ring
  have hz : P.base = ((s j - r * centre θ j : ℝ) : ℂ) * circleTriangle θ j +
      ((s (j + 1) - r * centre θ (j + 1) : ℝ) : ℂ) * circleTriangle θ (j + 1) := by
    have e0 := hcyc fun k => (centre θ k : ℂ) * circleTriangle θ k
    have e1 := hcyc fun k => (s k : ℂ) * circleTriangle θ k
    rw [show ∑ k, (centre θ k : ℂ) * circleTriangle θ k = 0 from hβ0] at e0
    rw [show ∑ k, (s k : ℂ) * circleTriangle θ k = P.base from hb] at e1
    have e2 : ((r * centre θ (j + 2) : ℝ) : ℂ) = s (j + 2) := by
      rw [div_mul_cancel₀ _ (hβ _).ne']
    push_cast at e2 ⊢
    linear_combination e1 - (r : ℂ) * e0 - circleTriangle θ (j + 2) * e2
  rcases (hle j).lt_or_eq with hx | hx
  · rcases (hle (j + 1)).lt_or_eq with hy | hy
    · refine absurd ((mem_piece_iff (hθ j) hsum P).2 ⟨_, _, sub_pos.2 hx, sub_pos.2 hy, ?_, hz, h5⟩)
        (hnot j)
      have e2 : r * centre θ (j + 2) = s (j + 2) := div_mul_cancel₀ _ (hβ _).ne'
      rw [hcycR] at hs1 hβ1
      nlinarith
    · refine mem_iUnion.2 ⟨j, ?_⟩
      rw [hy] at hz
      simp only [sub_self, Complex.ofReal_zero, zero_mul, add_zero] at hz
      simp only [mem_ofPred_eq, hz, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
        Complex.ofReal_im]
  · refine mem_iUnion.2 ⟨j + 1, ?_⟩
    rw [hx] at hz
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add] at hz
    simp only [mem_ofPred_eq, hz, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_im]

/-- The measure of the cell over an acute triangle inscribed in the unit circle. -/
theorem hyperbolicMeasure_cell_circleTriangle (hθ : ∀ j, θ j ∈ Ioo 0 (π / 2))
    (hsum : θ 0 + θ 1 + θ 2 = π) :
    hyperbolicMeasure (cell (finiteVertices (circleTriangle θ))) =
      ENNReal.ofReal (lobachevsky (θ 0) + lobachevsky (θ 1) + lobachevsky (θ 2)) := by
  have hsub : ⋃ j, piece θ j ⊆ cell (finiteVertices (circleTriangle θ)) :=
    iUnion_subset fun j P hP => by
      obtain ⟨s, h1, h2, h3, h4, -⟩ := exists_weights_of_mem_piece hθ hsum hP
      exact (mem_cell_circleTriangle_iff P).2 ⟨s, h1, h2, h3, h4⟩
  have hnull : hyperbolicMeasure
      (cell (finiteVertices (circleTriangle θ)) \ ⋃ j, piece θ j) = 0 :=
    measure_mono_null (cell_diff_pieces_subset hθ hsum) (measure_iUnion_null fun k =>
      hyperbolicMeasure_verticalPlane (fun h => by simpa [h] using normSq_circleTriangle θ k) 0)
  rw [← measure_eq_measure_of_null_sdiff hsub hnull,
    measure_iUnion (disjoint_piece hθ hsum) (fun j => measurableSet_rotatedSector _ _), tsum_fintype,
    Fin.sum_univ_three]
  have hp : ∀ j, hyperbolicMeasure (piece θ j) = ENNReal.ofReal (lobachevsky (θ j)) := fun j =>
    hyperbolicMeasure_rotatedSector _ (hθ j)
  have hpos : ∀ j, 0 ≤ lobachevsky (θ j) := fun j => (lobachevsky_pos (hθ j).1 (hθ j).2).le
  rw [hp, hp, hp, ← ENNReal.ofReal_add (hpos 0) (hpos 1),
    ← ENNReal.ofReal_add (add_nonneg (hpos 0) (hpos 1)) (hpos 2)]

/-- The arguments at the vertices of the triangle `0`, `1`, `z` are positive with sum `π`. -/
theorem arg_triangle {z : ℂ} (him : 0 < z.im) :
    0 < z.arg ∧ 0 < (1 / (1 - z)).arg ∧ 0 < (1 - 1 / z).arg ∧
      (1 / (1 - z)).arg = -(1 - z).arg ∧ z.arg + (1 / (1 - z)).arg + (1 - 1 / z).arg = π := by
  set A := z.arg with hA
  set B := -(1 - z).arg with hB
  have hz0 : z ≠ 0 := fun h => by simp [h] at him
  have hz1 : 1 - z ≠ 0 := fun h => him.ne' (by simpa using congrArg Complex.im h)
  have hA0 : 0 < A := (Complex.arg_nonneg_iff.2 him.le).lt_of_ne fun h =>
    him.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
  have hA1 : A < π := (Complex.arg_le_pi z).lt_of_ne fun h =>
    him.ne' (Complex.arg_eq_pi_iff.1 h).2
  have hB0 : 0 < B := neg_pos.2 (Complex.arg_neg_iff.2 (by simpa using him))
  have hB1 : B < π := neg_lt.1 (Complex.neg_pi_lt_arg _)
  have eB : (1 / (1 - z)).arg = B := by
    rw [one_div, Complex.arg_inv, if_neg, hB]
    intro h
    rw [hB, h] at hB0
    linarith [pi_pos]
  have hsin : 0 < sin (A + B) := by
    have e : ‖z‖ * ‖1 - z‖ * sin (A + B) = z.im := by
      have e1r : ‖1 - z‖ * cos B = 1 - z.re := by
        rw [hB, cos_neg, Complex.norm_mul_cos_arg]; simp
      have e1i : ‖1 - z‖ * sin B = z.im := by
        rw [hB, sin_neg, mul_neg, Complex.norm_mul_sin_arg]; simp
      rw [sin_add]
      linear_combination (‖1 - z‖ * cos B) * Complex.norm_mul_sin_arg z + z.im * e1r +
        (‖1 - z‖ * sin B) * Complex.norm_mul_cos_arg z + z.re * e1i
    exact pos_of_mul_pos_right (e ▸ him) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hlt : A + B < π := by
    by_contra h
    push Not at h
    have := sin_nonneg_of_nonneg_of_le_pi (x := A + B - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at this
    linarith
  have eC : (1 - 1 / z).arg = π - A - B := by
    have hne : ((z - 1).arg : Real.Angle) = ((π - B : ℝ) : Real.Angle) := by
      rw [show z - 1 = -(1 - z) by ring, Complex.arg_neg_coe_angle hz1, hB]
      simp [add_comm]
    have h2 : ((1 - 1 / z).arg : Real.Angle) = ((π - A - B : ℝ) : Real.Angle) := by
      rw [show 1 - 1 / z = (z - 1) / z by field_simp,
        Complex.arg_div_coe_angle (by rwa [← neg_sub, neg_ne_zero]) hz0, hne, ← Real.Angle.coe_sub,
        ← hA]
      congr 1
      ring
    have := Real.Angle.toReal_coe_eq_self_iff.2
      (show π - A - B ∈ Ioc (-π) π by constructor <;> linarith)
    rwa [← h2, Complex.arg_coe_angle_toReal_eq_arg] at this
  exact ⟨hA0, eB ▸ hB0, by rw [eC]; linarith, eB, by rw [eB, eC]; ring⟩

/-- An ideal tetrahedron with cross ratio `z` in the upper half-plane has the measure of the cell
over the inscribed triangle similar to `0`, `1`, `z`. -/
theorem hyperbolicMeasure_cell_eq_circleTriangle (hv : IsIndependent v) {z : ℂ}
    (hz : crossRatio (v 0) (v 1) (v 2) (v 3) = z) (him : 0 < z.im) :
    hyperbolicMeasure (cell v) = hyperbolicMeasure (cell (finiteVertices
      (circleTriangle ![(1 - 1 / z).arg, z.arg, (1 / (1 - z)).arg]))) := by
  obtain ⟨hA0, hB0, hC0, eB, hsum'⟩ := arg_triangle him
  rw [show (1 - 1 / z).arg = π - z.arg - (1 / (1 - z)).arg by linarith, eB]
  set A := z.arg with hA
  set B := -(1 - z).arg with hB
  rw [eB] at hB0 hsum'
  have hz0 : z ≠ 0 := fun h => by simp [h] at him
  have hz1 : 1 - z ≠ 0 := fun h => him.ne' (by simpa using congrArg Complex.im h)
  have hnA := norm_pos_iff.2 hz0
  have hnB := norm_pos_iff.2 hz1
  have ezr : ‖z‖ * cos A = z.re := Complex.norm_mul_cos_arg z
  have ezi : ‖z‖ * sin A = z.im := Complex.norm_mul_sin_arg z
  have e1r : ‖1 - z‖ * cos B = 1 - z.re := by
    rw [hB, cos_neg, Complex.norm_mul_cos_arg]; simp
  have e1i : ‖1 - z‖ * sin B = z.im := by
    rw [hB, sin_neg, mul_neg, Complex.norm_mul_sin_arg]; simp
  set θ : Fin 3 → ℝ := ![π - A - B, A, B] with hθdef
  set q := circleTriangle θ with hq
  -- the triangle on the circle is similar to `0`, `1`, `z`
  have hsine : ‖z‖ * sin (π - A - B) = sin B := by
    rw [show π - A - B = π - (A + B) by ring, sin_pi_sub, sin_add]
    refine mul_left_cancel₀ hnB.ne' ?_
    linear_combination (‖1 - z‖ * cos B) * ezi + z.im * e1r + (z.re - 1) * e1i +
      (‖1 - z‖ * sin B) * ezr
  have hsim : q 2 - q 0 = z * (q 1 - q 0) := by
    have hzz : z = (‖z‖ : ℂ) * Complex.exp (A * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    have hchord : ∀ t : ℝ, Complex.exp (2 * t * Complex.I) - 1 =
        2 * Complex.I * sin t * Complex.exp (t * Complex.I) := fun t => by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_two_mul', Complex.sin_two_mul,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have h : (cos t : ℂ) ^ 2 + (sin t : ℂ) ^ 2 = 1 := by exact_mod_cast cos_sq_add_sin_sq t
      linear_combination h - (2 * (sin t : ℂ) ^ 2) * Complex.I_sq
    have hBn : -(2 * (B : ℂ) * Complex.I) = 2 * ((-B : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hs : (‖z‖ : ℂ) * (sin (π - A - B) : ℝ) = (sin B : ℝ) := by exact_mod_cast hsine
    have hexp : Complex.exp (A * Complex.I) * Complex.exp (((π - A - B : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (((-B : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, show -Complex.exp (((-B : ℝ) : ℂ) * Complex.I) =
        Complex.exp (π * Complex.I) * Complex.exp (((-B : ℝ) : ℂ) * Complex.I) by
          rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    show Complex.exp (-(2 * (B : ℂ) * Complex.I)) - 1 =
      z * (Complex.exp (2 * ((π - A - B : ℝ) : ℂ) * Complex.I) - 1)
    rw [hBn, hchord, hchord]
    conv_rhs => rw [hzz]
    rw [sin_neg, Complex.ofReal_neg (sin B)]
    linear_combination (-(2 * Complex.I * (‖z‖ : ℂ) * (sin (π - A - B) : ℝ))) * hexp +
      (2 * Complex.I * Complex.exp (((-B : ℝ) : ℂ) * Complex.I)) * hs
  have d01 := vecDet_ne_zero hv (show (0 : Fin 4) ≠ 1 by decide)
  have d02 := vecDet_ne_zero hv (show (0 : Fin 4) ≠ 2 by decide)
  have d03 := vecDet_ne_zero hv (show (0 : Fin 4) ≠ 3 by decide)
  have d12 := vecDet_ne_zero hv (show (1 : Fin 4) ≠ 2 by decide)
  have d21 : q 1 - q 0 ≠ 0 := fun h => by
    have := (twiceArea_pos (θ := θ) (fun j => by
      fin_cases j <;> simp [hθdef] <;> constructor <;> linarith) (by simp [hθdef]; ring)).ne'
    rw [twiceArea, ← hq, h] at this
    simp at this
  -- a Möbius map takes the vertices to the inscribed triangle and infinity
  set p₂ := vecDet (v 1) (v 2) / vecDet (v 0) (v 2) with hp₂
  have hp₂0 : p₂ ≠ 0 := div_ne_zero d12 d02
  set α := (q 1 - q 0) / p₂ with hα
  have hα0 : α ≠ 0 := div_ne_zero d21 hp₂0
  have d10 : vecDet (v 1) (v 0) ≠ 0 := fun h => d01 (by
    simp only [vecDet] at h ⊢
    linear_combination -h)
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    !![α * -(v 1 1) + q 0 * -(v 0 1), α * v 1 0 + q 0 * v 0 0; -(v 0 1), v 0 0] with hM
  have hMv : ∀ x, M *ᵥ x = ![α * vecDet (v 1) x + q 0 * vecDet (v 0) x, vecDet (v 0) x] :=
    fun x => by
      funext a
      fin_cases a <;> simp [hM, vecDet, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hM0 : M.det ≠ 0 := by
    have : M.det = α * vecDet (v 1) (v 0) := by
      simp [hM, det_fin_two, vecDet]
      ring
    rw [this]
    exact mul_ne_zero hα0 d10
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq M.det two_pos
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hM0 hr.symm
  set g : SL(2, ℂ) := ⟨r⁻¹ • M, by rw [det_smul, Fintype.card_fin, ← hr]; field_simp⟩
  set c : Fin 4 → ℂ := ![r / (α * vecDet (v 1) (v 0)), r / vecDet (v 0) (v 1),
    r / vecDet (v 0) (v 2), r / vecDet (v 0) (v 3)] with hc
  have hvert : finiteVertices q = fun k => c k • ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v k) := by
    have e2 : α * vecDet (v 1) (v 2) = (q 1 - q 0) * vecDet (v 0) (v 2) := by
      rw [hα, hp₂]; field_simp
    have e3 : α * vecDet (v 1) (v 3) = (q 2 - q 0) * vecDet (v 0) (v 3) := by
      rw [hsim, ← hz, crossRatio, hα, hp₂]
      field_simp
    funext k a
    have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) = r⁻¹ • M := rfl
    rw [hg, smul_mulVec, hMv, smul_smul]
    fin_cases k <;> fin_cases a <;>
      simp [finiteVertices, hc, vecDet_self] <;> field_simp
    · linear_combination -e2
    · linear_combination -e3
  have hc0 : ∀ k, c k ≠ 0 := fun k => by
    fin_cases k <;> simp [hc, hr0, hα0, d10, d01, d02, d03]
  rw [← hyperbolicMeasure_cell_smul_mulVec hv g hc0, ← hvert, hq]

/-- An ideal tetrahedron whose cross ratio `z` is the apex of an acute triangle on `0` and `1` in
the upper half-plane has as measure the sum of the Lobachevsky functions of the angles. -/
theorem hyperbolicMeasure_cell_of_crossRatio (hv : IsIndependent v) {z : ℂ}
    (hz : crossRatio (v 0) (v 1) (v 2) (v 3) = z) (him : 0 < z.im) (h0 : 0 < z.re)
    (h1 : z.re < 1) (hacute : z.re < Complex.normSq z) :
    hyperbolicMeasure (cell v) = ENNReal.ofReal (lobachevsky z.arg +
      lobachevsky (1 / (1 - z)).arg + lobachevsky (1 - 1 / z).arg) := by
  obtain ⟨hA, hB, hC, -, hsum⟩ := arg_triangle him
  have hz0 : z ≠ 0 := fun h => by simp [h] at him
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  have hn1 : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 fun h =>
    him.ne' (by simpa using congrArg Complex.im h)
  have rB : 0 < (1 / (1 - z)).re := by
    rw [one_div, Complex.inv_re]
    exact div_pos (by simpa using h1) hn1
  have rC : 0 < (1 - 1 / z).re := by
    simp [Complex.inv_re, div_lt_one hn, hacute]
  have small : ∀ {w : ℂ}, 0 < w.re → w.arg < π / 2 := fun h =>
    (le_abs_self _).trans_lt (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h))
  rw [hyperbolicMeasure_cell_eq_circleTriangle hv hz him,
    hyperbolicMeasure_cell_circleTriangle (fun j => by
      fin_cases j
      · exact ⟨hC, small rC⟩
      · exact ⟨hA, small h0⟩
      · exact ⟨hB, small rB⟩) (by simp at hsum ⊢; linarith)]
  congr 1
  simp
  ring

end Canon.IdealTetrahedron

end
