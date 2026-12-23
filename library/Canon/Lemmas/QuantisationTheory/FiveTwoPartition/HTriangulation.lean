import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Body
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.FourierFamily
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fubini
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Line
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.SplitConstraint
import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# The partition function of the H-triangulation of `5₂`

A negative tetrahedron with the sides `(r, r, q, p)` and three positive ones with the sides
`(z, u, w, p)`, `(q, y, v, w)` and `(y, v, u, z)` have an oscillatory partition function: the
damped integral over `r` becomes a delta function of `p`.  Renormalised by the dilogarithm of the
weight of the edge of the knot, it tends to the profile at the origin as that weight tends to `0`
and the others to `2π`.

## Main results

* `QuantisationTheory.FiveTwo.hasPartitionValue_hTriangulation`
* `QuantisationTheory.FiveTwo.tendsto_renormalised_hValue`
-/

noncomputable section

open MeasureTheory Complex StateIntegral QuantumTeichmuller Filter
open scoped Real Topology

namespace QuantisationTheory.FiveTwo

variable {b : ℂ} {a c : ℝ} {A C : Fin 3 → ℝ}

/-- The sides of the tetrahedra of the H-triangulation, the faces numbered in the order
`p`, `w`, `v`, `r`, `q`, `z`, `y`, `u`. -/
def hFaces : Fin 4 → Fin 4 → Fin 8 :=
  ![![3, 3, 4, 0], ![5, 7, 1, 0], ![4, 6, 2, 1], ![6, 2, 7, 5]]

/-- The partition value of the H-triangulation: the weight of the negative tetrahedron at the
origin times the integral of the other three. -/
def hValue (b : ℂ) (a c : ℝ) (A C : Fin 3 → ℝ) : ℂ :=
  starRingEnd ℂ (positiveWeight b a c 0 0) * ∫ w : ℝ, ∫ v : ℝ, bodyIntegrand b A C 0 0 w v

/-- The quadratic phase of the H-triangulation. -/
def hPolynomial (a c : ℝ) (A C : Fin 3 → ℝ) : ℝ :=
  1 / 2 - (a * c + (a - c) / 3) - (1 - a) ^ 2 + ∑ k, (A k * C k + (A k - C k) / 3) + 1 / 6 -
    2 * A 1 * C 1 - (1 - C 1) ^ 2 + (A 2 - 1) ^ 2 -
    2 * (A 2 - 1) * (C 0 + (1 - A 1 - C 1) - (1 - A 2 - C 2))

/-- The damped integrand over two variables of the three weights. -/
def dampedBody (b : ℂ) (A C : Fin 3 → ℝ) (q x : ℝ × ℝ) : ℂ :=
  bodyIntegrand b A C q.2 0 x.1 x.2 * (Real.exp (-(2 * q.1 * (x.1 ^ 2 + x.2 ^ 2))) : ℝ)

/-- The damped integrand is continuous. -/
theorem continuous_dampedBody (hb : IsParameter b) (h : IsShape A C) :
    Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => dampedBody b A C z.1 z.2 := by
  have h1 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => bodyIntegrand b A C z.1.2 0 z.2.1 z.2.2 :=
    (continuous_bodyIntegrand hb h).comp (f := fun z : (ℝ × ℝ) × ℝ × ℝ =>
      (z.1.2, (0 : ℝ), z.2.1, z.2.2)) (by fun_prop)
  have h2 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ =>
      ((Real.exp (-(2 * z.1.1 * (z.2.1 ^ 2 + z.2.2 ^ 2))) : ℝ) : ℂ) := by fun_prop
  exact h1.mul h2

/-- The damped integrand decays exponentially, uniformly in its parameters. -/
theorem exists_norm_dampedBody_le (hb : IsParameter b) (h : IsShape A C) :
    ∃ bound : ℝ × ℝ → ℝ, Integrable bound (volume.prod volume) ∧
      ∀ q : ℝ × ℝ, 0 ≤ q.1 → ∀ x, ‖dampedBody b A C q x‖ ≤ bound x := by
  obtain ⟨K, κ, hK, hκ, hle⟩ := exists_norm_bodyIntegrand_le hb h
  refine ⟨fun x => K * Real.exp (-(κ / 2) * (|x.1| + |x.2|)),
    (integrable_exp_neg_abs_add_abs (by positivity)).const_mul K, fun q hq x => ?_⟩
  rw [dampedBody, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ((mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).trans (hle _ _ _ _)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le)
  have i1 := abs_sub_abs_le_abs_sub x.2 x.1
  rw [abs_sub_comm x.2] at i1
  nlinarith [abs_nonneg (q.2 - x.1), abs_nonneg (x.1 - x.2), abs_nonneg x.1]

/-- The damped integral over two variables is continuous and bounded and tends to the undamped
one. -/
theorem tendsto_integral_dampedBody (hb : IsParameter b) (h : IsShape A C) :
    Tendsto (fun q : ℝ × ℝ => ∫ x, dampedBody b A C q x ∂(volume.prod volume))
      (𝓝[>] 0 ×ˢ 𝓝 0) (𝓝 (∫ w : ℝ, ∫ v : ℝ, bodyIntegrand b A C 0 0 w v)) ∧
    (∃ M : ℝ, ∀ ε, 0 < ε → ∀ p : ℝ,
      ‖∫ x, dampedBody b A C (ε, p) x ∂(volume.prod volume)‖ ≤ M) ∧
    ∀ ε, 0 < ε → Continuous fun p : ℝ => ∫ x, dampedBody b A C (ε, p) x ∂(volume.prod volume) := by
  obtain ⟨B, hB, hle⟩ := exists_norm_dampedBody_le hb h
  have hc := continuous_dampedBody hb h
  have hq : ∀ q : ℝ × ℝ, AEStronglyMeasurable (dampedBody b A C q) (volume.prod volume) := fun q =>
    (hc.comp (f := fun x : ℝ × ℝ => (q, x)) (by fun_prop)).aestronglyMeasurable
  have hx : ∀ x : ℝ × ℝ, Continuous fun q => dampedBody b A C q x := fun x =>
    hc.comp (f := fun q : ℝ × ℝ => (q, x)) (by fun_prop)
  refine ⟨?_, ⟨∫ x, B x ∂(volume.prod volume),
    fun ε hε p => norm_integral_le_of_norm_le hB (.of_forall (hle (ε, p) hε.le))⟩,
    fun ε hε => continuous_of_dominated (fun p => hq (ε, p))
      (fun p => .of_forall (hle (ε, p) hε.le)) hB
      (.of_forall fun x => (hx x).comp (f := fun p : ℝ => (ε, p)) (by fun_prop))⟩
  have h0 : ∫ w : ℝ, ∫ v : ℝ, bodyIntegrand b A C 0 0 w v =
      ∫ x, dampedBody b A C (0, 0) x ∂(volume.prod volume) := by
    rw [integral_prod _ (hB.mono' (hq (0, 0)) (.of_forall (hle (0, 0) le_rfl)))]
    simp [dampedBody]
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence B (.of_forall hq) ?_ hB
    (.of_forall fun x => ((hx x).tendsto (0, 0)).mono_left ?_)
  · filter_upwards [(eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).prod_inl (𝓝 0)]
      with q hq using .of_forall (hle q (le_of_lt hq))
  · rw [nhds_prod_eq]
    exact prod_mono nhdsWithin_le_nhds le_rfl

/-- **The H-triangulation of `5₂`.** -/
theorem hasPartitionValue_hTriangulation {X : OrderedTriangulation} (τ : Fin 4 ≃ X.Tet)
    (e : Fin 8 ≃ X.Face) (hε₀ : X.sign (τ 0) = -1) (hε : ∀ k : Fin 3, X.sign (τ k.succ) = 1)
    (he : ∀ k i, X.face (τ k) i = e (hFaces k i)) (α : X.Shape) (hb : IsParameter b) :
    α.HasPartitionValue b
      (hValue b (α.angle (τ 0) 0 / π) (α.angle (τ 0) 2 / π)
        (fun k => α.angle (τ k.succ) 0 / π) (fun k => α.angle (τ k.succ) 2 / π)) := by
  classical
  set a := α.angle (τ 0) 0 / π with ha
  set c := α.angle (τ 0) 2 / π with hc
  set A : Fin 3 → ℝ := fun k => α.angle (τ k.succ) 0 / π with hA
  set C : Fin 3 → ℝ := fun k => α.angle (τ k.succ) 2 / π with hC
  have hπ := Real.pi_pos
  have hlt : ∀ t, α.angle t 0 / π + α.angle t 2 / π < 1 := fun t => by
    have := α.sum_angle t
    rw [Fin.sum_univ_three] at this
    rw [← add_div, div_lt_one hπ]
    linarith [α.angle_pos t 1]
  have ha0 : 0 < a := div_pos (α.angle_pos _ _) hπ
  have hc0 : 0 < c := div_pos (α.angle_pos _ _) hπ
  have hsh : IsShape A C := ⟨fun k => div_pos (α.angle_pos _ _) hπ,
    fun k => div_pos (α.angle_pos _ _) hπ, fun k => hlt _⟩
  set eJ : Fin 4 ⊕ Fin 4 ≃ X.Face := finSumFinEquiv.trans e
  let g : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    Matrix.toLin' !![0, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  let M : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
    Matrix.toLin' !![1, 0, 0, 0; -1, 1, 1, 1; 1, 0, -1, 0; -1, 0, 1, 1]
  have hM : |LinearMap.det M| = 1 := by
    simp [M, LinearMap.det_toLin', Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hval : ∀ (x ℓ : Fin 4 → ℝ) k i, Sum.elim x (g x + M ℓ) (eJ.symm (X.face (τ k) i)) =
      ![x 0, x 1, x 2, x 3, ℓ 0, -x 1 + (-ℓ 0 + ℓ 1 + ℓ 2 + ℓ 3), x 2 + (ℓ 0 - ℓ 2),
        -ℓ 0 + ℓ 2 + ℓ 3] (hFaces k i) := fun x ℓ k i => by
    rw [he]
    fin_cases k <;> fin_cases i <;>
      simp [hFaces, eJ, g, M, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four, finSumFinEquiv,
        Fin.addCases] <;> ring
  obtain ⟨hsurj, hμ, hemb⟩ := constraintMeasure_eq_map_freePoint eJ τ g M hM
    fun x ℓ j => by
      simp only [OrderedTriangulation.faceForms, LinearMap.pi_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.proj_apply, hval]
      fin_cases j <;> simp [hFaces] <;> ring
  set N : ℝ → ℂ := fun p => starRingEnd ℂ (positiveWeight b a c p 0) with hN
  have hNc : Continuous N := continuous_conj.comp
    ((continuous_positiveWeight hb ha0 (by linarith [hlt (τ 0)])).comp₂ continuous_id
      continuous_const)
  obtain ⟨K, hK, hKle⟩ := exists_norm_exp_div_dilogAt_le hb ha0 hc0 (hlt (τ 0))
  have hNle : ∀ p, ‖N p‖ ≤ K := fun p => by
    have e : ‖N p‖ = ‖exp (2 * π * halfWidth b * c * p) / dilogAt b p (a - 1)‖ := by
      simp [N, positiveWeight, norm_exp, mul_re, mul_im]
    rw [e]
    refine (hKle p).trans (mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2 ?_))
    have := hb.halfWidth_pos
    have : 0 ≤ min c (1 - a - c) := le_min hc0.le (by linarith [hlt (τ 0)])
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (abs_nonneg p)
  set F : ℝ → (Fin 4 → ℝ) → ℂ := fun ε x =>
    N (x 0) * (Real.exp (-(ε * x 0 ^ 2)) : ℝ) *
      (bodyIntegrand b A C (x 0) 0 (x 1) (x 2) *
        (Real.exp (-(2 * ε * (x 1 ^ 2 + x 2 ^ 2))) : ℝ)) *
      (exp (2 * π * I * (x 0) * (-x 3 : ℝ)) * (Real.exp (-(ε * (-x 3) ^ 2)) : ℝ)) with hFdef
  have hint : ∀ (ε : ℝ) (x : Fin 4 → ℝ), α.integrand b (freePoint X eJ g x) *
      (OrderedTriangulation.gaussianDamping ε (freePoint X eJ g x) : ℂ) = F ε x := fun ε x => by
    have hp : ∀ k i, freePoint X eJ g x (X.face (τ k) i) =
        ![x 0, x 1, x 2, x 3, 0, -x 1, x 2, 0] (hFaces k i) := fun k i => by
      have h := hval x 0 k i
      simp only [map_zero, add_zero, Pi.zero_apply, sub_zero, neg_zero] at h
      exact h
    have hsum : ∑ f, freePoint X eJ g x f ^ 2 =
        x 0 ^ 2 + x 3 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2) := by
      rw [← eJ.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [freePoint, g, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
    rw [OrderedTriangulation.gaussianDamping, hsum, OrderedTriangulation.Shape.integrand,
      ← τ.prod_comp, Fin.prod_univ_succ, Fin.prod_univ_three]
    simp only [hε, hε₀, tetrahedralFactor_eq hb, show ((-1 : ℤˣ) = 1) = False by simp, if_true,
      if_false, hp]
    simp only [hFaces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl, sub_zero]
    rw [conj_positiveWeight b, show -ε * (x 0 ^ 2 + x 3 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2)) =
      -(ε * x 0 ^ 2) + -(2 * ε * (x 1 ^ 2 + x 2 ^ 2)) + -(ε * (-x 3) ^ 2) by ring, Real.exp_add,
      Real.exp_add]
    simp only [F, N, bodyIntegrand, neg_zero, zero_add, zero_sub, ofReal_mul, A, C, a, c,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl]
    ring_nf
  obtain ⟨hlim, ⟨Mb, hMb⟩, hbodyc⟩ := tendsto_integral_dampedBody hb hsh
  obtain ⟨Kb, κb, hKb, hκb, hble⟩ := exists_norm_bodyIntegrand_le hb hsh
  have hFc : ∀ ε, Continuous (F ε) := fun ε =>
    (((hNc.comp (continuous_apply 0)).mul (by fun_prop)).mul
      (((continuous_bodyIntegrand hb hsh).comp (by fun_prop : Continuous fun x : Fin 4 → ℝ =>
        (x 0, (0 : ℝ), x 1, x 2))).mul (by fun_prop))).mul (by fun_prop)
  have hFi : ∀ ε, 0 < ε → Integrable (F ε) := fun ε hε => by
    refine ((Integrable.fintype_prod (f := fun _ : Fin 4 => fun t : ℝ => Real.exp (-ε * t ^ 2))
      fun _ => integrable_exp_neg_mul_sq hε).const_mul (K * Kb)).mono'
      (hFc ε).aestronglyMeasurable (.of_forall fun x => ?_)
    have hbx : ‖bodyIntegrand b A C (x 0) 0 (x 1) (x 2)‖ ≤ Kb :=
      (hble _ _ _ _).trans (mul_le_of_le_one_right hKb.le
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκb.le)
          (by positivity))))
    simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [norm_exp, show (2 * π * I * (x 0 : ℂ) * ((-x 3 : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero,
      one_mul, Fin.prod_univ_four]
    calc ‖N (x 0)‖ * Real.exp (-(ε * x 0 ^ 2)) *
          (‖bodyIntegrand b A C (x 0) 0 (x 1) (x 2)‖ *
            Real.exp (-(2 * ε * (x 1 ^ 2 + x 2 ^ 2)))) * Real.exp (-(ε * (-x 3) ^ 2))
        ≤ K * Real.exp (-(ε * x 0 ^ 2)) * (Kb * (Real.exp (-ε * x 1 ^ 2) *
            Real.exp (-ε * x 2 ^ 2))) * Real.exp (-(ε * (-x 3) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (hNle _) (Real.exp_pos _).le)
            (mul_le_mul hbx ?_ (Real.exp_pos _).le hKb.le) (by positivity) (by positivity))
            (Real.exp_pos _).le
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
      _ = _ := by simp only [neg_mul, neg_sq]; ring
  refine ⟨isClosed_of_forall_exists_face fun s => ?_, hsurj,
    eventually_mem_nhdsWithin.mono fun ε hε' => ?_, ?_, hb.re_pos, hb.im_add_inv⟩
  · obtain ⟨t, i⟩ := s
    obtain ⟨k, rfl⟩ := τ.surjective t
    have hex : ∀ (k : Fin 4) (i : Fin 4), ∃ k' i', (k', i') ≠ (k, i) ∧
        hFaces k' i' = hFaces k i := by decide
    obtain ⟨k', i', hne, heq⟩ := hex k i
    exact ⟨(τ k', i'), fun h => hne (Prod.ext (τ.injective (congrArg Prod.fst h))
      (congrArg Prod.snd h :)), by simp only [he, heq]⟩
  · rw [hμ, hemb.integrable_map_iff]
    exact (hFi ε hε').congr (.of_forall fun x => (hint ε x).symm)
  set H : ℝ → ℝ → ℂ := fun ε p => N p *
    ∫ x, dampedBody b A C (ε, p) x ∂(volume.prod volume) with hH
  have key := tendsto_integral_fourier_gaussian_family (h := H)
    (fun ε hε => hNc.mul (hbodyc ε hε)) (M := K * Mb)
    (fun ε hε p => (norm_mul _ _).le.trans
      (mul_le_mul (hNle p) (hMb ε hε p) (norm_nonneg _) hK.le))
    (((hNc.tendsto 0).comp tendsto_snd).mul hlim)
  refine key.congr' (eventually_mem_nhdsWithin.mono fun ε hε' => ?_)
  obtain ⟨-, hsl, hsplit⟩ := integral_fin_succ (hFi ε hε')
  beta_reduce
  rw [hμ, hemb.integral_map, integral_congr_ae (.of_forall (hint ε)), hsplit]
  refine integral_congr_ae ?_
  filter_upwards [hsl] with p hp
  obtain ⟨-, h3⟩ := integral_fin_three hp
  rw [h3]
  have hr : ∀ (p w v : ℝ), ∫ r : ℝ, F ε (Fin.cons p ![w, v, r]) =
      N p * (Real.exp (-(ε * p ^ 2)) : ℝ) *
        (bodyIntegrand b A C p 0 w v * (Real.exp (-(2 * ε * (w ^ 2 + v ^ 2))) : ℝ)) *
        ∫ z : ℝ, exp (2 * π * I * p * z) * (Real.exp (-(ε * z ^ 2)) : ℝ) := fun p w v => by
    rw [← integral_neg_eq_self (fun z : ℝ => exp (2 * π * I * p * z) *
      (Real.exp (-(ε * z ^ 2)) : ℝ)) volume, ← integral_const_mul]
    rfl
  simp only [hr]
  rw [integral_mul_const, integral_const_mul, hH]
  simp only [dampedBody]
  ring

/-- For every shape the renormalised value is a phase times the deformed profile. -/
theorem dilogAt_mul_hValue (hb : IsParameter b) (ha : 0 < a) (hac : a < 1) (h : IsShape A C) :
    dilogAt b 0 (a - 1) * hValue b a c A C *
        exp (-(π * halfWidth b ^ 2 * hPolynomial a c A C * I)) =
      exp (-(π * I / 12)) * exp (-(π * I / 3)) *
        lineIntegral b (A 2 - 1) 0 (A 0 - A 2) (C 1 - A 2)
          (C 0 + (1 - A 1 - C 1) - (1 - A 2 - C 2)) := by
  set σ := A 2 - 1 with hσ
  set e₃ := C 0 + (1 - A 1 - C 1) - (1 - A 2 - C 2) with he₃
  have hbody : ∀ w : ℝ, ∫ v : ℝ, bodyIntegrand b A C 0 0 w v =
      exp (bodyPhase b A C * I + π * halfWidth b ^ 2 * (σ ^ 2 - 2 * σ * e₃) * I) *
        lineKernel b 0 (A 0 - A 2) (C 1 - A 2) e₃ (((-w : ℝ) : ℂ) + halfWidth b * σ * I) :=
    fun w => by
    rw [integral_bodyIntegrand hb h]
    simp only [lineKernel, dilogAt, mul_div_assoc', ← exp_add, hσ, he₃]
    congr 1
    · congr 1
      push_cast
      ring_nf
      simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq]
      ring
    · simp only [sub_zero, zero_sub, neg_zero, ofReal_zero, zero_add]
      congr 1
      · congr 1 <;> (congr 1; push_cast; ring)
  have hc1 : |1 - a| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hinv := hb.dilogAt_mul_neg (r := 0) hc1
  rw [neg_zero, neg_sub] at hinv
  have hN : starRingEnd ℂ (positiveWeight b a c 0 0) =
      exp (-(weightPhase (2 * halfWidth b) a c * I)) * dilogAt b 0 (1 - a) := by
    rw [positiveWeight, map_div₀, ← exp_conj, hb.conj_dilogAt (by rwa [abs_sub_comm]),
      div_inv_eq_mul,
      neg_sub]
    congr 2
    simp
  rw [hValue, lineIntegral, integral_congr_ae (.of_forall hbody), integral_const_mul,
    integral_neg_eq_self (fun t : ℝ => lineKernel b 0 (A 0 - A 2) (C 1 - A 2) e₃
      ((t : ℂ) + halfWidth b * σ * I)) volume, hN]
  set L := ∫ t : ℝ, lineKernel b 0 (A 0 - A 2) (C 1 - A 2) e₃
    ((t : ℂ) + halfWidth b * σ * I)
  rw [show ∀ p q r s l u : ℂ, p * (q * r * (s * l)) * u = r * p * q * s * u * l from
    fun p q r s l u => by ring, hinv]
  simp only [← exp_add]
  congr 2
  simp only [bodyPhase, fourierPhase, weightPhase, originPhase, hPolynomial, Fin.sum_univ_three,
    hσ, he₃]
  push_cast
  ring

/-- **The limit of the renormalised value** as the weight of the knot tends to `0` and the others
to `2π`. -/
theorem tendsto_renormalised_hValue {T : Type*} {L : Filter T} [L.IsCountablyGenerated]
    (hb : IsParameter b) {a c : T → ℝ} {A C : T → Fin 3 → ℝ}
    (hshape : ∀ x, 0 < a x ∧ a x < 1 ∧ IsShape (A x) (C x))
    (h1 : Tendsto (fun x => A x 0 - A x 2) L (𝓝 0))
    (h2 : Tendsto (fun x => C x 1 - A x 2) L (𝓝 0))
    (h3 : Tendsto (fun x => C x 0 + (1 - A x 1 - C x 1) - (1 - A x 2 - C x 2)) L (𝓝 0)) :
    Tendsto (fun x => dilogAt b 0 (a x - 1) * hValue b (a x) (c x) (A x) (C x) *
        exp (-(π * halfWidth b ^ 2 * hPolynomial (a x) (c x) (A x) (C x) * I)))
      L (𝓝 (exp (-(π * I / 12)) * waveProfile b 0)) := by
  have hlim := (tendsto_lineIntegral hb 0 h1 h2 h3).const_mul
    (exp (-(π * I / 12)) * exp (-(π * I / 3)))
  have hgoal : exp (-(π * I / 12)) * exp (-(π * I / 3)) * lineIntegral b (-(1 / 2)) 0 0 0 0 =
      exp (-(π * I / 12)) * waveProfile b 0 := by
    rw [waveProfile]
    simp [mul_assoc]
  rw [← hgoal]
  refine hlim.congr' ?_
  have hn : ∀ f : T → ℝ, Tendsto f L (𝓝 0) → ∀ᶠ x in L, |f x| ≤ 1 / 12 := fun f hf =>
    hf.abs.eventually (eventually_le_nhds (by norm_num))
  filter_upwards [hn _ h1, hn _ h2, hn _ h3] with x k1 k2 k3
  obtain ⟨ha, ha1, hs⟩ := hshape x
  rw [dilogAt_mul_hValue hb ha ha1 hs]
  congr 1
  have a0 := hs.fst_pos 0
  have a1 := hs.fst_pos 1
  have a2 := hs.fst_pos 2
  have c0 := hs.trd_pos 0
  have c1 := hs.trd_pos 1
  have c2 := hs.trd_pos 2
  have s0 := hs.add_lt 0
  have s1 := hs.add_lt 1
  have s2 := hs.add_lt 2
  have hend := isLineHeight_neg_half k1 k2 k3
  refine lineIntegral_eq hb
    (Y := max (max (1 - A x 0) (1 - C x 1)) (max (1 - A x 2) (7 / 12)))
    (κ := min (min (C x 0 + (1 - A x 1 - C x 1) + C x 2)
      (1 - A x 0 - C x 0 + (1 - A x 2 - C x 2))) (5 / 12))
    (max_lt (max_lt (by linarith) (by linarith)) (max_lt (by linarith) (by norm_num)))
    (lt_min (lt_min (by linarith) (by linarith)) (by norm_num))
    { fst_le := hend.fst_le.trans (le_max_of_le_right (le_max_right _ _))
      snd_le := hend.snd_le.trans (le_max_of_le_right (le_max_right _ _))
      mid_le := hend.mid_le.trans (le_max_of_le_right (le_max_right _ _))
      left_le := (min_le_right _ _).trans hend.left_le
      right_le := (min_le_right _ _).trans hend.right_le }
    { fst_le := by
        rw [abs_of_neg (by linarith)]
        exact le_max_of_le_left (le_max_of_le_left (by linarith))
      snd_le := by
        rw [abs_of_neg (by linarith)]
        exact le_max_of_le_left (le_max_of_le_right (by linarith))
      mid_le := by
        rw [abs_of_neg (by linarith)]
        exact le_max_of_le_right (le_max_of_le_left (by linarith))
      left_le := ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
      right_le := ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith) }

end QuantisationTheory.FiveTwo

end
