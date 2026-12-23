import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Body
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fubini
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Line
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.SplitConstraint
import Canon.Lemmas.QuantumTeichmuller.Damping
import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# The partition function of the ideal triangulation of the complement of `5₂`

Three positive tetrahedra with the sides `(z, u, w, x)`, `(x, y, v, w)` and `(y, v, u, z)` have,
for a balanced shape, a partition function that converges absolutely and equals
`exp (iπh²P) ∫ J(x) exp (-2πhλx) dx` for the profile `J`, a quadratic polynomial `P` of the angles
and the gauge invariant combination `λ` of them.

## Main results

* `QuantisationTheory.FiveTwo.hasPartitionValue_ideal`
-/

noncomputable section

open MeasureTheory Complex StateIntegral QuantumTeichmuller Filter
open scoped Real Topology

namespace QuantisationTheory.FiveTwo

variable {b : ℂ} {A C : Fin 3 → ℝ}

/-- The combination `a₁ - a₃ + b₂ - c₁` of the angles in units of `π`. -/
def idealExponent (A C : Fin 3 → ℝ) : ℝ :=
  A 0 - A 2 + (1 - A 1 - C 1) - C 0

/-- The quadratic phase of the ideal triangulation. -/
def idealPolynomial (A C : Fin 3 → ℝ) : ℝ :=
  ∑ k, (A k * C k + (A k - C k) / 3) + 1 / 6 - 2 * A 1 * C 1 - (1 - C 1) ^ 2 + (1 - A 2) ^ 2 +
    (A 0 - A 2) ^ 2 - 2 * (A 0 - A 2) * (C 0 - (1 - A 1 - C 1))

/-- For a balanced shape the integral over `v` of the three weights is the integrand on the
plane at the heights `a₃ - 1` and `a₁ - a₃`. -/
theorem integral_bodyIntegrand_self (hb : IsParameter b) (h : IsShape A C)
    (h1 : 2 * A 2 = A 0 + C 1) (h2 : 1 - A 2 - C 2 = C 0 + (1 - A 1 - C 1)) (x w : ℝ) :
    ∫ v : ℝ, bodyIntegrand b A C x x w v =
      exp (π * halfWidth b ^ 2 * idealPolynomial A C * I) * exp (-(π * I / 3)) *
        planeIntegrand b (idealExponent A C) (A 2 - 1) (A 0 - A 2) (x, -w) := by
  rw [integral_bodyIntegrand hb h]
  have hC2 : C 2 = 1 - A 2 - C 0 - (1 - A 1 - C 1) := by linarith
  simp only [planeIntegrand, waveKernel, dilogAt, mul_div_assoc', div_mul_eq_mul_div, ← exp_add]
  congr 1
  · congr 1
    simp only [bodyPhase, fourierPhase, weightPhase, idealPolynomial, idealExponent,
      Fin.sum_univ_three, hC2]
    push_cast
    ring_nf
    simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq]
    ring
  · have e2 : (C 1 : ℂ) = 2 * A 2 - A 0 := by
      rw [show C 1 = 2 * A 2 - A 0 by linarith]; push_cast; ring
    congr 1
    · congr 1
      · congr 1
        push_cast; ring
      · congr 1
        push_cast; rw [e2]; ring

/-- The heights of a balanced shape are admissible. -/
theorem exists_isWaveHeight (h : IsShape A C) (h1 : 2 * A 2 = A 0 + C 1)
    (h2 : 1 - A 2 - C 2 = C 0 + (1 - A 1 - C 1)) :
    |idealExponent A C| < 1 ∧
      ∃ σ Y κ : ℝ, Y < 1 ∧ 0 < κ ∧ |idealExponent A C| < -σ ∧ -σ < 1 ∧
        IsWaveHeight Y κ (idealExponent A C) (A 2 - 1) (A 0 - A 2) ∧
        IsWaveHeight Y κ (idealExponent A C) σ 0 := by
  have a0 := h.fst_pos 0
  have a1 := h.fst_pos 1
  have a2 := h.fst_pos 2
  have c0 := h.trd_pos 0
  have c1 := h.trd_pos 1
  have c2 := h.trd_pos 2
  have s0 := h.add_lt 0
  have s1 := h.add_lt 1
  have s2 := h.add_lt 2
  set lam := idealExponent A C with hlam
  have hl : |lam| < 1 := by
    rw [hlam, idealExponent, abs_lt]
    constructor <;> linarith
  refine ⟨hl, -((1 + |lam|) / 2),
    max (max (1 - A 0) (1 - C 1)) (max (1 - A 2) ((1 + |lam|) / 2)),
    min (min (min (C 0) (1 - A 0 - C 0)) (min (1 - A 1 - C 1) (A 1))) ((1 - |lam|) / 4),
    ?_, ?_, by linarith, by linarith [abs_nonneg lam], ⟨?_, ?_, ?_, fun t x => ?_⟩,
    ⟨?_, ?_, ?_, fun t x => ?_⟩⟩
  · refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_) <;> linarith
  · refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) ?_ <;> linarith
  · rw [abs_of_neg (by linarith)]
    exact le_max_of_le_left (le_max_of_le_left (by linarith))
  · rw [abs_of_neg (by linarith)]
    exact le_max_of_le_left (le_max_of_le_right (by linarith))
  · rw [abs_of_neg (by linarith)]
    exact le_max_of_le_right (le_max_of_le_left (by linarith))
  · set κ := min (min (min (C 0) (1 - A 0 - C 0)) (min (1 - A 1 - C 1) (A 1))) ((1 - |lam|) / 4)
    have hκ1 : κ ≤ min (C 0) (1 - A 0 - C 0) := (min_le_left _ _).trans (min_le_left _ _)
    have hκ2 : κ ≤ min (1 - A 1 - C 1) (A 1) := (min_le_left _ _).trans (min_le_right _ _)
    have hκ0 : 0 < κ := by
      refine lt_min (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) ?_ <;> linarith
    have piece : ∀ u l r : ℝ, κ ≤ l → κ ≤ r → l * u - (l + r) * max u 0 ≤ -(κ * |u|) :=
      fun u l r hl hr => by
        rcases le_total u 0 with hu | hu
        · rw [max_eq_right hu, abs_of_nonpos hu]; nlinarith
        · rw [max_eq_left hu, abs_of_nonneg hu]; nlinarith
    have p1 := piece (t + x) (C 0) (1 - A 0 - C 0) (hκ1.trans (min_le_left _ _))
      (hκ1.trans (min_le_right _ _))
    have p2 := piece (t - x) (1 - A 1 - C 1) (A 1) (hκ2.trans (min_le_left _ _))
      (hκ2.trans (min_le_right _ _))
    have p3 : C 2 * t - (1 - A 2) * max t 0 ≤ 0 := by
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht]; nlinarith
      · rw [max_eq_left ht]; nlinarith
    have e : waveRate (A 2 - 1) (A 0 - A 2) lam t x =
        (C 0 * (t + x) - (C 0 + (1 - A 0 - C 0)) * max (t + x) 0) +
        ((1 - A 1 - C 1) * (t - x) - ((1 - A 1 - C 1) + A 1) * max (t - x) 0) +
        (C 2 * t - (1 - A 2) * max t 0) := by
      rw [show C 2 = 1 - A 2 - C 0 - (1 - A 1 - C 1) by linarith, waveRate, hlam, idealExponent,
        show A 0 - A 2 = A 2 - C 1 by linarith]
      rw [show A 0 = 2 * A 2 - C 1 by linarith]
      ring
    have hsum : |t| + |x| ≤ |t + x| + |t - x| := by
      rcases abs_cases t with ⟨et, -⟩ | ⟨et, -⟩ <;> rcases abs_cases x with ⟨ex, -⟩ | ⟨ex, -⟩ <;>
        rw [et, ex] <;>
        linarith [le_abs_self (t + x), neg_abs_le (t + x), le_abs_self (t - x),
          neg_abs_le (t - x)]
    nlinarith [mul_le_mul_of_nonneg_left hsum hκ0.le]
  · rw [add_zero, abs_neg, abs_of_pos (by linarith [abs_nonneg lam])]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [sub_zero, abs_neg, abs_of_pos (by linarith [abs_nonneg lam])]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [abs_neg, abs_of_pos (by linarith [abs_nonneg lam])]
    exact le_max_of_le_right (le_max_right _ _)
  · refine (waveRate_horizontal_le (by linarith : |lam| < -(-((1 + |lam|) / 2))) t x).trans
      (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (le_of_eq ?_))
        (by positivity)))
    ring

/-- The integral of the plane integrand at a balanced shape is that of the profile. -/
theorem integral_planeIntegrand_profile (hb : IsParameter b) (h : IsShape A C)
    (h1 : 2 * A 2 = A 0 + C 1) (h2 : 1 - A 2 - C 2 = C 0 + (1 - A 1 - C 1)) :
    Integrable (fun x : ℝ =>
        waveProfile b x * Real.exp (-(2 * π * halfWidth b * idealExponent A C * x))) ∧
      exp (-(π * I / 3)) *
          ∫ p, planeIntegrand b (idealExponent A C) (A 2 - 1) (A 0 - A 2) p
            ∂(volume.prod volume) =
        ∫ x : ℝ, waveProfile b x *
          Real.exp (-(2 * π * halfWidth b * idealExponent A C * x)) := by
  obtain ⟨-, σ, Y, κ, hY, hκ, hlσ, hσ, hstart, hend⟩ := exists_isWaveHeight h h1 h2
  set lam := idealExponent A C
  rw [integral_planeIntegrand_eq hb hY hκ hstart hend]
  have hi := integrable_planeIntegrand hb hY hκ hend
  have hσ0 : 0 < -σ := (abs_nonneg lam).trans_lt hlσ
  have hline : ∀ x : ℝ, lineIntegral b σ x 0 0 0 = lineIntegral b (-(1 / 2)) x 0 0 0 := fun x =>
    lineIntegral_eq hb (Y := max (-σ) (1 / 2)) (κ := min (-σ) (1 / 2))
      (max_lt hσ (by norm_num)) (lt_min hσ0 (by norm_num))
      { fst_le := by simp [abs_of_neg (neg_pos.1 hσ0)]
        snd_le := by simp [abs_of_neg (neg_pos.1 hσ0)]
        mid_le := by simp [abs_of_neg (neg_pos.1 hσ0)]
        left_le := by simp
        right_le := by linarith [min_le_left (-σ) (1 / 2 : ℝ)] }
      (by constructor <;> norm_num)
  have hslice : ∀ x : ℝ, exp (-(π * I / 3)) * ∫ t : ℝ, planeIntegrand b lam σ 0 (x, t) =
      waveProfile b x * Real.exp (-(2 * π * halfWidth b * lam * x)) := fun x => by
    rw [waveProfile, ← hline, lineIntegral, mul_assoc, mul_assoc (exp (-(π * I / 3))),
      ← integral_mul_const, ← integral_const_mul (exp (-(π * I * x ^ 2)))]
    congr 2
    funext t
    simp only [planeIntegrand, waveKernel, lineKernel, div_mul_eq_mul_div, mul_div_assoc',
      ofReal_exp, ← exp_add]
    congr 1
    · congr 1
      push_cast; ring
    · simp [sub_eq_add_neg]
  refine ⟨(hi.integral_prod_left.const_mul _).congr (.of_forall hslice), ?_⟩
  rw [integral_prod _ hi, ← integral_const_mul]
  exact integral_congr_ae (.of_forall hslice)

/-- The sides of the tetrahedra of the ideal triangulation, the faces numbered in the order
`x`, `w`, `v`, `z`, `y`, `u`. -/
def idealFaces : Fin 3 → Fin 4 → Fin 6 :=
  ![![3, 5, 1, 0], ![0, 4, 2, 1], ![4, 2, 5, 3]]

/-- **The ideal triangulation of the complement of `5₂`.** -/
theorem hasPartitionValue_ideal {X : OrderedTriangulation} (τ : Fin 3 ≃ X.Tet)
    (e : Fin 6 ≃ X.Face) (hε : ∀ k, X.sign (τ k) = 1)
    (he : ∀ k i, X.face (τ k) i = e (idealFaces k i)) (α : X.Shape)
    (h1 : 2 * α.angle (τ 2) 0 = α.angle (τ 0) 0 + α.angle (τ 1) 2)
    (h2 : α.angle (τ 2) 1 = α.angle (τ 0) 2 + α.angle (τ 1) 1) (hb : IsParameter b) :
    let A : Fin 3 → ℝ := fun k => α.angle (τ k) 0 / π
    let C : Fin 3 → ℝ := fun k => α.angle (τ k) 2 / π
    Integrable (fun x : ℝ =>
        waveProfile b x * Real.exp (-(2 * π * halfWidth b * idealExponent A C * x))) ∧
      α.HasPartitionValue b
        (exp (π * halfWidth b ^ 2 * idealPolynomial A C * I) *
          ∫ x : ℝ, waveProfile b x *
            Real.exp (-(2 * π * halfWidth b * idealExponent A C * x))) := by
  classical
  intro A C
  have hs : ∀ k, α.angle (τ k) 1 = π - α.angle (τ k) 0 - α.angle (τ k) 2 := fun k => by
    have := α.sum_angle (τ k)
    rw [Fin.sum_univ_three] at this
    linarith
  have hπ := Real.pi_pos
  have hsh : IsShape A C := ⟨fun k => div_pos (α.angle_pos _ _) hπ,
    fun k => div_pos (α.angle_pos _ _) hπ, fun k => by
      rw [← add_div, div_lt_one hπ]; linarith [hs k, α.angle_pos (τ k) 1]⟩
  have hA1 : 2 * A 2 = A 0 + C 1 := by
    simp only [A, C]; field_simp; linarith
  have hA2 : 1 - A 2 - C 2 = C 0 + (1 - A 1 - C 1) := by
    simp only [A, C]; rw [hs, hs] at h2; field_simp; linarith
  set eJ : Fin 3 ⊕ Fin 3 ≃ X.Face := finSumFinEquiv.trans e
  let g : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ := Matrix.toLin' !![-1, -1, 0; 1, 0, 1; -1, 0, 0]
  let M : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ := Matrix.toLin' !![1, 1, 1; 0, -1, 0; 0, 1, 1]
  have hM : |LinearMap.det M| = 1 := by
    simp [M, LinearMap.det_toLin', Matrix.det_fin_three]
  have hval : ∀ (p ℓ : Fin 3 → ℝ) k i, Sum.elim p (g p + M ℓ) (eJ.symm (X.face (τ k) i)) =
      ![p 0, p 1, p 2, (-p 0 - p 1) + (ℓ 0 + ℓ 1 + ℓ 2), (p 0 + p 2) - ℓ 1, -p 0 + (ℓ 1 + ℓ 2)]
        (idealFaces k i) := fun p ℓ k i => by
    rw [he]
    fin_cases k <;> fin_cases i <;>
      simp [idealFaces, eJ, g, M, Matrix.toLin'_apply, dotProduct,
        Fin.sum_univ_three, finSumFinEquiv, Fin.addCases] <;> ring
  obtain ⟨hsurj, hμ, hemb⟩ := constraintMeasure_eq_map_freePoint eJ τ g M hM
    fun p ℓ j => by
      simp only [OrderedTriangulation.faceForms, LinearMap.pi_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.proj_apply, hval]
      fin_cases j <;> simp [idealFaces] <;> ring
  have hint : ∀ p : Fin 3 → ℝ, α.integrand b (freePoint X eJ g p) =
      bodyIntegrand b A C (p 0) (p 0) (p 1) (p 2) := fun p => by
    have hp : ∀ k i, freePoint X eJ g p (X.face (τ k) i) =
        ![p 0, p 1, p 2, -p 0 - p 1, p 0 + p 2, -p 0] (idealFaces k i) := fun k i => by
      have h := hval p 0 k i
      simp only [map_zero, add_zero, Pi.zero_apply, sub_zero] at h
      exact h
    rw [OrderedTriangulation.Shape.integrand, ← τ.prod_comp, Fin.prod_univ_three]
    simp only [hε, tetrahedralFactor_eq hb, if_true, hp]
    simp [bodyIntegrand, idealFaces, A, C, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]
    ring_nf
  obtain ⟨K, κ, hK, hκ, hKle⟩ := exists_norm_bodyIntegrand_le hb hsh
  have hF : Integrable fun p : Fin 3 → ℝ => bodyIntegrand b A C (p 0) (p 0) (p 1) (p 2) := by
    refine ((integrable_exp_neg_sum_abs (n := 3) (κ := κ / 3) (by positivity)).const_mul K).mono'
      (((continuous_bodyIntegrand hb hsh).comp (by fun_prop : Continuous fun p : Fin 3 → ℝ =>
        (p 0, p 0, p 1, p 2))).aestronglyMeasurable) (.of_forall fun p => ?_)
    refine (hKle _ _ _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le)
    rw [Fin.sum_univ_three]
    have i1 := abs_sub_abs_le_abs_sub (p 0) (p 1)
    have i2 := abs_sub_abs_le_abs_sub (p 2) (p 1)
    rw [abs_sub_comm (p 2)] at i2
    nlinarith [abs_nonneg (p 0 - p 1), abs_nonneg (p 1 - p 2), abs_nonneg (p 1)]
  have hI : Integrable (α.integrand b) X.constraintMeasure := by
    rw [hμ, hemb.integrable_map_iff]
    exact hF.congr (.of_forall fun p => (hint p).symm)
  obtain ⟨hi1, hval1⟩ := integral_planeIntegrand_profile hb hsh hA1 hA2
  refine ⟨hi1, isClosed_of_forall_exists_face fun s => ?_, hsurj,
    eventually_mem_nhdsWithin.mono fun ε hε0 => ?_, ?_, hb.re_pos, hb.im_add_inv⟩
  · obtain ⟨t, i⟩ := s
    obtain ⟨k, rfl⟩ := τ.surjective t
    have hex : ∀ (k : Fin 3) (i : Fin 4), ∃ k' i', (k', i') ≠ (k, i) ∧
        idealFaces k' i' = idealFaces k i := by decide
    obtain ⟨k', i', hne, heq⟩ := hex k i
    exact ⟨(τ k', i'), fun h => hne (Prod.ext (τ.injective (congrArg Prod.fst h))
      (congrArg Prod.snd h :)), by simp only [he, heq]⟩
  · exact hI.mul_bdd (Complex.continuous_ofReal.comp
      (OrderedTriangulation.continuous_gaussianDamping ε)).aestronglyMeasurable
      (.of_forall fun x => OrderedTriangulation.norm_gaussianDamping_le (le_of_lt hε0) x)
  · refine (OrderedTriangulation.tendsto_integral_gaussianDamping hI).trans
      (le_of_eq (congrArg 𝓝 ?_))
    obtain ⟨-, h3⟩ := integral_fin_three hF
    rw [hμ, hemb.integral_map, integral_congr_ae (.of_forall hint), h3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, integral_bodyIntegrand_self hb hsh hA1 hA2]
    rw [integral_const_mul, ← hval1, mul_assoc]
    congr 2
    exact ((MeasurePreserving.id volume).prod (Measure.measurePreserving_neg
      (volume : Measure ℝ))).integral_comp
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding
      (planeIntegrand b (idealExponent A C) (A 2 - 1) (A 0 - A 2))

end QuantisationTheory.FiveTwo

end
