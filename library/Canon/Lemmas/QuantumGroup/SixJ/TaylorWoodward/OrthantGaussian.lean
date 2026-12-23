import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.Order.Star.Real

/-!
# Gaussian integrals over orthants

For a positive definite matrix `G` the integrals of `exp (-cGc/2)` and of its first two moments
over the orthant satisfy the identities of integration by parts, and the first is differentiable
in `G`.
-/

noncomputable section

open Matrix MeasureTheory Filter Topology Set

namespace QuantumGroup.SixJAsymptotic

variable {n : ℕ}

/-- The closed positive orthant. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {c | ∀ i, 0 ≤ c i}

/-- The Gaussian of a matrix. -/
def quadGauss (G : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) : ℝ :=
  Real.exp (-(c ⬝ᵥ G *ᵥ c) / 2)

/-- The mass of the orthant. -/
def orthantMass (G : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∫ c in orthant n, quadGauss G c

/-- The first moments of the orthant. -/
def orthantMoment (G : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∫ c in orthant n, c j * quadGauss G c

/-- The second moments of the orthant. -/
def orthantMoment₂ (G : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ∫ c in orthant n, c i * c j * quadGauss G c

/-- The matrix of a face of the orthant. -/
def faceMatrix (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  G.submatrix i.succAbove i.succAbove

theorem measurableSet_orthant : MeasurableSet (orthant n) := by
  simp only [orthant, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

theorem continuous_quadGauss (G : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadGauss G) := by
  unfold quadGauss dotProduct mulVec dotProduct
  fun_prop

theorem sq_le_dotProduct (c : Fin n → ℝ) (i : Fin n) : c i ^ 2 ≤ c ⬝ᵥ c := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => c j * c j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem dot_self_nonneg (c : Fin n → ℝ) : 0 ≤ c ⬝ᵥ c :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (c i)

/-- A positive definite form dominates a multiple of the sum of squares. -/
theorem exists_coercive {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ ε, 0 < ε ∧ ∀ c, ε * (c ⬝ᵥ c) ≤ c ⬝ᵥ G *ᵥ c := by
  set K : Set (Fin n → ℝ) := {x | x ⬝ᵥ x = 1}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
      (isBounded_iff_forall_norm_le.2 ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).2
        fun i => ?_⟩)
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 ((sq_le_dotProduct x i).trans (le_of_eq hx))
  have hscale : ∀ c : Fin n → ℝ, c ≠ 0 → (√(c ⬝ᵥ c))⁻¹ • c ∈ K ∧ 0 < c ⬝ᵥ c := fun c hc => by
    have hp : 0 < c ⬝ᵥ c := lt_of_le_of_ne (dot_self_nonneg c)
      fun h => hc (dotProduct_self_eq_zero.1 h.symm)
    refine ⟨?_, hp⟩
    simp only [K, Set.mem_ofPred, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hp.le]
  rcases K.eq_empty_or_nonempty with hne | hne
  · refine ⟨1, one_pos, fun c => ?_⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact absurd (hscale c hc).1 (by simp [hne])
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne
      (f := fun x => x ⬝ᵥ G *ᵥ x) (by unfold dotProduct mulVec dotProduct; fun_prop)
    refine ⟨x ⬝ᵥ G *ᵥ x, by simpa using hG.dotProduct_mulVec_pos (x := x) fun h => by simp [K, h] at hx,
      fun c => ?_⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · obtain ⟨hcK, hp⟩ := hscale c hc
      have h := hmin hcK
      simp only [Set.mem_ofPred, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le] at h
      rwa [le_inv_mul_iff₀ hp, mul_comm] at h

theorem one_add_le_mul_exp {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    1 + t ≤ (1 + 1 / δ) * Real.exp (δ * t) := by
  have h := Real.add_one_le_exp (δ * t)
  have h1 : t ≤ 1 / δ * Real.exp (δ * t) := by
    rw [one_div, le_inv_mul_iff₀ hδ]; linarith
  nlinarith [Real.one_le_exp (mul_nonneg hδ.le ht)]

/-- A polynomially bounded multiple of a coercive Gaussian is dominated by a Gaussian. -/
theorem abs_mul_quadGauss_le {G : Matrix (Fin n) (Fin n) ℝ} {ε K f : ℝ} {c : Fin n → ℝ}
    (hε : 0 < ε) (hG : ε * (c ⬝ᵥ c) ≤ c ⬝ᵥ G *ᵥ c) (hK : 0 ≤ K)
    (hf : |f| ≤ K * (1 + c ⬝ᵥ c)) :
    |f * quadGauss G c| ≤ K * (1 + 4 / ε) * Real.exp (-(ε / 4) * (c ⬝ᵥ c)) := by
  have ht : 0 ≤ c ⬝ᵥ c := dot_self_nonneg c
  have h1 := one_add_le_mul_exp (show 0 < ε / 4 by positivity) ht
  rw [one_div_div] at h1
  rw [abs_mul, quadGauss, abs_of_pos (Real.exp_pos _)]
  calc |f| * Real.exp (-(c ⬝ᵥ G *ᵥ c) / 2)
      ≤ K * (1 + c ⬝ᵥ c) * Real.exp (-(ε * (c ⬝ᵥ c)) / 2) :=
        mul_le_mul hf (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
    _ ≤ K * ((1 + 4 / ε) * Real.exp (ε / 4 * (c ⬝ᵥ c))) * Real.exp (-(ε * (c ⬝ᵥ c)) / 2) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_assoc _ (Real.exp _), ← Real.exp_add]; ring_nf

theorem integrable_exp_neg_dotProduct {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun c : Fin n → ℝ => Real.exp (-δ * (c ⬝ᵥ c)) := by
  have h := Integrable.fintype_prod (f := fun (_ : Fin n) (x : ℝ) => Real.exp (-δ * x ^ 2))
    (μ := fun _ => volume) fun _ => integrable_exp_neg_mul_sq hδ
  rw [← volume_pi] at h
  refine h.congr (Eventually.of_forall fun c => ?_)
  simp only [← Real.exp_sum, ← Finset.mul_sum, dotProduct, sq]

theorem integrableOn_mul_quadGauss {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {f : (Fin n → ℝ) → ℝ} (hc : Continuous f) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ c, |f c| ≤ K * (1 + c ⬝ᵥ c)) :
    IntegrableOn (fun c => f c * quadGauss G c) (orthant n) := by
  obtain ⟨ε, hε, hcoer⟩ := exists_coercive hG
  refine (((integrable_exp_neg_dotProduct (show 0 < ε / 4 by positivity)).const_mul
    (K * (1 + 4 / ε))).mono' (hc.mul (continuous_quadGauss G)).aestronglyMeasurable
      (Eventually.of_forall fun c => ?_)).integrableOn
  exact abs_mul_quadGauss_le hε (hcoer c) hK (hf c)

theorem abs_coord_le (c : Fin n → ℝ) (i : Fin n) : |c i| ≤ 1 * (1 + c ⬝ᵥ c) := by
  nlinarith [sq_le_dotProduct c i, sq_abs (c i), sq_nonneg (|c i| - 1)]

theorem abs_coord_mul_le (c : Fin n → ℝ) (i j : Fin n) : |c i * c j| ≤ 1 * (1 + c ⬝ᵥ c) := by
  rw [abs_mul]
  nlinarith [sq_le_dotProduct c i, sq_le_dotProduct c j, sq_abs (c i), sq_abs (c j),
    sq_nonneg (|c i| - |c j|)]

theorem integrableOn_quadGauss {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    IntegrableOn (quadGauss G) (orthant n) := by
  have := integrableOn_mul_quadGauss hG (continuous_const (y := (1 : ℝ))) zero_le_one fun c => by
    rw [abs_one]
    linarith [dot_self_nonneg c]
  simpa using this

/-- The derivative of the Gaussian along a coordinate. -/
theorem hasDerivAt_quadGauss {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.IsHermitian)
    (i : Fin (n + 1)) (c : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (fun y => quadGauss G (i.insertNth y c))
      (-((G *ᵥ i.insertNth x c) i) * quadGauss G (i.insertNth x c)) x := by
  have hins : ∀ b, HasDerivAt (fun y => (i.insertNth y c : Fin (n + 1) → ℝ) b)
      (if b = i then 1 else 0) x := fun b => by
    refine Fin.succAboveCases i ?_ (fun k => ?_) b
    · simp only [Fin.insertNth_apply_same, if_true]
      exact hasDerivAt_id x
    · simpa [Fin.succAbove_ne] using hasDerivAt_const x (c k)
  have hq : HasDerivAt (fun y => (i.insertNth y c : Fin (n + 1) → ℝ) ⬝ᵥ
      G *ᵥ (i.insertNth y c : Fin (n + 1) → ℝ)) (2 * (G *ᵥ i.insertNth x c) i) x := by
    simp only [dotProduct, mulVec]
    refine (HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => (hins a).fun_mul
      (HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => (hins b).const_mul (G a b))).congr_deriv ?_
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [two_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show G a i = G i a by simpa using hG.apply i a, mul_comm]
  exact (hq.neg.div_const 2).exp.congr_deriv (by simp only [quadGauss, Pi.neg_apply]; ring)

/-- **Integration by parts on the orthant.** -/
theorem orthant_integral_deriv {φ g : (Fin (n + 1) → ℝ) → ℝ} (i : Fin (n + 1))
    (hd : ∀ c x, HasDerivAt (fun y => φ (i.insertNth y c)) (g (i.insertNth x c)) x)
    (hg : IntegrableOn g (orthant (n + 1)))
    (hlim : ∀ c, Tendsto (fun x => φ (i.insertNth x c)) atTop (𝓝 0)) :
    ∫ c in orthant (n + 1), g c = -∫ c in orthant n, φ (i.insertNth 0 c) := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
  have happ : ∀ p : ℝ × (Fin n → ℝ), e p = i.insertNth p.1 p.2 := fun p => rfl
  have hpre : e ⁻¹' orthant (n + 1) = Ici 0 ×ˢ orthant n := by
    ext p
    simp [orthant, happ, Fin.forall_iff_succAbove i]
  have hint : Integrable (fun p => g (e p))
      ((volume.restrict (Ici (0 : ℝ))).prod (volume.restrict (orthant n))) := by
    rw [Measure.prod_restrict, ← hpre, ← Measure.volume_eq_prod]
    exact (he.integrableOn_comp_preimage e.measurableEmbedding).2 hg
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod_symm _ hint, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_left_ae] with c hc
  simp only [happ] at hc ⊢
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => hd c x) (hc.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl))
    (hlim c), zero_sub]

/-- Polynomially bounded multiples of the Gaussian vanish at infinity along a coordinate. -/
theorem tendsto_mul_quadGauss {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef)
    {f : (Fin (n + 1) → ℝ) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ c, |f c| ≤ K * (1 + c ⬝ᵥ c))
    (i : Fin (n + 1)) (c : Fin n → ℝ) :
    Tendsto (fun x => f (i.insertNth x c) * quadGauss G (i.insertNth x c)) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hcoer⟩ := exists_coercive hG
  refine squeeze_zero_norm (a := fun x => K * (1 + 4 / ε) * Real.exp (-(ε / 4) * x ^ 2))
    (fun x => ?_) ?_
  · refine (abs_mul_quadGauss_le hε (hcoer _) hK (hf _)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := sq_le_dotProduct (i.insertNth x c : Fin (n + 1) → ℝ) i
    rw [Fin.insertNth_apply_same] at this
    nlinarith
  · have h : Tendsto (fun x : ℝ => -(ε / 4) * x ^ 2) atTop atBot :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h).const_mul (K * (1 + 4 / ε))

theorem faceMatrix_posDef {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef)
    (i : Fin (n + 1)) : (faceMatrix G i).PosDef :=
  hG.submatrix Fin.succAbove_right_injective

theorem quadGauss_insertNth_zero (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (c : Fin n → ℝ) : quadGauss G (i.insertNth 0 c) = quadGauss (faceMatrix G i) c := by
  simp [quadGauss, faceMatrix, dotProduct, mulVec, Fin.sum_univ_succAbove _ i]

/-- The first moments solve a linear system with the masses of the faces. -/
theorem sum_mul_orthantMoment {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef)
    (i : Fin (n + 1)) : ∑ j, G i j * orthantMoment G j = orthantMass (faceMatrix G i) := by
  have hsum : ∀ c : Fin (n + 1) → ℝ, -((G *ᵥ c) i) * quadGauss G c =
      -∑ j, G i j * (c j * quadGauss G c) := fun c => by
    simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  have hint : ∀ j, IntegrableOn (fun c => G i j * (c j * quadGauss G c)) (orthant (n + 1)) :=
    fun j => (integrableOn_mul_quadGauss hG (continuous_apply j) zero_le_one
      fun c => abs_coord_le c j).const_mul _
  have key := orthant_integral_deriv (φ := quadGauss G) (g := fun c => -((G *ᵥ c) i) * quadGauss G c) i
    (fun c x => hasDerivAt_quadGauss hG.isHermitian i c x)
    (by simp only [hsum]; exact (integrable_finsetSum _ fun j _ => hint j).neg)
    (fun c => by
      simpa using tendsto_mul_quadGauss hG (f := fun _ => 1) zero_le_one (fun d => by
        rw [abs_one]
        linarith [dot_self_nonneg d]) i c)
  simp only [hsum, quadGauss_insertNth_zero] at key
  rw [integral_neg, integral_finsetSum _ fun j _ => hint j, neg_inj] at key
  simp only [integral_const_mul] at key
  exact key

/-- The second moments solve a linear system with the mass and the first moments of the faces. -/
theorem sum_mul_orthantMoment₂ {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hG : G.PosDef)
    (i j : Fin (n + 1)) : ∑ k, G i k * orthantMoment₂ G k j =
      (if i = j then orthantMass G else 0) +
        (i.insertNth 0 (orthantMoment (faceMatrix G i)) : Fin (n + 1) → ℝ) j := by
  set u : Fin (n + 1) → ℝ := fun b => if b = j then 1 else 0
  have hsum : ∀ c : Fin (n + 1) → ℝ, (u i - c j * (G *ᵥ c) i) * quadGauss G c =
      u i * quadGauss G c - ∑ k, G i k * (c k * c j * quadGauss G c) := fun c => by
    simp only [sub_mul, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ k, IntegrableOn (fun c => G i k * (c k * c j * quadGauss G c))
      (orthant (n + 1)) := fun k =>
    (integrableOn_mul_quadGauss hG ((continuous_apply k).mul (continuous_apply j)) zero_le_one
      fun c => abs_coord_mul_le c k j).const_mul _
  have hint0 : IntegrableOn (fun c => u i * quadGauss G c) (orthant (n + 1)) :=
    (integrableOn_quadGauss hG).const_mul _
  have hφd : ∀ c x, HasDerivAt (fun y => (i.insertNth y c : Fin (n + 1) → ℝ) j *
      quadGauss G (i.insertNth y c))
      ((u i - (i.insertNth x c : Fin (n + 1) → ℝ) j * (G *ᵥ i.insertNth x c) i) *
        quadGauss G (i.insertNth x c)) x := fun c x => by
    have hj : HasDerivAt (fun y => (i.insertNth y c : Fin (n + 1) → ℝ) j) (u i) x := by
      refine Fin.succAboveCases (α := fun b =>
        HasDerivAt (fun y => (i.insertNth y c : Fin (n + 1) → ℝ) b) (if i = b then 1 else 0) x)
        i ?_ (fun k => ?_) j
      · simp only [Fin.insertNth_apply_same, if_true]
        exact hasDerivAt_id x
      · simpa [(Fin.succAbove_ne i k).symm] using hasDerivAt_const x (c k)
    exact (hj.mul (hasDerivAt_quadGauss hG.isHermitian i c x)).congr_deriv (by ring)
  have key := orthant_integral_deriv (φ := fun c => c j * quadGauss G c)
    (g := fun c => (u i - c j * (G *ᵥ c) i) * quadGauss G c) i hφd
    (by simp only [hsum]; exact hint0.sub (integrable_finsetSum _ fun k _ => hint k))
    (fun c => tendsto_mul_quadGauss hG zero_le_one (fun d => abs_coord_le d j) i c)
  simp only [hsum] at key
  rw [integral_sub hint0 (integrable_finsetSum _ fun k _ => hint k),
    integral_finsetSum _ fun k _ => hint k] at key
  simp only [integral_const_mul, quadGauss_insertNth_zero] at key
  have hb : ∫ c in orthant n, (i.insertNth 0 c : Fin (n + 1) → ℝ) j * quadGauss (faceMatrix G i) c =
      (i.insertNth 0 (orthantMoment (faceMatrix G i)) : Fin (n + 1) → ℝ) j := by
    refine Fin.succAboveCases (α := fun b =>
      ∫ c in orthant n, (i.insertNth 0 c : Fin (n + 1) → ℝ) b * quadGauss (faceMatrix G i) c =
        (i.insertNth 0 (orthantMoment (faceMatrix G i)) : Fin (n + 1) → ℝ) b)
      i ?_ (fun k => ?_) j <;>
      simp [orthantMoment]
  rw [hb, ← orthantMass] at key
  simp only [orthantMoment₂]
  simp only [u, ite_mul, one_mul, zero_mul] at key
  linarith

/-- The derivative of the mass along a line of matrices. -/
theorem hasDerivAt_orthantMass {G Δ : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    HasDerivAt (fun s : ℝ => orthantMass (G + s • Δ))
      (-(∑ i, ∑ j, Δ i j * orthantMoment₂ G i j) / 2) 0 := by
  obtain ⟨ε, hε, hcoer⟩ := exists_coercive hG
  set C := ∑ i, ∑ j, |Δ i j| with hC
  have hC0 : 0 ≤ C := by positivity
  have hΔ : ∀ c : Fin n → ℝ, |c ⬝ᵥ Δ *ᵥ c| ≤ C * (c ⬝ᵥ c) := fun c => by
    have hij : ∀ i j, |c i * (Δ i j * c j)| ≤ |Δ i j| * (c ⬝ᵥ c) := fun i j => by
      rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |c i|, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      nlinarith [sq_le_dotProduct c i, sq_le_dotProduct c j, sq_abs (c i), sq_abs (c j),
        sq_nonneg (|c i| - |c j|)]
    have e : c ⬝ᵥ Δ *ᵥ c = ∑ i, ∑ j, c i * (Δ i j * c j) := by
      simp [dotProduct, mulVec, Finset.mul_sum]
    rw [e, hC, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hij i j)
  have hexp : ∀ (s : ℝ) (c : Fin n → ℝ),
      c ⬝ᵥ (G + s • Δ) *ᵥ c = c ⬝ᵥ G *ᵥ c + s * (c ⬝ᵥ Δ *ᵥ c) := fun s c => by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  set δ := ε / (2 * (C + 1)) with hδ
  have hcoer' : ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ c : Fin n → ℝ,
      ε / 2 * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G + s • Δ) *ᵥ c := fun s hs c => by
    have ht : 0 ≤ c ⬝ᵥ c := dot_self_nonneg c
    rw [mem_ball_zero_iff, Real.norm_eq_abs, hδ, lt_div_iff₀ (by positivity)] at hs
    have h1 : |s * (c ⬝ᵥ Δ *ᵥ c)| ≤ ε / 2 * (c ⬝ᵥ c) := by
      rw [abs_mul]
      calc |s| * |c ⬝ᵥ Δ *ᵥ c| ≤ |s| * (C * (c ⬝ᵥ c)) :=
            mul_le_mul_of_nonneg_left (hΔ c) (abs_nonneg s)
        _ ≤ ε / 2 * (c ⬝ᵥ c) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg s]) ht
    rw [hexp]
    linarith [hcoer c, (abs_le.1 h1).1]
  set F' := fun (s : ℝ) (c : Fin n → ℝ) => -(c ⬝ᵥ Δ *ᵥ c) / 2 * quadGauss (G + s • Δ) c
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (orthant n)) (F := fun s c => quadGauss (G + s • Δ) c) (F' := F')
    (bound := fun c => C / 2 * (1 + 4 / (ε / 2)) * Real.exp (-(ε / 2 / 4) * (c ⬝ᵥ c)))
    (Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ by positivity))
    (Eventually.of_forall fun s => (continuous_quadGauss _).aestronglyMeasurable)
    (by simpa [IntegrableOn] using integrableOn_quadGauss hG)
    (by
      refine (Continuous.mul ?_ (continuous_quadGauss _)).aestronglyMeasurable
      unfold dotProduct mulVec dotProduct
      fun_prop)
    (Eventually.of_forall fun c s hs => abs_mul_quadGauss_le (half_pos hε) (hcoer' s hs c)
      (by positivity) (by
        rw [abs_div, abs_neg, abs_two]
        have := hΔ c
        linarith))
    ((integrable_exp_neg_dotProduct (by positivity)).const_mul _).restrict
    (Eventually.of_forall fun c s _ => by
      have : HasDerivAt (fun s => -(c ⬝ᵥ (G + s • Δ) *ᵥ c) / 2) (-(c ⬝ᵥ Δ *ᵥ c) / 2) s := by
        simp only [hexp]
        simpa using ((((hasDerivAt_id s).mul_const (c ⬝ᵥ Δ *ᵥ c)).const_add
          (c ⬝ᵥ G *ᵥ c)).neg.div_const 2)
      exact this.exp.congr_deriv (by simp only [F', quadGauss]; ring))
  refine hderiv.2.congr_deriv ?_
  have hint : ∀ i j, IntegrableOn (fun c => -(Δ i j) / 2 * (c i * c j * quadGauss G c)) (orthant n) :=
    fun i j => (integrableOn_mul_quadGauss hG ((continuous_apply i).mul (continuous_apply j))
      zero_le_one fun c => abs_coord_mul_le c i j).const_mul _
  have e : ∀ c, F' 0 c = ∑ i, ∑ j, -(Δ i j) / 2 * (c i * c j * quadGauss G c) := fun c => by
    simp only [F', zero_smul, add_zero, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, orthantMoment₂]
  ring

end QuantumGroup.SixJAsymptotic
