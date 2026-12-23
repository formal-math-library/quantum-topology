/-
The continuity of the frame exponent in the Hermitian form of the periods.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Blocks
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Cayley
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearAlgebra
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The frame exponent and the Hermitian form of the periods

The frame exponent is continuous on the ratios of two isotropic frames whose pairing is fixed.
A real-linear map which preserves the imaginary part of an inner product and lengthens no vector
by more than a factor near one shortens none by more than such a factor, so it moves the inner
products little, and with them the frame exponent.  A block triangular matrix with the unit in
one corner has the exponent of its other block.

## Main results

* `FarTopology.ConformalBlocks.FrameCocycle.frameExponent_reindex_fromBlocks_one`.
* `FarTopology.ConformalBlocks.FrameCocycle.exists_pos_norm_frameExponent_sub_lt`.
-/

noncomputable section

open Complex
open scoped Matrix InnerProductSpace ComplexConjugate

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ}

/-- The frame exponent of a block triangular matrix with the unit as one diagonal block is that of
the other block. -/
theorem frameExponent_reindex_fromBlocks_one {a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin n)
    {A : Matrix (Fin a) (Fin a) ℂ} (hA : A.det ≠ 0) (Z : Matrix (Fin a) (Fin b) ℂ) :
    frameExponent (Matrix.reindex e e (Matrix.fromBlocks A Z 0 1)) = frameExponent A := by
  set M := Matrix.fromBlocks A Z 0 (1 : Matrix (Fin b) (Fin b) ℂ)
  have hinv : (Matrix.reindex e e M)⁻¹ =
      Matrix.reindex e e (Matrix.fromBlocks A⁻¹ (-(A⁻¹ * Z)) 0 1) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), Matrix.fromBlocks_one]
  have hmap : (Matrix.reindex e e M).map (starRingEnd ℂ) =
      Matrix.reindex e e
        (Matrix.fromBlocks (A.map (starRingEnd ℂ)) (Z.map (starRingEnd ℂ)) 0 1) := by
    ext i j
    simp only [M, Matrix.reindex_apply, Matrix.map_apply, Matrix.submatrix_apply]
    rcases e.symm i with i | i <;> rcases e.symm j with j | j <;>
      simp [Matrix.one_apply, apply_ite (starRingEnd ℂ)]
  have hroots : ((Matrix.reindex e e M)⁻¹ *
        (Matrix.reindex e e M).map (starRingEnd ℂ)).charpoly.roots =
      (A⁻¹ * A.map (starRingEnd ℂ)).charpoly.roots + b • {1} := by
    rw [hinv, hmap, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.reindex_apply, Matrix.charpoly_reindex, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    rw [Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.roots_mul
      (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
      Matrix.charpoly_one, Fintype.card_fin, ← map_one Polynomial.C, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C]
  have harg : frameArgument (Matrix.reindex e e M) = frameArgument A := by
    simp only [frameArgument, hroots, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
      Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton, if_true, smul_zero,
      add_zero]
  rw [frameExponent, frameExponent, harg, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

/-- The ratios of two isotropic frames with the pairing `C`. -/
def frameRatios (C : Matrix (Fin n) (Fin n) ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {R | ∃ P Q : Matrix (Fin n) (Fin n) ℂ, P.det ≠ 0 ∧ Q.det ≠ 0 ∧ HasRealGram P ∧ HasRealGram Q ∧
    crossMatrix P Q = C ∧ R = Q * P⁻¹}

/-- A ratio of two frames is invertible. -/
theorem det_ne_zero_of_mem_frameRatios {C : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin n) (Fin n) ℂ} (h : R ∈ frameRatios C) : R.det ≠ 0 := by
  obtain ⟨P, Q, hP, hQ, -, -, -, rfl⟩ := h
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero hQ (inv_ne_zero hP)

/-- **The frame exponent is continuous on ratios of isotropic frames with fixed pairing.** -/
theorem continuousOn_frameExponent (C : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousOn frameExponent (frameRatios C) := by
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  rw [continuousOn_iff_continuous_domRestrict]
  have hR : Continuous fun x : frameRatios C => (x : Matrix (Fin n) (Fin n) ℂ) :=
    continuous_subtype_val
  have harg : Continuous fun x : frameRatios C => frameArgument x.1 := by
    refine continuous_frameArgument (R := fun x : frameRatios C => x.1)
      (k := n - (toComplex C).rank) ?_ ?_ ?_
    · exact (continuous_inv_of_det_ne_zero hR fun x => det_ne_zero_of_mem_frameRatios x.2)
        |>.matrix_mul (hR.matrix_map Complex.continuous_conj)
    · intro x
      obtain ⟨P, Q, hP, hQ, gP, gQ, -, hx⟩ := x.2
      rw [hx]
      exact norm_root_ratio hP hQ gP gQ
    · intro x
      obtain ⟨P, Q, hP, hQ, gP, gQ, hC, hx⟩ := x.2
      rw [hx, rootMultiplicity_ratio hP hQ gP gQ, hC]
  exact (continuous_ofReal.comp (hR.matrix_det.norm.log fun x =>
      norm_ne_zero_iff.2 (det_ne_zero_of_mem_frameRatios x.2))).add
    ((continuous_ofReal.comp harg).mul continuous_const)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Isotropic bases of a complex inner product space, one written in the other by the conjugate
of `R`, exhibit `R` as a ratio of frames. -/
theorem mem_frameRatios_of_inner (hn : Module.finrank ℂ V = n) {u v : Fin n → V}
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (huu : ∀ i j, (⟪u i, u j⟫_ℂ).im = 0) (hvv : ∀ i j, (⟪v i, v j⟫_ℂ).im = 0)
    {R : Matrix (Fin n) (Fin n) ℂ} (hR : ∀ i, v i = ∑ j, conj (R i j) • u j) :
    R ∈ frameRatios (Matrix.of fun i l => (⟪v i, u l⟫_ℂ).im) := by
  let o : OrthonormalBasis (Fin n) ℂ V := (stdOrthonormalBasis ℂ V).reindex (finCongr hn)
  let M : (Fin n → V) → Matrix (Fin n) (Fin n) ℂ := fun w =>
    Matrix.of fun i k => conj (o.repr (w i) k)
  have hgram : ∀ (w w' : Fin n → V) (i l : Fin n), (M w * (M w')ᴴ) i l = ⟪w i, w' l⟫_ℂ := by
    intro w w' i l
    rw [← o.repr.inner_map_map (w i) (w' l), PiLp.inner_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [M, mul_comm]
  have hdet : ∀ w : Fin n → V, LinearIndependent ℂ w → (M w).det ≠ 0 := by
    intro w hw
    have h := (Module.Basis.is_basis_iff_det o.toBasis).1
      ⟨hw, hw.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin n).trans hn.symm)⟩
    have e : M w = ((o.toBasis.toMatrix w).transpose).map (starRingEnd ℂ) := by
      ext i k
      simp [M, Module.Basis.toMatrix_apply]
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
    exact (map_ne_zero (starRingEnd ℂ)).2 h.ne_zero
  have hQ : M v = R * M u := by
    ext i k
    simp [M, hR i, Matrix.mul_apply, map_sum]
  refine ⟨M u, M v, hdet u hu, hdet v hv, ?_, ?_, ?_, ?_⟩
  · ext i l
    simp [hgram, huu]
  · ext i l
    simp [hgram, hvv]
  · ext i l
    simp [crossMatrix, hgram]
  · rw [hQ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet u hu)),
      Matrix.mul_one]

omit [FiniteDimensional ℂ V] in
/-- The inner products of a frame written in another one. -/
theorem inner_eq_mul_inner {u v : Fin n → V} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : ∀ i, v i = ∑ j, conj (R i j) • u j) :
    Matrix.of (fun i l => ⟪v i, u l⟫_ℂ) = R * Matrix.of fun i l => ⟪u i, u l⟫_ℂ := by
  ext i l
  simp [hR i, sum_inner, inner_smul_left, Matrix.mul_apply]

omit [FiniteDimensional ℂ V] in
/-- An independent family has an invertible matrix of inner products. -/
theorem det_inner_ne_zero {u : Fin n → V} (hu : LinearIndependent ℂ u) :
    (Matrix.of fun i l => ⟪u i, u l⟫_ℂ).det ≠ 0 := fun h => by
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine hc0 (funext fun l => Fintype.linearIndependent_iff.1 hu c ?_ l)
  have key : ∀ i, ⟪u i, ∑ l, c l • u l⟫_ℂ = 0 := fun i => by
    rw [inner_sum]
    exact (Finset.sum_congr rfl fun l _ => by
      rw [inner_smul_right]; exact mul_comm _ _).trans (congrFun hc i)
  rw [← inner_self_eq_zero (𝕜 := ℂ), sum_inner]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, key, mul_zero]

/-- **The frame exponent moves little under symplectic maps which lengthen little.** -/
theorem exists_pos_norm_frameExponent_sub_lt (hn : Module.finrank ℂ V = n) {u v : Fin n → V}
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (huu : ∀ i j, (⟪u i, u j⟫_ℂ).im = 0) (hvv : ∀ i j, (⟪v i, v j⟫_ℂ).im = 0)
    {R : Matrix (Fin n) (Fin n) ℂ} (hR : ∀ i, v i = ∑ j, conj (R i j) • u j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
      [FiniteDimensional ℂ V'] (T : V →ₗ[ℝ] V'), Module.finrank ℂ V' = n →
      (∀ x y, (⟪T x, T y⟫_ℂ).im = (⟪x, y⟫_ℂ).im) → (∀ x, ‖T x‖ ≤ (1 + η) * ‖x‖) →
      ∀ R' : Matrix (Fin n) (Fin n) ℂ, (∀ i, T (v i) = ∑ j, conj (R' i j) • T (u j)) →
        R'.det ≠ 0 ∧ ‖frameExponent R' - frameExponent R‖ < ε := by
  set C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l => (⟪v i, u l⟫_ℂ).im
  let f : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ :=
    fun M => Matrix.of M.1 * (Matrix.of M.2)⁻¹
  set H₀ : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) :=
    (fun i l => ⟪v i, u l⟫_ℂ, fun i l => ⟪u i, u l⟫_ℂ)
  have hf₀ : f H₀ = R := by
    show Matrix.of (fun i l => ⟪v i, u l⟫_ℂ) * (Matrix.of fun i l => ⟪u i, u l⟫_ℂ)⁻¹ = R
    rw [inner_eq_mul_inner hR, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_inner_ne_zero hu)), Matrix.mul_one]
  have hf : ContinuousAt f H₀ := by
    have hdet : (Matrix.of H₀.2).det ≠ 0 := det_inner_ne_zero hu
    have hinv : ContinuousAt Inv.inv (Matrix.of H₀.2) := continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)
    refine ContinuousAt.mul (continuous_matrix fun i j => by simp; fun_prop).continuousAt ?_
    exact ContinuousAt.comp (g := Inv.inv) (f := fun M : (Fin n → Fin n → ℂ) × _ => Matrix.of M.2)
      hinv (continuous_matrix fun i j => by simp; fun_prop).continuousAt
  have hmem := mem_frameRatios_of_inner hn hu hv huu hvv hR
  have hg : ContinuousWithinAt (fun M => frameExponent (f M)) (f ⁻¹' frameRatios C) H₀ :=
    ((continuousOn_frameExponent C) _ (hf₀.symm ▸ hmem)).comp hf.continuousWithinAt
      fun M hM => hM
  obtain ⟨ρ, hρ, hclose⟩ := Metric.continuousWithinAt_iff.1 hg ε hε
  obtain ⟨B, hB, hBu, hBv⟩ : ∃ B : ℝ, 0 < B ∧ (∀ i, ‖u i‖ ^ 2 ≤ B) ∧ ∀ i, ‖v i‖ ^ 2 ≤ B := by
    refine ⟨1 + (∑ i, ‖u i‖ ^ 2) + ∑ i, ‖v i‖ ^ 2, by positivity, fun i => ?_, fun i => ?_⟩
    · nlinarith [Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i),
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖v j‖]
    · nlinarith [Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i),
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖u j‖]
  refine ⟨min 1 (ρ / (4 * B)), lt_min one_pos (by positivity), ?_⟩
  intro V' _ _ _ T hn' him hle R' hR'
  set η := min 1 (ρ / (4 * B))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη0 : 0 ≤ η := le_min zero_le_one (by positivity)
  -- a symplectic map which lengthens little shortens little
  have hsq : ∀ x, |‖T x‖ ^ 2 - ‖x‖ ^ 2| ≤ 3 * η * ‖x‖ ^ 2 := by
    intro x
    have hup : ‖T x‖ ^ 2 ≤ (1 + η) ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle x) 2
    have hlow : ‖x‖ ^ 2 ≤ (1 + η) * ‖T x‖ * ‖x‖ := by
      have h1 : (⟪T x, T (Complex.I • x)⟫_ℂ).im = ‖x‖ ^ 2 := by
        rw [him, inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp [← Complex.ofReal_pow]
      have h2 := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (T x) (T (Complex.I • x)))
      rw [h1, abs_of_nonneg (sq_nonneg _)] at h2
      have h3 := hle (Complex.I • x)
      rw [norm_smul, Complex.norm_I, one_mul] at h3
      calc ‖x‖ ^ 2 ≤ ‖T x‖ * ‖T (Complex.I • x)‖ := h2
        _ ≤ ‖T x‖ * ((1 + η) * ‖x‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = _ := by ring
    have hlow' : ‖x‖ ≤ (1 + η) * ‖T x‖ := by
      rcases eq_or_lt_of_le (norm_nonneg x) with h | h
      · rw [← h]; positivity
      · exact le_of_mul_le_mul_right (by linarith [pow_two ‖x‖]) h
    have hlow2 : ‖x‖ ^ 2 ≤ (1 + η) ^ 2 * ‖T x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hlow' 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖T x‖, mul_nonneg hη0 (sq_nonneg ‖x‖),
      mul_nonneg hη0 (sq_nonneg ‖T x‖)]
  have hinner : ∀ x y, ‖x‖ ^ 2 ≤ B → ‖y‖ ^ 2 ≤ B →
      ‖⟪T x, T y⟫_ℂ - ⟪x, y⟫_ℂ‖ ≤ 3 * η * B := by
    intro x y hx hy
    have hre : |(⟪T x, T y⟫_ℂ).re - (⟪x, y⟫_ℂ).re| ≤ 3 * η * B := by
      have h1 := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ) (T x) (T y)
      have h2 := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ) x y
      simp only [RCLike.re_to_complex, ← map_add, ← map_sub, ← pow_two] at h1 h2
      rw [h1, h2]
      have hp := parallelogram_law_with_norm ℂ x y
      have ha := abs_le.1 (hsq (x + y))
      have hb := abs_le.1 (hsq (x - y))
      rw [abs_le]
      constructor <;> nlinarith
    rw [show ⟪T x, T y⟫_ℂ - ⟪x, y⟫_ℂ = (((⟪T x, T y⟫_ℂ).re - (⟪x, y⟫_ℂ).re : ℝ) : ℂ) from
      Complex.ext (by simp) (by simp [him]), Complex.norm_real]
    exact hre
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun x hx => ?_
    have h := hsq x
    rw [hx, norm_zero] at h
    by_contra hx0
    have hpos : 0 < ‖x‖ ^ 2 := by positivity
    have h' := him x (Complex.I • x)
    rw [hx, inner_zero_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at h'
    simp [← Complex.ofReal_pow] at h'
    exact hx0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'.symm))
  have hli : ∀ w : Fin n → V, LinearIndependent ℂ w → (∀ i j, (⟪w i, w j⟫_ℂ).im = 0) →
      LinearIndependent ℂ fun i => T (w i) := by
    intro w hw hiso
    refine linearIndependent_complex_of_isotropic
      (W := Submodule.span ℝ (Set.range fun i => T (w i))) (fun a ha b hb => ?_)
      (fun i => Submodule.subset_span (Set.mem_range_self i))
      ((hw.restrict_scalars (smul_left_injective ℝ one_ne_zero)).map' T
        (LinearMap.ker_eq_bot.2 hTinj))
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨i, rfl⟩ := ha
        obtain ⟨j, rfl⟩ := hb
        rw [him, hiso]
      | zero => simp
      | add b b' _ _ h h' => simp [inner_add_right, h, h']
      | smul r b _ h => simp [inner_smul_right_eq_smul, h]
    | zero => simp
    | add a a' _ _ h h' => simp [inner_add_left, h, h']
    | smul r a _ h => simp [inner_smul_left_eq_smul, h]
  have hmem' : R' ∈ frameRatios C := by
    have h := mem_frameRatios_of_inner hn' (hli u hu huu) (hli v hv hvv)
      (fun i j => by rw [him, huu]) (fun i j => by rw [him, hvv]) hR'
    simpa only [him] using h
  set H' : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) :=
    (fun i l => ⟪T (v i), T (u l)⟫_ℂ, fun i l => ⟪T (u i), T (u l)⟫_ℂ)
  have hf' : f H' = R' := by
    show Matrix.of (fun i l => ⟪T (v i), T (u l)⟫_ℂ) *
      (Matrix.of fun i l => ⟪T (u i), T (u l)⟫_ℂ)⁻¹ = R'
    rw [inner_eq_mul_inner hR', Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_inner_ne_zero (hli u hu huu))),
      Matrix.mul_one]
  refine ⟨det_ne_zero_of_mem_frameRatios hmem', ?_⟩
  have hlt : 3 * η * B < ρ := by
    have h : η * (4 * B) ≤ ρ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  have hdist : dist H' H₀ < ρ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor <;> refine (dist_pi_lt_iff hρ).2 fun i => (dist_pi_lt_iff hρ).2 fun l => ?_ <;>
      rw [dist_eq_norm]
    · exact (hinner _ _ (hBv i) (hBu l)).trans_lt hlt
    · exact (hinner _ _ (hBu i) (hBu l)).trans_lt hlt
  have hH' : H' ∈ f ⁻¹' frameRatios C := by rwa [Set.mem_preimage, hf']
  have := hclose hH' hdist
  rwa [hf', hf₀, dist_eq_norm] at this

end FarTopology.ConformalBlocks.FrameCocycle

end
