/-
The frame exponent on Siegel's half space.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Argument
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UnitInterval

/-!
# The frame exponent on Siegel's half space

Siegel's half space consists of the symmetric complex matrices `Z` with positive definite
imaginary part, the matrices of periods of two transverse Lagrangian subgroups in dual bases.
On it the frame exponent is the logarithm of `det (Z / i)` that is continuous and vanishes at
`Z = i`, and it is the only one.

## Main results

* `QuantisationTheory.exp_frameExponent_of_mem_siegel`: its exponential is `det (-i Z)`.
* `QuantisationTheory.continuousOn_frameExponent_siegel`: it is continuous there.
* `QuantisationTheory.frameExponent_eq_of_continuousOn`: every such logarithm equals it.
-/

noncomputable section

open Complex Set
open scoped Matrix unitInterval

namespace QuantisationTheory

open FarTopology.ConformalBlocks FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ}

/-- Siegel's half space: symmetric matrices with positive definite imaginary part. -/
def siegelHalfSpace (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {Z | Z.IsSymm ∧ (Z.map Complex.im).PosDef}

variable {Z : Matrix (Fin n) (Fin n) ℂ}

/-- On a non-zero vector the form of a point of the half space has positive imaginary part. -/
theorem im_dotProduct_pos (hZ : Z ∈ siegelHalfSpace n) {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ Z *ᵥ v).im := by
  set p : Fin n → ℝ := fun k => (v k).re with hp
  set q : Fin n → ℝ := fun k => (v k).im with hq
  set Y := Z.map Complex.im with hY
  have hsym : ∀ j k, Z k j = Z j k := fun j k => hZ.1.apply j k
  have hcross : (∑ j, ∑ k, (Z j k).re * (p j * q k - q j * p k)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hsym j k]; ring
  have e : (star v ⬝ᵥ Z *ᵥ v).im = p ⬝ᵥ Y *ᵥ p + q ⬝ᵥ Y *ᵥ q := by
    refine Eq.trans ?_ (add_zero _)
    rw [← hcross]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp [hY, hp, hq]
    ring
  have hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ Y *ᵥ x := fun x hx => by
    simpa using hZ.2.dotProduct_mulVec_pos hx
  have hnn : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ Y *ᵥ x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le
  rw [e]
  rcases eq_or_ne p 0 with h | h
  · have hq0 : q ≠ 0 := fun h' => hv (funext fun k => Complex.ext (congrFun h k) (congrFun h' k))
    exact add_pos_of_nonneg_of_pos (hnn p) (hpos q hq0)
  · exact add_pos_of_pos_of_nonneg (hpos p h) (hnn q)

/-- The points of the half space are invertible. -/
theorem det_ne_zero_of_mem_siegel (hZ : Z ∈ siegelHalfSpace n) : Z.det ≠ 0 := fun h => by
  obtain ⟨v, hv, hZv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  simpa [hZv] using im_dotProduct_pos hZ hv

/-- The eigenvalues of `Z⁻¹ Z̄` have norm one and none of them is `1`. -/
theorem norm_eq_one_and_ne_one_of_mem_roots (hZ : Z ∈ siegelHalfSpace n) {z : ℂ}
    (hz : z ∈ (conjRatio Z).charpoly.roots) : ‖z‖ = 1 ∧ z ≠ 1 := by
  have hdet : (Matrix.scalar (Fin n) z - conjRatio Z).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots'.1 hz).2
  obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [Matrix.sub_mulVec, sub_eq_zero] at hTv
  have he : Z.map (starRingEnd ℂ) *ᵥ v = z • (Z *ᵥ v) := by
    have h := congrArg (fun x => Z *ᵥ x) hTv
    simp only [conjRatio, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (det_ne_zero_of_mem_siegel hZ).isUnit, Matrix.one_mul] at h
    rw [← h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1
    ext k
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hc : starRingEnd ℂ (star v ⬝ᵥ Z *ᵥ v) = z * (star v ⬝ᵥ Z *ᵥ v) := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← he]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp [hZ.1.apply j k]
    ring
  have him := im_dotProduct_pos hZ hv
  set w := star v ⬝ᵥ Z *ᵥ v
  have hw : w ≠ 0 := fun h => by simp [h] at him
  refine ⟨?_, fun h1 => ?_⟩
  · have h := congrArg norm hc
    rw [Complex.norm_conj, norm_mul] at h
    exact (mul_left_eq_self₀.1 h.symm).resolve_right (norm_ne_zero_iff.2 hw)
  · rw [h1, one_mul] at hc
    exact him.ne' (Complex.conj_eq_iff_im.1 hc)

/-- The eigenvalue `1` does not occur on the half space. -/
theorem rootMultiplicity_one_of_mem_siegel (hZ : Z ∈ siegelHalfSpace n) :
    (conjRatio Z).charpoly.rootMultiplicity 1 = 0 :=
  Polynomial.rootMultiplicity_eq_zero fun h => (norm_eq_one_and_ne_one_of_mem_roots hZ
    (Polynomial.mem_roots'.2 ⟨(Matrix.charpoly_monic _).ne_zero, h⟩)).2 rfl

/-- The frame exponent is continuous on Siegel's half space. -/
theorem continuousOn_frameExponent_siegel :
    ContinuousOn (frameExponent : Matrix (Fin n) (Fin n) ℂ → ℂ) (siegelHalfSpace n) := by
  have : FirstCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℂ))
  rw [continuousOn_iff_continuous_domRestrict]
  have hd : Continuous fun Z : siegelHalfSpace n => (Z : Matrix (Fin n) (Fin n) ℂ).det :=
    continuous_subtype_val.matrix_det
  have hinv : Continuous fun Z : siegelHalfSpace n => (Z : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hd.inv₀ fun Z => det_ne_zero_of_mem_siegel Z.2).smul
      continuous_subtype_val.matrix_adjugate
  have hT : Continuous fun Z : siegelHalfSpace n => conjRatio (Z : Matrix (Fin n) (Fin n) ℂ) :=
    hinv.matrix_mul (continuous_subtype_val.matrix_map Complex.continuous_conj)
  have hA := continuous_frameArgument hT
    (fun Z z hz => (norm_eq_one_and_ne_one_of_mem_roots Z.2 hz).1)
    (fun Z => rootMultiplicity_one_of_mem_siegel Z.2)
  exact (continuous_ofReal.comp (hd.norm.log fun Z =>
    norm_ne_zero_iff.2 (det_ne_zero_of_mem_siegel Z.2))).add
      ((continuous_ofReal.comp hA).mul continuous_const)

/-- The segment from `i` to a point of the half space stays in it. -/
theorem segment_mem_siegel (hZ : Z ∈ siegelHalfSpace n) (t : I) :
    ((1 - (t : ℝ)) : ℂ) • (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) + ((t : ℝ) : ℂ) • Z ∈
      siegelHalfSpace n := by
  refine ⟨((Matrix.isSymm_one.smul _).smul _).add (hZ.1.smul _), ?_⟩
  have e : (((1 - (t : ℝ)) : ℂ) • (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) +
      ((t : ℝ) : ℂ) • Z).map Complex.im =
      (1 - (t : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) + (t : ℝ) • Z.map Complex.im := by
    ext j k
    simp [Matrix.one_apply]
    split_ifs <;> simp
  rw [e]
  rcases eq_or_lt_of_le t.2.1 with h | h
  · simpa [← h] using Matrix.PosDef.one
  · exact Matrix.PosDef.posSemidef_add (Matrix.PosDef.one.posSemidef.smul (sub_nonneg.2 t.2.2))
      (hZ.2.smul h)

/-- The frame exponent vanishes at `i`. -/
theorem frameExponent_I_smul_one :
    frameExponent (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 0 := by
  have hinv : (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = -Complex.I • 1 :=
    Matrix.inv_eq_left_inv (by simp [smul_smul])
  have hT : (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).map (starRingEnd ℂ) =
      Matrix.diagonal fun _ => (-1 : ℂ) := by
    rw [hinv]
    ext j k
    simp [Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hroots : (Polynomial.X + 1 : Polynomial ℂ).roots = {-1} := by
    simpa using Polynomial.roots_X_add_C (1 : ℂ)
  rw [frameExponent, frameArgument, hT, Matrix.charpoly_diagonal]
  simp [hroots, Multiset.map_nsmul, Multiset.sum_nsmul]

/-- **On Siegel's half space the exponential of the frame exponent is `det (Z / i)`.** -/
theorem exp_frameExponent_of_mem_siegel (hZ : Z ∈ siegelHalfSpace n) :
    Complex.exp (frameExponent Z) = (-Complex.I • Z).det := by
  set γ : I → Matrix (Fin n) (Fin n) ℂ := fun t =>
    ((1 - (t : ℝ)) : ℂ) • (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) + ((t : ℝ) : ℂ) • Z
    with hγ
  have hm : ∀ t, γ t ∈ siegelHalfSpace n := segment_mem_siegel hZ
  have hne : ∀ t, (-Complex.I • γ t).det ≠ 0 := fun t => by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero))
      (det_ne_zero_of_mem_siegel (hm t))
  have hγc : Continuous γ := by rw [hγ]; fun_prop
  set f : I → ℂ := fun t => Complex.exp (frameExponent (γ t)) / (-Complex.I • γ t).det with hf
  have hfc : Continuous f :=
    ((continuousOn_frameExponent_siegel.comp_continuous hγc hm).cexp).div₀
      (hγc.const_smul (-Complex.I)).matrix_det hne
  have hpow : ∀ t, f t ^ 4 = 1 := by
    intro t
    have hd := det_ne_zero_of_mem_siegel (hm t)
    have hI : ((-Complex.I) ^ Fintype.card (Fin n)) ^ 4 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num [neg_pow, Complex.I_pow_four]
    have h4 := exp_four_frameArgument
      fun z hz => (norm_eq_one_and_ne_one_of_mem_roots (hm t) hz).1
    rw [hf]
    simp only
    rw [div_pow, Matrix.det_smul, mul_pow, hI, one_mul, div_eq_one_iff_eq (pow_ne_zero _ hd),
      frameExponent, Complex.exp_add, mul_pow, ← Complex.exp_nat_mul (n := 4)
        ((frameArgument (γ t) : ℂ) * Complex.I),
      ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hd)]
    push_cast
    rw [← mul_assoc, h4, div_pow, show ((‖(γ t).det‖ : ℂ)) ^ 4 = (((‖(γ t).det‖ : ℂ)) ^ 2) ^ 2 by
      ring, ← Complex.mul_conj']
    have hc : starRingEnd ℂ (γ t).det ≠ 0 := (map_ne_zero _).2 hd
    field_simp
  have hfin : Finite {z : ℂ // z ^ 4 = 1} := by
    refine ((Polynomial.X ^ 4 - Polynomial.C (1 : ℂ)).roots.toFinset.finite_toSet.subset
      fun z hz => ?_).to_subtype
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, by simp [show z ^ 4 = 1 from hz]⟩
  have h0 : f 0 = 1 := by
    simp [hf, hγ, frameExponent_I_smul_one, smul_smul]
  have h1 := PreconnectedSpace.constant inferInstance
    (hfc.subtype_mk hpow : Continuous fun t => (⟨f t, hpow t⟩ : {z : ℂ // z ^ 4 = 1}))
    (x := 1) (y := 0)
  have h2 : f 1 = 1 := (congrArg Subtype.val h1).trans h0
  simp only [hf] at h2
  rw [div_eq_one_iff_eq (hne 1)] at h2
  simpa [hγ] using h2

/-- **The frame exponent is the only logarithm of `det (Z / i)` on Siegel's half space that is
continuous and vanishes at `i`.** -/
theorem frameExponent_eq_of_continuousOn {F : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hF : ContinuousOn F (siegelHalfSpace n))
    (hexp : ∀ Z ∈ siegelHalfSpace n, Complex.exp (F Z) = (-Complex.I • Z).det)
    (h0 : F (Complex.I • 1) = 0) (hZ : Z ∈ siegelHalfSpace n) : F Z = frameExponent Z := by
  set γ : I → Matrix (Fin n) (Fin n) ℂ := fun t =>
    ((1 - (t : ℝ)) : ℂ) • (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) + ((t : ℝ) : ℂ) • Z
    with hγ
  have hm : ∀ t, γ t ∈ siegelHalfSpace n := segment_mem_siegel hZ
  have hγc : Continuous γ := by rw [hγ]; fun_prop
  have hk : ∀ t, ∃ k : ℤ, F (γ t) = frameExponent (γ t) + k * (2 * Real.pi * Complex.I) :=
    fun t => Complex.exp_eq_exp_iff_exists_int.1
      ((hexp _ (hm t)).trans (exp_frameExponent_of_mem_siegel (hm t)).symm)
  choose k hk using hk
  have hre : ∀ t, (k t : ℝ) = (F (γ t) - frameExponent (γ t)).im / (2 * Real.pi) := fun t => by
    rw [hk t]
    simp [field]
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    exact ((Complex.continuous_im.comp ((hF.comp_continuous hγc hm).sub
      (continuousOn_frameExponent_siegel.comp_continuous hγc hm))).div_const _).congr
        fun t => (hre t).symm
  have h := hk 1
  rw [PreconnectedSpace.constant inferInstance hkc (x := 1) (y := 0)] at h
  have hk0 := hre 0
  simp [hγ, h0, frameExponent_I_smul_one] at hk0
  simpa [hγ, hk0] using h

end QuantisationTheory

end
