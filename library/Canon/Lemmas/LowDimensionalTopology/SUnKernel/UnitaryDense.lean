/-
Polynomials do not vanish identically near a tuple of unitary matrices.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.MvPolynomial

/-!
# Unitary tuples are dense for the Zariski topology

A non-zero polynomial in the entries of a tuple of complex matrices is non-zero at some tuple of
unitary matrices in any given open set that contains one: in a Cayley chart the unitary matrices
are the real points of a linear space.

## Main results

* `LowDimensionalTopology.SUnKernel.exists_unitary_eval_ne_zero`
-/

open Matrix MvPolynomial Filter Topology

namespace LowDimensionalTopology.SUnKernel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The point of a tuple of matrices, as a family of entries. -/
def entries {R : Type*} (Z : ι → Matrix κ κ R) : ι × κ × κ → R :=
  fun v => Z v.1 v.2.1 v.2.2

/-- The linear chart of the skew-Hermitian matrices by real matrices, complexified. -/
noncomputable def skewChart (R : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  Complex.I • ((R + Rᵀ) + Complex.I • (R - Rᵀ))

omit [Fintype κ] [DecidableEq κ] in
/-- Every matrix is in the complexified chart. -/
theorem exists_skewChart_eq (Z : Matrix κ κ ℂ) : ∃ R, skewChart R = Z := by
  refine ⟨(1 / (2 * (1 + Complex.I))) • ((-Complex.I) • Z) +
    (Complex.I / (2 * (1 + Complex.I))) • ((-Complex.I) • Z)ᵀ, ?_⟩
  have h1 : (1 : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  ext i j
  simp only [skewChart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]
  field_simp
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by
    rw [pow_succ, Complex.I_sq, neg_one_mul], show Complex.I ^ 4 = 1 by
    rw [pow_succ, pow_succ, Complex.I_sq]; simp]
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- At real matrices the chart is skew-Hermitian. -/
theorem star_skewChart (R : κ → κ → ℝ) :
    star (skewChart (Matrix.of fun i j => (R i j : ℂ))) =
      -skewChart (Matrix.of fun i j => (R i j : ℂ)) := by
  ext i j
  simp [skewChart, Matrix.transpose_apply]
  ring

/-- The determinant of `1 - Z` is non-zero for a skew-Hermitian matrix. -/
theorem det_one_sub_ne_zero {Z : Matrix κ κ ℂ} (hZ : star Z = -Z) : (1 - Z).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hZv : Z *ᵥ v = v := by
    rw [Matrix.sub_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have h1 : star (star v ⬝ᵥ (Z *ᵥ v)) = -(star v ⬝ᵥ (Z *ᵥ v)) := by
    rw [← star_dotProduct, star_mulVec, ← dotProduct_mulVec, ← star_eq_conjTranspose, hZ,
      Matrix.neg_mulVec, dotProduct_neg]
  rw [hZv] at h1
  have h3 : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by rw [← star_dotProduct]
  rw [h3] at h1
  have h0 : star v ⬝ᵥ v = 0 := by linear_combination (1 / 2 : ℂ) * h1
  refine hv0 (funext fun i => ?_)
  have h4 : ∑ j, Complex.normSq (v j) = 0 := by
    have : ((∑ j, Complex.normSq (v j) : ℝ) : ℂ) = 0 := by
      rw [← h0, dotProduct, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => by
        simp [Complex.normSq_eq_conj_mul_self]
    exact_mod_cast this
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (v j)).1 h4 i
    (Finset.mem_univ i)

/-- The Cayley chart at a unitary matrix, cleared of the denominator. -/
def cayley (U Z : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  U * ((1 + Z) * (1 - Z).adjugate)

/-- At a skew-Hermitian matrix the Cayley chart is unitary. -/
theorem cayley_mem_unitaryGroup {U Z : Matrix κ κ ℂ} (hU : U ∈ unitaryGroup κ ℂ)
    (hZ : star Z = -Z) : ((1 - Z).det)⁻¹ • cayley U Z ∈ unitaryGroup κ ℂ := by
  have hd := det_one_sub_ne_zero hZ
  have he : ((1 - Z).det)⁻¹ • cayley U Z = U * ((1 + Z) * (1 - Z)⁻¹) := by
    rw [cayley, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.mul_smul]
  rw [he]
  refine mul_mem hU (mem_unitaryGroup_iff.2 ?_)
  have hu : IsUnit (1 - Z).det := isUnit_iff_ne_zero.2 hd
  have hc : (1 + Z) * (1 - Z) = (1 - Z) * (1 + Z) := by noncomm_ring
  have hs : star ((1 + Z) * (1 - Z)⁻¹) = (1 + Z)⁻¹ * (1 - Z) := by
    rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv,
      ← star_eq_conjTranspose, ← star_eq_conjTranspose]
    simp [hZ, sub_eq_add_neg]
  have hu' : IsUnit (1 + Z).det := by
    have h := det_one_sub_ne_zero (Z := -Z) (by simp [hZ])
    rw [sub_neg_eq_add] at h
    exact isUnit_iff_ne_zero.2 h
  rw [hs]
  calc (1 + Z) * (1 - Z)⁻¹ * ((1 + Z)⁻¹ * (1 - Z))
      = (1 + Z) * ((1 + Z) * (1 - Z))⁻¹ * (1 - Z) := by
        rw [Matrix.mul_inv_rev]; simp only [mul_assoc]
    _ = (1 + Z) * ((1 - Z) * (1 + Z))⁻¹ * (1 - Z) := by rw [hc]
    _ = 1 := by
        rw [Matrix.mul_inv_rev, ← mul_assoc (1 + Z), mul_nonsing_inv _ hu', one_mul,
          nonsing_inv_mul _ hu]

/-- A non-zero polynomial in the entries is non-zero at some unitary tuple in any open set that
contains a unitary tuple. -/
theorem exists_unitary_eval_ne_zero {f : MvPolynomial (ι × κ × κ) ℂ} (hf : f ≠ 0)
    {V : Set (ι → Matrix κ κ ℂ)} (hV : IsOpen V) {U₀ : ι → Matrix κ κ ℂ} (hU₀ : U₀ ∈ V)
    (hU : ∀ i, U₀ i ∈ unitaryGroup κ ℂ) :
    ∃ U ∈ V, (∀ i, U i ∈ unitaryGroup κ ℂ) ∧ eval (entries U) f ≠ 0 := by
  by_contra H
  push Not at H
  set pt : (ι × κ × κ → ℂ) → ι → Matrix κ κ ℂ := fun r i =>
      skewChart (Matrix.of fun a b => r (i, a, b))
  set val : (ι × κ × κ → ℂ) → ι → Matrix κ κ ℂ :=
    fun r i => ((1 - pt r i).det)⁻¹ • cayley (U₀ i) (pt r i)
  set P : ι → Matrix κ κ (MvPolynomial (ι × κ × κ) ℂ) := fun i =>
    Matrix.of fun a b => C Complex.I * (X (i, a, b) + X (i, b, a) +
      C Complex.I * (X (i, a, b) - X (i, b, a)))
  have hP : ∀ r i, (P i).map (eval r) = pt r i := fun r i => by
    ext a b
    simp [P, pt, skewChart]
    ring
  set den : MvPolynomial (ι × κ × κ) ℂ := ∏ i, (1 - P i).det
  have hden : ∀ r, eval r den = ∏ i, (1 - pt r i).det := fun r => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _), hP,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hclear : ∀ q : MvPolynomial (ι × κ × κ) ℂ, ∃ (num : MvPolynomial (ι × κ × κ) ℂ) (N : ℕ),
      ∀ r, eval r den ≠ 0 → eval r num = eval r den ^ N * eval (entries (val r)) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 0, fun r _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨n₁, N₁, h₁⟩ := hp
      obtain ⟨n₂, N₂, h₂⟩ := hq
      exact ⟨den ^ N₂ * n₁ + den ^ N₁ * n₂, N₁ + N₂, fun r hr => by
        simp [h₁ r hr, h₂ r hr]; ring⟩
    | mul_X p v hp =>
      obtain ⟨n₁, N₁, h₁⟩ := hp
      obtain ⟨i, a, b⟩ := v
      classical
      refine ⟨n₁ * ((∏ j ∈ Finset.univ.erase i, (1 - P j).det) *
        ((((U₀ i).map C) * ((1 + P i) * (1 - P i).adjugate) :
          Matrix κ κ (MvPolynomial (ι × κ × κ) ℂ)) a b)), N₁ + 1, fun r hr => ?_⟩
      have hi : (1 - pt r i).det ≠ 0 := by
        rw [hden] at hr
        exact Finset.prod_ne_zero_iff.1 hr i (Finset.mem_univ i)
      have hM : eval r (((((U₀ i).map C) * ((1 + P i) * (1 - P i).adjugate) :
          Matrix κ κ (MvPolynomial (ι × κ × κ) ℂ)) a b)) =
          cayley (U₀ i) (pt r i) a b := by
        have : ((((U₀ i).map C) * ((1 + P i) * (1 - P i).adjugate))).map (eval r) =
            cayley (U₀ i) (pt r i) := by
          change (eval r).mapMatrix _ = _
          rw [map_mul, map_mul, RingHom.map_adjugate, map_add, map_sub, map_one]
          simp only [RingHom.mapMatrix_apply, hP, Matrix.map_map, cayley]
          congr 1
          ext; simp
        exact congrFun (congrFun this a) b
      have herase : eval r (∏ j ∈ Finset.univ.erase i, (1 - P j).det) * (1 - pt r i).det =
          eval r den := by
        rw [show den = (∏ j ∈ Finset.univ.erase i, (1 - P j).det) * (1 - P i).det from
          (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm, map_mul]
        congr 1
        rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub _), hP,
          Matrix.map_one _ (map_zero _) (map_one _)]
      simp only [map_mul, eval_X, hM, h₁ r hr, pow_succ, entries, val, Matrix.smul_apply,
        smul_eq_mul]
      rw [← herase]
      field_simp
  obtain ⟨num, N, hnum⟩ := hclear f
  have hreal : ∀ r : ι × κ × κ → ℝ, eval (fun v => (r v : ℂ)) den ≠ 0 := fun r => by
    rw [hden, Finset.prod_ne_zero_iff]
    exact fun i _ => det_one_sub_ne_zero (star_skewChart _)
  have hval0 : val (fun _ => 0) = U₀ := by
    funext i
    have : pt (fun _ => 0) i = 0 := by ext a b; simp [pt, skewChart]
    simp [val, this, cayley]
  have hcont : ContinuousAt (fun r : ι × κ × κ → ℝ => val fun v => (r v : ℂ)) 0 := by
    refine continuousAt_pi.2 fun i => ?_
    have hpt : Continuous fun r : ι × κ × κ → ℝ => pt (fun v => (r v : ℂ)) i := by
      simp only [pt, skewChart]; fun_prop
    simp only [val]
    refine ContinuousAt.fun_smul ?_ ?_
    · exact ((continuous_const.sub hpt).matrix_det.continuousAt).inv₀
        (det_one_sub_ne_zero (star_skewChart _))
    · simp only [cayley]
      exact (continuous_const.matrix_mul ((continuous_const.add hpt).matrix_mul
        (continuous_const.sub hpt).matrix_adjugate)).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (hV.mem_nhds (by
    simpa [hval0] using hU₀)))
  have hzero : num = 0 := by
    refine MvPolynomial.funext_set (fun _ => ((↑) : ℝ → ℂ) '' Set.Ioo (-ε) ε)
      (fun _ => (Set.Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn)
      fun x hx => ?_
    choose r hr hrx using fun v => hx v (Set.mem_univ v)
    obtain rfl : x = fun v => (r v : ℂ) := funext fun v => (hrx v).symm
    rw [hnum _ (hreal r), map_zero, H _ (hball (mem_ball_zero_iff.2 ((pi_norm_lt_iff hε).2
      fun v => abs_lt.2 (hr v)))) fun i => cayley_mem_unitaryGroup (hU i) (star_skewChart _),
      mul_zero]
  set Q : MvPolynomial (ι × κ × κ) ℂ := ∏ i,
    ((star (U₀ i)).map C * (Matrix.of fun a b => X (i, a, b)) + 1).det
  have hQev : ∀ x : ι × κ × κ → ℂ,
      eval x Q = ∏ i, (star (U₀ i) * (Matrix.of fun a b => x (i, a, b)) + 1).det := fun x => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [RingHom.map_det]
    congr 1
    simp only [map_add, map_mul, map_one, RingHom.mapMatrix_apply, Matrix.map_map]
    congr 2 <;> (ext; simp)
  have hQ : Q ≠ 0 := fun h => by
    have h1 := congrArg (eval (entries U₀)) h
    rw [hQev, map_zero, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, -, h2⟩ := h1
    rw [show (Matrix.of fun a b => entries U₀ (i, a, b)) = U₀ i from rfl,
      (mem_unitaryGroup_iff').1 (hU i), show (1 : Matrix κ κ ℂ) + 1 = (2 : ℂ) • 1 by
        rw [two_smul], det_smul, det_one, mul_one] at h2
    exact pow_ne_zero _ two_ne_zero h2
  refine hf ((mul_eq_zero.1 (MvPolynomial.funext fun x => ?_ : f * Q = 0)).resolve_right hQ)
  rw [map_mul, map_zero, mul_eq_zero]
  by_cases hx : eval x Q = 0
  · exact .inr hx
  left
  rw [hQev, Finset.prod_eq_zero_iff] at hx
  push Not at hx
  set W : ι → Matrix κ κ ℂ := fun i => star (U₀ i) * Matrix.of fun a b => x (i, a, b)
  have hW : ∀ i, IsUnit (W i + 1).det := fun i =>
    isUnit_iff_ne_zero.2 (hx i (Finset.mem_univ i))
  choose R hR using fun i => exists_skewChart_eq ((W i - 1) * (W i + 1)⁻¹)
  set r : ι × κ × κ → ℂ := fun v => R v.1 v.2.1 v.2.2
  have hpt : ∀ i, pt r i = (W i - 1) * (W i + 1)⁻¹ := fun i => hR i
  have hsub : ∀ i, 1 - pt r i = (2 : ℂ) • (W i + 1)⁻¹ := fun i => by
    rw [hpt]
    conv_lhs => arg 1; rw [← mul_nonsing_inv _ (hW i)]
    rw [← sub_mul, add_sub_sub_cancel, ← two_smul ℂ (1 : Matrix κ κ ℂ), Matrix.smul_mul, one_mul]
  have hdet : ∀ i, (1 - pt r i).det ≠ 0 := fun i => by
    rw [hsub, det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (inv_ne_zero (hW i).ne_zero)
  have hvr : entries (val r) = x := by
    funext v
    obtain ⟨i, a, b⟩ := v
    have hd : (1 - pt r i).det ≠ 0 := hdet i
    have h1 : (1 + pt r i) = (2 : ℂ) • (W i * (W i + 1)⁻¹) := by
      rw [hpt]
      conv_lhs => arg 1; rw [← mul_nonsing_inv _ (hW i)]
      rw [← add_mul, ← Matrix.smul_mul, two_smul]
      congr 1; abel
    have h2 : val r i = Matrix.of fun a b => x (i, a, b) := by
      show ((1 - pt r i).det)⁻¹ • cayley (U₀ i) (pt r i) = _
      rw [cayley, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Ring.inverse_eq_inv',
        ← Matrix.inv_def, h1]
      have h3 : (1 - pt r i)⁻¹ = (1 / 2 : ℂ) • (W i + 1) := by
        refine Matrix.inv_eq_right_inv ?_
        rw [hsub, smul_mul_smul_comm, nonsing_inv_mul _ (hW i)]
        norm_num
      rw [h3, smul_mul_smul_comm, mul_assoc (W i), nonsing_inv_mul _ (hW i), mul_one,
        show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
      simp only [W, ← mul_assoc, (mem_unitaryGroup_iff).1 (hU i), one_mul]
    simp [entries, h2]
  have hdr : eval r den ≠ 0 := by
    rw [hden, Finset.prod_ne_zero_iff]; exact fun i _ => hdet i
  have := hnum r hdr
  rw [hzero, map_zero, hvr] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hdr)

end LowDimensionalTopology.SUnKernel
