/-
The linearised Seiberg-Witten operator along an affine path of constant configurations of the
flat three-torus.
-/
import Canon.Lemmas.SeibergWitten.TorusPrincipalGap

/-!
# The linearised operator along an affine path on the flat three-torus

On the flat three-torus with the spin-c structure of the third coordinate field, the affine
path of configurations from `(0, A₀ + i c θ²)` to the constant configuration `(1, A₀)` consists
of the constant configurations with the real spinor `t` and the gauge field `A₀ + i s θ²`,
`s = (1 - t) c`.  The part of order zero of the linearised operator at such a configuration is
a symmetric matrix made of four blocks `[[α, β], [β, 0]]`, whose eigenvalues
`(α ± √(α² + 4 β²)) / 2` and eigenvectors are given in closed form, and the eigenvectors of the
operator for the eigenvalues in `[-2, 2]` are constant.

* `SeibergWitten.torusAffineModel`, `SeibergWitten.linearizationSymbol_torusFrame_affine`: the
  part of order zero and the pointwise operator.
* `SeibergWitten.exists_eq_torusConstJet_of_linearizationSymbol_affine_eq_smul`: the elements of
  `L²_1` on which the operator acts as a number `μ`, `|μ| ≤ 2`, are constant.
* `SeibergWitten.torusAffineBranch`, `SeibergWitten.torusAffineEigenMap`: the eight eigenvalues
  of the part of order zero and their eigenvectors.
* `SeibergWitten.torusAffineModel_eq_smul_iff`: the eigenvectors of the part of order zero.
* `SeibergWitten.ncard_nonneg_torusAffineBranch_one`,
  `SeibergWitten.ncard_nonneg_torusAffineBranch_zero`: four eigenvalues are non-negative at the
  end of the path and six at its start.
* `SeibergWitten.torusReducibleEigenMap`, `SeibergWitten.torusAffineModel_zero_eq_smul_iff`,
  `SeibergWitten.ncard_nonneg_torusAffineBranch_zero_zero`: along the path of reducible
  configurations from `(0, A₀)` to `(0, A₀ + i c θ²)` the part of order zero is diagonal in
  fixed coordinates, and all eight eigenvalues vanish at its start.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-! ## The part of order zero -/

/-- The part of order zero of the linearised operator on the flat three-torus at the constant
configuration with the real spinor `t` and the gauge field `A₀ + i s θ²`: a symmetric matrix
made of the four blocks `[[± s / 2, β], [β, 0]]`, which pair a component of the spinor with a
component of the one-form or with the function. -/
def torusAffineModel (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (⟨s / 2 * v.1.re + t / 2 * v.2.1 2, -(s / 2) * v.1.imI - t / 2 * v.2.1 1,
      -(s / 2) * v.1.imJ + t / 2 * v.2.1 0, s / 2 * v.1.imK + t * v.2.2⟩,
    ![t / 2 * v.1.imJ, -(t / 2) * v.1.imI, t / 2 * v.1.re], t * v.1.imK)

/-- The real part of the spinor of the part of order zero. -/
theorem torusAffineModel_re (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).1.re = s / 2 * v.1.re + t / 2 * v.2.1 2 :=
  rfl

/-- The first imaginary part of the spinor of the part of order zero. -/
theorem torusAffineModel_imI (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).1.imI = -(s / 2) * v.1.imI - t / 2 * v.2.1 1 :=
  rfl

/-- The second imaginary part of the spinor of the part of order zero. -/
theorem torusAffineModel_imJ (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).1.imJ = -(s / 2) * v.1.imJ + t / 2 * v.2.1 0 :=
  rfl

/-- The third imaginary part of the spinor of the part of order zero. -/
theorem torusAffineModel_imK (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).1.imK = s / 2 * v.1.imK + t * v.2.2 :=
  rfl

/-- The one-form of the part of order zero. -/
theorem torusAffineModel_form (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).2.1 = ![t / 2 * v.1.imJ, -(t / 2) * v.1.imI, t / 2 * v.1.re] :=
  rfl

/-- The function of the part of order zero. -/
theorem torusAffineModel_fn (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).2.2 = t * v.1.imK :=
  rfl

/-- On the flat three-torus the pointwise operator of the constant configuration with the real
spinor `t` and the gauge field `A₀ + i s θ²` is the part of order zero on the value plus the
principal part of flat space on the derivatives. -/
theorem linearizationSymbol_torusFrame_affine (q : FlatTorus 3) (t s : ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) ![0, 0, s] J =
      torusAffineModel t s J.1 + ∑ i, torusPrincipal (Pi.single i 1) (J.2 i) := by
  rw [linearizationSymbol_torusFrame]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [torusPrincipal, Fin.sum_univ_three, Prod.fst_add]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, torusAffineModel_re, torusAffineModel_imI,
      torusAffineModel_imJ, torusAffineModel_imK] <;> ring
  · funext k
    simp only [torusAffineModel_form, torusPrincipal, Fin.sum_univ_three, Prod.snd_add,
      Prod.fst_add, Pi.add_apply]
    fin_cases k <;>
      simp [quadraticPolar_eq, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ,
        imQ_imK] <;> ring
  · simp [torusAffineModel_fn, torusPrincipal, Fin.sum_univ_three, spinorInner, spinorSMul,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring

/-! ## Eigenvectors for eigenvalues in `[-2, 2]` are constant -/

/-- The part of order zero increases the Euclidean square norm at most by the factor `3`. -/
theorem tripleNormSq_torusAffineModel_le {t s : ℝ} (ht : |t| ≤ 1) (hs : |s| ≤ 1)
    (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (torusAffineModel t s v) ≤ 3 * tripleNormSq v := by
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_le.mp ht
    nlinarith
  have hs2 : s ^ 2 ≤ 1 := by
    have := abs_le.mp hs
    nlinarith
  have key : ∀ a b X Y : ℝ, (a * X + b * Y) ^ 2 ≤ 2 * a ^ 2 * X ^ 2 + 2 * b ^ 2 * Y ^ 2 :=
    fun a b X Y => by nlinarith [sq_nonneg (a * X - b * Y)]
  have k1 := key (s / 2) (t / 2) v.1.re (v.2.1 2)
  have k2 := key (-(s / 2)) (-(t / 2)) v.1.imI (v.2.1 1)
  have k3 := key (-(s / 2)) (t / 2) v.1.imJ (v.2.1 0)
  have k4 := key (s / 2) t v.1.imK v.2.2
  simp only [tripleNormSq, torusAffineModel_re, torusAffineModel_imI, torusAffineModel_imJ,
    torusAffineModel_imK, torusAffineModel_form, torusAffineModel_fn, Matrix.cons_val]
  have q1 := sq_nonneg v.1.re
  have q2 := sq_nonneg v.1.imI
  have q3 := sq_nonneg v.1.imJ
  have q4 := sq_nonneg v.1.imK
  have q5 := sq_nonneg (v.2.1 0)
  have q6 := sq_nonneg (v.2.1 1)
  have q7 := sq_nonneg (v.2.1 2)
  have q8 := sq_nonneg v.2.2
  nlinarith [mul_nonneg (sub_nonneg.2 ht2) q1, mul_nonneg (sub_nonneg.2 ht2) q2,
    mul_nonneg (sub_nonneg.2 ht2) q3, mul_nonneg (sub_nonneg.2 ht2) q4,
    mul_nonneg (sub_nonneg.2 ht2) q5, mul_nonneg (sub_nonneg.2 ht2) q6,
    mul_nonneg (sub_nonneg.2 ht2) q7, mul_nonneg (sub_nonneg.2 ht2) q8,
    mul_nonneg (sub_nonneg.2 hs2) q1, mul_nonneg (sub_nonneg.2 hs2) q2,
    mul_nonneg (sub_nonneg.2 hs2) q3, mul_nonneg (sub_nonneg.2 hs2) q4]

/-- **No small eigenvalues at non-zero frequencies.**  If the vector `c` has square length at
least `39`, `|t| ≤ 1`, `|s| ≤ 1` and `|μ| ≤ 2`, then the system `N x + P y = μ x`,
`N y - P x = μ y` for the part of order zero `N` and the principal part `P` with the vector `c`
has only the zero solution. -/
theorem eq_zero_of_torusAffineModel_add_torusPrincipal {t s μ : ℝ} (ht : |t| ≤ 1)
    (hs : |s| ≤ 1) (hμ : |μ| ≤ 2) {c : Fin 3 → ℝ} (hc : 39 ≤ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
    {x y : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (h1 : torusAffineModel t s x + torusPrincipal c y = μ • x)
    (h2 : torusAffineModel t s y - torusPrincipal c x = μ • y) : x = 0 ∧ y = 0 := by
  have e1 : torusPrincipal c y = μ • x - torusAffineModel t s x := eq_sub_of_add_eq' h1
  have e2 : torusPrincipal c x = -(μ • y - torusAffineModel t s y) := by
    rw [neg_sub, ← h2]
    abel
  have hμ2 : μ ^ 2 ≤ 4 := by
    have := abs_le.mp hμ
    nlinarith
  have qx := tripleNormSq_nonneg x
  have qy := tripleNormSq_nonneg y
  have a1 : 39 * tripleNormSq y ≤ tripleNormSq (torusPrincipal c y) := by
    rw [tripleNormSq_torusPrincipal]
    have p1 := sq_nonneg (c 0 * y.2.1 0 + c 1 * y.2.1 1 + c 2 * y.2.1 2)
    have p2 := sq_nonneg y.2.2
    nlinarith
  have a2 : 39 * tripleNormSq x ≤ tripleNormSq (torusPrincipal c x) := by
    rw [tripleNormSq_torusPrincipal]
    have p1 := sq_nonneg (c 0 * x.2.1 0 + c 1 * x.2.1 1 + c 2 * x.2.1 2)
    have p2 := sq_nonneg x.2.2
    nlinarith
  have b1 : tripleNormSq (torusPrincipal c y) ≤ 14 * tripleNormSq x := by
    rw [e1]
    have h3 := tripleNormSq_smul_sub_le μ x (torusAffineModel t s x)
    have h4 := tripleNormSq_torusAffineModel_le ht hs x
    nlinarith
  have b2 : tripleNormSq (torusPrincipal c x) ≤ 14 * tripleNormSq y := by
    rw [e2, tripleNormSq_neg]
    have h3 := tripleNormSq_smul_sub_le μ y (torusAffineModel t s y)
    have h4 := tripleNormSq_torusAffineModel_le ht hs y
    nlinarith
  exact ⟨eq_zero_of_tripleNormSq_eq_zero (by linarith),
    eq_zero_of_tripleNormSq_eq_zero (by linarith)⟩

/-- **Eigenvectors for small eigenvalues are constant.**  On the flat three-torus let `J` be an
element of `L²_1` on which the pointwise operator of the constant configuration with the real
spinor `t`, `|t| ≤ 1`, and the gauge field `A₀ + i s θ²`, `|s| ≤ 1`, acts almost everywhere as
multiplication by `μ`, `|μ| ≤ 2`.  Then `J` is a constant `p`, an eigenvector for `μ` of the
part of order zero. -/
theorem exists_eq_torusConstJet_of_linearizationSymbol_affine_eq_smul {t s μ : ℝ}
    (ht : |t| ≤ 1) (hs : |s| ≤ 1) (hμ : |μ| ≤ 2)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3))))
    (h : ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
      linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
        (t • (1 : ℍ[ℝ])) ![0, 0, s] (J.1 q) = μ • (J.1 q).1) :
    ∃ p, torusAffineModel t s p = μ • p ∧ J = torusConstJet p := by
  have hae : ∀ {P : FlatTorus 3 → Prop},
      (∀ᵐ q ∂frameVolume (torusFrame (d := 3)), P q) ↔ ∀ᵐ q ∂haar 3, P q := by
    intro P
    rw [frameVolume_torusFrame_eq_haar]
  have hJ : MemLp (fun q => J.1 q) 2 (haar 3) := by
    have aux : ∀ f : FlatTorus 3 →
        (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ),
        MemLp f 2 (frameVolume (torusFrame (d := 3))) → MemLp f 2 (haar 3) := by
      intro f hf
      rwa [frameVolume_torusFrame_eq_haar] at hf
    exact aux _ (Lp.memLp J.1)
  have h' : ∀ᵐ q ∂haar 3,
      torusSymbolCLM (t • (1 : ℍ[ℝ])) ![0, 0, s] (J.1 q) = μ • (J.1 q).1 := by
    refine hae.1 ?_
    filter_upwards [h] with q hq
    rw [torusSymbolCLM_apply q, hq]
  have hsym : ∀ (p v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (c : Fin 3 → ℝ),
      torusSymbolCLM (t • (1 : ℍ[ℝ])) ![0, 0, s] (p, fun i => c i • v) =
        torusAffineModel t s p + torusPrincipal c v := by
    intro p v c
    rw [torusSymbolCLM_apply (proj 0), linearizationSymbol_torusFrame_affine,
      sum_torusPrincipal_single_smul]
  have hF : MemLp (fun q => (J.1 q).1) 2 (haar 3) :=
    (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).comp_memLp' hJ
  have hcos1 : ∀ n : Fin 3 → ℤ, (cosCoeff n (fun q => J.1 q)).1 =
      cosCoeff n (fun q => (J.1 q).1) := fun n =>
    (cosCoeff_clm_comp (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) hJ n).symm
  have hsin1 : ∀ n : Fin 3 → ℤ, (sinCoeff n (fun q => J.1 q)).1 =
      sinCoeff n (fun q => (J.1 q).1) := fun n =>
    (sinCoeff_clm_comp (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) hJ n).symm
  have hcos2 : ∀ (n : Fin 3 → ℤ) (i : Fin 3), (cosCoeff n (fun q => J.1 q)).2 i =
      (2 * Real.pi * n i) • sinCoeff n (fun q => (J.1 q).1) := fun n i =>
    ((cosCoeff_clm_comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) hJ n).symm).trans
      (cosCoeff_of_isWeakFrameDeriv (J.2 i) n)
  have hsin2 : ∀ (n : Fin 3 → ℤ) (i : Fin 3), (sinCoeff n (fun q => J.1 q)).2 i =
      (2 * Real.pi * n i) • -cosCoeff n (fun q => (J.1 q).1) := fun n i =>
    (((sinCoeff_clm_comp ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) hJ n).symm).trans
      (sinCoeff_of_isWeakFrameDeriv (J.2 i) n)).trans (smul_neg _ _).symm
  have key1 : ∀ n : Fin 3 → ℤ,
      torusAffineModel t s (cosCoeff n (fun q => (J.1 q).1)) +
        torusPrincipal (fun i => 2 * Real.pi * n i) (sinCoeff n (fun q => (J.1 q).1)) =
      μ • cosCoeff n (fun q => (J.1 q).1) := by
    intro n
    have e1 := cosCoeff_clm_comp (torusSymbolCLM (t • (1 : ℍ[ℝ])) ![0, 0, s]) hJ n
    rw [cosCoeff_congr_ae h' n, cosCoeff_smul] at e1
    have e2 : cosCoeff n (fun q => J.1 q) = (cosCoeff n (fun q => (J.1 q).1),
        fun i => (2 * Real.pi * n i) • sinCoeff n (fun q => (J.1 q).1)) :=
      Prod.ext (hcos1 n) (funext (hcos2 n))
    rw [e2, hsym] at e1
    exact e1.symm
  have key2 : ∀ n : Fin 3 → ℤ,
      torusAffineModel t s (sinCoeff n (fun q => (J.1 q).1)) -
        torusPrincipal (fun i => 2 * Real.pi * n i) (cosCoeff n (fun q => (J.1 q).1)) =
      μ • sinCoeff n (fun q => (J.1 q).1) := by
    intro n
    have e1 := sinCoeff_clm_comp (torusSymbolCLM (t • (1 : ℍ[ℝ])) ![0, 0, s]) hJ n
    rw [sinCoeff_congr_ae h' n, sinCoeff_smul] at e1
    have e2 : sinCoeff n (fun q => J.1 q) = (sinCoeff n (fun q => (J.1 q).1),
        fun i => (2 * Real.pi * n i) • -cosCoeff n (fun q => (J.1 q).1)) :=
      Prod.ext (hsin1 n) (funext (hsin2 n))
    rw [e2, hsym, torusPrincipal_neg, ← sub_eq_add_neg] at e1
    exact e1.symm
  have hzero : ∀ n : Fin 3 → ℤ, n ≠ 0 → cosCoeff n (fun q => (J.1 q).1) = 0 ∧
      sinCoeff n (fun q => (J.1 q).1) = 0 := fun n hn =>
    eq_zero_of_torusAffineModel_add_torusPrincipal ht hs hμ (le_sq_two_pi_mul n hn) (key1 n)
      (key2 n)
  have hconst := ae_eq_const_of_coeff_eq_zero hF hzero
  refine ⟨cosCoeff 0 (fun q => (J.1 q).1), ?_, ?_⟩
  · have e := key1 0
    have hc0 : (fun i : Fin 3 => 2 * Real.pi * ((0 : Fin 3 → ℤ) i : ℝ)) = 0 := by
      funext i
      simp
    rw [hc0, torusPrincipal_zero, add_zero] at e
    exact e
  · rw [← sub_eq_zero]
    refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero _ _ ?_
    have hc := torusConstJet_ae (d := 3) (cosCoeff 0 (fun q => (J.1 q).1))
    have hsub := Lp.coeFn_sub J.1 (torusConstJet (d := 3) (cosCoeff 0 (fun q => (J.1 q).1))).1
    filter_upwards [hae.2 hconst, hc, hsub] with q h1 h2 h3
    rw [Submodule.coe_sub, h3, Pi.sub_apply, Prod.fst_sub, h2, h1, sub_self]

/-! ## The eight eigenvalues of the part of order zero -/

/-- The eight eigenvalues of the part of order zero: for each of the four blocks
`[[α, β], [β, 0]]` the two roots `(α ± √(α² + 4 β²)) / 2` of `λ² - α λ - β²`, with
`(α, β) = (s/2, t/2)`, `(-s/2, -t/2)`, `(-s/2, t/2)` and `(s/2, t)`. -/
def torusAffineBranch (t s : ℝ) : Fin 8 → ℝ :=
  ![(s / 2 + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2, (s / 2 - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2,
    (-(s / 2) + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2, (-(s / 2) - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2,
    (-(s / 2) + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2, (-(s / 2) - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2,
    (s / 2 + Real.sqrt (s ^ 2 / 4 + 4 * t ^ 2)) / 2,
    (s / 2 - Real.sqrt (s ^ 2 / 4 + 4 * t ^ 2)) / 2]

/-- The eigenvectors of the eight eigenvalues, for `s ≥ 0`: in a block `[[α, β], [β, 0]]` the
root `λ` that stays away from zero as `β → 0` has the eigenvector `(λ, β)`, the root that tends
to zero has the eigenvector `(β, λ - α)`. -/
def torusAffineEigenMap (t s : ℝ) : (Fin 8 → ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ where
  toFun x := (⟨x 0 * torusAffineBranch t s 0 + x 1 * (t / 2),
      -(x 2 * (t / 2)) + x 3 * torusAffineBranch t s 3,
      x 4 * (t / 2) + x 5 * torusAffineBranch t s 5,
      x 6 * torusAffineBranch t s 6 + x 7 * t⟩,
    ![x 4 * (torusAffineBranch t s 4 + s / 2) + x 5 * (t / 2),
      x 2 * (torusAffineBranch t s 2 + s / 2) - x 3 * (t / 2),
      x 0 * (t / 2) + x 1 * (torusAffineBranch t s 1 - s / 2)],
    x 6 * t + x 7 * (torusAffineBranch t s 7 - s / 2))
  map_add' x y := by
    refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) ?_)
    · show (x 0 + y 0) * torusAffineBranch t s 0 + (x 1 + y 1) * (t / 2) =
        x 0 * torusAffineBranch t s 0 + x 1 * (t / 2) +
          (y 0 * torusAffineBranch t s 0 + y 1 * (t / 2))
      ring
    · show -((x 2 + y 2) * (t / 2)) + (x 3 + y 3) * torusAffineBranch t s 3 =
        -(x 2 * (t / 2)) + x 3 * torusAffineBranch t s 3 +
          (-(y 2 * (t / 2)) + y 3 * torusAffineBranch t s 3)
      ring
    · show (x 4 + y 4) * (t / 2) + (x 5 + y 5) * torusAffineBranch t s 5 =
        x 4 * (t / 2) + x 5 * torusAffineBranch t s 5 +
          (y 4 * (t / 2) + y 5 * torusAffineBranch t s 5)
      ring
    · show (x 6 + y 6) * torusAffineBranch t s 6 + (x 7 + y 7) * t =
        x 6 * torusAffineBranch t s 6 + x 7 * t + (y 6 * torusAffineBranch t s 6 + y 7 * t)
      ring
    · fin_cases i
      · show (x 4 + y 4) * (torusAffineBranch t s 4 + s / 2) + (x 5 + y 5) * (t / 2) =
          x 4 * (torusAffineBranch t s 4 + s / 2) + x 5 * (t / 2) +
            (y 4 * (torusAffineBranch t s 4 + s / 2) + y 5 * (t / 2))
        ring
      · show (x 2 + y 2) * (torusAffineBranch t s 2 + s / 2) - (x 3 + y 3) * (t / 2) =
          x 2 * (torusAffineBranch t s 2 + s / 2) - x 3 * (t / 2) +
            (y 2 * (torusAffineBranch t s 2 + s / 2) - y 3 * (t / 2))
        ring
      · show (x 0 + y 0) * (t / 2) + (x 1 + y 1) * (torusAffineBranch t s 1 - s / 2) =
          x 0 * (t / 2) + x 1 * (torusAffineBranch t s 1 - s / 2) +
            (y 0 * (t / 2) + y 1 * (torusAffineBranch t s 1 - s / 2))
        ring
    · show (x 6 + y 6) * t + (x 7 + y 7) * (torusAffineBranch t s 7 - s / 2) =
        x 6 * t + x 7 * (torusAffineBranch t s 7 - s / 2) +
          (y 6 * t + y 7 * (torusAffineBranch t s 7 - s / 2))
      ring
  map_smul' c x := by
    refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) ?_)
    · show c * x 0 * torusAffineBranch t s 0 + c * x 1 * (t / 2) =
        c * (x 0 * torusAffineBranch t s 0 + x 1 * (t / 2))
      ring
    · show -(c * x 2 * (t / 2)) + c * x 3 * torusAffineBranch t s 3 =
        c * (-(x 2 * (t / 2)) + x 3 * torusAffineBranch t s 3)
      ring
    · show c * x 4 * (t / 2) + c * x 5 * torusAffineBranch t s 5 =
        c * (x 4 * (t / 2) + x 5 * torusAffineBranch t s 5)
      ring
    · show c * x 6 * torusAffineBranch t s 6 + c * x 7 * t =
        c * (x 6 * torusAffineBranch t s 6 + x 7 * t)
      ring
    · fin_cases i
      · show c * x 4 * (torusAffineBranch t s 4 + s / 2) + c * x 5 * (t / 2) =
          c * (x 4 * (torusAffineBranch t s 4 + s / 2) + x 5 * (t / 2))
        ring
      · show c * x 2 * (torusAffineBranch t s 2 + s / 2) - c * x 3 * (t / 2) =
          c * (x 2 * (torusAffineBranch t s 2 + s / 2) - x 3 * (t / 2))
        ring
      · show c * x 0 * (t / 2) + c * x 1 * (torusAffineBranch t s 1 - s / 2) =
          c * (x 0 * (t / 2) + x 1 * (torusAffineBranch t s 1 - s / 2))
        ring
    · show c * x 6 * t + c * x 7 * (torusAffineBranch t s 7 - s / 2) =
        c * (x 6 * t + x 7 * (torusAffineBranch t s 7 - s / 2))
      ring

/-- The eigenvalues are continuous along the affine path `s = (1 - t) c`. -/
theorem continuous_torusAffineBranch (c : ℝ) (i : Fin 8) :
    Continuous fun t => torusAffineBranch t ((1 - t) * c) i := by
  fin_cases i
  · show Continuous fun t : ℝ =>
      (((1 - t) * c) / 2 + Real.sqrt (((1 - t) * c) ^ 2 / 4 + t ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ =>
      (((1 - t) * c) / 2 - Real.sqrt (((1 - t) * c) ^ 2 / 4 + t ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ =>
      (-(((1 - t) * c) / 2) + Real.sqrt (((1 - t) * c) ^ 2 / 4 + t ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ =>
      (-(((1 - t) * c) / 2) - Real.sqrt (((1 - t) * c) ^ 2 / 4 + t ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ =>
      (-(((1 - t) * c) / 2) + Real.sqrt (((1 - t) * c) ^ 2 / 4 + t ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ =>
      (-(((1 - t) * c) / 2) - Real.sqrt (((1 - t) * c) ^ 2 / 4 + t ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ =>
      (((1 - t) * c) / 2 + Real.sqrt (((1 - t) * c) ^ 2 / 4 + 4 * t ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ =>
      (((1 - t) * c) / 2 - Real.sqrt (((1 - t) * c) ^ 2 / 4 + 4 * t ^ 2)) / 2
    fun_prop

/-- The eigenvalues lie in the open window `(-2, 2)`. -/
theorem abs_torusAffineBranch_lt {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (i : Fin 8) : |torusAffineBranch t s i| < 2 := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hs0, hs1⟩ := hs
  have h1 : Real.sqrt (s ^ 2 / 4 + t ^ 2) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have h2 : Real.sqrt (s ^ 2 / 4 + 4 * t ^ 2) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have p1 := Real.sqrt_nonneg (s ^ 2 / 4 + t ^ 2)
  have p2 := Real.sqrt_nonneg (s ^ 2 / 4 + 4 * t ^ 2)
  rw [abs_lt]
  fin_cases i
  · show -2 < (s / 2 + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 ∧
      (s / 2 + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 < 2
    constructor <;> linarith
  · show -2 < (s / 2 - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 ∧
      (s / 2 - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 < 2
    constructor <;> linarith
  · show -2 < (-(s / 2) + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 ∧
      (-(s / 2) + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 < 2
    constructor <;> linarith
  · show -2 < (-(s / 2) - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 ∧
      (-(s / 2) - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 < 2
    constructor <;> linarith
  · show -2 < (-(s / 2) + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 ∧
      (-(s / 2) + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 < 2
    constructor <;> linarith
  · show -2 < (-(s / 2) - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 ∧
      (-(s / 2) - Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2 < 2
    constructor <;> linarith
  · show -2 < (s / 2 + Real.sqrt (s ^ 2 / 4 + 4 * t ^ 2)) / 2 ∧
      (s / 2 + Real.sqrt (s ^ 2 / 4 + 4 * t ^ 2)) / 2 < 2
    constructor <;> linarith
  · show -2 < (s / 2 - Real.sqrt (s ^ 2 / 4 + 4 * t ^ 2)) / 2 ∧
      (s / 2 - Real.sqrt (s ^ 2 / 4 + 4 * t ^ 2)) / 2 < 2
    constructor <;> linarith

/-- The eigenvalues at the spinor `1` and the base gauge field. -/
theorem torusAffineBranch_one_zero :
    torusAffineBranch 1 0 = ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2), 1 / 2, -(1 / 2), 1, -1] := by
  have h1 : Real.sqrt ((0 : ℝ) ^ 2 / 4 + 1 ^ 2) = 1 := by norm_num
  have h2 : Real.sqrt ((0 : ℝ) ^ 2 / 4 + 4 * 1 ^ 2) = 2 := by
    rw [show ((0 : ℝ) ^ 2 / 4 + 4 * 1 ^ 2) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold torusAffineBranch
  rw [h1, h2]
  norm_num

/-- The eigenvalues at the vanishing spinor and the gauge field `A₀ + i c θ²`, `c ≥ 0`. -/
theorem torusAffineBranch_zero_left {c : ℝ} (hc : 0 ≤ c) :
    torusAffineBranch 0 c = ![c / 2, 0, 0, -(c / 2), 0, -(c / 2), c / 2, 0] := by
  have h1 : Real.sqrt (c ^ 2 / 4 + (0 : ℝ) ^ 2) = c / 2 := by
    rw [show c ^ 2 / 4 + (0 : ℝ) ^ 2 = (c / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have h2 : Real.sqrt (c ^ 2 / 4 + 4 * (0 : ℝ) ^ 2) = c / 2 := by
    rw [show c ^ 2 / 4 + 4 * (0 : ℝ) ^ 2 = (c / 2) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  unfold torusAffineBranch
  rw [h1, h2]
  funext i
  fin_cases i <;> simp <;> ring

/-- At the spinor `1` and the base gauge field four of the eight eigenvalues are non-negative. -/
theorem ncard_nonneg_torusAffineBranch_one :
    Set.ncard {i | 0 ≤ torusAffineBranch 1 0 i} = 4 := by
  have hset : {i | 0 ≤ torusAffineBranch 1 0 i} = ({0, 2, 4, 6} : Finset (Fin 8)) := by
    ext i
    rw [torusAffineBranch_one_zero]
    fin_cases i <;> simp
  rw [hset, Set.ncard_coe_finset]
  rfl

/-- At the vanishing spinor and the gauge field `A₀ + i c θ²`, `c > 0`, six of the eight
eigenvalues are non-negative: `c / 2` twice, `0` four times, and `-c / 2` twice. -/
theorem ncard_nonneg_torusAffineBranch_zero {c : ℝ} (hc : 0 < c) :
    Set.ncard {i | 0 ≤ torusAffineBranch 0 c i} = 6 := by
  have hset : {i | 0 ≤ torusAffineBranch 0 c i} = ({0, 1, 2, 4, 6, 7} : Finset (Fin 8)) := by
    ext i
    rw [torusAffineBranch_zero_left hc.le]
    fin_cases i <;> simp <;> linarith
  rw [hset, Set.ncard_coe_finset]
  rfl

/-! ## The eigenvectors of the part of order zero -/

/-- The first component of the one-form of the part of order zero. -/
theorem torusAffineModel_form_zero (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).2.1 0 = t / 2 * v.1.imJ :=
  rfl

/-- The second component of the one-form of the part of order zero. -/
theorem torusAffineModel_form_one (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).2.1 1 = -(t / 2) * v.1.imI :=
  rfl

/-- The third component of the one-form of the part of order zero. -/
theorem torusAffineModel_form_two (t s : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    (torusAffineModel t s v).2.1 2 = t / 2 * v.1.re :=
  rfl

/-- The real part of the spinor of a combination of eigenvectors. -/
theorem torusAffineEigenMap_re (t s : ℝ) (x : Fin 8 → ℝ) :
    (torusAffineEigenMap t s x).1.re = x 0 * torusAffineBranch t s 0 + x 1 * (t / 2) :=
  rfl

/-- The first imaginary part of the spinor of a combination of eigenvectors. -/
theorem torusAffineEigenMap_imI (t s : ℝ) (x : Fin 8 → ℝ) :
    (torusAffineEigenMap t s x).1.imI = -(x 2 * (t / 2)) + x 3 * torusAffineBranch t s 3 :=
  rfl

/-- The second imaginary part of the spinor of a combination of eigenvectors. -/
theorem torusAffineEigenMap_imJ (t s : ℝ) (x : Fin 8 → ℝ) :
    (torusAffineEigenMap t s x).1.imJ = x 4 * (t / 2) + x 5 * torusAffineBranch t s 5 :=
  rfl

/-- The third imaginary part of the spinor of a combination of eigenvectors. -/
theorem torusAffineEigenMap_imK (t s : ℝ) (x : Fin 8 → ℝ) :
    (torusAffineEigenMap t s x).1.imK = x 6 * torusAffineBranch t s 6 + x 7 * t :=
  rfl

/-- The first component of the one-form of a combination of eigenvectors. -/
theorem torusAffineEigenMap_form_zero (t s : ℝ) (x : Fin 8 → ℝ) :
    (torusAffineEigenMap t s x).2.1 0 =
      x 4 * (torusAffineBranch t s 4 + s / 2) + x 5 * (t / 2) :=
  rfl

/-- The second component of the one-form of a combination of eigenvectors. -/
theorem torusAffineEigenMap_form_one (t s : ℝ) (x : Fin 8 → ℝ) :
    (torusAffineEigenMap t s x).2.1 1 =
      x 2 * (torusAffineBranch t s 2 + s / 2) - x 3 * (t / 2) :=
  rfl

/-- The third component of the one-form of a combination of eigenvectors. -/
theorem torusAffineEigenMap_form_two (t s : ℝ) (x : Fin 8 → ℝ) :
    (torusAffineEigenMap t s x).2.1 2 =
      x 0 * (t / 2) + x 1 * (torusAffineBranch t s 1 - s / 2) :=
  rfl

/-- The function of a combination of eigenvectors. -/
theorem torusAffineEigenMap_fn (t s : ℝ) (x : Fin 8 → ℝ) :
    (torusAffineEigenMap t s x).2.2 = x 6 * t + x 7 * (torusAffineBranch t s 7 - s / 2) :=
  rfl

/-- The eight eigenvalues in terms of the larger roots `L` of `λ² - (s / 2) λ - t² / 4` and `M`
of `λ² - (s / 2) λ - t²`. -/
theorem exists_torusAffineBranch_eq (t s : ℝ) :
    ∃ L M : ℝ, L ^ 2 - s / 2 * L - t ^ 2 / 4 = 0 ∧ M ^ 2 - s / 2 * M - t ^ 2 = 0 ∧ s / 4 ≤ L ∧
      s / 4 ≤ M ∧
      torusAffineBranch t s = ![L, s / 2 - L, L - s / 2, -L, L - s / 2, -L, M, s / 2 - M] := by
  have h1 := Real.sq_sqrt (show (0 : ℝ) ≤ s ^ 2 / 4 + t ^ 2 by positivity)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ s ^ 2 / 4 + 4 * t ^ 2 by positivity)
  have p1 := Real.sqrt_nonneg (s ^ 2 / 4 + t ^ 2)
  have p2 := Real.sqrt_nonneg (s ^ 2 / 4 + 4 * t ^ 2)
  refine ⟨(s / 2 + Real.sqrt (s ^ 2 / 4 + t ^ 2)) / 2,
    (s / 2 + Real.sqrt (s ^ 2 / 4 + 4 * t ^ 2)) / 2, ?_, ?_, by linarith, by linarith, ?_⟩
  · linear_combination (1 / 4) * h1
  · linear_combination (1 / 4) * h2
  · unfold torusAffineBranch
    funext i
    fin_cases i <;> simp <;> ring

/-- The part of order zero multiplies each of the eight eigenvectors by its eigenvalue. -/
theorem torusAffineModel_eigenMap (t s : ℝ) (x : Fin 8 → ℝ) :
    torusAffineModel t s (torusAffineEigenMap t s x) =
      torusAffineEigenMap t s (fun i => torusAffineBranch t s i * x i) := by
  obtain ⟨L, M, hL, hM, -, -, hbr⟩ := exists_torusAffineBranch_eq t s
  have b0 : torusAffineBranch t s 0 = L := congrFun hbr 0
  have b1 : torusAffineBranch t s 1 = s / 2 - L := congrFun hbr 1
  have b2 : torusAffineBranch t s 2 = L - s / 2 := congrFun hbr 2
  have b3 : torusAffineBranch t s 3 = -L := congrFun hbr 3
  have b4 : torusAffineBranch t s 4 = L - s / 2 := congrFun hbr 4
  have b5 : torusAffineBranch t s 5 = -L := congrFun hbr 5
  have b6 : torusAffineBranch t s 6 = M := congrFun hbr 6
  have b7 : torusAffineBranch t s 7 = s / 2 - M := congrFun hbr 7
  refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) ?_)
  · simp only [torusAffineModel_re, torusAffineEigenMap_re, torusAffineEigenMap_form_two, b0, b1]
    linear_combination (-(x 0)) * hL
  · simp only [torusAffineModel_imI, torusAffineEigenMap_imI, torusAffineEigenMap_form_one, b2,
      b3]
    linear_combination (-(x 3)) * hL
  · simp only [torusAffineModel_imJ, torusAffineEigenMap_imJ, torusAffineEigenMap_form_zero, b4,
      b5]
    linear_combination (-(x 5)) * hL
  · simp only [torusAffineModel_imK, torusAffineEigenMap_imK, torusAffineEigenMap_fn, b6, b7]
    linear_combination (-(x 6)) * hM
  · fin_cases i
    · show (torusAffineModel t s (torusAffineEigenMap t s x)).2.1 0 =
        (torusAffineEigenMap t s fun i => torusAffineBranch t s i * x i).2.1 0
      simp only [torusAffineModel_form_zero, torusAffineEigenMap_imJ,
        torusAffineEigenMap_form_zero, b4, b5]
      linear_combination (-(x 4)) * hL
    · show (torusAffineModel t s (torusAffineEigenMap t s x)).2.1 1 =
        (torusAffineEigenMap t s fun i => torusAffineBranch t s i * x i).2.1 1
      simp only [torusAffineModel_form_one, torusAffineEigenMap_imI,
        torusAffineEigenMap_form_one, b2, b3]
      linear_combination (-(x 2)) * hL
    · show (torusAffineModel t s (torusAffineEigenMap t s x)).2.1 2 =
        (torusAffineEigenMap t s fun i => torusAffineBranch t s i * x i).2.1 2
      simp only [torusAffineModel_form_two, torusAffineEigenMap_re,
        torusAffineEigenMap_form_two, b0, b1]
      linear_combination (-(x 1)) * hL
  · simp only [torusAffineModel_fn, torusAffineEigenMap_imK, torusAffineEigenMap_fn, b6, b7]
    linear_combination (-(x 7)) * hM

/-- The map onto the eigenvectors is injective for `s ≥ 0`, unless `t = s = 0`. -/
theorem torusAffineEigenMap_injective {t s : ℝ} (hs : 0 ≤ s) (hts : 0 < t + s) :
    Function.Injective (torusAffineEigenMap t s) := by
  obtain ⟨L, M, -, -, hLs, hMs, hbr⟩ := exists_torusAffineBranch_eq t s
  have b0 : torusAffineBranch t s 0 = L := congrFun hbr 0
  have b1 : torusAffineBranch t s 1 = s / 2 - L := congrFun hbr 1
  have b2 : torusAffineBranch t s 2 = L - s / 2 := congrFun hbr 2
  have b3 : torusAffineBranch t s 3 = -L := congrFun hbr 3
  have b4 : torusAffineBranch t s 4 = L - s / 2 := congrFun hbr 4
  have b5 : torusAffineBranch t s 5 = -L := congrFun hbr 5
  have b6 : torusAffineBranch t s 6 = M := congrFun hbr 6
  have b7 : torusAffineBranch t s 7 = s / 2 - M := congrFun hbr 7
  have hD : L ^ 2 + t ^ 2 / 4 ≠ 0 := by
    rcases hs.eq_or_lt with h | h
    · have h0 : 0 < t := by linarith
      positivity
    · have h0 : 0 < L := by linarith
      positivity
  have hD' : M ^ 2 + t ^ 2 ≠ 0 := by
    rcases hs.eq_or_lt with h | h
    · have h0 : 0 < t := by linarith
      positivity
    · have h0 : 0 < M := by linarith
      positivity
  intro x y h
  have e1 : x 0 * L + x 1 * (t / 2) = y 0 * L + y 1 * (t / 2) := by
    have e := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.re) h
    simpa only [torusAffineEigenMap_re, b0] using e
  have e2 : -(x 2 * (t / 2)) + x 3 * -L = -(y 2 * (t / 2)) + y 3 * -L := by
    have e := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imI) h
    simpa only [torusAffineEigenMap_imI, b3] using e
  have e3 : x 4 * (t / 2) + x 5 * -L = y 4 * (t / 2) + y 5 * -L := by
    have e := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imJ) h
    simpa only [torusAffineEigenMap_imJ, b5] using e
  have e4 : x 6 * M + x 7 * t = y 6 * M + y 7 * t := by
    have e := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imK) h
    simpa only [torusAffineEigenMap_imK, b6] using e
  have e5 : x 4 * (L - s / 2 + s / 2) + x 5 * (t / 2) =
      y 4 * (L - s / 2 + s / 2) + y 5 * (t / 2) := by
    have e := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1 0) h
    simpa only [torusAffineEigenMap_form_zero, b4] using e
  have e6 : x 2 * (L - s / 2 + s / 2) - x 3 * (t / 2) =
      y 2 * (L - s / 2 + s / 2) - y 3 * (t / 2) := by
    have e := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1 1) h
    simpa only [torusAffineEigenMap_form_one, b2] using e
  have e7 : x 0 * (t / 2) + x 1 * (s / 2 - L - s / 2) =
      y 0 * (t / 2) + y 1 * (s / 2 - L - s / 2) := by
    have e := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1 2) h
    simpa only [torusAffineEigenMap_form_two, b1] using e
  have e8 : x 6 * t + x 7 * (s / 2 - M - s / 2) = y 6 * t + y 7 * (s / 2 - M - s / 2) := by
    have e := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.2) h
    simpa only [torusAffineEigenMap_fn, b7] using e
  have c0 : x 0 = y 0 := mul_left_cancel₀ hD (by linear_combination L * e1 + t / 2 * e7)
  have c1 : x 1 = y 1 := mul_left_cancel₀ hD (by linear_combination t / 2 * e1 - L * e7)
  have c2 : x 2 = y 2 := mul_left_cancel₀ hD (by linear_combination -(t / 2) * e2 + L * e6)
  have c3 : x 3 = y 3 := mul_left_cancel₀ hD (by linear_combination -L * e2 - t / 2 * e6)
  have c4 : x 4 = y 4 := mul_left_cancel₀ hD (by linear_combination t / 2 * e3 + L * e5)
  have c5 : x 5 = y 5 := mul_left_cancel₀ hD (by linear_combination -L * e3 + t / 2 * e5)
  have c6 : x 6 = y 6 := mul_left_cancel₀ hD' (by linear_combination M * e4 + t * e8)
  have c7 : x 7 = y 7 := mul_left_cancel₀ hD' (by linear_combination t * e4 - M * e8)
  funext i
  fin_cases i
  exacts [c0, c1, c2, c3, c4, c5, c6, c7]

/-- **The eigenvectors of the part of order zero.**  For `s ≥ 0` and `t + s > 0` the solutions
of `N p = μ p` are the combinations of the eight eigenvectors whose eigenvalue is `μ`. -/
theorem torusAffineModel_eq_smul_iff {t s : ℝ} (hs : 0 ≤ s) (hts : 0 < t + s) (μ : ℝ)
    (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusAffineModel t s p = μ • p ↔
      ∃ x : Fin 8 → ℝ, (∀ i, torusAffineBranch t s i * x i = μ * x i) ∧
        torusAffineEigenMap t s x = p := by
  have hinj := torusAffineEigenMap_injective hs hts
  have hsurj : Function.Surjective (torusAffineEigenMap t s) := by
    have h1 : Function.Injective
        (tripleCoord.toLinearMap ∘ₗ torusAffineEigenMap t s) := tripleCoord.injective.comp hinj
    intro p
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp h1 (tripleCoord p)
    exact ⟨x, tripleCoord.injective hx⟩
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := hsurj p
    refine ⟨x, fun i => ?_, rfl⟩
    have h2 : torusAffineEigenMap t s (fun i => torusAffineBranch t s i * x i) =
        torusAffineEigenMap t s (μ • x) := by
      rw [← torusAffineModel_eigenMap, h, map_smul]
    exact congrFun (hinj h2) i
  · rintro ⟨x, hx, rfl⟩
    rw [torusAffineModel_eigenMap, ← map_smul]
    congr 1
    funext i
    exact hx i

/-! ## The path of reducible configurations -/

/-- The coordinates in which the part of order zero at the vanishing spinor is diagonal, numbered
as the eigenvalues of `SeibergWitten.torusAffineBranch 0 s`: the four components of the spinor
carry the eigenvalues `s / 2`, `-s / 2`, `-s / 2` and `s / 2`, the one-form and the function the
eigenvalue `0`. -/
def torusReducibleEigenMap : (Fin 8 → ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ where
  toFun x := (⟨x 0, x 3, x 5, x 6⟩, ![x 4, x 2, x 1], x 7)
  map_add' x y := by
    refine Prod.ext (Quaternion.ext _ _ rfl rfl rfl rfl) (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> rfl
  map_smul' a x := by
    refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) rfl)
    · show a * x 0 = a * x 0
      rfl
    · show a * x 3 = a * x 3
      rfl
    · show a * x 5 = a * x 5
      rfl
    · show a * x 6 = a * x 6
      rfl
    · fin_cases i <;> rfl

/-- The coordinates of the vanishing spinor are injective. -/
theorem torusReducibleEigenMap_injective : Function.Injective torusReducibleEigenMap := by
  intro x y h
  have e0 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.re) h
  have e3 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imI) h
  have e5 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imJ) h
  have e6 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.1.imK) h
  have e4 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1 0) h
  have e2 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1 1) h
  have e1 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.1 2) h
  have e7 := congrArg (fun w : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ => w.2.2) h
  funext i
  fin_cases i
  exacts [e0, e1, e2, e3, e4, e5, e6, e7]

/-- **The eigenvectors of the part of order zero at the vanishing spinor.**  For `s ≥ 0` the
solutions of `N p = μ p` at the spinor `0` are the triples whose coordinates vanish wherever
the eigenvalue is not `μ`. -/
theorem torusAffineModel_zero_eq_smul_iff {s : ℝ} (hs : 0 ≤ s) (μ : ℝ)
    (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusAffineModel 0 s p = μ • p ↔
      ∃ x : Fin 8 → ℝ, (∀ i, torusAffineBranch 0 s i * x i = μ * x i) ∧
        torusReducibleEigenMap x = p := by
  have hbr := torusAffineBranch_zero_left hs
  have hsurj : ∀ p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, torusReducibleEigenMap
      ![p.1.re, p.2.1 2, p.2.1 1, p.1.imI, p.2.1 0, p.1.imJ, p.1.imK, p.2.2] = p := by
    intro p
    refine Prod.ext (Quaternion.ext _ _ rfl rfl rfl rfl) (Prod.ext (funext fun i => ?_) rfl)
    fin_cases i <;> rfl
  have hmodel : ∀ x : Fin 8 → ℝ, torusAffineModel 0 s (torusReducibleEigenMap x) =
      torusReducibleEigenMap (fun i => torusAffineBranch 0 s i * x i) := by
    intro x
    rw [hbr]
    refine Prod.ext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Prod.ext (funext fun i => ?_) ?_)
    · show s / 2 * x 0 + 0 / 2 * x 1 = s / 2 * x 0
      ring
    · show -(s / 2) * x 3 - 0 / 2 * x 2 = -(s / 2) * x 3
      ring
    · show -(s / 2) * x 5 + 0 / 2 * x 4 = -(s / 2) * x 5
      ring
    · show s / 2 * x 6 + 0 * x 7 = s / 2 * x 6
      ring
    · fin_cases i
      · show 0 / 2 * x 5 = 0 * x 4
        ring
      · show -(0 / 2) * x 3 = 0 * x 2
        ring
      · show 0 / 2 * x 0 = 0 * x 1
        ring
    · show 0 * x 6 = 0 * x 7
      ring
  constructor
  · intro h
    obtain ⟨x, rfl⟩ : ∃ x, torusReducibleEigenMap x = p := ⟨_, hsurj p⟩
    refine ⟨x, fun i => ?_, rfl⟩
    have h2 : torusReducibleEigenMap (fun i => torusAffineBranch 0 s i * x i) =
        torusReducibleEigenMap (μ • x) := by
      rw [← hmodel, h, map_smul]
    exact congrFun (torusReducibleEigenMap_injective h2) i
  · rintro ⟨x, hx, rfl⟩
    rw [hmodel, ← map_smul]
    congr 1
    funext i
    exact hx i

/-- The eigenvalues are continuous along the path of reducible configurations `s = t c`. -/
theorem continuous_torusAffineBranch_zero (c : ℝ) (i : Fin 8) :
    Continuous fun t => torusAffineBranch 0 (t * c) i := by
  fin_cases i
  · show Continuous fun t : ℝ => ((t * c) / 2 + Real.sqrt ((t * c) ^ 2 / 4 + 0 ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ => ((t * c) / 2 - Real.sqrt ((t * c) ^ 2 / 4 + 0 ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ => (-((t * c) / 2) + Real.sqrt ((t * c) ^ 2 / 4 + 0 ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ => (-((t * c) / 2) - Real.sqrt ((t * c) ^ 2 / 4 + 0 ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ => (-((t * c) / 2) + Real.sqrt ((t * c) ^ 2 / 4 + 0 ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ => (-((t * c) / 2) - Real.sqrt ((t * c) ^ 2 / 4 + 0 ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ => ((t * c) / 2 + Real.sqrt ((t * c) ^ 2 / 4 + 4 * 0 ^ 2)) / 2
    fun_prop
  · show Continuous fun t : ℝ => ((t * c) / 2 - Real.sqrt ((t * c) ^ 2 / 4 + 4 * 0 ^ 2)) / 2
    fun_prop

/-- At the vanishing spinor and the base gauge field all eight eigenvalues vanish. -/
theorem ncard_nonneg_torusAffineBranch_zero_zero :
    Set.ncard {i | 0 ≤ torusAffineBranch 0 0 i} = 8 := by
  have hset : {i | 0 ≤ torusAffineBranch 0 0 i} = Set.univ := by
    ext i
    rw [torusAffineBranch_zero_left le_rfl]
    fin_cases i <;> simp
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end SeibergWitten
