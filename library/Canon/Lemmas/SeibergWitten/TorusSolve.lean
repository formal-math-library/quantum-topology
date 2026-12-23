/-
Solving the linearised Seiberg-Witten equation on the flat three-torus by Fourier modes.
-/
import Canon.Lemmas.Manifold.TorusFourierWeak
import Canon.Lemmas.SeibergWitten.TorusLinearization
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The linearised operator on the flat three-torus is onto

At a constant configuration of the flat three-torus with a real spinor `t`, `0 < |t| ≤ 1`, and
the base gauge field, the linearised Seiberg-Witten operator acts on each Fourier mode, the pair
of the cosine and the sine coefficient of a triple, by an endomorphism of a space of dimension
sixteen.  It is invertible there, with an inverse that gains one derivative, and so every square
integrable triple is the image of an element of `L²_1`.

* `SeibergWitten.torusModeEnd t c`: the operator on the Fourier mode of frequency `c / 2 π`.
* `SeibergWitten.torusModeEnd_injective`, `SeibergWitten.torusModeEnd_surjective`: it is
  invertible for `0 < |t| ≤ 1`.
* `SeibergWitten.tripleNormSq_le_of_torusModeEnd_two_pi`: the estimates for its inverse.
* `SeibergWitten.exists_frameSobolevJets_linearizationSymbol_torusFrame_eq`: the equation `T J = f`
  has a solution in `L²_1` for every square integrable `f`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-- The principal part of the operator on a Fourier mode, as an endomorphism of the space of
triples. -/
def torusPrincipalEnd (c : Fin 3 → ℝ) : Module.End ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun := torusPrincipal c
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [torusPrincipal, mul_add]
    · funext k
      simp [torusPrincipal]
      ring
    · simp [torusPrincipal, Finset.sum_add_distrib, mul_add]
  map_smul' a v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [torusPrincipal]
    · funext k
      simp [torusPrincipal]
      ring
    · simp only [torusPrincipal, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- The value of the endomorphism. -/
theorem torusPrincipalEnd_apply (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusPrincipalEnd c v = torusPrincipal c v := rfl

/-- The principal part is odd in the frequency. -/
theorem torusPrincipal_neg_left (c : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    torusPrincipal (-c) v = -torusPrincipal c v := by
  have h0 : imQ (-c) = -imQ c := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [torusPrincipal, h0]
  · funext k
    simp [torusPrincipal]
    ring
  · simp [torusPrincipal, Finset.mul_sum]

/-- The operator at the constant spinor `t` on the Fourier mode of frequency `c / 2 π`: the pair
`(x, y)` of the cosine and the sine coefficient of a triple goes to the pair of the cosine and
the sine coefficient of its image, `(P x + N y, P y - N x)`, for the part of order zero `P` and
the principal part `N`. -/
def torusModeEnd (t : ℝ) (c : Fin 3 → ℝ) :
    Module.End ℝ ((ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  ((torusPotentialEnd t).comp (LinearMap.fst ℝ _ _) +
      (torusPrincipalEnd c).comp (LinearMap.snd ℝ _ _)).prod
    ((torusPotentialEnd t).comp (LinearMap.snd ℝ _ _) -
      (torusPrincipalEnd c).comp (LinearMap.fst ℝ _ _))

/-- The value of the operator on a Fourier mode. -/
theorem torusModeEnd_apply (t : ℝ) (c : Fin 3 → ℝ)
    (p : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    torusModeEnd t c p =
      (torusPotential (t • (1 : ℍ[ℝ])) p.1 + torusPrincipal c p.2,
        torusPotential (t • (1 : ℍ[ℝ])) p.2 - torusPrincipal c p.1) := rfl

/-- The part of order zero at the constant spinor `t` decreases the Euclidean square norm at
most by the factor `t² / 4`. -/
theorem tripleNormSq_le_torusPotential (t : ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    t ^ 2 * tripleNormSq v ≤ 4 * tripleNormSq (torusPotential (t • (1 : ℍ[ℝ])) v) := by
  rw [torusPotential_smul_one]
  simp only [tripleNormSq, Matrix.cons_val]
  have p1 := sq_nonneg (t * v.2.2)
  have p2 := sq_nonneg (t * v.1.imK)
  nlinarith

/-- The Euclidean square norm of a difference: `|x - y|² ≤ 2 |x|² + 2 |y|²`. -/
theorem tripleNormSq_sub_le (x y : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq (x - y) ≤ 2 * tripleNormSq x + 2 * tripleNormSq y := by
  have h := tripleNormSq_smul_sub_le 1 x y
  rw [one_smul] at h
  linarith

/-- **The estimate on one Fourier mode.**  If the operator at the constant spinor `t`,
`|t| ≤ 1`, takes the mode `(x, y)` of frequency `c / 2 π` to `(A, B)`, then
`(|c|² - 2) (|x|² + |y|²) ≤ 2 (|A|² + |B|²)`. -/
theorem tripleNormSq_le_of_torusModeEnd {t : ℝ} (ht : |t| ≤ 1) (c : Fin 3 → ℝ)
    (p : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 - 2) * (tripleNormSq p.1 + tripleNormSq p.2) ≤
      2 * (tripleNormSq (torusModeEnd t c p).1 + tripleNormSq (torusModeEnd t c p).2) := by
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_le.mp ht
    nlinarith
  have qx := tripleNormSq_nonneg p.1
  have qy := tripleNormSq_nonneg p.2
  have e1 : torusPrincipal c p.2 =
      (torusModeEnd t c p).1 - torusPotential (t • (1 : ℍ[ℝ])) p.1 := by
    rw [torusModeEnd_apply]
    exact (add_sub_cancel_left _ _).symm
  have e2 : torusPrincipal c p.1 =
      -((torusModeEnd t c p).2 - torusPotential (t • (1 : ℍ[ℝ])) p.2) := by
    rw [torusModeEnd_apply]
    show torusPrincipal c p.1 = -(torusPotential (t • (1 : ℍ[ℝ])) p.2 - torusPrincipal c p.1 -
      torusPotential (t • (1 : ℍ[ℝ])) p.2)
    rw [sub_sub_cancel_left, neg_neg]
  have a1 : (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) * tripleNormSq p.2 ≤
      tripleNormSq (torusPrincipal c p.2) := by
    rw [tripleNormSq_torusPrincipal]
    have p1 := sq_nonneg (c 0 * p.2.2.1 0 + c 1 * p.2.2.1 1 + c 2 * p.2.2.1 2)
    have p2 := sq_nonneg p.2.2.2
    have p3 : 0 ≤ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by positivity
    nlinarith [mul_nonneg p3 p2]
  have a2 : (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) * tripleNormSq p.1 ≤
      tripleNormSq (torusPrincipal c p.1) := by
    rw [tripleNormSq_torusPrincipal]
    have p1 := sq_nonneg (c 0 * p.1.2.1 0 + c 1 * p.1.2.1 1 + c 2 * p.1.2.1 2)
    have p2 := sq_nonneg p.1.2.2
    have p3 : 0 ≤ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by positivity
    nlinarith [mul_nonneg p3 p2]
  have b1 : tripleNormSq (torusPrincipal c p.2) ≤
      2 * tripleNormSq (torusModeEnd t c p).1 + 2 * tripleNormSq p.1 := by
    rw [e1]
    have h3 := tripleNormSq_sub_le (torusModeEnd t c p).1 (torusPotential (t • (1 : ℍ[ℝ])) p.1)
    have h4 := tripleNormSq_torusPotential_le t p.1
    nlinarith
  have b2 : tripleNormSq (torusPrincipal c p.1) ≤
      2 * tripleNormSq (torusModeEnd t c p).2 + 2 * tripleNormSq p.2 := by
    rw [e2, tripleNormSq_neg]
    have h3 := tripleNormSq_sub_le (torusModeEnd t c p).2 (torusPotential (t • (1 : ℍ[ℝ])) p.2)
    have h4 := tripleNormSq_torusPotential_le t p.2
    nlinarith
  nlinarith

/-- The Euclidean square norm of the zero triple. -/
theorem tripleNormSq_zero : tripleNormSq (0 : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = 0 := by
  simp [tripleNormSq]

/-- The operator at a constant spinor `t`, `0 < |t| ≤ 1`, is injective on every Fourier mode of
the flat three-torus. -/
theorem torusModeEnd_injective {t : ℝ} (ht : |t| ≤ 1) (ht0 : t ≠ 0) (n : Fin 3 → ℤ) :
    Function.Injective (torusModeEnd t fun i => 2 * Real.pi * n i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have ht2 : 0 < t ^ 2 := by positivity
  have qx := tripleNormSq_nonneg p.1
  have qy := tripleNormSq_nonneg p.2
  by_cases hn : n = 0
  · subst hn
    have hc0 : (fun i : Fin 3 => 2 * Real.pi * ((0 : Fin 3 → ℤ) i : ℝ)) = 0 := by
      funext i
      simp
    rw [hc0, torusModeEnd_apply, torusPrincipal_zero, torusPrincipal_zero, add_zero,
      sub_zero] at hp
    have key : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, torusPotential (t • (1 : ℍ[ℝ])) v = 0 → v = 0 := by
      intro v hv
      have h := tripleNormSq_le_torusPotential t v
      rw [hv, tripleNormSq_zero] at h
      have qv := tripleNormSq_nonneg v
      exact eq_zero_of_tripleNormSq_eq_zero (le_antisymm (by nlinarith) qv)
    exact Prod.ext (key _ (congrArg Prod.fst hp)) (key _ (congrArg Prod.snd hp))
  · have h := tripleNormSq_le_of_torusModeEnd ht (fun i => 2 * Real.pi * n i) p
    have h39 := le_sq_two_pi_mul n hn
    rw [hp] at h
    simp only [Prod.fst_zero, Prod.snd_zero, tripleNormSq_zero, add_zero, mul_zero] at h
    exact Prod.ext (eq_zero_of_tripleNormSq_eq_zero (by nlinarith))
      (eq_zero_of_tripleNormSq_eq_zero (by nlinarith))

/-- The operator at a constant spinor `t`, `0 < |t| ≤ 1`, is surjective on every Fourier mode of
the flat three-torus. -/
theorem torusModeEnd_surjective {t : ℝ} (ht : |t| ≤ 1) (ht0 : t ≠ 0) (n : Fin 3 → ℤ) :
    Function.Surjective (torusModeEnd t fun i => 2 * Real.pi * n i) :=
  LinearMap.injective_iff_surjective.mp (torusModeEnd_injective ht ht0 n)

/-- **Uniform estimates on the Fourier modes.**  If the operator at the constant spinor `t`,
`|t| ≤ 1`, takes the mode `(x, y)` of frequency `n` to `(A, B)`, then
`t² (|x|² + |y|²) ≤ 4 (|A|² + |B|²)` and `|2 π n|² (|x|² + |y|²) ≤ 3 (|A|² + |B|²)`. -/
theorem tripleNormSq_le_of_torusModeEnd_two_pi {t : ℝ} (ht : |t| ≤ 1) (n : Fin 3 → ℤ)
    (p : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    t ^ 2 * (tripleNormSq p.1 + tripleNormSq p.2) ≤
        4 * (tripleNormSq (torusModeEnd t (fun i => 2 * Real.pi * n i) p).1 +
          tripleNormSq (torusModeEnd t (fun i => 2 * Real.pi * n i) p).2) ∧
      ((2 * Real.pi * n 0) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2) *
          (tripleNormSq p.1 + tripleNormSq p.2) ≤
        3 * (tripleNormSq (torusModeEnd t (fun i => 2 * Real.pi * n i) p).1 +
          tripleNormSq (torusModeEnd t (fun i => 2 * Real.pi * n i) p).2) := by
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_le.mp ht
    nlinarith
  have qx := tripleNormSq_nonneg p.1
  have qy := tripleNormSq_nonneg p.2
  have qa := tripleNormSq_nonneg (torusModeEnd t (fun i => 2 * Real.pi * n i) p).1
  have qb := tripleNormSq_nonneg (torusModeEnd t (fun i => 2 * Real.pi * n i) p).2
  by_cases hn : n = 0
  · subst hn
    have hc0 : (fun i : Fin 3 => 2 * Real.pi * ((0 : Fin 3 → ℤ) i : ℝ)) = 0 := by
      funext i
      simp
    rw [hc0] at qa qb ⊢
    refine ⟨?_, ?_⟩
    · rw [torusModeEnd_apply, torusPrincipal_zero, torusPrincipal_zero, add_zero, sub_zero]
      have h1 := tripleNormSq_le_torusPotential t p.1
      have h2 := tripleNormSq_le_torusPotential t p.2
      linarith
    · simp only [Pi.zero_apply, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, zero_mul]
      linarith
  · have h := tripleNormSq_le_of_torusModeEnd ht (fun i => 2 * Real.pi * n i) p
    have h39 := le_sq_two_pi_mul n hn
    constructor <;> nlinarith

/-- The square of the norm of a triple is at most its Euclidean square norm. -/
theorem norm_sq_le_tripleNormSq (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : ‖v‖ ^ 2 ≤ tripleNormSq v := by
  have hq := tripleNormSq_nonneg v
  have hφ : ‖v.1‖ ^ 2 = v.1.re ^ 2 + v.1.imI ^ 2 + v.1.imJ ^ 2 + v.1.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h1 : ‖v.1‖ ≤ Real.sqrt (tripleNormSq v) := by
    rw [← abs_of_nonneg (norm_nonneg v.1)]
    refine Real.abs_le_sqrt ?_
    rw [hφ]
    unfold tripleNormSq
    nlinarith [sq_nonneg (v.2.1 0), sq_nonneg (v.2.1 1), sq_nonneg (v.2.1 2), sq_nonneg v.2.2]
  have h2 : ‖v.2.1‖ ≤ Real.sqrt (tripleNormSq v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    have hk := Finset.single_le_sum (f := fun j => v.2.1 j ^ 2)
      (fun j _ => sq_nonneg (v.2.1 j)) (Finset.mem_univ k)
    rw [Fin.sum_univ_three] at hk
    unfold tripleNormSq
    nlinarith [sq_nonneg v.2.2, sq_nonneg v.1.re, sq_nonneg v.1.imI, sq_nonneg v.1.imJ,
      sq_nonneg v.1.imK]
  have h3 : ‖v.2.2‖ ≤ Real.sqrt (tripleNormSq v) := by
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    unfold tripleNormSq
    nlinarith [sq_nonneg (v.2.1 0), sq_nonneg (v.2.1 1), sq_nonneg (v.2.1 2),
      sq_nonneg v.1.re, sq_nonneg v.1.imI, sq_nonneg v.1.imJ, sq_nonneg v.1.imK]
  have h : ‖v‖ ≤ Real.sqrt (tripleNormSq v) := by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le h1 (max_le h2 h3)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (tripleNormSq v) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) h 2
    _ = tripleNormSq v := Real.sq_sqrt hq

/-- The Euclidean square norm of a triple is at most five times the square of its norm. -/
theorem tripleNormSq_le_norm_sq (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleNormSq v ≤ 5 * ‖v‖ ^ 2 := by
  have hφ : ‖v.1‖ ^ 2 = v.1.re ^ 2 + v.1.imI ^ 2 + v.1.imJ ^ 2 + v.1.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have h3 : ‖v.2.1‖ ≤ ‖v.2‖ := norm_fst_le v.2
  have h4 : ‖v.2.2‖ ≤ ‖v.2‖ := norm_snd_le v.2
  have hb : ∀ k, v.2.1 k ^ 2 ≤ ‖v‖ ^ 2 := by
    intro k
    have h5 : ‖v.2.1 k‖ ≤ ‖v.2.1‖ := norm_le_pi_norm _ k
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (h5.trans (h3.trans h2)) 2
  have hf : v.2.2 ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (h4.trans h2) 2
  have hφ' : ‖v.1‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  unfold tripleNormSq
  linarith

/-- The part of order zero at a constant spinor `t ≠ 0` is injective. -/
theorem eq_zero_of_torusPotential_eq_zero {t : ℝ} (ht0 : t ≠ 0) {v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ}
    (h : torusPotential (t • (1 : ℍ[ℝ])) v = 0) : v = 0 := by
  have ht2 : 0 < t ^ 2 := by positivity
  have h1 := tripleNormSq_le_torusPotential t v
  rw [h, tripleNormSq_zero] at h1
  have qv := tripleNormSq_nonneg v
  exact eq_zero_of_tripleNormSq_eq_zero (le_antisymm (by nlinarith) qv)

/-- **Solvability on the flat three-torus.**  At the constant configuration with a real spinor
`t`, `0 < |t| ≤ 1`, and the base gauge field, every square integrable triple `f` is the image
under the pointwise operator of an element of `L²_1`: the equation is solved on each Fourier
mode, and the estimates for the solutions make them and their derivatives square summable. -/
theorem exists_frameSobolevJets_linearizationSymbol_torusFrame_eq {t : ℝ} (ht : |t| ≤ 1)
    (ht0 : t ≠ 0) {f : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ} (hf : MemLp f 2 (haar 3)) :
    ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (isLocalFrameOn_torusFrame (d := 3))),
      ∀ᵐ q ∂frameVolume (torusFrame (d := 3)),
        linearizationSymbol (isLocalFrameOn_torusFrame (d := 3)) (torusFrame 2) q
          (t • (1 : ℍ[ℝ])) 0 (J.1 q) = f q := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hbes := summable_norm_sq_cosCoeff_add_sinCoeff hf
  choose sol hsol using fun n : Fin 3 → ℤ =>
    torusModeEnd_surjective ht ht0 n (cosCoeff n f, sinCoeff n f)
  have hsol1 : ∀ n, torusPotential (t • (1 : ℍ[ℝ])) (sol n).1 +
      torusPrincipal (fun i => 2 * Real.pi * n i) (sol n).2 = cosCoeff n f := fun n =>
    congrArg Prod.fst (hsol n)
  have hsol2 : ∀ n, torusPotential (t • (1 : ℍ[ℝ])) (sol n).2 -
      torusPrincipal (fun i => 2 * Real.pi * n i) (sol n).1 = sinCoeff n f := fun n =>
    congrArg Prod.snd (hsol n)
  have hsym : ∀ n, sol (-n) = ((sol n).1, -(sol n).2) := by
    intro n
    apply torusModeEnd_injective ht ht0 (-n)
    have hc : (fun i : Fin 3 => 2 * Real.pi * (((-n) i : ℤ) : ℝ)) =
        -fun i : Fin 3 => 2 * Real.pi * (n i : ℝ) := by
      funext i
      simp
    have hP : torusPotential (t • (1 : ℍ[ℝ])) (-(sol n).2) =
        -torusPotential (t • (1 : ℍ[ℝ])) (sol n).2 := (torusPotentialEnd t).map_neg _
    rw [hsol (-n), cosCoeff_neg, sinCoeff_neg, hc, torusModeEnd_apply, torusPrincipal_neg_left,
      torusPrincipal_neg_left, torusPrincipal_neg, neg_neg, hP, ← hsol1 n, ← hsol2 n]
    refine Prod.ext rfl ?_
    show -(torusPotential (t • (1 : ℍ[ℝ])) (sol n).2 -
      torusPrincipal (fun i => 2 * Real.pi * n i) (sol n).1) =
      -torusPotential (t • (1 : ℍ[ℝ])) (sol n).2 -
        -torusPrincipal (fun i => 2 * Real.pi * n i) (sol n).1
    abel
  have hb : ∀ n, t ^ 2 * (tripleNormSq (sol n).1 + tripleNormSq (sol n).2) ≤
        4 * (tripleNormSq (cosCoeff n f) + tripleNormSq (sinCoeff n f)) ∧
      ((2 * Real.pi * n 0) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2) *
          (tripleNormSq (sol n).1 + tripleNormSq (sol n).2) ≤
        3 * (tripleNormSq (cosCoeff n f) + tripleNormSq (sinCoeff n f)) := by
    intro n
    have h := tripleNormSq_le_of_torusModeEnd_two_pi ht n (sol n)
    rw [hsol n] at h
    exact h
  have hQ : Summable fun n : Fin 3 → ℤ =>
      tripleNormSq (cosCoeff n f) + tripleNormSq (sinCoeff n f) := by
    refine Summable.of_nonneg_of_le
      (fun n => add_nonneg (tripleNormSq_nonneg _) (tripleNormSq_nonneg _)) (fun n => ?_)
      (hbes.mul_left 5)
    have h1 := tripleNormSq_le_norm_sq (cosCoeff n f)
    have h2 := tripleNormSq_le_norm_sq (sinCoeff n f)
    show _ ≤ 5 * (‖cosCoeff n f‖ ^ 2 + ‖sinCoeff n f‖ ^ 2)
    linarith
  obtain ⟨F, hF, hFc⟩ := exists_memLp_cosCoeff_sinCoeff_eq (d := 3)
    (c := fun n => (sol n).1) (s := fun n => (sol n).2)
    (by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        (hQ.mul_left (4 / t ^ 2))
      have h1 := norm_sq_le_tripleNormSq (sol n).1
      have h2 := norm_sq_le_tripleNormSq (sol n).2
      have h3 := (hb n).1
      show _ ≤ 4 / t ^ 2 * (tripleNormSq (cosCoeff n f) + tripleNormSq (sinCoeff n f))
      rw [div_mul_eq_mul_div, le_div_iff₀ ht2]
      nlinarith)
    (fun n => by rw [hsym n]) (fun n => by rw [hsym n])
  have hG : ∀ i : Fin 3, ∃ G : FlatTorus 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ, MemLp G 2 (haar 3) ∧
      ∀ n, cosCoeff n G = (2 * Real.pi * n i) • (sol n).2 ∧
        sinCoeff n G = -((2 * Real.pi * n i) • (sol n).1) := by
    intro i
    refine exists_memLp_cosCoeff_sinCoeff_eq (d := 3)
      (c := fun n => (2 * Real.pi * n i) • (sol n).2)
      (s := fun n => -((2 * Real.pi * n i) • (sol n).1)) ?_ (fun n => ?_) (fun n => ?_)
    · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hQ.mul_left 3)
      have h1 := norm_sq_le_tripleNormSq (sol n).1
      have h2 := norm_sq_le_tripleNormSq (sol n).2
      have h3 := (hb n).2
      have q1 := tripleNormSq_nonneg (sol n).1
      have q2 := tripleNormSq_nonneg (sol n).2
      have hi : (2 * Real.pi * n i) ^ 2 ≤
          (2 * Real.pi * n 0) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2 := by
        have hk := Finset.single_le_sum (f := fun j : Fin 3 => (2 * Real.pi * n j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rwa [Fin.sum_univ_three] at hk
      show ‖(2 * Real.pi * n i) • (sol n).2‖ ^ 2 + ‖-((2 * Real.pi * n i) • (sol n).1)‖ ^ 2 ≤
        3 * (tripleNormSq (cosCoeff n f) + tripleNormSq (sinCoeff n f))
      rw [norm_neg, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
      have e1 : (2 * Real.pi * n i) ^ 2 * ‖(sol n).2‖ ^ 2 + (2 * Real.pi * n i) ^ 2 *
          ‖(sol n).1‖ ^ 2 ≤ (2 * Real.pi * n i) ^ 2 *
          (tripleNormSq (sol n).1 + tripleNormSq (sol n).2) := by
        have := sq_nonneg (2 * Real.pi * n i)
        nlinarith
      have e2 : (2 * Real.pi * n i) ^ 2 * (tripleNormSq (sol n).1 + tripleNormSq (sol n).2) ≤
          ((2 * Real.pi * n 0) ^ 2 + (2 * Real.pi * n 1) ^ 2 + (2 * Real.pi * n 2) ^ 2) *
          (tripleNormSq (sol n).1 + tripleNormSq (sol n).2) :=
        mul_le_mul_of_nonneg_right hi (add_nonneg q1 q2)
      linarith
    · show (2 * Real.pi * ((-n) i : ℤ)) • (sol (-n)).2 = (2 * Real.pi * n i) • (sol n).2
      rw [hsym n]
      simp
    · show -((2 * Real.pi * ((-n) i : ℤ)) • (sol (-n)).1) = - -((2 * Real.pi * n i) • (sol n).1)
      rw [hsym n]
      simp
  choose G hGm hGc using hG
  have hw : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i F (G i) := fun i =>
    isWeakFrameDeriv_of_cosCoeff_sinCoeff hF (hGm i)
      (fun n => by rw [(hGc i n).1, (hFc n).2]) (fun n => by rw [(hGc i n).2, (hFc n).1])
  have hΦ : MemLp (fun q => (F q, fun i => G i q)) 2 (haar 3) :=
    MemLp.of_fst_snd ⟨hF, MemLp.of_eval hGm⟩
  have hΦ' : MemLp (fun q => (F q, fun i => G i q)) 2 (frameVolume (torusFrame (d := 3))) := by
    rw [frameVolume_torusFrame_eq_haar]
    exact hΦ
  refine ⟨sobolevJetOf isLocalFrameOn_torusFrame (fun q => (F q, fun i => G i q)) hΦ' hw, ?_⟩
  have hLΦ : MemLp (fun q => torusSymbolCLM (t • (1 : ℍ[ℝ])) 0 (F q, fun i => G i q)) 2
      (haar 3) := (torusSymbolCLM (t • (1 : ℍ[ℝ])) 0).comp_memLp' hΦ
  have hcos1 : ∀ n : Fin 3 → ℤ, cosCoeff n (fun q => (F q, fun i => G i q)) =
      ((sol n).1, fun i => (2 * Real.pi * n i) • (sol n).2) := by
    intro n
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact ((cosCoeff_clm_comp (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) hΦ n).symm).trans (hFc n).1
    · exact ((cosCoeff_clm_comp ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
          (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) hΦ n).symm).trans (hGc i n).1
  have hsin1 : ∀ n : Fin 3 → ℤ, sinCoeff n (fun q => (F q, fun i => G i q)) =
      ((sol n).2, fun i => (2 * Real.pi * n i) • -(sol n).1) := by
    intro n
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact ((sinCoeff_clm_comp (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) hΦ n).symm).trans (hFc n).2
    · exact (((sinCoeff_clm_comp ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)
          (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))) hΦ n).symm).trans (hGc i n).2).trans
        (smul_neg _ _).symm
  have hf' : MemLp (fun q => (-1 : ℝ) • f q) 2 (haar 3) := hf.const_smul (-1 : ℝ)
  have hdiff : (fun q => torusSymbolCLM (t • (1 : ℍ[ℝ])) 0 (F q, fun i => G i q) +
      (-1 : ℝ) • f q) =ᵐ[haar 3] 0 := by
    refine ae_eq_zero_of_coeff_eq_zero (hLΦ.add hf') fun n => ⟨?_, ?_⟩
    · rw [cosCoeff_add hLΦ hf', cosCoeff_smul,
        cosCoeff_clm_comp (torusSymbolCLM (t • (1 : ℍ[ℝ])) 0) hΦ n, hcos1 n,
        torusSymbolCLM_apply (proj 0), linearizationSymbol_torusFrame_smul, hsol1 n]
      simp
    · rw [sinCoeff_add hLΦ hf', sinCoeff_smul,
        sinCoeff_clm_comp (torusSymbolCLM (t • (1 : ℍ[ℝ])) 0) hΦ n, hsin1 n,
        torusSymbolCLM_apply (proj 0), linearizationSymbol_torusFrame_smul, torusPrincipal_neg,
        ← sub_eq_add_neg, hsol2 n]
      simp
  have hae : ∀ {P : FlatTorus 3 → Prop},
      (∀ᵐ q ∂haar 3, P q) → ∀ᵐ q ∂frameVolume (torusFrame (d := 3)), P q := by
    intro P hP
    rwa [frameVolume_torusFrame_eq_haar]
  filter_upwards [sobolevJetOf_ae isLocalFrameOn_torusFrame (fun q => (F q, fun i => G i q))
    hΦ' hw, hae hdiff] with q h1 h2
  rw [h1, ← torusSymbolCLM_apply q]
  have h3 : torusSymbolCLM (t • (1 : ℍ[ℝ])) 0 (F q, fun i => G i q) + (-1 : ℝ) • f q = 0 := h2
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h3
  exact h3

end SeibergWitten
