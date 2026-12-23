import Canon.Other.Proofs.FiniteType.HorizontalChord
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Rectangle
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-!
# The KZ form on ordered configurations

On increasing `n`-tuples of reals, a convex open set, the form
`Σ_{a,b} ½ T a b · d log (x a - x b)` of an infinitesimal braid family is closed and its values at
each point commute, by the relation of Arnold. So it has joint solutions, and two of them differ
by a constant factor on the right.
-/

noncomputable section

open Set Filter Topology

namespace Canon.NilpotentODE

variable {n : ℕ}

/-- The increasing `n`-tuples of reals. -/
def orderedConfigs (n : ℕ) : Set (Fin n → ℝ) := {x | StrictMono x}

/-- Ordered configurations form an open set. -/
theorem isOpen_orderedConfigs : IsOpen (orderedConfigs n) := by
  have : orderedConfigs n = ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {x | x p.1.1 < x p.1.2} := by
    ext x
    simp [orderedConfigs, StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun p => isOpen_lt (continuous_apply _) (continuous_apply _)

/-- Ordered configurations form a convex set. -/
theorem convex_orderedConfigs : Convex ℝ (orderedConfigs n) := by
  intro x hx y hy a b ha hb hab i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.lt_or_eq with ha | rfl
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx hij) ha)
      (mul_le_mul_of_nonneg_left (hy hij).le hb)
  · simpa [show b = 1 by simpa using hab] using hy hij

/-- The difference of the coordinates `a` and `b`. -/
def coordSub (a b : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b

/-- The logarithmic differential of the difference of the coordinates `a` and `b`. -/
def dlogSub (x : Fin n → ℝ) (a b : Fin n) (v : Fin n → ℝ) : ℝ := (v a - v b) / (x a - x b)

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The KZ form of the family `T`. -/
def configForm (T : Fin n → Fin n → 𝔸) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] 𝔸 :=
  ∑ a, ∑ b, (x a - x b)⁻¹ • (coordSub a b).smulRight ((2 : ℝ)⁻¹ • T a b)

/-- The KZ form as a sum over ordered pairs of points. -/
theorem configForm_apply (T : Fin n → Fin n → 𝔸) (x v : Fin n → ℝ) :
    configForm T x v = (2 : ℝ)⁻¹ • ∑ a, ∑ b, dlogSub x a b v • T a b := by
  simp only [configForm, Finset.smul_sum, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [coordSub, dlogSub]
  ring_nf

/-- The values of the form lie in any space containing the family. -/
theorem configForm_mem {I : Submodule ℂ 𝔸} {T : Fin n → Fin n → 𝔸} (hI : ∀ a b, T a b ∈ I)
    (x v : Fin n → ℝ) : configForm T x v ∈ I := by
  rw [configForm_apply]
  exact Submodule.smul_of_tower_mem I _ (I.sum_mem fun a _ => I.sum_mem fun b _ =>
    Submodule.smul_of_tower_mem I _ (hI a b))

section Closed

variable {T : Fin n → Fin n → 𝔸}

/-- The three-term relation of Arnold for logarithmic differentials of differences. -/
theorem dlogSub_arnold {x : Fin n → ℝ} {i j k : Fin n} (hij : x i ≠ x j) (hjk : x j ≠ x k)
    (hki : x k ≠ x i) (v w : Fin n → ℝ) :
    dlogSub x i j v * dlogSub x i k w - dlogSub x i k v * dlogSub x i j w +
      (dlogSub x j k v * dlogSub x j i w - dlogSub x j i v * dlogSub x j k w) +
      (dlogSub x k i v * dlogSub x k j w - dlogSub x k j v * dlogSub x k i w) = 0 := by
  have h₁ := sub_ne_zero.2 hij
  have h₂ := sub_ne_zero.2 hjk
  have h₃ := sub_ne_zero.2 hki
  have h₁' := sub_ne_zero.2 hij.symm
  have h₂' := sub_ne_zero.2 hjk.symm
  have h₃' := sub_ne_zero.2 hki.symm
  simp only [dlogSub]
  field_simp
  ring

/-- The logarithmic differential does not depend on the order of the two points. -/
theorem dlogSub_comm (x : Fin n → ℝ) (a b : Fin n) (v : Fin n → ℝ) :
    dlogSub x a b v = dlogSub x b a v := by
  simp only [dlogSub]
  rw [← neg_sub (v b), ← neg_sub (x b), neg_div_neg_eq]

/-- The commutator of two chords at a common strand. -/
def chordBracket (T : Fin n → Fin n → 𝔸) (i j k : Fin n) : 𝔸 :=
  T i j * T i k - T i k * T i j

variable (hT : IsInfinitesimalBraidFamily T)
include hT

omit [NormedAlgebra ℂ 𝔸] in
/-- The bracket of two chords changes sign with the common strand exchanged, by the four-term
relation. -/
theorem chordBracket_swap (i j k : Fin n) : chordBracket T i j k = -chordBracket T j i k := by
  rcases eq_or_ne i j with rfl | hij
  · simp [chordBracket, hT.diag]
  rcases eq_or_ne i k with rfl | hik
  · simp [chordBracket, hT.diag, hT.symm j i]
  rcases eq_or_ne j k with rfl | hjk
  · simp [chordBracket, hT.diag]
  have h := (hT.fourTerm hij hik hjk).eq
  rw [eq_neg_iff_add_eq_zero, chordBracket, chordBracket, hT.symm j i,
    ← sub_eq_zero.2 h]
  noncomm_ring

omit [NormedAlgebra ℂ 𝔸] in
/-- A commutator of two chords is the sum of the brackets at their common strands. -/
theorem commutator_eq_chordBracket (i j k l : Fin n) :
    T i j * T k l - T k l * T i j =
      (if i = k then chordBracket T i j l else 0) + (if i = l then chordBracket T i j k else 0) +
      (if j = k then chordBracket T j i l else 0) +
      (if j = l then chordBracket T j i k else 0) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [chordBracket, hT.diag]
  rcases eq_or_ne k l with rfl | hkl
  · rcases eq_or_ne i k with rfl | hik
    · simp [chordBracket, hT.diag, hij.symm]
    rcases eq_or_ne j k with rfl | hjk
    · simp [chordBracket, hT.diag, hij]
    · simp [hT.diag, hik, hjk]
  rcases eq_or_ne i k with rfl | hik
  · rcases eq_or_ne j l with rfl | hjl
    · simp [chordBracket, hij, hij.symm]
    · simp [chordBracket, hkl, hij.symm, hjl]
  rcases eq_or_ne i l with rfl | hil
  · rcases eq_or_ne j k with rfl | hjk
    · simp [chordBracket, hij, hij.symm, hT.symm j i]
    · simp [chordBracket, hik, hij.symm, hjk, hT.symm k i]
  rcases eq_or_ne j k with rfl | hjk
  · simp [chordBracket, hij, hil, hkl, hT.symm j i]
  rcases eq_or_ne j l with rfl | hjl
  · simp [chordBracket, hij, hik, hjk, hT.symm j i, hT.symm k j]
  simp [hik, hil, hjk, hjl, (hT.disjoint hij hkl hik hil hjk hjl).eq]

/-- The brackets weighted by products of logarithmic differentials add to zero. -/
theorem sum_chordBracket_eq_zero {x : Fin n → ℝ} (hx : Function.Injective x) (v w : Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, (dlogSub x i j v * dlogSub x i k w) • chordBracket T i j k = 0 := by
  set B := chordBracket T
  set α : Fin n → Fin n → Fin n → ℝ := fun i j k => dlogSub x i j v * dlogSub x i k w
  set S := ∑ i, ∑ j, ∑ k, α i j k • B i j k
  have h23 : ∀ i j k, B i k j = -B i j k := fun i j k => by simp [B, chordBracket]
  have h12 : ∀ i j k, B j i k = -B i j k := fun i j k => by
    simp only [B, chordBracket_swap hT i j k, neg_neg]
  have hcyc : ∀ i j k, B j k i = B i j k := fun i j k => by
    rw [h23 j i k, h12 i j k, neg_neg]
  -- the sum is invariant under cyclic renaming and changes sign with the last two indices
  have e₁ : S = ∑ i, ∑ j, ∑ k, α j k i • B i j k := by
    simp only [S]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hcyc i j k]
  have e₂ : S = ∑ i, ∑ j, ∑ k, α k i j • B i j k := by
    rw [e₁]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hcyc i j k]
  have e₃ : ∀ β : Fin n → Fin n → Fin n → ℝ,
      ∑ i, ∑ j, ∑ k, β i k j • B i j k = -∑ i, ∑ j, ∑ k, β i j k • B i j k := fun β => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h23 i j k, smul_neg]
  have key : (6 : ℝ) • S = ∑ i, ∑ j, ∑ k, ((α i j k - α i k j) + (α j k i - α j i k) +
      (α k i j - α k j i)) • B i j k := by
    simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [e₃ α, e₃ fun i j k => α j k i, e₃ fun i j k => α k i j, ← e₁, ← e₂]
    module
  have hz : (6 : ℝ) • S = 0 := by
    rw [key]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [B, chordBracket, hT.diag]
    rcases eq_or_ne j k with rfl | hjk
    · simp [B, chordBracket]
    rcases eq_or_ne k i with rfl | hki
    · simp [B, chordBracket, hT.diag]
    rw [show α i j k - α i k j + (α j k i - α j i k) + (α k i j - α k j i) = 0 from
      dlogSub_arnold (hx.ne hij) (hx.ne hjk) (hx.ne hki) v w, zero_smul]
  exact (smul_eq_zero.1 hz).resolve_left (by norm_num)

/-- At each configuration the values of the KZ form commute. -/
theorem commute_configForm {x : Fin n → ℝ} (hx : Function.Injective x) (v w : Fin n → ℝ) :
    Commute (configForm T x v) (configForm T x w) := by
  rw [configForm_apply, configForm_apply]
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  rw [commute_iff_eq, ← sub_eq_zero]
  have expand : ∀ v w : Fin n → ℝ,
      (∑ i, ∑ j, dlogSub x i j v • T i j) * (∑ i, ∑ j, dlogSub x i j w • T i j) =
        ∑ i, ∑ j, ∑ k, ∑ l, (dlogSub x i j v * dlogSub x k l w) • (T i j * T k l) := fun v w => by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm]
  rw [expand v w]
  have expand' : (∑ i, ∑ j, dlogSub x i j w • T i j) * (∑ i, ∑ j, dlogSub x i j v • T i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, (dlogSub x i j v * dlogSub x k l w) • (T k l * T i j) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    simp only [mul_comm (dlogSub x _ _ v)]
  rw [expand']
  simp only [← Finset.sum_sub_distrib, ← smul_sub, commutator_eq_chordBracket hT, smul_add,
    smul_ite, smul_zero, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  have e := sum_chordBracket_eq_zero hT hx v w
  have e₂ : ∑ i, ∑ j, ∑ k, (dlogSub x i j v * dlogSub x k i w) • chordBracket T i j k = 0 := by
    simpa only [dlogSub_comm x _ _ w] using e
  have e₃ : ∑ i, ∑ j, ∑ l, (dlogSub x i j v * dlogSub x j l w) • chordBracket T j i l = 0 := by
    rw [Finset.sum_comm]
    simpa only [dlogSub_comm x _ _ v] using e
  have e₄ : ∑ i, ∑ j, ∑ k, (dlogSub x i j v * dlogSub x k j w) • chordBracket T j i k = 0 := by
    simpa only [dlogSub_comm x _ _ w] using e₃
  simp only [e, e₂, e₃, e₄, add_zero]

end Closed

/-- The form is differentiable where the points are distinct. -/
theorem differentiableOn_configForm (T : Fin n → Fin n → 𝔸) :
    DifferentiableOn ℝ (configForm T) {x | Function.Injective x} := by
  intro x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold configForm
  refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => ?_
  rcases eq_or_ne a b with rfl | hab
  · simp only [sub_self, inv_zero]
    exact differentiableAt_const _
  · exact (((differentiableAt_apply (𝕜 := ℝ) a x).sub (differentiableAt_apply (𝕜 := ℝ) b x)).inv
      (sub_ne_zero.2 (hx.ne hab))).smul_const _

/-- The form is closed. -/
theorem fderiv_configForm_symm (T : Fin n → Fin n → 𝔸) {x : Fin n → ℝ}
    (hx : Function.Injective x) (v w : Fin n → ℝ) :
    fderiv ℝ (configForm T) x v w = fderiv ℝ (configForm T) x w v := by
  have hd : ∀ a b : Fin n, ∃ c : ℝ, HasFDerivAt
      (fun y : Fin n → ℝ => (y a - y b)⁻¹ • (coordSub a b).smulRight ((2 : ℝ)⁻¹ • T a b))
      ((c • coordSub a b).smulRight ((coordSub a b).smulRight ((2 : ℝ)⁻¹ • T a b))) x := by
    intro a b
    rcases eq_or_ne a b with rfl | hab
    · refine ⟨0, ?_⟩
      simp only [sub_self, inv_zero, zero_smul]
      simp only [ContinuousLinearMap.zero_smulRight]
      exact hasFDerivAt_const _ _
    · refine ⟨-((x a - x b) ^ 2)⁻¹, ?_⟩
      have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-((x a - x b) ^ 2)⁻¹) (coordSub a b x) :=
        hasDerivAt_inv (sub_ne_zero.2 (hx.ne hab))
      have hsub : HasFDerivAt (coordSub a b : (Fin n → ℝ) → ℝ) (coordSub a b) x :=
        (coordSub a b).hasFDerivAt
      have hcomp : HasFDerivAt (fun y : Fin n → ℝ => (y a - y b)⁻¹)
          ((-((x a - x b) ^ 2)⁻¹) • coordSub a b) x := hinv.comp_hasFDerivAt x hsub
      exact hcomp.smul_const ((coordSub a b).smulRight ((2 : ℝ)⁻¹ • T a b))
  choose c hc using hd
  have h : HasFDerivAt (configForm T) (∑ a, ∑ b,
      (c a b • coordSub a b).smulRight ((coordSub a b).smulRight ((2 : ℝ)⁻¹ • T a b))) x :=
    HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => hc a b
  rw [h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [smul_smul, mul_comm, mul_left_comm]

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸} {N : ℕ} (hN : I ^ N = ⊥)
  {T : Fin n → Fin n → 𝔸}

include hN in
/-- Joint solutions of the KZ form on ordered configurations. -/
theorem exists_configSolution (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ orderedConfigs n) (c : 𝔸) :
    ∃ G, IsJointSolutionOn (configForm T) G (orderedConfigs n) ∧ G x₀ = c :=
  exists_isJointSolutionOn hN convex_orderedConfigs isOpen_orderedConfigs
    ((differentiableOn_configForm T).mono fun _ hx => StrictMono.injective hx)
    (fun _ hx => fderiv_configForm_symm T (StrictMono.injective hx))
    (fun _ hx => commute_configForm hT (StrictMono.injective hx))
    (fun x _ => configForm_mem hI x) hx₀ c

end Canon.NilpotentODE
