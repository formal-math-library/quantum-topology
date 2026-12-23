import Canon.Lemmas.MainEquivalence.DeepCoweights.CartanMatrix
import Canon.Lemmas.SatakeTheory.PinningPart2.CofinalBase
import Mathlib.Data.Prod.Lex

/-!
# Values of smaller dominant coweights

Let `S` be a finite set of weights that is stable under simple reflections, and `ν` a dominant
coweight below `d • m` for a dominant coweight `m`.  Then `ν` has no smaller values on `S` than
`d • m`.  If `m` has its least value at one element of `S` only, then `ν` is much larger than `d`
times this value at the others, and larger at this one.

## Main results

* `MainEquivalence.exists_toLinearMap_le`: values of smaller coweights.
* `MainEquivalence.mul_lt_toLinearMap`: the value at the place of the least one.
* `MainEquivalence.mul_le_two_mul_toLinearMap`: the values at other places.
-/

open Matrix RootPairing

namespace MainEquivalence

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} {b : P.Base}
  {S : Set X} {l m ν : Y} {x : X}

/-- Values at a reflected weight. -/
theorem toLinearMap_reflection (i : ι) (y : Y) : P.toLinearMap (P.reflection i x) y =
    P.toLinearMap x y - P.coroot' i x * P.root' i y := by
  rw [reflection_apply, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
  rfl

/-- Reflections change the sign of their coroots. -/
theorem coroot'_reflection (i : ι) : P.coroot' i (P.reflection i x) = -P.coroot' i x := by
  rw [reflection_apply, map_sub, map_smul, P.root_coroot'_eq_pairing, P.pairing_same, smul_eq_mul]
  ring

/-- Values of a sum of simple coroots of which at most one is positive. -/
theorem toLinearMap_sum_le {n : b.support → ℤ} (hn : ∀ i, 0 ≤ n i) (i : b.support)
    (hx : ∀ j : b.support, j ≠ i → P.coroot' j x ≤ 0) :
    P.toLinearMap x (∑ j, n j • P.coroot j) ≤ n i * P.coroot' i x := by
  classical
  rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), map_zsmul, smul_eq_mul]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj ↦ ?_)
  rw [map_zsmul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hn j) (hx j (Finset.ne_of_mem_erase hj))

/-- Sums of simple coroots are not positive where the simple coroots are not. -/
theorem toLinearMap_nonpos (hx : ∀ i ∈ b.support, P.coroot' i x ≤ 0) (hl : l ∈ b.corootCone) :
    P.toLinearMap x l ≤ 0 := by
  induction hl using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    exact hx i hi
  | zero => simp
  | add a a' _ _ h h' => simpa using add_nonpos h h'

variable [Finite ι]

/-- Let a weight be fixed by all simple reflections but one, and a coweight too.  Then the roots
whose coroots vanish at the weight vanish at the coweight. -/
theorem root'_eq_zero_of_coroot'_eq_zero {j₀ : b.support} (hx : ∀ j ∈ b.support, j ≠ j₀ →
    P.coroot' j x = 0) (hx₀ : P.coroot' j₀ x ≠ 0) (hm : ∀ j ∈ b.support, j ≠ j₀ → P.root' j m = 0)
    {i : ι} (hi : P.coroot' i x = 0) : P.root' i m = 0 := by
  have := Fintype.ofFinite ι
  have h (j) : 2 * P.RootForm (P.root j) x =
      P.RootForm (P.root j) (P.root j) * P.coroot' j x := by
    have := congrArg (P.toLinearMap x) (P.rootForm_self_smul_coroot j)
    rw [map_smul, map_nsmul, P.toLinearMap_apply_apply_Polarization] at this
    simpa using this.symm
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  have h₁ := h i
  rw [hi, mul_zero, hf, map_sum, LinearMap.sum_apply, Finset.sum_eq_single_of_mem (j₀ : ι) j₀.2
    fun j hj hne ↦ by
      have h₂ := h j
      rw [hx j hj hne, mul_zero] at h₂
      rw [map_zsmul, LinearMap.smul_apply, (mul_eq_zero.1 h₂).resolve_left two_ne_zero, smul_zero],
    map_zsmul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, h] at h₁
  have h₃ : f j₀ = 0 := (mul_eq_zero.1 h₁).resolve_right
    (mul_ne_zero (IsAnisotropic.rootForm_root_ne_zero (P := P) j₀) hx₀)
  rw [root', hf, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [map_zsmul, LinearMap.smul_apply]
  obtain rfl | hne := eq_or_ne j j₀
  · rw [h₃, zero_smul]
  · exact smul_eq_zero_of_right _ (hm j hj hne)

/-- A dominant coweight has a least value on a finite set at an element that is not lowered within
the set by simple reflections. -/
theorem exists_forall_reflection_notMem [P.IsReduced] (hS : S.Finite) (hν : b.IsDominantCoweight ν)
    (hne : S.Nonempty) : ∃ y ∈ S, (∀ x ∈ S, P.toLinearMap y ν ≤ P.toLinearMap x ν) ∧
      ∀ i ∈ b.support, 0 < P.coroot' i y → P.reflection i y ∉ S := by
  obtain ⟨r, -, hr⟩ := b.exists_pos_sum_root'_eq_two
  obtain ⟨y, hy, hmin⟩ := S.exists_min_image (fun x ↦ toLex (P.toLinearMap x ν,
    P.toLinearMap x (∑ i, r i • P.coroot i))) hS hne
  refine ⟨y, hy, fun x hx ↦ ?_, fun i hi hc h ↦ ?_⟩
  · exact (Prod.Lex.toLex_le_toLex.1 (hmin x hx)).elim le_of_lt fun h ↦ h.1.le
  · have h₂ := Prod.Lex.toLex_le_toLex.1 (hmin _ h)
    rw [toLinearMap_reflection, toLinearMap_reflection, hr ⟨i, hi⟩] at h₂
    have h₃ := mul_nonneg hc.le (hν i hi)
    omega

variable (hS' : ∀ i ∈ b.support, ∀ x ∈ S, P.reflection i x ∈ S)

include hS'

/-- **A smaller dominant coweight has no smaller values** on a stable set of weights. -/
theorem exists_toLinearMap_le [P.IsReduced] (hS : S.Finite) (hν : b.IsDominantCoweight ν)
    (h : l - ν ∈ b.corootCone) (hx : x ∈ S) : ∃ y ∈ S, P.toLinearMap y l ≤ P.toLinearMap x ν := by
  obtain ⟨y, hy, hmin, hy'⟩ := exists_forall_reflection_notMem hS hν ⟨x, hx⟩
  refine ⟨y, hy, le_trans ?_ (hmin x hx)⟩
  have := toLinearMap_nonpos (fun i hi ↦ not_lt.1 fun hc ↦ hy' i hi hc (hS' i hi y hy)) h
  rwa [map_sub, sub_nonpos] at this

variable {x₀ : X} (hx₀ : x₀ ∈ S) (hm : b.IsDominantCoweight m)
  (hlt : ∀ x ∈ S, x ≠ x₀ → P.toLinearMap x₀ m < P.toLinearMap x m)

include hx₀ hm hlt

omit [Finite ι] in
/-- Simple coroots are not positive at the place of the least value. -/
theorem coroot'_nonpos (i : b.support) : P.coroot' i x₀ ≤ 0 := by
  by_contra! hc
  have h₁ := hlt _ (hS' i i.2 _ hx₀) fun h ↦ by
    have := coroot'_reflection (P := P) (x := x₀) i
    rw [h] at this
    omega
  rw [toLinearMap_reflection] at h₁
  have := mul_nonneg hc.le (hm i i.2)
  omega

/-- **Smaller dominant coweights are larger at the place of the least value.** -/
theorem mul_lt_toLinearMap (h₀ : ∀ i ∈ b.support, P.coroot' i x₀ = 0 → P.root' i m = 0)
    (hν : b.IsDominantCoweight ν) {d : ℤ} (h : d • m - ν ∈ b.corootCone) (hne : ν ≠ d • m) :
    d * P.toLinearMap x₀ m < P.toLinearMap x₀ ν := by
  obtain ⟨n, hn, hn'⟩ := b.mem_corootCone_iff_int.1 h
  have h₁ := coroot'_nonpos hS' hx₀ hm hlt
  by_contra! h₂
  have h₃ (i) : n i * P.coroot' i x₀ = 0 := by
    refine (mul_nonpos_of_nonneg_of_nonpos (hn i) (h₁ i)).antisymm (le_trans ?_
      (toLinearMap_sum_le hn i fun j _ ↦ h₁ j))
    rw [hn', map_sub, map_zsmul, smul_eq_mul]
    exact sub_nonneg.2 h₂
  have key := nonneg_of_cartanMatrix_mulVec b (fun i ↦ -n i) fun j hj ↦ by
    have hj' : P.root' j m = 0 := h₀ j j.2 ((mul_eq_zero.1 (h₃ j)).resolve_left fun h ↦ by
      simp [h] at hj)
    have h₄ := congrArg (P.root' j) hn'
    rw [b.root'_sum_zsmul, map_sub, map_zsmul, hj', smul_zero, zero_sub] at h₄
    have h₅ : (b.cartanMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun i ↦ -(n i : ℚ)) j =
        (P.root' j ν : ℤ) := by
      rw [← neg_eq_iff_eq_neg.2 h₄]
      push_cast
      simp only [mulVec, dotProduct, map_apply, mul_neg, Finset.sum_neg_distrib]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ (mul_comm _ _).trans
        (congrArg (fun z : ℤ ↦ (n i : ℚ) * z) (P.algebraMap_pairingIn ℤ (j : ι) (i : ι))))
    rw [h₅]
    exact_mod_cast hν j j.2
  refine hne ?_
  rw [eq_comm, ← sub_eq_zero, ← hn']
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have : (0 : ℚ) ≤ -n i := key i
  rw [le_antisymm (by exact_mod_cast neg_nonneg.1 this) (hn i), zero_smul]

/-- **Smaller dominant coweights are much larger at the other places.** -/
theorem mul_le_two_mul_toLinearMap [P.IsReduced] (hS : S.Finite) (hν : b.IsDominantCoweight ν)
    {d : ℤ} (hd : 0 ≤ d) (h : d • m - ν ∈ b.corootCone) (hx : x ∈ S) (hne : x ≠ x₀) :
    d * (2 * P.toLinearMap x₀ m + 1) ≤ 2 * P.toLinearMap x ν := by
  obtain ⟨y, hy, hmin, hy'⟩ :=
    exists_forall_reflection_notMem (hS.sdiff (t := {x₀})) hν ⟨x, hx, hne⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmin x ⟨hx, hne⟩) zero_le_two)
  have h₁ := hlt y hy.1 hy.2
  by_cases hc : ∀ i ∈ b.support, P.coroot' i y ≤ 0
  · have h₂ := toLinearMap_nonpos hc h
    rw [map_sub, map_zsmul, smul_eq_mul] at h₂
    nlinarith
  · push Not at hc
    obtain ⟨i, hi, hc⟩ := hc
    obtain rfl : P.reflection i y = x₀ := by
      by_contra h₂
      exact hy' i hi hc ⟨hS' i hi y hy.1, h₂⟩
    obtain ⟨n, hn, hn'⟩ := b.mem_corootCone_iff_int.1 h
    have h₂ := toLinearMap_sum_le hn ⟨i, hi⟩ fun j _ ↦ coroot'_nonpos hS' hx₀ hm hlt j
    have h₃ := toLinearMap_sum_le (x := P.root i) hn ⟨i, hi⟩ fun j hj ↦
      (P.algebraMap_pairingIn ℤ i (j : ι)).symm.trans_le
        (b.pairingIn_le_zero_of_ne (Subtype.coe_injective.ne hj.symm) hi j.2)
    rw [hn', map_sub, map_zsmul, smul_eq_mul] at h₂ h₃
    rw [coroot'_reflection] at h₂
    rw [P.root_coroot'_eq_pairing, P.pairing_same] at h₃
    rw [toLinearMap_reflection] at h₁ ⊢
    rw [toLinearMap_reflection, toLinearMap_reflection] at h₂
    have h₅ : 1 ≤ P.coroot' i y * P.root' i m := by omega
    have h₆ := le_mul_of_one_le_right hd h₅
    have h₇ := mul_le_mul_of_nonneg_left h₃ hc.le
    have h₈ := mul_nonneg hc.le (hν i hi)
    have h₉ : P.toLinearMap (P.root i) = P.root' i := rfl
    rw [h₉] at h₇
    nlinarith

end MainEquivalence
