/-
Strings along a simple root in the weight representations of the h-adic quantum group, and the
R-matrix series in rank one.
-/
import Mathlib.RingTheory.Noetherian.Basic
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries

/-!
# Strings along a simple root and the R-matrix in rank one

In a weight representation `M` of the h-adic quantum group the operators `E i` and `F i` are
nilpotent on each weight vector, and every weight vector is a combination of vectors `F i ^ k v`
with `v` a weight vector killed by `E i`.  For a weight `l`, the series of the R-matrix
`∑ n, q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! q ^ (l + n α, m - n α)` times
`F ^ n w ⊗ E ^ n u`, on vectors `u`, `w` of weights `l`, `m`, terminates and commutes with the
coproduct of `E i` and of `F i`.

## Main results

* `QuantumGroup.HadicWeightRep.exists_pow_E_eq_zero`, `exists_pow_F_eq_zero`: nilpotence.
* `QuantumGroup.HadicWeightRep.mem_stringSpan`: every weight vector is in the span of the
  `F i ^ k v`, for weight vectors `v` killed by `E i`.
* `QuantumGroup.HadicWeightRep.flipSeries_comp_tensorE`, `flipSeries_comp_tensorF`: the series
  is equivariant.
-/

open PowerSeries TensorProduct

noncomputable section

namespace QuantumGroup

/-- The exponent is determined by the series `q ^ c`. -/
theorem hadicPow_injective : Function.Injective hadicPow := fun a b h => by
  have h1 := congrArg (fun u : ℂ⟦X⟧ˣ => coeff 1 (u : ℂ⟦X⟧)) h
  change coeff 1 (rescale a (exp ℂ)) = coeff 1 (rescale b (exp ℂ)) at h1
  simpa [coeff_rescale, coeff_exp] using h1

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

variable (M N : HadicWeightRep Λ B α) (i : ι)

variable (B α) in
/-- The scalar `q_i - q_i⁻¹`. -/
def qDiff : ℂ⟦X⟧ :=
  (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) - (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)

omit [DecidableEq ι] in
include Λ in
omit [Fact (∀ i, α i ∈ Λ)] in
theorem qDiff_ne_zero : qDiff B α i ≠ 0 := by
  intro h
  have h1 := hadicPow_injective (Units.ext (sub_eq_zero.mp h))
  exact IsCartanForm.root_self_ne_zero (B := B) i (by linear_combination h1)

/-- A representation of finite rank has finitely many weights. -/
theorem finite_weights : {l | weightSpace M.H l ≠ ⊥}.Finite := by
  have : IsNoetherian ℂ⟦X⟧ M.M := isNoetherian_of_isNoetherianRing_of_finite ℂ⟦X⟧ M.M
  exact WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace M.H)

omit [DecidableEq ι] in
include Λ B in
omit [Fact (∀ i, α i ∈ Λ)] in
theorem nsmul_root_injective : Function.Injective fun n : ℕ => n • α i := by
  intro a b h
  have h0 : α i ≠ 0 := (IsCartanForm.linearIndependent (B := B)).ne_zero i
  have h1 : ((a : ℂ) - b) • α i = 0 := by
    rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, sub_eq_zero]
    exact h
  exact Nat.cast_injective (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right h0))

/-- The powers of `E i` raise the weight by multiples of the simple root `α i`. -/
theorem pow_E_mem_weightSpace {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (k : ℕ) : (M.E i ^ k) v ∈ weightSpace M.H (l + k • α i) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← add_assoc]
    exact E_mem_weightSpace M i ih

/-- Some power of `E i` kills the whole representation. -/
theorem exists_pow_E_eq_zero : ∃ n, M.E i ^ n = 0 := by
  classical
  have h : ∀ l ∈ (finite_weights M).toFinset, ∃ n, ∀ v ∈ weightSpace M.H l,
      (M.E i ^ n) v = 0 := by
    intro l _
    by_contra hc
    push Not at hc
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => l + n • α i)
      (fun a b h => nsmul_root_injective (Λ := Λ) (B := B) i (add_left_cancel h))
      (fun n => ?_) (finite_weights M)
    obtain ⟨v, hv, h0⟩ := hc n
    exact fun hbot => h0 (by simpa [hbot] using pow_E_mem_weightSpace M i hv n)
  choose n hn using h
  refine ⟨(finite_weights M).toFinset.attach.sup fun l => n l.1 l.2,
    ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_⟩
  by_cases hl : weightSpace M.H l = ⊥
  · rw [hl, Submodule.mem_bot] at hv
    simp [hv]
  · have hm : l ∈ (finite_weights M).toFinset := by simpa using hl
    have hle := Finset.le_sup (f := fun l => n l.1 l.2) (Finset.mem_attach _ ⟨l, hm⟩)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, add_comm, pow_add, Module.End.mul_apply, hn l hm v hv, map_zero, LinearMap.zero_apply]

/-- Some power of `F i` kills the whole representation. -/
theorem exists_pow_F_eq_zero : ∃ n, M.F i ^ n = 0 := by
  classical
  have h : ∀ l ∈ (finite_weights M).toFinset, ∃ n, ∀ v ∈ weightSpace M.H l,
      (M.F i ^ n) v = 0 := by
    intro l _
    by_contra hc
    push Not at hc
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => l - n • α i)
      (fun a b h => nsmul_root_injective (Λ := Λ) (B := B) i (sub_right_injective h))
      (fun n => ?_) (finite_weights M)
    obtain ⟨v, hv, h0⟩ := hc n
    exact fun hbot => h0 (by simpa [hbot] using pow_F_mem_weightSpace M i hv n)
  choose n hn using h
  refine ⟨(finite_weights M).toFinset.attach.sup fun l => n l.1 l.2,
    ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_⟩
  by_cases hl : weightSpace M.H l = ⊥
  · rw [hl, Submodule.mem_bot] at hv
    simp [hv]
  · have hm : l ∈ (finite_weights M).toFinset := by simpa using hl
    have hle := Finset.le_sup (f := fun l => n l.1 l.2) (Finset.mem_attach _ ⟨l, hm⟩)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, add_comm, pow_add, Module.End.mul_apply, hn l hm v hv, map_zero, LinearMap.zero_apply]

omit [DecidableEq ι] [IsCartanForm B α] in
variable (B α) in
/-- The sum `s_(n + 1)` in closed form: `q_i ^ n s_(n + 1)` is
`[n + 1]_{q_i} (q ^ (l, α_i) - q ^ (-(l, α_i) + n (α_i, α_i)))`. -/
theorem pow_mul_lowerScalar_succ (l : Module.Dual ℂ 𝔥) (n : ℕ) :
    (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ n * lowerScalar B α i l (n + 1) =
      qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1) *
        ((hadicPow (pairing B l (α i)) : ℂ⟦X⟧) -
          (hadicPow (-pairing B l (α i) + n * B (α i) (α i)) : ℂ⟦X⟧)) := by
  simpa [lowerScalar] using pow_mul_lowerScalar_succ_sub B α i l n n le_rfl

omit [DecidableEq ι] [IsCartanForm B α] in
variable (B α) in
/-- The sum `s_(n + 1)` vanishes exactly when `2 (l, α_i) = n (α_i, α_i)`. -/
theorem lowerScalar_succ_eq_zero_iff (l : Module.Dual ℂ 𝔥) (n : ℕ) :
    lowerScalar B α i l (n + 1) = 0 ↔ 2 * pairing B l (α i) = n * B (α i) (α i) := by
  have hu : qInt (hadicPow (B (α i) (α i) / 2)) ((n : ℤ) + 1) ≠ 0 := fun h => by
    simpa [h, Nat.cast_add_one_ne_zero] using
      (constantCoeff_qInt_hadicPow_succ (B (α i) (α i) / 2) n).symm
  have hp : (hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ n ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  rw [← mul_eq_zero_iff_left hp, pow_mul_lowerScalar_succ, mul_eq_zero, or_iff_right hu,
    sub_eq_zero]
  constructor
  · intro h
    linear_combination hadicPow_injective (Units.ext h)
  · intro h
    congr 2
    linear_combination h

/-- On a vector of weight `l` killed by `F_i E_i`:
`(q_i - q_i⁻¹) E_i F_i ^ (j + 1) v = s_(j + 1) F_i ^ j v`. -/
theorem smul_E_pow_F_succ_of_F_E {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (h : M.F i (M.E i v) = 0) (j : ℕ) :
    qDiff B α i • M.E i ((M.F i ^ (j + 1)) v) =
      lowerScalar B α i l (j + 1) • (M.F i ^ j) v := by
  induction j with
  | zero =>
    simp only [qDiff]
    rw [zero_add, pow_one, pow_zero, Module.End.one_apply, smul_E_F_apply M i hv, h,
      smul_zero, zero_add, lowerScalar, Finset.sum_range_one, zero_smul, sub_zero]
  | succ j ih =>
    simp only [qDiff] at ih ⊢
    rw [pow_succ' (M.F i) (j + 1), Module.End.mul_apply,
      smul_E_F_apply M i (pow_F_mem_weightSpace M i hv (j + 1)), ← map_smul, ih, map_smul,
      ← Module.End.mul_apply, ← pow_succ', ← add_smul, lowerScalar, lowerScalar,
      Finset.sum_range_succ _ (j + 1)]

/-- For a non-zero vector of weight `l` killed by `F_i E_i` the number `2 (l, α_i) / (α_i, α_i)`
is a natural number `h`, and `F_i ^ h` does not kill it. -/
theorem exists_natCast_of_F_E {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (h : M.F i (M.E i v) = 0) (h0 : v ≠ 0) :
    ∃ n : ℕ, 2 * pairing B l (α i) = n * B (α i) (α i) ∧ (M.F i ^ n) v ≠ 0 ∧
      (M.F i ^ (n + 1)) v = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_pow_F_eq_zero M i
  have hex : ∃ n, (M.F i ^ n) v = 0 := ⟨N, by simp [hN]⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun hz => h0 (by simpa [hz] using Nat.find_spec hex)
  have hne : (M.F i ^ n) v ≠ 0 := Nat.find_min hex (hn ▸ Nat.lt_succ_self n)
  have hz : (M.F i ^ (n + 1)) v = 0 := hn ▸ Nat.find_spec hex
  refine ⟨n, (lowerScalar_succ_eq_zero_iff B α i l n).mp ?_, hne, hz⟩
  have h2 := smul_E_pow_F_succ_of_F_E M i hv h n
  rw [hz, map_zero, smul_zero] at h2
  exact (smul_eq_zero.mp h2.symm).resolve_right hne

omit [DecidableEq ι] [IsCartanForm B α] in
variable (B α) in
/-- For `j < h = 2 (l, α_i) / (α_i, α_i)` the sum `s_(j + 1)` is `(q_i - q_i⁻¹)` times the unit
`[j + 1]_{q_i} [h - j]_{q_i}`. -/
theorem lowerScalar_succ_eq (l : Module.Dual ℂ 𝔥) {h j : ℕ}
    (hl : 2 * pairing B l (α i) = h * B (α i) (α i)) (hj : j < h) :
    lowerScalar B α i l (j + 1) = qDiff B α i *
      (qInt (hadicPow (B (α i) (α i) / 2)) ((j : ℤ) + 1) *
        qInt (hadicPow (B (α i) (α i) / 2)) ((h - j : ℕ) : ℤ)) := by
  set d := B (α i) (α i)
  set v := hadicPow (d / 2) with hvdef
  have hinv : v⁻¹ = hadicPow (-(d / 2)) := (hadicPow_neg _).symm
  have hz : ∀ z : ℤ, v ^ z = hadicPow (z * (d / 2)) := fun z => (hadicPow_int_mul z _).symm
  have key : qDiff B α i * qInt v ((h - j : ℕ) : ℤ) =
      ((v ^ ((h - j : ℕ) : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) -
        ((v ^ (-((h - j : ℕ) : ℤ)) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) := by
    rw [← sub_inv_mul_qInt, qDiff, hinv]
  have hp := pow_mul_lowerScalar_succ B α i l j
  refine mul_left_cancel₀ (pow_ne_zero j (Units.ne_zero v)) ?_
  rw [hp, mul_left_comm (qDiff B α i), key, hz, hz, ← Units.val_pow_eq_pow_val, ← hadicPow_nat_mul]
  rw [mul_left_comm, mul_sub (hadicPow _ : ℂ⟦X⟧), ← Units.val_mul, ← Units.val_mul,
    ← hadicPow_add, ← hadicPow_add]
  push_cast [Nat.cast_sub hj.le]
  congr 4
  · linear_combination hl / 2
  · linear_combination -hl / 2

/-- For a vector `v` of weight `l` killed by `E_i` and `j < h = 2 (l, α_i) / (α_i, α_i)`, the
vector `F_i ^ j v` is a multiple of `E_i F_i ^ (j + 1) v` by a unit. -/
theorem exists_smul_E_pow_F_succ {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (hE : M.E i v = 0) {h j : ℕ} (hl : 2 * pairing B l (α i) = h * B (α i) (α i)) (hj : j < h) :
    ∃ c : ℂ⟦X⟧, c • M.E i ((M.F i ^ (j + 1)) v) = (M.F i ^ j) v := by
  set v' := hadicPow (B (α i) (α i) / 2)
  obtain ⟨k, hk⟩ : ∃ k, h - j = k + 1 := ⟨h - j - 1, by omega⟩
  have hu : IsUnit (qInt v' ((j : ℤ) + 1) * qInt v' ((h - j : ℕ) : ℤ)) := by
    rw [hk, Nat.cast_succ]
    refine IsUnit.mul ?_ ?_ <;>
    · rw [isUnit_iff_constantCoeff, constantCoeff_qInt_hadicPow_succ]
      exact isUnit_iff_ne_zero.mpr (Nat.cast_add_one_ne_zero _)
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  refine ⟨c, ?_⟩
  have h1 := smul_E_pow_F_succ_of_F_E M i hv (by rw [hE, map_zero]) j
  rw [lowerScalar_succ_eq B α i l hl hj, mul_smul] at h1
  rw [smul_right_injective M.M (qDiff_ne_zero (Λ := Λ) i) h1, smul_smul, hc, one_smul]

/-- The span of the vectors `F i ^ k v` of weight `l`, with `v` a weight vector killed by `E i`. -/
def stringSpan (l : Module.Dual ℂ 𝔥) : Submodule ℂ⟦X⟧ M.M :=
  Submodule.span ℂ⟦X⟧ {u | ∃ (v : M.M) (k : ℕ),
    v ∈ weightSpace M.H (l + k • α i) ∧ M.E i v = 0 ∧ u = (M.F i ^ k) v}

theorem stringSpan_le (l : Module.Dual ℂ 𝔥) : stringSpan M i l ≤ weightSpace M.H l := by
  refine Submodule.span_le.mpr ?_
  rintro u ⟨v, k, hv, -, rfl⟩
  simpa using pow_F_mem_weightSpace M i hv k

/-- A vector killed by `F_i` in the image under `E_i` of a weight space is zero. -/
theorem eq_zero_of_F_eq_zero_of_eq_E {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) (h : M.F i (M.E i v) = 0) : M.E i v = 0 := by
  by_contra hne
  have hv0 : v ≠ 0 := fun hz => hne (by simp [hz])
  obtain ⟨n, hn, hFn, -⟩ := exists_natCast_of_F_E M i hv h hv0
  obtain ⟨N, hN⟩ := exists_pow_E_eq_zero M i
  -- the weight `l + α` of the lowest vector has `2 (l + α, α) = -m (α, α)`
  classical
  have hex : ∃ m, (M.E i ^ m) (M.E i v) = 0 := ⟨N, by simp [hN]⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun hz => hne (by simpa [hz] using Nat.find_spec hex)
  set y := M.E i v
  have hy : y ∈ weightSpace M.H (l + α i) := E_mem_weightSpace M i hv
  have hmne : (M.E i ^ m) y ≠ 0 := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
  have key : ∀ j, qDiff B α i • M.F i ((M.E i ^ (j + 1)) y) =
      -lowerScalar B α i (l + α i + j • α i) (j + 1) • (M.E i ^ j) y := by
    intro j
    induction j with
    | zero =>
      have h3 := smul_E_F_apply M i hy
      rw [h, map_zero, smul_zero, eq_comm, add_eq_zero_iff_eq_neg] at h3
      simpa [qDiff, lowerScalar] using h3
    | succ j ih =>
      have h3 := smul_E_F_apply M i (pow_E_mem_weightSpace M i hy (j + 1))
      simp only [qDiff] at ih ⊢
      rw [← map_smul, ih, map_smul, ← Module.End.mul_apply (M.E i) (M.E i ^ j), ← pow_succ']
        at h3
      rw [pow_succ' (M.E i) (j + 1), Module.End.mul_apply, eq_sub_of_add_eq h3.symm]
      rw [lowerScalar, lowerScalar, Finset.sum_range_succ' _ (j + 1), zero_smul, sub_zero,
        neg_add, ← sub_eq_add_neg, sub_smul]
      have hsum : ∀ t ∈ Finset.range (j + 1),
          cartanScalar B α i (l + α i + (j + 1) • α i - (t + 1) • α i) =
            cartanScalar B α i (l + α i + j • α i - t • α i) := fun t _ => by
        congr 1
        simp only [succ_nsmul]
        abel
      rw [Finset.sum_congr rfl hsum]
  have hz : (M.E i ^ (m + 1)) y = 0 := hm ▸ Nat.find_spec hex
  have h2 := key m
  rw [hz, map_zero, smul_zero] at h2
  have hs : lowerScalar B α i (l + α i + m • α i) (m + 1) = 0 :=
    neg_eq_zero.mp ((smul_eq_zero.mp h2.symm).resolve_right hmne)
  have hs' := (lowerScalar_succ_eq_zero_iff B α i _ m).mp hs
  rw [pairing_add_left, pairing_add_left, pairing_nsmul_left, pairing_self] at hs'
  have hne' : ((n + m + 2 : ℕ) : ℂ) * B (α i) (α i) = 0 := by
    push_cast
    linear_combination hs' - hn
  rcases mul_eq_zero.mp hne' with h4 | h4
  · exact absurd (Nat.cast_eq_zero.mp h4) (by omega)
  · exact IsCartanForm.root_self_ne_zero (B := B) i h4

/-- Every weight vector is in the span of the strings `F_i ^ k v` from vectors killed by `E_i`. -/
theorem mem_stringSpan {l : Module.Dual ℂ 𝔥} {x : M.M} (hx : x ∈ weightSpace M.H l) :
    x ∈ stringSpan M i l := by
  obtain ⟨N, hN⟩ := exists_pow_E_eq_zero M i
  have hxN : (M.E i ^ N) x = 0 := by simp [hN]
  clear hN
  induction N generalizing l x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hxN
    simp [hxN]
  | succ N ih =>
    have hlow : stringSpan M i (l + α i) ≤ (stringSpan M i l).map (M.E i) ⊔
        (weightSpace M.H (l + α i) ⊓ LinearMap.ker (M.F i)) := by
      refine Submodule.span_le.mpr ?_
      rintro u ⟨v, k, hv, hE, rfl⟩
      by_cases hv0 : v = 0
      · simp [hv0]
      obtain ⟨h, hl, -, hkill⟩ := exists_natCast_of_F_E M i hv (by rw [hE, map_zero]) hv0
      rcases lt_or_ge k h with hk | hk
      · obtain ⟨c, hc⟩ := exists_smul_E_pow_F_succ M i hv hE hl hk
        refine Submodule.mem_sup_left ⟨c • (M.F i ^ (k + 1)) v, ?_, by rw [map_smul, hc]⟩
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, k + 1, ?_, hE, rfl⟩)
        rwa [succ_nsmul', ← add_assoc]
      · refine Submodule.mem_sup_right ⟨by simpa using pow_F_mem_weightSpace M i hv k, ?_⟩
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [SetLike.mem_coe, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ', add_right_comm,
          add_comm (h + 1), pow_add, Module.End.mul_apply, hkill, map_zero]
    have hEx := hlow (ih (E_mem_weightSpace M i hx)
      (by rwa [← Module.End.mul_apply, ← pow_succ]))
    obtain ⟨y', ⟨y, hy, rfl⟩, z, ⟨-, hz⟩, hsum⟩ := Submodule.mem_sup.mp hEx
    have hxy : x - y ∈ weightSpace M.H l := sub_mem hx (stringSpan_le M i l hy)
    have hzE : M.E i (x - y) = z := by rw [map_sub, ← hsum, add_sub_cancel_left]
    have hz0 : M.E i (x - y) = 0 :=
      eq_zero_of_F_eq_zero_of_eq_E M i hxy (hzE ▸ LinearMap.mem_ker.mp hz)
    have hmem : x - y ∈ stringSpan M i l :=
      Submodule.subset_span ⟨x - y, 0, by simpa using hxy, hz0, by simp⟩
    simpa using add_mem hmem hy

/-- The linear map with given values on the weight spaces. -/
def weightExtend {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    (f : ∀ l, weightSpace M.H l →ₗ[ℂ⟦X⟧] P) : M.M →ₗ[ℂ⟦X⟧] P :=
  letI := Classical.decEq (Module.Dual ℂ 𝔥)
  DirectSum.toModule ℂ⟦X⟧ (Module.Dual ℂ 𝔥) P f ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun l => weightSpace M.H l)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace M.H)
        M.iSup_weightSpace)).symm.toLinearMap

theorem weightExtend_apply {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    (f : ∀ l, weightSpace M.H l →ₗ[ℂ⟦X⟧] P) {l : Module.Dual ℂ 𝔥} {v : M.M}
    (hv : v ∈ weightSpace M.H l) : weightExtend M f v = f l ⟨v, hv⟩ := by
  classical
  rw [weightExtend, LinearMap.comp_apply, LinearEquiv.coe_coe]
  convert DirectSum.toModule_lof ℂ⟦X⟧ (φ := f) l ⟨v, hv⟩ using 2
  rw [LinearEquiv.symm_apply_eq]
  exact (DirectSum.coeLinearMap_of (fun l => weightSpace M.H l) l ⟨v, hv⟩).symm

/-- Two linear maps on a tensor product that agree on the tensors of weight vectors are equal. -/
theorem ext_tmul_weight {P : Type*} [AddCommGroup P] [Module ℂ⟦X⟧ P]
    {f g : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] P}
    (h : ∀ (l m : Module.Dual ℂ 𝔥) (u : M.M) (w : N.M), u ∈ weightSpace M.H l →
      w ∈ weightSpace N.H m → f (u ⊗ₜ[ℂ⟦X⟧] w) = g (u ⊗ₜ[ℂ⟦X⟧] w)) : f = g := by
  refine TensorProduct.ext ?_
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l u hu => ?_
  exact ext_of_iSup_weightSpace N.iSup_weightSpace fun m w hw => h l m u w hu hw

variable (B α) in
/-- The coefficient `q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]_{q_i}! q ^ (l + n α, m - n α)` of
`F_i ^ n w ⊗ E_i ^ n u` in the value on `u ⊗ w` of the flip composed with the R-matrix along
`α_i`. -/
def flipCoeff (l m : Module.Dual ℂ 𝔥) (n : ℕ) : ℂ⟦X⟧ :=
  seriesCoeff B α i n * qDiff B α i ^ n *
    (hadicPow (pairing B (l + n • α i) (m - n • α i)) : ℂ⟦X⟧)

/-- The flip composed with the first `K` terms of the series of the R-matrix along `α_i`. -/
def flipSeries (K : ℕ) : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M :=
  TensorProduct.lift (weightExtend M fun l => (weightExtend N fun m =>
    ∑ n ∈ Finset.range K, flipCoeff B α i l m n •
      (TensorProduct.mk ℂ⟦X⟧ N.M M.M).compl₁₂ ((N.F i ^ n) ∘ₗ (weightSpace N.H m).subtype)
        ((M.E i ^ n) ∘ₗ (weightSpace M.H l).subtype)).flip)

theorem flipSeries_apply (K : ℕ) {l m : Module.Dual ℂ 𝔥} {u : M.M} {w : N.M}
    (hu : u ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H m) :
    flipSeries M N i K (u ⊗ₜ[ℂ⟦X⟧] w) = ∑ n ∈ Finset.range K,
      flipCoeff B α i l m n • ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u) := by
  rw [flipSeries, TensorProduct.lift.tmul, weightExtend_apply M _ hu, LinearMap.flip_apply,
    weightExtend_apply N _ hw]
  simp

/-- The series keeps the weight. -/
theorem flipSeries_comp_H (K : ℕ) (x : 𝔥) :
    flipSeries M N i K ∘ₗ tensorH M N x = tensorH N M x ∘ₗ flipSeries M N i K := by
  refine ext_tmul_weight M N fun l m u w hu hw => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    mem_weightSpace.mp (tmul_mem_weightSpace M N hu hw) x, map_smul, flipSeries_apply M N i K hu hw,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, mem_weightSpace.mp (tmul_mem_weightSpace N M (pow_F_mem_weightSpace N i hw n)
    (pow_E_mem_weightSpace M i hu n)) x, smul_comm]
  congr 2
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
  ring

/-- The commutator of `E_i` and `F_i ^ (n + 1)` on a vector of weight `l`:
`(q_i - q_i⁻¹) (E_i F_i ^ (n + 1) - F_i ^ (n + 1) E_i) v = s_(n + 1) F_i ^ n v`. -/
theorem smul_commutator_E_pow_F {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (n : ℕ) : qDiff B α i • (M.E i ((M.F i ^ (n + 1)) v) - (M.F i ^ (n + 1)) (M.E i v)) =
      lowerScalar B α i l (n + 1) • (M.F i ^ n) v := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Module.End.one_apply, smul_sub, qDiff,
      smul_E_F_apply M i hv, add_sub_cancel_left, lowerScalar, Finset.sum_range_one, zero_smul,
      sub_zero]
  | succ n ih =>
    rw [smul_sub, sub_eq_iff_eq_add] at ih ⊢
    simp only [qDiff] at ih ⊢
    rw [pow_succ' (M.F i) (n + 1), Module.End.mul_apply, Module.End.mul_apply,
      smul_E_F_apply M i (pow_F_mem_weightSpace M i hv (n + 1)), ← map_smul, ih, map_add, map_smul,
      map_smul, ← Module.End.mul_apply (M.F i) (M.F i ^ n), ← pow_succ', add_right_comm,
      ← add_smul, lowerScalar, lowerScalar, Finset.sum_range_succ _ (n + 1)]

/-- The commutator of `E_i ^ (n + 1)` and `F_i` on a vector of weight `l`:
`(q_i - q_i⁻¹) (E_i ^ (n + 1) F_i - F_i E_i ^ (n + 1)) v = s_(n + 1) E_i ^ n v`, with the sum
`s_(n + 1)` taken at the weight `l + n α_i`. -/
theorem smul_commutator_pow_E_F {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l)
    (n : ℕ) : qDiff B α i • ((M.E i ^ (n + 1)) (M.F i v) - M.F i ((M.E i ^ (n + 1)) v)) =
      lowerScalar B α i (l + n • α i) (n + 1) • (M.E i ^ n) v := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Module.End.one_apply, smul_sub, qDiff,
      smul_E_F_apply M i hv, add_sub_cancel_left, lowerScalar, Finset.sum_range_one, zero_smul,
      sub_zero, add_zero]
  | succ n ih =>
    rw [smul_sub, sub_eq_iff_eq_add] at ih ⊢
    simp only [qDiff] at ih ⊢
    rw [pow_succ' (M.E i) (n + 1), Module.End.mul_apply, Module.End.mul_apply, ← map_smul, ih,
      map_add, map_smul, map_smul, smul_E_F_apply M i (pow_E_mem_weightSpace M i hv (n + 1)),
      ← Module.End.mul_apply (M.E i) (M.E i ^ n), ← pow_succ', add_comm _ (cartanScalar _ _ _ _ • _),
      ← add_assoc, ← add_smul, lowerScalar, lowerScalar, Finset.sum_range_succ' _ (n + 1)]
    congr 3
    · refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
      simp only [succ_nsmul]
      abel
    · rw [zero_smul, sub_zero]

omit [DecidableEq ι] [IsCartanForm B α] in
variable (B α) in
/-- The recursion of the coefficients that makes the series commute with `E_i`. -/
theorem flipCoeff_succ_E (l m : Module.Dual ℂ 𝔥) (n : ℕ) :
    flipCoeff B α i (l + α i) m n * (hadicPow (pairing B m (α i)) : ℂ⟦X⟧) =
      flipCoeff B α i l m n + seriesCoeff B α i (n + 1) * qDiff B α i ^ n *
        ((hadicPow (pairing B (l + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) *
          (hadicPow (pairing B (l + (n + 1) • α i) (α i)) : ℂ⟦X⟧)) *
        lowerScalar B α i m (n + 1) := by
  have hcore := seriesCoeff_succ_mul_lowerScalar_sub B α i m n n le_rfl
  rw [Nat.sub_self, sub_self (n : ℂ), zero_mul, sub_zero,
    show lowerScalar B α i m 0 = 0 from Finset.sum_range_zero _, sub_zero] at hcore
  set p := pairing B (l + n • α i) (m - n • α i) with hp
  set b := pairing B m (α i) with hb
  set d := B (α i) (α i)
  have hd : pairing B (α i) (α i) = d := pairing_self B (α i)
  have hb' : pairing B (α i) m = b := pairing_comm B _ _
  have e1 : (hadicPow (pairing B (l + α i + n • α i) (m - n • α i)) : ℂ⟦X⟧) *
      (hadicPow b : ℂ⟦X⟧) = (hadicPow (p + b - n * d) : ℂ⟦X⟧) * (hadicPow b : ℂ⟦X⟧) := by
    congr 3
    simp only [hp, pairing_add_left, pairing_sub_right, pairing_nsmul_left, pairing_nsmul_right,
      hd, hb']
    ring
  have e2 : (hadicPow (pairing B (l + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) *
      (hadicPow (pairing B (l + (n + 1) • α i) (α i)) : ℂ⟦X⟧) =
      (hadicPow (p + b - n * d) : ℂ⟦X⟧) := by
    rw [← Units.val_mul, ← hadicPow_add]
    congr 2
    simp only [hp, pairing_add_left, pairing_sub_right, pairing_nsmul_left, pairing_nsmul_right,
      hd, hb']
    push_cast
    ring
  have e3 : (hadicPow (p + b - n * d) : ℂ⟦X⟧) * (hadicPow (-b + n * d) : ℂ⟦X⟧) =
      (hadicPow p : ℂ⟦X⟧) := by
    rw [← Units.val_mul, ← hadicPow_add]
    congr 2
    ring
  rw [flipCoeff, flipCoeff, mul_assoc, e1, e2, ← hp]
  linear_combination (-(qDiff B α i ^ n * (hadicPow (p + b - n * d) : ℂ⟦X⟧))) * hcore +
    (seriesCoeff B α i n * qDiff B α i ^ n) * e3

omit [DecidableEq ι] [IsCartanForm B α] in
variable (B α) in
/-- The recursion of the coefficients that makes the series commute with `F_i`. -/
theorem flipCoeff_succ_F (l m : Module.Dual ℂ 𝔥) (n : ℕ) :
    flipCoeff B α i l m n =
      (hadicPow (pairing B l (-α i)) : ℂ⟦X⟧) * flipCoeff B α i l (m - α i) n +
        seriesCoeff B α i (n + 1) * qDiff B α i ^ n *
        (hadicPow (pairing B (l - α i + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) *
        lowerScalar B α i (l + n • α i) (n + 1) := by
  have hcore := seriesCoeff_succ_mul_lowerScalar_sub B α i (l + n • α i) n n le_rfl
  rw [Nat.sub_self, sub_self (n : ℂ), zero_mul, sub_zero,
    show lowerScalar B α i (l + n • α i) 0 = 0 from Finset.sum_range_zero _, sub_zero,
    pairing_add_left, pairing_nsmul_left, pairing_self] at hcore
  set p := pairing B (l + n • α i) (m - n • α i) with hp
  set a := pairing B l (α i) with ha
  set d := B (α i) (α i)
  have hd : pairing B (α i) (α i) = d := pairing_self B (α i)
  have e1 : (hadicPow (pairing B l (-α i)) : ℂ⟦X⟧) *
      (hadicPow (pairing B (l + n • α i) (m - α i - n • α i)) : ℂ⟦X⟧) =
      (hadicPow (p - a - n * d) : ℂ⟦X⟧) * (hadicPow (-a) : ℂ⟦X⟧) := by
    rw [← Units.val_mul, ← hadicPow_add, ← Units.val_mul, ← hadicPow_add]
    congr 2
    simp only [hp, ha, pairing_add_left, pairing_sub_right, pairing_neg_right, pairing_nsmul_left,
      pairing_nsmul_right, hd]
    ring
  have e2 : (hadicPow (pairing B (l - α i + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) =
      (hadicPow (p - a - n * d) : ℂ⟦X⟧) := by
    congr 2
    simp only [hp, ha, pairing_add_left, pairing_sub_left, pairing_sub_right, pairing_nsmul_left,
      pairing_nsmul_right, hd]
    push_cast
    ring
  have e3 : (hadicPow (p - a - n * d) : ℂ⟦X⟧) * (hadicPow (a + n * d) : ℂ⟦X⟧) =
      (hadicPow p : ℂ⟦X⟧) := by
    rw [← Units.val_mul, ← hadicPow_add]
    congr 2
    ring
  have e4 : (hadicPow (-a) : ℂ⟦X⟧) = (hadicPow (-(a + n * d) + n * d) : ℂ⟦X⟧) := by
    congr 2
    ring
  rw [flipCoeff, flipCoeff, e2, ← hp]
  linear_combination (-(seriesCoeff B α i n * qDiff B α i ^ n)) * e1 -
    (qDiff B α i ^ n * (hadicPow (p - a - n * d) : ℂ⟦X⟧)) * hcore -
    (seriesCoeff B α i n * qDiff B α i ^ n) * e3 -
    (seriesCoeff B α i n * qDiff B α i ^ n * (hadicPow (p - a - n * d) : ℂ⟦X⟧)) * e4

/-- The series commutes with the coproduct `E_i ⊗ K_i + 1 ⊗ E_i` of `E_i`, once its last term
vanishes. -/
theorem flipSeries_comp_tensorE {K : ℕ} (hK : M.E i ^ K = 0) :
    flipSeries M N i K ∘ₗ tensorE M N i = tensorE N M i ∘ₗ flipSeries M N i K := by
  refine ext_tmul_weight M N fun l m u w hu hw => ?_
  let g : ℕ → N.M ⊗[ℂ⟦X⟧] M.M := fun n => (flipCoeff B α i l m n *
    (hadicPow (pairing B (l + n • α i) (α i)) : ℂ⟦X⟧)) •
      ((N.E i ((N.F i ^ n) w) - (N.F i ^ n) (N.E i w)) ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u)
  have hg : ∑ n ∈ Finset.range K, g n = ∑ n ∈ Finset.range K, g (n + 1) := by
    have h1 := Finset.sum_range_succ g K
    rw [Finset.sum_range_succ'] at h1
    simpa [g, hK] using h1.symm
  simp only [LinearMap.comp_apply, tensorE, LinearMap.add_apply, TensorProduct.map_tmul,
    Module.End.one_apply, N.K_apply _ m w hw, tmul_smul, map_add, map_smul,
    flipSeries_apply M N i K hu hw, flipSeries_apply M N i K (E_mem_weightSpace M i hu) hw,
    flipSeries_apply M N i K hu (E_mem_weightSpace N i hw), map_sum, Finset.smul_sum,
    M.K_apply _ _ _ (pow_E_mem_weightSpace M i hu _), smul_smul, ← Module.End.mul_apply,
    ← pow_succ, ← pow_succ']
  simp only [one_mul, smul_add, smul_smul]
  have hterm : ∀ n ∈ Finset.range K,
      ((hadicPow (pairing B m (α i)) : ℂ⟦X⟧) * flipCoeff B α i (l + α i) m n) •
          ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ (n + 1)) u) +
        flipCoeff B α i l (m + α i) n • ((N.F i ^ n * N.E i) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u) -
        ((flipCoeff B α i l m n * (hadicPow (pairing B (l + n • α i) (α i)) : ℂ⟦X⟧)) •
            ((N.E i * N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u) +
          flipCoeff B α i l m n • ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ (n + 1)) u)) =
      g (n + 1) - g n := by
    intro n _
    have hg1 : g (n + 1) = (seriesCoeff B α i (n + 1) * qDiff B α i ^ n *
        ((hadicPow (pairing B (l + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) *
          (hadicPow (pairing B (l + (n + 1) • α i) (α i)) : ℂ⟦X⟧)) *
        lowerScalar B α i m (n + 1)) •
          ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ (n + 1)) u) := by
      simp only [g, flipCoeff]
      rw [mul_smul _ (lowerScalar _ _ _ _ _),
        TensorProduct.smul_tmul' (lowerScalar B α i m (n + 1)),
        ← smul_commutator_E_pow_F N i hw n]
      simp only [TensorProduct.smul_tmul', smul_smul]
      congr 2
      ring
    have he : flipCoeff B α i l (m + α i) n = flipCoeff B α i l m n *
        (hadicPow (pairing B (l + n • α i) (α i)) : ℂ⟦X⟧) := by
      rw [flipCoeff, flipCoeff, add_sub_right_comm, pairing_add_right, hadicPow_add, Units.val_mul]
      ring
    rw [hg1, mul_comm (hadicPow (pairing B m (α i)) : ℂ⟦X⟧), flipCoeff_succ_E, add_smul, he]
    simp only [g, TensorProduct.sub_tmul, smul_sub, ← Module.End.mul_apply]
    abel
  rw [← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← hg, sub_self]

/-- The series commutes with the coproduct `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` of `F_i`, once its last term
vanishes. -/
theorem flipSeries_comp_tensorF {K : ℕ} (hK : M.E i ^ K = 0) :
    flipSeries M N i K ∘ₗ tensorF M N i = tensorF N M i ∘ₗ flipSeries M N i K := by
  refine ext_tmul_weight M N fun l m u w hu hw => ?_
  let g : ℕ → N.M ⊗[ℂ⟦X⟧] M.M := fun n => flipCoeff B α i (l - α i) m n •
    ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] ((M.E i ^ n) (M.F i u) - M.F i ((M.E i ^ n) u)))
  have hg : ∑ n ∈ Finset.range K, g n = ∑ n ∈ Finset.range K, g (n + 1) := by
    have h1 := Finset.sum_range_succ g K
    rw [Finset.sum_range_succ'] at h1
    simpa [g, hK] using h1.symm
  simp only [LinearMap.comp_apply, tensorF, LinearMap.add_apply, TensorProduct.map_tmul,
    Module.End.one_apply, M.K_apply _ l u hu, map_add, map_smul,
    ← TensorProduct.smul_tmul',
    flipSeries_apply M N i K hu hw, flipSeries_apply M N i K (F_mem_weightSpace M i hu) hw,
    flipSeries_apply M N i K hu (F_mem_weightSpace N i hw), map_sum, Finset.smul_sum,
    N.K_apply _ _ _ (pow_F_mem_weightSpace N i hw _), smul_smul, ← Module.End.mul_apply,
    ← pow_succ, ← pow_succ']
  simp only [one_mul, smul_add, smul_smul]
  have hterm : ∀ n ∈ Finset.range K,
      flipCoeff B α i (l - α i) m n • ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n * M.F i) u) +
        ((hadicPow (pairing B l (-α i)) : ℂ⟦X⟧) * flipCoeff B α i l (m - α i) n) •
          ((N.F i ^ (n + 1)) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u) -
        (flipCoeff B α i l m n • ((N.F i ^ (n + 1)) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u) +
          (flipCoeff B α i l m n * (hadicPow (pairing B (m - n • α i) (-α i)) : ℂ⟦X⟧)) •
            ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.F i * M.E i ^ n) u)) =
      g n - g (n + 1) := by
    intro n _
    have hg1 : g (n + 1) = (seriesCoeff B α i (n + 1) * qDiff B α i ^ n *
        (hadicPow (pairing B (l - α i + (n + 1) • α i) (m - (n + 1) • α i)) : ℂ⟦X⟧) *
        lowerScalar B α i (l + n • α i) (n + 1)) •
          ((N.F i ^ (n + 1)) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u) := by
      simp only [g, flipCoeff]
      rw [mul_smul _ (lowerScalar _ _ _ _ _),
        ← TensorProduct.tmul_smul (lowerScalar B α i (l + n • α i) (n + 1)),
        ← smul_commutator_pow_E_F M i hu n]
      simp only [TensorProduct.tmul_smul, smul_smul]
      congr 1
      ring
    have he : flipCoeff B α i (l - α i) m n = flipCoeff B α i l m n *
        (hadicPow (pairing B (m - n • α i) (-α i)) : ℂ⟦X⟧) := by
      rw [flipCoeff, flipCoeff, mul_assoc (seriesCoeff B α i n * _), ← Units.val_mul,
        ← hadicPow_add, pairing_neg_right, pairing_comm B (m - n • α i), ← sub_eq_add_neg,
        ← pairing_sub_left, sub_add_eq_add_sub]
    rw [hg1]
    simp only [g, ← he, TensorProduct.tmul_sub, smul_sub, ← Module.End.mul_apply]
    nth_rewrite 1 [flipCoeff_succ_F B α i l m n]
    rw [add_smul]
    abel
  rw [← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← hg, sub_self]

end HadicWeightRep

end QuantumGroup
