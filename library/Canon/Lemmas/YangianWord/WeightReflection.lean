/-
Weight vectors of the zero modes and their reflection.
-/
import Canon.Lemmas.YangianWord.Radical
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Reflection of weights

For operators with the commutation relations of `sl(2)`, scaled by `d`, and `F` locally nilpotent,
`E ^ k` is injective on the vectors of weight `-k`.  On the simple module the vectors of given
colours are weight vectors of the zero modes, and this moves a nonzero colour part to a lower one.

## Main declarations

* `YangianWord.eq_zero_of_pow_apply_eq_zero`: the injectivity.
* `YangianWord.weightSpace B δ μ`: the classes of vectors of colours `μ`.
* `YangianWord.qcartan_zero_apply`: the weight of a colour part.
-/

noncomputable section

namespace YangianWord

section SlTwo

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {E F H : Module.End K V} {d : K}

/-- The operator `H` on a power of `E` applied to a weight vector. -/
theorem cartan_pow_raise_apply (hHE : H * E = E * H + (2 * d) • E) {v : V} {l : K}
    (hv : H v = (l * d) • v) (j : ℕ) : H ((E ^ j) v) = ((l + 2 * j) * d) • (E ^ j) v := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    have h := LinearMap.congr_fun hHE ((E ^ j) v)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, ih, map_smul] at h
    rw [pow_succ', Module.End.mul_apply, h]
    push_cast
    module

/-- A power of `E` past `F` on a weight vector. -/
theorem pow_raise_lower_apply (hEF : E * F = F * E + H) (hHE : H * E = E * H + (2 * d) • E)
    {v : V} {l : K} (hv : H v = (l * d) • v) (j : ℕ) :
    (E ^ (j + 1)) (F v) = F ((E ^ (j + 1)) v) + ((j + 1) * (l + j) * d) • (E ^ j) v := by
  induction j with
  | zero =>
    have h := LinearMap.congr_fun hEF v
    simp only [Module.End.mul_apply, LinearMap.add_apply, hv] at h
    simpa using h
  | succ j ih =>
    have h := LinearMap.congr_fun hEF ((E ^ (j + 1)) v)
    simp only [Module.End.mul_apply, LinearMap.add_apply, cartan_pow_raise_apply hHE hv] at h
    rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, h, ← Module.End.mul_apply E,
      ← pow_succ', ← Module.End.mul_apply E, ← pow_succ']
    push_cast
    module

/-- **Reflection.** If `F` is locally nilpotent, `E ^ k` is injective on vectors of weight `-k`. -/
theorem eq_zero_of_pow_apply_eq_zero [CharZero K] (hd : d ≠ 0) (hEF : E * F = F * E + H)
    (hHE : H * E = E * H + (2 * d) • E) (hHF : H * F = F * H - (2 * d) • F) :
    ∀ (p : ℕ) {v : V} {k j : ℕ}, (F ^ p) v = 0 → H v = (-(k : K) * d) • v → j ≤ k →
      (E ^ j) v = 0 → v = 0 := by
  intro p
  induction p with
  | zero => intro v k j h _ _ _; simpa using h
  | succ p ih =>
    intro v k j hp hv hjk hj
    have hj' : (E ^ (j + 1)) v = 0 := by rw [pow_succ', Module.End.mul_apply, hj, map_zero]
    have hFv : F v = 0 := by
      refine ih (v := F v) (k := k + 2) (j := j + 1) (by rwa [← Module.End.mul_apply, ← pow_succ])
        ?_ (by omega) ?_
      · have h := LinearMap.congr_fun hHF v
        simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, hv,
          map_smul] at h
        rw [h]
        push_cast
        module
      · rw [pow_raise_lower_apply hEF hHE hv, hj', hj]; simp
    clear hj'
    induction j with
    | zero => simpa using hj
    | succ j ihj =>
      refine ihj (by omega) ?_
      have h := pow_raise_lower_apply hEF hHE hv j
      rw [hFv, map_zero, hj, map_zero, zero_add, eq_comm] at h
      refine (smul_eq_zero.1 h).resolve_left (mul_ne_zero (mul_ne_zero ?_ ?_) hd)
      · exact_mod_cast j.succ_ne_zero
      · rw [neg_add_eq_sub, sub_ne_zero, Ne, Nat.cast_inj]
        omega

end SlTwo

variable {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι] (B : ι → ι → K) (δ : ι → ℕ → K)

/-- A zero Cartan mode past a lowering operator. -/
theorem IsTriangular.cartan_zero_mul_lower {A : Type*} [Ring A] [Algebra K A]
    {e f h : ι → ℕ → A} (hT : IsTriangular B e f h) (i j : ι) (s : ℕ) :
    h i 0 * f j s = f j s * h i 0 - (2 * B i j) • f j s := by
  have h1 := hT.lower_shift i j 0 s
  simp only [cartanTerm_succ, cartanTerm_zero, one_mul, mul_one] at h1
  linear_combination (norm := module) h1

/-- A zero Cartan mode past a raising operator. -/
theorem IsTriangular.cartan_zero_mul_raise {A : Type*} [Ring A] [Algebra K A]
    {e f h : ι → ℕ → A} (hT : IsTriangular B e f h) (i j : ι) (s : ℕ) :
    h i 0 * e j s = e j s * h i 0 + (2 * B i j) • e j s := by
  have h1 := hT.raise_shift i j 0 s
  simp only [cartanTerm_succ, cartanTerm_zero, one_mul, mul_one] at h1
  linear_combination (norm := module) h1

/-- The classes of the vectors of given colours. -/
def weightSpace (μ : Multiset ι) : Submodule K (Irreducible B δ) :=
  (graded K μ).map (mk B δ)

/-- A zero Cartan mode is a scalar on the classes of given colours. -/
theorem qcartan_zero_apply (i : ι) {μ : Multiset ι} {v : Irreducible B δ}
    (hv : v ∈ weightSpace B δ μ) :
    qcartan B δ i 0 v = (δ i 0 - (μ.map fun j => 2 * B i j).sum) • v := by
  obtain ⟨y, hy, rfl⟩ := hv
  refine graded_induction (P := fun z => qcartan B δ i 0 (mk B δ z)
    = (δ i 0 - (μ.map fun j => 2 * B i j).sum) • mk B δ z) hy (by simp)
    (fun a b ha hb => by rw [map_add, map_add, ha, hb, smul_add]) fun w hw c => ?_
  subst hw
  rw [← Finsupp.smul_single_one, map_smul, map_smul, smul_comm _ c]
  congr 1
  clear hy
  induction w with
  | nil => simpa [highest] using qcartan_highest B δ i 0
  | cons a w ih =>
    have h := LinearMap.congr_fun
      ((isTriangular_irreducible B δ).cartan_zero_mul_lower B i a.1 a.2)
      (mk B δ (Finsupp.single w 1))
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, ih, map_smul,
      qlower_mk, lower_single] at h
    rw [h, List.map_cons, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons]
    module

/-- A raising mode removes its colour from the classes of given colours, or kills them. -/
theorem pow_qraise_mem_weightSpace (i : ι) (r k : ℕ) {μ : Multiset ι} {v : Irreducible B δ}
    (hv : v ∈ weightSpace B δ μ) :
    (qraise B δ i r ^ k) v = 0 ∨ ∃ μ', μ = Multiset.replicate k i + μ' ∧
      (qraise B δ i r ^ k) v ∈ weightSpace B δ μ' := by
  induction k with
  | zero => exact Or.inr ⟨μ, by simp, by simpa using hv⟩
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases ih with h | ⟨μ', rfl, y, hy, he⟩
    · exact Or.inl (by rw [h, map_zero])
    · rw [← he, qraise_mk]
      by_cases hi : i ∈ μ'
      · refine Or.inr ⟨μ'.erase i, ?_, _, (raise_mem_graded B δ i r hy).1, rfl⟩
        rw [Multiset.replicate_succ, Multiset.cons_add, ← Multiset.add_cons, Multiset.cons_erase hi]
      · exact Or.inl (by rw [(raise_mem_graded B δ i r hy).2 hi, map_zero])

end YangianWord
