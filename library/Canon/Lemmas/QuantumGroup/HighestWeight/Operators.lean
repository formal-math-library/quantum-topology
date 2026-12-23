/-
Commutation of raising operators with powers of lowering operators, and local nilpotency.
-/
import Canon.Lemmas.QuantumGroup.Triangular.Relations
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-!
# Operator identities for highest weight theory

In an algebra with families `e`, `f`, `g` satisfying the relations other than the Serre
relations (`IsPreRep`):

* `IsPreRep.e_mul_f_pow`: the commutator of `e i` with a power of `f i`;
* `IsPreRep.e_f_pow_apply`: on a vector `v` killed by `e i` on which the `g μ` act through a
  character `ψ`, `e i (f i ^ m v)` is an explicit multiple of `f i ^ (m - 1) v`;
* `IsPreRep.e_pow_prod_f_apply`: a word of length `n` in the `f`s applied to a vector killed by
  all `e i` is killed by `e i ^ (n + 1)`.

For operators `x`, `y` with vanishing iterated twisted commutator, `y` preserves the vectors
killed by a power of `x` (`twAd_pow_apply_eq_zero`): this is how the Serre relations give local
nilpotency.
-/

namespace QuantumGroup.Triangular

variable {k I L : Type*} [CommRing k] [AddCommGroup L]

section Algebra

variable {A : Type*} [Ring A] [Algebra k A] {D : Datum k I L} {e f : I → A} {g : L → A}

namespace IsPreRep

/-- A group-like element commutes with a power of `f i` up to a power of the character. -/
theorem g_mul_f_pow (h : IsPreRep D e f g) (μ : L) (i : I) (s : ℕ) :
    g μ * f i ^ s = D.χ i (-μ) ^ s • (f i ^ s * g μ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h.g_f, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ]

/-- The commutator of `e i` with a power of `f i`. -/
theorem e_mul_f_pow (h : IsPreRep D e f g) (i : I) (m : ℕ) :
    e i * f i ^ m = f i ^ m * e i +
      D.c i • ∑ s ∈ Finset.range m, f i ^ (m - 1 - s) * (g (D.α i) - g (-D.α i)) * f i ^ s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : ∑ s ∈ Finset.range (m + 1),
          f i ^ (m + 1 - 1 - s) * (g (D.α i) - g (-D.α i)) * f i ^ s
        = (∑ s ∈ Finset.range m, f i ^ (m - 1 - s) * (g (D.α i) - g (-D.α i)) * f i ^ s) * f i
          + f i ^ m * (g (D.α i) - g (-D.α i)) := by
      rw [Finset.sum_range_succ', Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hs' := Finset.mem_range.mp hs
        have e2 : m + 1 - 1 - (s + 1) = m - 1 - s := by omega
        rw [e2, pow_succ, mul_assoc, mul_assoc, mul_assoc]
      · simp
    have e0 : e i * f i ^ (m + 1) = f i ^ (m + 1) * e i
        + D.c i • ((∑ s ∈ Finset.range m,
            f i ^ (m - 1 - s) * (g (D.α i) - g (-D.α i)) * f i ^ s) * f i)
        + D.c i • (f i ^ m * (g (D.α i) - g (-D.α i))) := by
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc (f i ^ m), h.e_f i, mul_add, ← mul_assoc,
        smul_mul_assoc, mul_smul_comm]
      abel
    rw [e0, e1, smul_add, add_assoc]

/-- `e i` commutes with the powers of `f j` for `j ≠ i`. -/
theorem e_mul_f_pow_of_ne (h : IsPreRep D e f g) {i j : I} (hij : i ≠ j) (m : ℕ) :
    e i * f j ^ m = f j ^ m * e i := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, h.e_f_ne i j hij, ← mul_assoc]

end IsPreRep

end Algebra

section Module

variable {V : Type*} [AddCommGroup V] [Module k V] {D : Datum k I L}
  {e f : I → Module.End k V} {g : L → Module.End k V}

namespace IsPreRep

/-- A word in the `f`s applied to a vector on which the `g μ` act through `ψ` is again such a
vector, for the character `ψ` twisted by the character of the word. -/
theorem g_prod_f_apply (h : IsPreRep D e f g) {v : V} {ψ : L → k} (hv : ∀ μ, g μ v = ψ μ • v)
    (w : List I) (μ : L) :
    g μ ((w.map f).prod v) = (D.wt w (-μ) * ψ μ) • (w.map f).prod v := by
  have h1 := LinearMap.congr_fun (h.g_mul_prod_f μ w) v
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at h1
  rw [h1, hv, map_smul, smul_smul]

/-- On a vector `v` killed by `e i` on which the `g μ` act through `ψ`, the operator `e i`
maps `f i ^ m v` to an explicit multiple of `f i ^ (m - 1) v`. -/
theorem e_f_pow_apply (h : IsPreRep D e f g) {v : V} {ψ : L → k} (hv : ∀ μ, g μ v = ψ μ • v)
    {i : I} (hev : e i v = 0) (m : ℕ) :
    e i ((f i ^ m) v) = (D.c i * ∑ s ∈ Finset.range m,
      (ψ (D.α i) * D.χ i (-D.α i) ^ s - ψ (-D.α i) * D.χ i (D.α i) ^ s)) • (f i ^ (m - 1)) v := by
  have h1 := LinearMap.congr_fun (h.e_mul_f_pow i m) v
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.sub_apply] at h1
  rw [h1, hev, map_zero, zero_add, mul_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.mp hs
  have hg : ∀ μ, g μ ((f i ^ s) v) = (D.χ i (-μ) ^ s * ψ μ) • (f i ^ s) v := by
    intro μ
    have h2 := LinearMap.congr_fun (h.g_mul_f_pow μ i s) v
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h2
    rw [h2, hv, map_smul, smul_smul]
  rw [hg, hg, neg_neg, ← sub_smul, map_smul, ← Module.End.mul_apply, ← pow_add]
  have e1 : m - 1 - s + s = m - 1 := by omega
  rw [e1]
  congr 1
  ring

/-- `e i` kills `f j ^ m v` when it kills `v` and `j ≠ i`. -/
theorem e_f_pow_apply_of_ne (h : IsPreRep D e f g) {v : V} {i j : I} (hij : i ≠ j)
    (hev : e i v = 0) (m : ℕ) : e i ((f j ^ m) v) = 0 := by
  have h1 := LinearMap.congr_fun (h.e_mul_f_pow_of_ne hij m) v
  simp only [Module.End.mul_apply] at h1
  rw [h1, hev, map_zero]

/-- The raising operators lower the length of words: a word of length `n + 1` in the `f`s
applied to a vector `v` killed by all `e i`, on which the `g μ` act through `ψ`, is mapped by
`e i` into the span of the words of length `n` applied to `v`. -/
theorem e_prod_f_apply_mem (h : IsPreRep D e f g) {v : V} {ψ : L → k}
    (hv : ∀ μ, g μ v = ψ μ • v) (hev : ∀ i, e i v = 0) (i : I) (w : List I) :
    e i ((w.map f).prod v) ∈ Submodule.span k
      {x | ∃ w' : List I, w'.length + 1 = w.length ∧ x = (w'.map f).prod v} := by
  classical
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Module.End.one_apply, hev]
    exact Submodule.zero_mem _
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    have hmem : (w.map f).prod v ∈ Submodule.span k
        {x | ∃ w' : List I, w'.length + 1 = (j :: w).length ∧ x = (w'.map f).prod v} :=
      Submodule.subset_span ⟨w, rfl, rfl⟩
    have hstep : f j (e i ((w.map f).prod v)) ∈ Submodule.span k
        {x | ∃ w' : List I, w'.length + 1 = (j :: w).length ∧ x = (w'.map f).prod v} := by
      have hle : Submodule.span k
          {x | ∃ w' : List I, w'.length + 1 = w.length ∧ x = (w'.map f).prod v} ≤
          (Submodule.span k {x | ∃ w' : List I, w'.length + 1 = (j :: w).length ∧
            x = (w'.map f).prod v}).comap (f j) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w', hw', rfl⟩
        refine Submodule.subset_span ⟨j :: w', ?_, ?_⟩
        · simp [hw']
        · simp
      exact hle ih
    by_cases hij : i = j
    · subst hij
      have h1 := LinearMap.congr_fun (h.e_f i) ((w.map f).prod v)
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.sub_apply] at h1
      rw [h1, h.g_prod_f_apply hv, h.g_prod_f_apply hv]
      refine Submodule.add_mem _ hstep (Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_))
      · exact Submodule.smul_mem _ _ hmem
      · exact Submodule.smul_mem _ _ hmem
    · have h1 := LinearMap.congr_fun (h.e_f_ne i j hij) ((w.map f).prod v)
      simp only [Module.End.mul_apply] at h1
      rw [h1]
      exact hstep

/-- A word of length `n` in the `f`s applied to a vector killed by all `e i`, on which the
`g μ` act through a character, is killed by the power `n + 1` of every `e i`. -/
theorem e_pow_prod_f_apply (h : IsPreRep D e f g) {v : V} {ψ : L → k}
    (hv : ∀ μ, g μ v = ψ μ • v) (hev : ∀ i, e i v = 0) (i : I) (w : List I) :
    (e i ^ (w.length + 1)) ((w.map f).prod v) = 0 := by
  have key : ∀ (n : ℕ) (x : V), x ∈ Submodule.span k
      {x | ∃ w' : List I, w'.length = n ∧ x = (w'.map f).prod v} → (e i ^ (n + 1)) x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hle : Submodule.span k {x | ∃ w' : List I, w'.length = 0 ∧ x = (w'.map f).prod v}
          ≤ LinearMap.ker (e i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w', hw', rfl⟩
        rw [List.length_eq_zero_iff.mp hw']
        simpa using hev i
      simpa using hle hx
    | succ n ih =>
      intro x hx
      have hle : Submodule.span k {x | ∃ w' : List I, w'.length = n + 1 ∧ x = (w'.map f).prod v}
          ≤ (Submodule.span k
            {x | ∃ w' : List I, w'.length = n ∧ x = (w'.map f).prod v}).comap (e i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w', hw', rfl⟩
        have h2 := h.e_prod_f_apply_mem hv hev i w'
        rw [hw'] at h2
        simpa using h2
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (hle hx)
  exact key w.length _ (Submodule.subset_span ⟨w, rfl, rfl⟩)

end IsPreRep

/-- If the iterated twisted commutator of `x` on `y` vanishes, then `y` maps a vector killed by
`x ^ N` to a vector killed by `x ^ (N + n)`, where `n` is the number of twists. -/
theorem twAd_pow_apply_eq_zero {x y : Module.End k V} (ts : List k) (h : twAd x ts y = 0)
    {N : ℕ} {v : V} (hv : (x ^ N) v = 0) : (x ^ (N + ts.length)) (y v) = 0 := by
  have key : ∀ (ts : List k) (m : ℕ),
      (∀ (N : ℕ) (v : V), (x ^ N) v = 0 → (x ^ (N + m)) (twAd x ts y v) = 0) →
      ∀ (N : ℕ) (v : V), (x ^ N) v = 0 → (x ^ (N + (m + ts.length))) (y v) = 0 := by
    intro ts
    induction ts with
    | nil =>
      intro m hm N v hv
      simpa using hm N v hv
    | cons t ts ih =>
      intro m hm N v hv
      have hW : ∀ (N : ℕ) (v : V), (x ^ N) v = 0 →
          (x ^ (N + (m + 1))) (twAd x ts y v) = 0 := by
        intro N
        induction N with
        | zero =>
          intro v hv
          have : v = 0 := by simpa using hv
          rw [this, map_zero, map_zero]
        | succ N ihN =>
          intro v hv
          have hxv : (x ^ N) (x v) = 0 := by
            rw [← Module.End.mul_apply, ← pow_succ]
            exact hv
          have h1 := hm (N + 1) v hv
          rw [twAd_cons, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
            Module.End.mul_apply, map_sub, map_smul] at h1
          have h2 := ihN (x v) hxv
          have e1 : N + 1 + m = N + (m + 1) := by ring
          rw [e1, h2, smul_zero, sub_zero] at h1
          have e2 : N + 1 + (m + 1) = N + (m + 1) + 1 := by ring
          rw [e2, pow_succ, Module.End.mul_apply]
          exact h1
      have h3 := ih (m + 1) hW N v hv
      have e3 : m + (t :: ts).length = m + 1 + ts.length := by
        rw [List.length_cons]
        ring
      rw [e3]
      exact h3
  have h0 : ∀ (N : ℕ) (v : V), (x ^ N) v = 0 → (x ^ (N + 0)) (twAd x ts y v) = 0 := by
    intro N v _
    rw [h, LinearMap.zero_apply, map_zero]
  have := key ts 0 h0 N v hv
  rwa [zero_add] at this

end Module

end QuantumGroup.Triangular
