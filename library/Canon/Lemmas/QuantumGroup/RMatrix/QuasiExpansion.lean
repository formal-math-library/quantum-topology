/-
The expansion of a product of q-exponentials of pure tensors, and of the factor of the universal
R-matrix of the h-adic quantum group that is such a product.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Lemmas.QuantumGroup.HadicPBW.Tests

/-!
# The expansion of the factor `R̃` of the universal R-matrix of `U_h(𝔤)`

Let `k` be a commutative ring and `h = X` the variable of `k⟦X⟧`.  In an algebra over `k⟦X⟧` the
product of two sums in the `h`-adic topology is the sum of the products of the terms, over the
pairs of indices; this file proves it, iterates it over the positions of a list and applies it
to a product of `q`-exponentials `∏_r exp_{p r} (c r • a r ⊗̂ b r)` in a completed tensor
product, whose scalars `c r` are multiples of `h`: such a product is the sum over the families
`m` of exponents of the terms
`∏_r (c r ^ m r / (m r)_{p r}!) • (∏_r a r ^ m r) ⊗̂ (∏_r b r ^ m r)`.

The factor `R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)` of the universal R-matrix of the
`h`-adic quantum group along a word `w` (`QuantumGroup.UhB.rMatrix.quasi`) is such a product.

## Main results

* `Hadic.HasSum.mul`: the product of two sums.
* `Hadic.HasSum.sum_fiber`: regrouping a sum along the finite fibres of a map.
* `Hadic.hasSum_list_prod_ofFn`: the product of finitely many sums.
* `Hadic.HasSum.mul_antidiagonal`: the Cauchy product of two sums indexed by `ℕ`.
* `Hadic.HasSum.mul_add_eq_add_mul_of_succ`: telescoping, from relations between consecutive
  terms of a sum `s` to an identity `s * (c + b) = (d + a) * s`.
* `Hadic.hasSum_list_prod_qExp_tmul`: the expansion of a product of `q`-exponentials of
  multiples of pure tensors.
* `QuantumGroup.UhB.rMatrix.hasSum_quasiTerm`: `R̃` is the sum of the terms
  `QuantumGroup.UhB.rMatrix.quasiTerm k C t w m`, for any word `w`.
* `QuantumGroup.UhB.rMatrix.isUnit_quasi`: `R̃` is invertible, for any word `w`.
* `QuantumGroup.UhB.rMatrix.hasSum_quasiTerm_pbwDeg`: for a reduced word, `R̃` is the sum of its
  parts of given height, each a finite sum of terms.
-/

open PowerSeries

namespace Hadic

section General

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {ι κ : Type*}

/-- Sums commute with multiplication on the left by a fixed element. -/
theorem HasSum.mul_left {x : ι → A} {s : A} (hx : HasSum k x s) (a : A) :
    HasSum k (fun i => a * x i) (a * s) :=
  hx.map k (LinearMap.mulLeft k⟦X⟧ a)

/-- Sums commute with multiplication on the right by a fixed element. -/
theorem HasSum.mul_right {x : ι → A} {s : A} (hx : HasSum k x s) (a : A) :
    HasSum k (fun i => x i * a) (s * a) :=
  hx.map k (LinearMap.mulRight k⟦X⟧ a)

/-- The product of two sums is the sum of the products of the terms, over the pairs of
indices. -/
theorem HasSum.mul {x : ι → A} {y : κ → A} {s u : A} (hx : HasSum k x s) (hy : HasSum k y u) :
    HasSum k (fun p : ι × κ => x p.1 * y p.2) (s * u) := by
  classical
  intro n
  obtain ⟨F₁, hF₁⟩ := hx n
  obtain ⟨F₂, hF₂⟩ := hy n
  obtain ⟨Z₁, hZ₁⟩ := (isZeroConvergent_iff k).1 (hx.isZeroConvergent k) n
  obtain ⟨Z₂, hZ₂⟩ := (isZeroConvergent_iff k).1 (hy.isZeroConvergent k) n
  refine ⟨(F₁ ∪ Z₁) ×ˢ (F₂ ∪ Z₂), fun G hG => ?_⟩
  obtain ⟨a, ha⟩ := hF₁ (F₁ ∪ Z₁) Finset.subset_union_left
  obtain ⟨b, hb⟩ := hF₂ (F₂ ∪ Z₂) Finset.subset_union_left
  obtain ⟨c, hc⟩ := exists_sum_eq_smul k (n := n) (x := fun p : ι × κ => x p.1 * y p.2)
    (G \ (F₁ ∪ Z₁) ×ˢ (F₂ ∪ Z₂)) fun p hp => by
      have hp' : p.1 ∉ F₁ ∪ Z₁ ∨ p.2 ∉ F₂ ∪ Z₂ := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        exact (Finset.mem_sdiff.1 hp).2 (Finset.mem_product.2 hcon)
      rcases hp' with h | h
      · obtain ⟨v, hv⟩ := hZ₁ p.1 fun h' => h (Finset.mem_union_right _ h')
        exact ⟨v * y p.2, by rw [hv, smul_mul_assoc]⟩
      · obtain ⟨v, hv⟩ := hZ₂ p.2 fun h' => h (Finset.mem_union_right _ h')
        exact ⟨x p.1 * v, by rw [hv, mul_smul_comm]⟩
  refine ⟨a * u + (∑ i ∈ F₁ ∪ Z₁, x i) * b - c, ?_⟩
  rw [← Finset.sum_sdiff hG, hc, Finset.sum_product, ← Finset.sum_mul_sum, smul_sub, smul_add,
    ← smul_mul_assoc, ← ha, ← mul_smul_comm, ← hb]
  noncomm_ring

/-- Regrouping: if a family has a sum and the index type is cut into the finite fibres `g c`
of a map `f`, then the sums of the family over the fibres have the same sum. -/
theorem HasSum.sum_fiber {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {x : ι → V} {s : V}
    (hx : HasSum k x s) (f : ι → κ) (g : κ → Finset ι) (hg : ∀ c i, i ∈ g c ↔ f i = c) :
    HasSum k (fun c => ∑ i ∈ g c, x i) s := by
  classical
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F.image f, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := hF (G.biUnion g) fun i hi =>
    Finset.mem_biUnion.2 ⟨f i, hG (Finset.mem_image_of_mem f hi), (hg _ _).2 rfl⟩
  refine ⟨y, ?_⟩
  rw [← hy, Finset.sum_biUnion]
  intro c _ c' _ hcc'
  exact Finset.disjoint_left.2 fun i hi hi' => hcc' (((hg c i).1 hi).symm.trans ((hg c' i).1 hi'))

/-- The product of the sums of finitely many families, taken in the order of the positions,
is the sum over all choices of one index per position of the products of the chosen terms. -/
theorem hasSum_list_prod_ofFn : ∀ {N : ℕ} {x : Fin N → ι → A} {s : Fin N → A},
    (∀ r, HasSum k (x r) (s r)) →
      HasSum k (fun m : Fin N → ι => (List.ofFn fun r => x r (m r)).prod) (List.ofFn s).prod
  | 0, x, s, _ => by
    have h := hasSum_sum k (fun m : Fin 0 → ι => (List.ofFn fun r => x r (m r)).prod)
    simpa using h
  | N + 1, x, s, h => by
    have h1 := (h 0).mul k (hasSum_list_prod_ofFn (x := fun r => x r.succ)
      (s := fun r => s r.succ) fun r => h r.succ)
    have h2 := h1.comp_equiv k (Fin.consEquiv fun _ : Fin (N + 1) => ι).symm
    rw [List.ofFn_succ, List.prod_cons]
    convert h2 using 1
    funext m
    simp only [Function.comp_apply, Fin.consEquiv_symm_apply, List.ofFn_succ, List.prod_cons]
    rfl

/-- The Cauchy product: the product of the sums of two families indexed by the natural numbers
is the sum of the family of the finite sums `∑_{i + j = n} x i * y j`. -/
theorem HasSum.mul_antidiagonal {x y : ℕ → A} {s u : A} (hx : HasSum k x s) (hy : HasSum k y u) :
    HasSum k (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n, x p.1 * y p.2) (s * u) :=
  (hx.mul k hy).sum_fiber k (fun p : ℕ × ℕ => p.1 + p.2) Finset.antidiagonal
    fun _ _ => Finset.mem_antidiagonal

/-- Dropping the first term of a family indexed by the natural numbers. -/
theorem HasSum.nat_succ {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {x : ℕ → V} {s : V}
    (hx : HasSum k x s) : HasSum k (fun n : ℕ => x (n + 1)) (s - x 0) := by
  classical
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F.image Nat.pred, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := hF (insert 0 (G.map (addRightEmbedding 1))) fun i hi => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i.pred, hG ?_, ?_⟩)
      · exact Finset.mem_image_of_mem _ hi
      · rw [addRightEmbedding_apply, Nat.pred_eq_sub_one, Nat.sub_add_cancel h0]
  refine ⟨y, ?_⟩
  rw [← hy, Finset.sum_insert, Finset.sum_map]
  · simp only [addRightEmbedding_apply]
    abel
  · simp

/-- Telescoping: if the terms of a family `x` with sum `s` satisfy `a * x 0 = x 0 * b` and
`a * x (n + 1) - x (n + 1) * b = x n * c - d * x n` for all `n`, then
`s * (c + b) = (d + a) * s`. -/
theorem HasSum.mul_add_eq_add_mul_of_succ [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A] {x : ℕ → A}
    {s a b c d : A} (hx : HasSum k x s) (h0 : a * x 0 = x 0 * b)
    (h : ∀ n, a * x (n + 1) - x (n + 1) * b = x n * c - d * x n) :
    s * (c + b) = (d + a) * s := by
  have h1 := ((hx.mul_left k a).sub k (hx.mul_right k b)).nat_succ k
  have h2 := (hx.mul_right k c).sub k (hx.mul_left k d)
  have h3 : (fun n : ℕ => ((fun i => a * x i) - fun i => x i * b) (n + 1)) =
      (fun i => x i * c) - fun i => d * x i := by
    funext n
    simp only [Pi.sub_apply]
    exact h n
  rw [h3] at h1
  have h4 := h1.unique k h2
  simp only [Pi.sub_apply] at h4
  rw [h0, sub_self, sub_zero] at h4
  calc s * (c + b) = s * c - d * s + (d * s + s * b) := by noncomm_ring
    _ = a * s - s * b + (d * s + s * b) := by rw [h4]
    _ = (d + a) * s := by noncomm_ring

end General

section QExp

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B]

/-- The product of the elements `a r ⊗̂ b r`, in the order of the positions, is the element
`(∏ a r) ⊗̂ (∏ b r)`. -/
theorem list_prod_ofFn_tmul : ∀ {N : ℕ} (a : Fin N → A) (b : Fin N → B),
    (List.ofFn fun r => tmul k (a r) (b r)).prod = tmul k (List.ofFn a).prod (List.ofFn b).prod
  | 0, a, b => by simp [tmul_one_one]
  | N + 1, a, b => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_ofFn_tmul, tmul_mul_tmul, List.ofFn_succ,
      List.prod_cons, List.ofFn_succ, List.prod_cons]

/-- The powers of a multiple of `a ⊗̂ b`. -/
theorem smul_tmul_pow (c : k⟦X⟧) (a : A) (b : B) (m : ℕ) :
    (c • tmul k a b) ^ m = c ^ m • tmul k (a ^ m) (b ^ m) := by
  induction m with
  | zero => simp [tmul_one_one]
  | succ m ih => rw [pow_succ, ih, smul_mul_smul_comm, tmul_mul_tmul, ← pow_succ, ← pow_succ,
      ← pow_succ]

/-- The product of a family of multiples `c r • x r`, in the order of the positions, is the
product of the scalars times the product of the elements. -/
theorem prod_ofFn_smul {D : Type*} [Ring D] [Algebra k⟦X⟧ D] {N : ℕ} (c : Fin N → k⟦X⟧)
    (x : Fin N → D) :
    (List.ofFn fun r => c r • x r).prod = (∏ r, c r) • (List.ofFn x).prod := by
  have h := list_prod_map_smul k (List.ofFn fun r => (c r, x r))
  simp only [List.map_ofFn] at h
  have h1 : ((fun p : k⟦X⟧ × D => p.1 • p.2) ∘ fun r => (c r, x r)) = fun r => c r • x r := rfl
  have h2 : (Prod.fst ∘ fun r => (c r, x r)) = c := rfl
  have h3 : (Prod.snd ∘ fun r => (c r, x r)) = x := rfl
  rw [h1, h2, h3, List.prod_ofFn] at h
  exact h

/-- The term of index `m` in the expansion of a product of `q`-exponentials
`∏_r exp_{p r} (c r • a r ⊗̂ b r)`: the element
`∏_r (c r ^ m r / (m r)_{p r}!) • (∏_r a r ^ m r) ⊗̂ (∏_r b r ^ m r)`, with the products of the
powers in the order of the positions. -/
noncomputable def qExpProdTerm {N : ℕ} (p c : Fin N → k⟦X⟧) (a : Fin N → A) (b : Fin N → B)
    (m : Fin N → ℕ) : completedTensor k A B :=
  (∏ r, Ring.inverse (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1), p r ^ l) *
      c r ^ m r) •
    tmul k (List.ofFn fun r => a r ^ m r).prod (List.ofFn fun r => b r ^ m r).prod

/-- The term of index `0` is `1`. -/
theorem qExpProdTerm_zero {N : ℕ} (p c : Fin N → k⟦X⟧) (a : Fin N → A) (b : Fin N → B) :
    qExpProdTerm k p c a b 0 = 1 := by
  simp [qExpProdTerm, tmul_one_one]

/-- The term of index `m` is a multiple of `h ^ (∑ r, m r)` when the `c r` are multiples of
`h`. -/
theorem exists_qExpProdTerm_eq_smul {N : ℕ} (p : Fin N → k⟦X⟧) {c : Fin N → k⟦X⟧}
    (hc : ∀ r, ∃ y : k⟦X⟧, c r = X * y) (a : Fin N → A) (b : Fin N → B) (m : Fin N → ℕ) :
    ∃ z : completedTensor k A B, qExpProdTerm k p c a b m = (X ^ (∑ r, m r) : k⟦X⟧) • z := by
  choose y hy using hc
  refine ⟨(∏ r, Ring.inverse (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1), p r ^ l) *
      y r ^ m r) •
    tmul k (List.ofFn fun r => a r ^ m r).prod (List.ofFn fun r => b r ^ m r).prod, ?_⟩
  rw [qExpProdTerm, smul_smul, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [hy r, mul_pow]
  ring

/-- A product of `q`-exponentials `∏_r exp_{p r} (c r • a r ⊗̂ b r)`, in the order of the
positions, whose scalars `c r` are multiples of `h` and whose numbers `(m)_{p r}!` are units of
`k⟦X⟧`, is the sum over the families `m` of exponents of the terms
`∏_r (c r ^ m r / (m r)_{p r}!) • (∏_r a r ^ m r) ⊗̂ (∏_r b r ^ m r)`. -/
theorem hasSum_list_prod_qExp_tmul {N : ℕ} (p : Fin N → k⟦X⟧)
    (hp : ∀ r (m : ℕ), IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p r ^ l))
    {c : Fin N → k⟦X⟧} (hc : ∀ r, ∃ y : k⟦X⟧, c r = X * y) (a : Fin N → A) (b : Fin N → B) :
    HasSum k (qExpProdTerm k p c a b)
      (List.ofFn fun r => qExp k (p r) (c r • tmul k (a r) (b r))).prod := by
  have h : ∀ r, HasSum k (fun m : ℕ =>
      Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), p r ^ l) •
        (c r • tmul k (a r) (b r)) ^ m) (qExp k (p r) (c r • tmul k (a r) (b r))) := fun r => by
    obtain ⟨y, hy⟩ := hc r
    rw [qExp_eq_tsum_smul k (p r) (hp r)]
    exact hasSum_tsum_smul_pow k _ ⟨y • tmul k (a r) (b r), by rw [hy, smul_smul]⟩
  have e : qExpProdTerm k p c a b = fun m : Fin N → ℕ => (List.ofFn fun r =>
      Ring.inverse (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1), p r ^ l) •
        (c r • tmul k (a r) (b r)) ^ m r).prod := by
    funext m
    rw [qExpProdTerm, ← list_prod_ofFn_tmul, ← prod_ofFn_smul]
    congr 2
    funext r
    rw [smul_tmul_pow, smul_smul]
  rw [e]
  have h' := hasSum_list_prod_ofFn k h
  exact h'

end QExp

end Hadic

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The term of index `m` in the expansion of the factor `R̃` of the universal R-matrix along a
word `w`: the element
`∏_r ((p_r - p_r⁻¹) ^ m r / (m r)_{p_r⁻²}!) • (∏_r E_r ^ m r) ⊗̂ (∏_r F_r ^ m r)`,
the products of the powers of the root vectors being taken from the first position of `w` to
the last; `p = e^{-t h}`, `p_r`, `E_r` and `F_r` are those of `rMatrix.quasi`. -/
noncomputable def rMatrix.quasiTerm (w : List I) (m : Fin w.length → ℕ) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  Hadic.qExpProdTerm k
    (fun r : Fin w.length => (((q k (-t) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧))
    (fun r : Fin w.length => ((q k (-t) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
      (((q k (-t) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))
    (fun r : Fin w.length => rootVectorE (q k (-t)) C (E k C t) (F k C t)
      (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
      (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) w r)
    (fun r : Fin w.length => rootVectorF (q k (-t)) C (E k C t) (F k C t)
      (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
      (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) w r) m

/-- The explicit form of the terms of the expansion of the factor `R̃`. -/
theorem rMatrix.quasiTerm_eq (w : List I) (m : Fin w.length → ℕ) :
    rMatrix.quasiTerm k C t w m =
      (∏ r : Fin w.length,
        Ring.inverse (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1),
          (((q k (-t) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) *
        (((q k (-t) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k (-t) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m r) •
      Hadic.tmul k
        (List.ofFn fun r : Fin w.length => rootVectorE (q k (-t)) C (E k C t) (F k C t)
          (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
          (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) w r ^ m r).prod
        (List.ofFn fun r : Fin w.length => rootVectorF (q k (-t)) C (E k C t) (F k C t)
          (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
          (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) w r ^ m r).prod :=
  rfl

/-- The term of index `0` of the expansion of the factor `R̃` is `1`. -/
theorem rMatrix.quasiTerm_zero (w : List I) : rMatrix.quasiTerm k C t w 0 = 1 :=
  Hadic.qExpProdTerm_zero k _ _ _ _

/-- The term of index `m` of the expansion of the factor `R̃` is a multiple of
`h ^ (∑ r, m r)`. -/
theorem rMatrix.exists_quasiTerm_eq_smul (w : List I) (m : Fin w.length → ℕ) :
    ∃ z : Hadic.completedTensor k (UhB k C t) (UhB k C t),
      rMatrix.quasiTerm k C t w m = (X ^ (∑ r, m r) : k⟦X⟧) • z :=
  Hadic.exists_qExpProdTerm_eq_smul k _
    (fun r => exists_q_pow_sub_inv_eq k (-t) (C.d (w.get r))) _ _ m

/-- **The expansion of the factor `R̃` of the universal R-matrix.**  Along any word `w`, the
product of `q`-exponentials `R̃ = ∏_r exp_{p_r⁻²} ((p_r - p_r⁻¹) • E_r ⊗̂ F_r)` is the sum, in
the `h`-adic topology, over the families `m` of exponents indexed by the positions of `w`, of
the terms `∏_r ((p_r - p_r⁻¹) ^ m r / (m r)_{p_r⁻²}!) • (∏_r E_r ^ m r) ⊗̂ (∏_r F_r ^ m r)`. -/
theorem rMatrix.hasSum_quasiTerm (w : List I) :
    Hadic.HasSum k (rMatrix.quasiTerm k C t w) (rMatrix.quasi k C t w) :=
  Hadic.hasSum_list_prod_qExp_tmul k _
    (fun r => isUnit_prod_sum_range_q_pow k (-t) (C.d (w.get r)))
    (fun r => exists_q_pow_sub_inv_eq k (-t) (C.d (w.get r))) _ _

/-- The factor `R̃` of the universal R-matrix along any word is invertible. -/
theorem rMatrix.isUnit_quasi (w : List I) : IsUnit (rMatrix.quasi k C t w) :=
  Hadic.isUnit_of_hasSum_of_X_pow_sum_smul k (rMatrix.hasSum_quasiTerm k C t w)
    (rMatrix.quasiTerm_zero k C t w) (rMatrix.exists_quasiTerm_eq_smul k C t w)

section Reduced

variable [Fintype I]

omit [DecidableEq I] in
/-- For a reduced word, only finitely many families of exponents have a weight of a given
height. -/
theorem finite_setOf_pbwDeg_eq {w : List I} (hw : C.IsReducedWord w) (d : ℕ) :
    {m : Fin w.length → ℕ | pbwDeg C w m = d}.Finite := by
  refine Set.Finite.subset
    (Fintype.piFinset fun _ : Fin w.length => Finset.range (d + 1)).finite_toSet fun m hm => ?_
  have hm : pbwDeg C w m = d := hm
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro r
  rw [Finset.mem_range]
  have h1 := le_pbwDeg C hw m r
  omega

/-- Along a reduced word, the factor `R̃` is the sum over the heights `d` of the finite sums
of the terms of its expansion whose weight `∑ r, m r • γ_r` has height `d`. -/
theorem rMatrix.hasSum_quasiTerm_pbwDeg {w : List I} (hw : C.IsReducedWord w) :
    Hadic.HasSum k
      (fun d : ℕ => ∑ m ∈ (finite_setOf_pbwDeg_eq C hw d).toFinset, rMatrix.quasiTerm k C t w m)
      (rMatrix.quasi k C t w) :=
  (rMatrix.hasSum_quasiTerm k C t w).sum_fiber k (pbwDeg C w) _ fun d m => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

end Reduced

end UhB

end QuantumGroup
