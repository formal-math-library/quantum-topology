/-
The multiplicativity of the quasi-R-matrix of the form on words.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.CanonicalElement

/-!
# Multiplicativity of the quasi-R-matrix

Let `Θ(a, f)⁽ᵐ⁾ = Words.quasiLevel q C a f m` be the part of degree `m` of the quasi-R-matrix of
two families `a`, `f` in an algebra.  This file proves that it is multiplicative in `a`, and in
`f`, in a tensor product `B ⊗ U`: for families `α`, `α'` in `B` with
`α'_i α_j = q ^ (i · j) α_j α'_i` and a family `φ` in `U`,

`Θ(α + α', φ)⁽ᵐ⁾ = ∑_{p + r = m} Θ(α, φ)⁽ᵖ⁾ Θ(α', φ)⁽ʳ⁾`.

The proof is by uniqueness: both sides are `1` in degree `0`, lie in `B ⊗ (words of length m in
φ)` and have the same commutators with the elements `1 ⊗ ε i`, where `(ε, φ, γ)` is a triple
satisfying the relations of `U_q(𝔤)` other than the Serre relations; so their difference
commutes with the `1 ⊗ ε i`, and it vanishes as soon as the only element of the span of the
words of a positive length in `φ` that commutes with all `ε i` is zero.

## Main results

* `Words.mul_quasiLevel_of_twisted`: an element that commutes with the two families up to
  inverse scalars commutes with the quasi-R-matrix.
* `Words.quasiLevel_mul_left_eq_mul_right`: group-like elements can be moved from one family to
  the other.
* `Words.e_mul_quasiConv_succ`: the convolution `Words.quasiConv` of two quasi-R-matrices
  satisfies the commutation relations of the quasi-R-matrix of the sum of the families.
* `Words.eq_zero_of_mem_tensorSpan_of_commute`: an element of `B ⊗ S` that commutes with the
  `1 ⊗ ε i` is zero, if the elements of `S` that commute with the `ε i` are zero.
* `Words.quasiLevel_add_eq_quasiConv`, `Words.quasiLevel_add_right`: multiplicativity in the
  first and in the second family.
-/

namespace QuantumGroup

namespace Words

open Finsupp Triangular

section twisted

variable {I : Type*} {k : Type*} [Field k] {T : Type*} [Ring T] [Algebra k T]

/-- An element that commutes with the members of a family up to scalars commutes with the
products of the family along words up to the products of the scalars. -/
theorem mul_prod_map_of_twisted {a : I → T} {z : T} {c : I → k}
    (hz : ∀ j, z * a j = c j • (a j * z)) (w : List I) :
    z * (w.map a).prod = (w.map c).prod • ((w.map a).prod * z) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hz, smul_mul_assoc, mul_assoc, ih,
      mul_smul_comm, smul_smul, List.map_cons, List.prod_cons, mul_assoc]

/-- An element that commutes with the members of a family up to scalars commutes with the
reverse evaluations of the elements of weight `ν` up to the product of the scalars over `ν`. -/
theorem mul_evalRev_of_twisted {a : I → T} {z : T} {c : I → k}
    (hz : ∀ j, z * a j = c j • (a j * z)) {ν : Multiset I} {x : List I →₀ k}
    (hx : x ∈ wt k ν) : z * evalRev a x = (ν.map c).prod • (evalRev a x * z) := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hprod : (w.reverse.map c).prod = (ν.map c).prod := by
      rw [← (hw : (w : Multiset I) = ν), Multiset.map_coe, Multiset.prod_coe, List.map_reverse,
        List.prod_reverse]
    rw [evalRev_single, one_smul, mul_prod_map_of_twisted hz, hprod]
  | zero => rw [map_zero, mul_zero, zero_mul, smul_zero]
  | add x y _ _ hx hy => rw [map_add, mul_add, hx, hy, add_mul, smul_add]
  | smul d x _ hx => rw [map_smul, mul_smul_comm, hx, smul_mul_assoc, smul_comm]

/-- An element that commutes with the first family up to scalars and with the second family up
to the inverse scalars commutes with the canonical sums of families of weight `ν`. -/
theorem mul_canonSum_of_twisted {a a' : I → T} {z : T} {c : I → k} (hc : ∀ j, c j ≠ 0)
    (hz : ∀ j, z * a j = c j • (a j * z)) (hz' : ∀ j, z * a' j = (c j)⁻¹ • (a' j * z))
    {ν : Multiset I} {n : ℕ} {b b' : Fin n → List I →₀ k} (hb : ∀ s, b s ∈ wt k ν)
    (hb' : ∀ s, b' s ∈ wt k ν) : z * canonSum a a' b b' = canonSum a a' b b' * z := by
  have hone : (ν.map c).prod * (ν.map fun j => (c j)⁻¹).prod = 1 := by
    rw [← Multiset.prod_map_mul]
    refine Multiset.prod_eq_one fun y hy => ?_
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hy
    exact mul_inv_cancel₀ (hc j)
  unfold canonSum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, mul_evalRev_of_twisted hz (hb s), smul_mul_assoc, mul_assoc,
    mul_evalRev_of_twisted hz' (hb' s), mul_smul_comm, smul_smul, hone, one_smul, mul_assoc]

end twisted

section twistedQuasi

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}
  {T : Type*} [Ring T] [Algebra k T]

/-- An element that commutes with the first family up to scalars and with the second family up
to the inverse scalars commutes with the components of the quasi-R-matrix. -/
theorem mul_quasiR_of_twisted {a a' : I → T} {z : T} {c : I → k} (hc : ∀ j, c j ≠ 0)
    (hz : ∀ j, z * a j = c j • (a j * z)) (hz' : ∀ j, z * a' j = (c j)⁻¹ • (a' j * z))
    (ν : Multiset I) : z * quasiR q C a a' ν = quasiR q C a a' ν * z := by
  unfold quasiR
  have hb := (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec
  rw [mul_smul_comm, smul_mul_assoc, mul_canonSum_of_twisted hc hz hz' hb.mem hb.mem']

/-- An element that commutes with the first family up to scalars and with the second family up
to the inverse scalars commutes with the parts of the quasi-R-matrix. -/
theorem mul_quasiLevel_of_twisted [Finite I] {a a' : I → T} {z : T} {c : I → k}
    (hc : ∀ j, c j ≠ 0) (hz : ∀ j, z * a j = c j • (a j * z))
    (hz' : ∀ j, z * a' j = (c j)⁻¹ • (a' j * z)) (m : ℕ) :
    z * quasiLevel q C a a' m = quasiLevel q C a a' m * z := by
  unfold quasiLevel
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ => mul_quasiR_of_twisted hc hz hz' ν

end twistedQuasi

section grouplike

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {T : Type*} [Ring T]
  [Algebra k T]

/-- The reverse evaluation at a family multiplied by group-like elements that commute with the
family: on the elements of weight `ν` the group-like elements collect on the left. -/
theorem evalRev_mul_of_mem_wt {g : Λ → T} {a : I → T} (hg0 : g 0 = 1)
    (hg : ∀ μ ν, g (μ + ν) = g μ * g ν) (hga : ∀ μ j, Commute (g μ) (a j)) (ρ : I → Λ)
    {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ wt k ν) :
    evalRev (fun i => g (ρ i) * a i) x = g (ν.map ρ).sum * evalRev a x := by
  have hw : ∀ w : List I, (w.map fun i => g (ρ i) * a i).prod =
      g (w.map ρ).sum * (w.map a).prod := by
    intro w
    induction w with
    | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.sum_nil, hg0, List.map_nil,
        List.prod_nil, mul_one]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, hg, List.map_cons,
        List.prod_cons, mul_assoc, mul_assoc, ← mul_assoc (a i), ← (hga _ i).eq, mul_assoc]
  have h := wt_le_comap (evalRev (fun i => g (ρ i) * a i) -
      LinearMap.mulLeft k (g (ν.map ρ).sum) ∘ₗ evalRev a) ⊥ ν (fun w hw' => ?_) hx
  · exact sub_eq_zero.mp ((Submodule.mem_bot k).mp h)
  · rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply, evalRev_single,
      evalRev_single, one_smul, one_smul, hw, LinearMap.mulLeft_apply, sub_eq_zero,
      List.map_reverse, List.sum_reverse, ← hw', Multiset.map_coe, Multiset.sum_coe]

variable [DecidableEq I] {q : kˣ} {C : CartanDatum I}

/-- Group-like elements that commute with the first family come out of the components of the
quasi-R-matrix. -/
theorem quasiR_mul_left {g : Λ → T} {a : I → T} (hg0 : g 0 = 1)
    (hg : ∀ μ ν, g (μ + ν) = g μ * g ν) (hga : ∀ μ j, Commute (g μ) (a j)) (ρ : I → Λ)
    (a' : I → T) (ν : Multiset I) :
    quasiR q C (fun i => g (ρ i) * a i) a' ν = g (ν.map ρ).sum * quasiR q C a a' ν := by
  have hb := (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec
  unfold quasiR canonSum
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [evalRev_mul_of_mem_wt hg0 hg hga ρ (hb.mem s), mul_assoc]

/-- Group-like elements that commute with both families come out of the components of the
quasi-R-matrix, also from the second family. -/
theorem quasiR_mul_right {g : Λ → T} {a a' : I → T} (hg0 : g 0 = 1)
    (hg : ∀ μ ν, g (μ + ν) = g μ * g ν) (hga : ∀ μ j, Commute (g μ) (a j))
    (hga' : ∀ μ j, Commute (g μ) (a' j)) (ρ : I → Λ) (ν : Multiset I) :
    quasiR q C a (fun i => g (ρ i) * a' i) ν = g (ν.map ρ).sum * quasiR q C a a' ν := by
  have hb := (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec
  unfold quasiR canonSum
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [evalRev_mul_of_mem_wt hg0 hg hga' ρ (hb.mem' s), ← mul_assoc,
    ← (commute_evalRev (hga _) (_ : List I →₀ k)).eq, mul_assoc]

/-- Group-like elements that commute with both families can be moved from the first family to
the second in the parts of the quasi-R-matrix. -/
theorem quasiLevel_mul_left_eq_mul_right [Finite I] {g : Λ → T} {a a' : I → T} (hg0 : g 0 = 1)
    (hg : ∀ μ ν, g (μ + ν) = g μ * g ν) (hga : ∀ μ j, Commute (g μ) (a j))
    (hga' : ∀ μ j, Commute (g μ) (a' j)) (ρ : I → Λ) (m : ℕ) :
    quasiLevel q C (fun i => g (ρ i) * a i) a' m =
      quasiLevel q C a (fun i => g (ρ i) * a' i) m := by
  unfold quasiLevel
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [quasiR_mul_left hg0 hg hga ρ a' ν, quasiR_mul_right hg0 hg hga hga' ρ ν]

end grouplike

section convolution

variable {T : Type*} [Ring T]

/-- The commutator of an element `e` with the convolution of two sequences `A`, `A'`, when the
commutators with the terms of the sequences are given by a recursion. -/
theorem mul_sum_antidiagonal_sub {A A' : ℕ → T} {e X Y X' Y' : T}
    (h0 : e * A 0 = A 0 * e) (h0' : e * A' 0 = A' 0 * e)
    (hA : ∀ p, e * A (p + 1) - A (p + 1) * e = A p * X - Y * A p)
    (hA' : ∀ r, e * A' (r + 1) - A' (r + 1) * e = A' r * X' - Y' * A' r)
    (hX : ∀ r, X * A' r = A' r * X) (hY' : ∀ p, Y' * A p = A p * Y') (m : ℕ) :
    e * (∑ p ∈ Finset.antidiagonal (m + 1), A p.1 * A' p.2) -
        (∑ p ∈ Finset.antidiagonal (m + 1), A p.1 * A' p.2) * e =
      (∑ p ∈ Finset.antidiagonal m, A p.1 * A' p.2) * (X + X') -
        (Y + Y') * ∑ p ∈ Finset.antidiagonal m, A p.1 * A' p.2 := by
  have key : ∀ p r, e * (A p * A' r) - A p * A' r * e =
      (e * A p - A p * e) * A' r + A p * (e * A' r - A' r * e) := fun p r => by noncomm_ring
  have h1 : ∑ p ∈ Finset.antidiagonal (m + 1), (e * A p.1 - A p.1 * e) * A' p.2 =
      ∑ p ∈ Finset.antidiagonal m, (A p.1 * X - Y * A p.1) * A' p.2 := by
    rw [Finset.Nat.sum_antidiagonal_succ, h0, sub_self, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun p _ => by rw [hA]
  have h2 : ∑ p ∈ Finset.antidiagonal (m + 1), A p.1 * (e * A' p.2 - A' p.2 * e) =
      ∑ p ∈ Finset.antidiagonal m, A p.1 * (A' p.2 * X' - Y' * A' p.2) := by
    rw [Finset.Nat.sum_antidiagonal_succ', h0', sub_self, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun p _ => by rw [hA']
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun p _ => key p.1 p.2, Finset.sum_add_distrib, h1, h2,
    ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e1 : A p.1 * X * A' p.2 = A p.1 * A' p.2 * X := by rw [mul_assoc, hX, mul_assoc]
  have e2 : A p.1 * (Y' * A' p.2) = Y' * (A p.1 * A' p.2) := by
    rw [← mul_assoc, ← hY', mul_assoc]
  rw [sub_mul, e1, mul_sub, e2, mul_add, add_mul]
  noncomm_ring

end convolution

section conv

variable {I : Type*} [Finite I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*}
  [Field k] (q : kˣ) (C : CartanDatum I) {R : LatticeDatum C Λ} {T : Type*} [Ring T] [Algebra k T]
  {a a' e₃ f₃ : I → T} {g₃ : Λ → T}

/-- The convolution of the quasi-R-matrices of two families `a`, `a'` against the same family
`f`: in degree `m`, the sum of the products `Θ(a, f)⁽ᵖ⁾ Θ(a', f)⁽ʳ⁾` over `p + r = m`. -/
noncomputable def quasiConv (a a' f : I → T) (m : ℕ) : T :=
  ∑ p ∈ Finset.antidiagonal m, quasiLevel q C a f p.1 * quasiLevel q C a' f p.2

variable {q C}

/-- The convolution in degree zero is `1`. -/
theorem quasiConv_zero (a a' f : I → T) : quasiConv q C a a' f 0 = 1 := by
  unfold quasiConv
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, quasiLevel_zero, quasiLevel_zero, one_mul]

/-- The convolution of the quasi-R-matrices of two families `a`, `a'` that commute up to the
powers `q ^ (i · j)` satisfies the commutation relations with `e₃ i` of the quasi-R-matrix of
the family `a + a'`. -/
theorem e_mul_quasiConv_succ (h₃ : IsPreRep (preDatum q R) e₃ f₃ g₃)
    (hee : ∀ i j, Commute (e₃ i) (a j)) (hee' : ∀ i j, Commute (e₃ i) (a' j))
    (hge : ∀ μ j, Commute (g₃ μ) (a j)) (hge' : ∀ μ j, Commute (g₃ μ) (a' j))
    (hef : ∀ i j, Commute (a i) (f₃ j)) (hef' : ∀ i j, Commute (a' i) (f₃ j))
    (hqc : ∀ i j, a' i * a j = ((q ^ C.pairing j i : kˣ) : k) • (a j * a' i))
    (hr : ∀ y ∈ radical q C, evalRev a y = 0) (hr' : ∀ y ∈ radical q C, evalRev a' y = 0)
    (hr₃ : ∀ x ∈ radical q C, evalRev f₃ x = 0) {i : I} (hc : cst q C i ≠ 0) (m : ℕ) :
    e₃ i * quasiConv q C a a' f₃ (m + 1) - quasiConv q C a a' f₃ (m + 1) * e₃ i =
      quasiConv q C a a' f₃ m * ((a i + a' i) * g₃ (-R.root i)) -
        (a i + a' i) * g₃ (R.root i) * quasiConv q C a a' f₃ m := by
  have hinv : ∀ n : ℤ, (((q ^ (-n) : kˣ) : k))⁻¹ = ((q ^ n : kˣ) : k) := by
    intro n
    rw [← Units.val_inv_eq_inv_val, zpow_neg, inv_inv]
  have hinv' : ∀ n : ℤ, (((q ^ n : kˣ) : k))⁻¹ = ((q ^ (-n) : kˣ) : k) := by
    intro n
    rw [← Units.val_inv_eq_inv_val, zpow_neg]
  -- `a i * g₃ (-root i)` commutes with the quasi-R-matrix of `a'`
  have hX : ∀ r, a i * g₃ (-R.root i) * quasiLevel q C a' f₃ r =
      quasiLevel q C a' f₃ r * (a i * g₃ (-R.root i)) := by
    refine mul_quasiLevel_of_twisted (c := fun j => ((q ^ (-C.pairing i j) : kˣ) : k))
      (fun j => Units.ne_zero _) (fun j => ?_) (fun j => ?_)
    · have h1 : a i * a' j = ((q ^ (-C.pairing i j) : kˣ) : k) • (a' j * a i) := by
        rw [hqc j i, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_smul]
      rw [mul_assoc, (hge' _ j).eq, ← mul_assoc, h1, smul_mul_assoc, mul_assoc]
    · rw [hinv, mul_assoc, g_neg_root_mul_f h₃, mul_smul_comm, ← mul_assoc, (hef i j).eq,
        mul_assoc]
  -- `a' i * g₃ (root i)` commutes with the quasi-R-matrix of `a`
  have hY' : ∀ p, a' i * g₃ (R.root i) * quasiLevel q C a f₃ p =
      quasiLevel q C a f₃ p * (a' i * g₃ (R.root i)) := by
    refine mul_quasiLevel_of_twisted (c := fun j => ((q ^ C.pairing j i : kˣ) : k))
      (fun j => Units.ne_zero _) (fun j => ?_) (fun j => ?_)
    · rw [mul_assoc, (hge _ j).eq, ← mul_assoc, hqc i j, smul_mul_assoc, mul_assoc]
    · have h1 : g₃ (R.root i) * f₃ j =
          ((q ^ (-C.pairing j i) : kˣ) : k) • (f₃ j * g₃ (R.root i)) := by
        have hp : R.pairing j (R.root i) = C.pairing j i := by
          rw [R.pairing_root, pairing_comm C j i]
          rfl
        rw [g_mul_f h₃, hp]
      rw [hinv', mul_assoc, h1, mul_smul_comm, ← mul_assoc, (hef' i j).eq, mul_assoc]
  have h := mul_sum_antidiagonal_sub (A := quasiLevel q C a f₃) (A' := quasiLevel q C a' f₃)
    (e := e₃ i) (X := a i * g₃ (-R.root i)) (Y := a i * g₃ (R.root i))
    (X' := a' i * g₃ (-R.root i)) (Y' := a' i * g₃ (R.root i))
    (by rw [quasiLevel_zero, mul_one, one_mul]) (by rw [quasiLevel_zero, mul_one, one_mul])
    (fun p => e_mul_quasiLevel_succ h₃ hee hge hef hr hr₃ hc p)
    (fun r => e_mul_quasiLevel_succ h₃ hee' hge' hef' hr' hr₃ hc r) hX hY' m
  rw [← add_mul, ← add_mul] at h
  exact h

end conv

section tensor

open TensorProduct

variable {I : Type*} {k : Type*} [Field k] {B U : Type*} [Ring B] [Algebra k B] [Ring U]
  [Algebra k U]

/-- The span of the products of a family along the words of length `n`. -/
def wordSpan (φ : I → U) (n : ℕ) : Submodule k U :=
  Submodule.span k {u | ∃ w : List I, w.length = n ∧ u = (w.map φ).prod}

/-- The product of the spans of the words of lengths `p` and `r` lies in the span of the words
of length `p + r`. -/
theorem mul_mem_wordSpan {φ : I → U} {p r : ℕ} {u u' : U} (hu : u ∈ wordSpan (k := k) φ p)
    (hu' : u' ∈ wordSpan (k := k) φ r) : u * u' ∈ wordSpan (k := k) φ (p + r) := by
  unfold wordSpan at hu hu' ⊢
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    induction hu' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w', hw', rfl⟩ := hy
      refine Submodule.subset_span ⟨w ++ w', ?_, ?_⟩
      · rw [List.length_append, hw, hw']
      · rw [List.map_append, List.prod_append]
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

/-- The reverse evaluation of an element of weight `ν` lies in the span of the words of length
the number of letters of `ν`. -/
theorem evalRev_mem_wordSpan (φ : I → U) {ν : Multiset I} {x : List I →₀ k}
    (hx : x ∈ wt k ν) : evalRev φ x ∈ wordSpan (k := k) φ ν.card := by
  refine (wt_le_comap (evalRev φ) (wordSpan φ ν.card) ν fun w hw => ?_) hx
  rw [evalRev_single, one_smul]
  refine Submodule.subset_span ⟨w.reverse, ?_, rfl⟩
  rw [List.length_reverse, ← hw]
  rfl

/-- The span of the pure tensors `β ⊗ u` with `u` in a subspace `S` of the second factor. -/
def tensorSpan (B : Type*) [Ring B] [Algebra k B] (S : Submodule k U) :
    Submodule k (B ⊗[k] U) :=
  Submodule.span k {t | ∃ (β : B) (u : U), u ∈ S ∧ t = β ⊗ₜ[k] u}

/-- A pure tensor whose second factor lies in `S` lies in `tensorSpan B S`. -/
theorem tmul_mem_tensorSpan {S : Submodule k U} (β : B) {u : U} (hu : u ∈ S) :
    β ⊗ₜ[k] u ∈ tensorSpan B S :=
  Submodule.subset_span ⟨β, u, hu, rfl⟩

/-- Products of elements of `tensorSpan B S` and `tensorSpan B S'` lie in `tensorSpan B S''`
when the products of elements of `S` and `S'` lie in `S''`. -/
theorem mul_mem_tensorSpan {S S' S'' : Submodule k U}
    (hS : ∀ u ∈ S, ∀ u' ∈ S', u * u' ∈ S'') {t t' : B ⊗[k] U} (ht : t ∈ tensorSpan B S)
    (ht' : t' ∈ tensorSpan B S') : t * t' ∈ tensorSpan B S'' := by
  unfold tensorSpan at ht ht'
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, u, hu, rfl⟩ := hx
    induction ht' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β', u', hu', rfl⟩ := hy
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul_mem_tensorSpan _ (hS u hu u' hu')
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c hy
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hx

/-- An element of `tensorSpan B S` that commutes with the elements `1 ⊗ ε i` vanishes, if the
elements of `S` that commute with all `ε i` vanish. -/
theorem eq_zero_of_mem_tensorSpan_of_commute {S : Submodule k U} {ε : I → U}
    (hS : ∀ u ∈ S, (∀ i, ε i * u = u * ε i) → u = 0) {t : B ⊗[k] U}
    (ht : t ∈ tensorSpan B S)
    (hcomm : ∀ i, ((1 : B) ⊗ₜ[k] ε i) * t = t * ((1 : B) ⊗ₜ[k] ε i)) : t = 0 := by
  classical
  let ℬ := Module.Basis.ofVectorSpace k B
  have hmem : ∀ t ∈ tensorSpan B S, ∀ j,
      TensorProduct.equivFinsuppOfBasisLeft (N := U) ℬ t j ∈ S := by
    intro t ht j
    unfold tensorSpan at ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, u, hu, rfl⟩ := hx
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
      exact S.smul_mem _ hu
    | zero =>
      rw [map_zero]
      exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add, Finsupp.add_apply]
      exact S.add_mem hx hy
    | smul c x _ hx =>
      rw [map_smul, Finsupp.smul_apply]
      exact S.smul_mem c hx
  have hl : ∀ (u₀ : U) (t : B ⊗[k] U) j,
      TensorProduct.equivFinsuppOfBasisLeft (N := U) ℬ (((1 : B) ⊗ₜ[k] u₀) * t) j =
        u₀ * TensorProduct.equivFinsuppOfBasisLeft (N := U) ℬ t j := by
    intro u₀ t j
    induction t using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, Finsupp.zero_apply, mul_zero]
    | tmul β u =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, mul_smul_comm]
    | add x y hx hy =>
      rw [mul_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, mul_add]
  have hr : ∀ (u₀ : U) (t : B ⊗[k] U) j,
      TensorProduct.equivFinsuppOfBasisLeft (N := U) ℬ (t * ((1 : B) ⊗ₜ[k] u₀)) j =
        TensorProduct.equivFinsuppOfBasisLeft (N := U) ℬ t j * u₀ := by
    intro u₀ t j
    induction t using TensorProduct.induction_on with
    | zero => rw [zero_mul, map_zero, Finsupp.zero_apply, zero_mul]
    | tmul β u =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, smul_mul_assoc]
    | add x y hx hy =>
      rw [add_mul, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, add_mul]
  refine (TensorProduct.equivFinsuppOfBasisLeft (N := U) ℬ).injective ?_
  rw [map_zero]
  ext j
  rw [Finsupp.zero_apply]
  exact hS _ (hmem t ht j) fun i => by rw [← hl, hcomm, hr]

end tensor

section multiplicative

open TensorProduct

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {B U : Type*} [Ring B]
  [Algebra k B] [Ring U] [Algebra k U]

/-- In a tensor product the elements of the second factor commute with those of the first. -/
theorem commute_one_tmul_tmul_one (β : B) (u : U) :
    Commute ((1 : B) ⊗ₜ[k] u) (β ⊗ₜ[k] (1 : U)) := by
  rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, one_mul]

/-- Reverse evaluation at a family in the first factor of a tensor product. -/
theorem evalRev_tmul_one (β : I → B) (x : List I →₀ k) :
    evalRev (fun i => β i ⊗ₜ[k] (1 : U)) x = evalRev β x ⊗ₜ[k] (1 : U) :=
  (map_evalRev (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] U) β x).symm

/-- Reverse evaluation at a family in the second factor of a tensor product. -/
theorem evalRev_one_tmul (φ : I → U) (x : List I →₀ k) :
    evalRev (fun i => (1 : B) ⊗ₜ[k] φ i) x = (1 : B) ⊗ₜ[k] evalRev φ x :=
  (map_evalRev (Algebra.TensorProduct.includeRight : U →ₐ[k] B ⊗[k] U) φ x).symm

variable [DecidableEq I] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The component of weight `ν` of the quasi-R-matrix of a family in the first factor and a
family `φ` in the second factor of a tensor product lies in the span of the pure tensors whose
second factor is a word of length `|ν|` in `φ`. -/
theorem quasiR_mem_tensorSpan (β : I → B) (φ : I → U) (ν : Multiset I) :
    quasiR q C (fun i => β i ⊗ₜ[k] (1 : U)) (fun i => (1 : B) ⊗ₜ[k] φ i) ν ∈
      tensorSpan B (wordSpan (k := k) φ ν.card) := by
  unfold quasiR canonSum
  have hb := (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => ?_)
  rw [evalRev_tmul_one, evalRev_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact tmul_mem_tensorSpan _ (evalRev_mem_wordSpan φ (hb.mem' s))

variable [Finite I]

/-- The part of degree `m` of the quasi-R-matrix of a family in the first factor and a family
`φ` in the second factor of a tensor product lies in the span of the pure tensors whose second
factor is a word of length `m` in `φ`. -/
theorem quasiLevel_mem_tensorSpan (β : I → B) (φ : I → U) (m : ℕ) :
    quasiLevel q C (fun i => β i ⊗ₜ[k] (1 : U)) (fun i => (1 : B) ⊗ₜ[k] φ i) m ∈
      tensorSpan B (wordSpan (k := k) φ m) := by
  unfold quasiLevel
  refine Submodule.sum_mem _ fun ν hν => ?_
  have h := quasiR_mem_tensorSpan (q := q) (C := C) β φ ν
  rwa [mem_level.mp hν] at h

/-- The convolution of the quasi-R-matrices of two families in the first factor against a
family `φ` in the second factor lies, in degree `m`, in the span of the pure tensors whose
second factor is a word of length `m` in `φ`. -/
theorem quasiConv_mem_tensorSpan (β β' : I → B) (φ : I → U) (m : ℕ) :
    quasiConv q C (fun i => β i ⊗ₜ[k] (1 : U)) (fun i => β' i ⊗ₜ[k] (1 : U))
        (fun i => (1 : B) ⊗ₜ[k] φ i) m ∈ tensorSpan B (wordSpan (k := k) φ m) := by
  unfold quasiConv
  refine Submodule.sum_mem _ fun p hp => ?_
  have hpm : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
  have h := mul_mem_tensorSpan (B := B) (S := wordSpan (k := k) φ p.1)
    (S' := wordSpan (k := k) φ p.2) (S'' := wordSpan (k := k) φ (p.1 + p.2))
    (fun u hu u' hu' => mul_mem_wordSpan hu hu')
    (quasiLevel_mem_tensorSpan (q := q) (C := C) β φ p.1)
    (quasiLevel_mem_tensorSpan (q := q) (C := C) β' φ p.2)
  rwa [hpm] at h

variable {ε φ : I → U} {γ : Λ → U} {α α' : I → B}

/-- **Multiplicativity of the quasi-R-matrix.**  Let `(ε, φ, γ)` satisfy the relations of
`U_q(𝔤)` other than the Serre relations in `U`, and let `α`, `α'` be two families in `B` with
`α'_i α_j = q ^ (i · j) α_j α'_i`, such that the radical of the form acts by zero through
`α`, `α'`, `α + α'` and `φ`.  If the only element of the span of the words of a positive length
in `φ` that commutes with all `ε i` is zero, then in `B ⊗ U` the quasi-R-matrix of `α + α'`
against `φ` is the convolution of the quasi-R-matrices of `α` and of `α'`:
`Θ(α + α', φ)⁽ᵐ⁾ = ∑_{p + r = m} Θ(α, φ)⁽ᵖ⁾ Θ(α', φ)⁽ʳ⁾`. -/
theorem quasiLevel_add_eq_quasiConv (h : IsPreRep (preDatum q R) ε φ γ)
    (hqc : ∀ i j, α' i * α j = ((q ^ C.pairing j i : kˣ) : k) • (α j * α' i))
    (hr : ∀ y ∈ radical q C, evalRev α y = 0) (hr' : ∀ y ∈ radical q C, evalRev α' y = 0)
    (hrs : ∀ y ∈ radical q C, evalRev (fun i => α i + α' i) y = 0)
    (hφ : ∀ x ∈ radical q C, evalRev φ x = 0) (hc : ∀ i, cst q C i ≠ 0)
    (huniq : ∀ n, n ≠ 0 → ∀ u ∈ wordSpan (k := k) φ n, (∀ i, ε i * u = u * ε i) → u = 0)
    (m : ℕ) :
    quasiLevel q C (fun i => (α i + α' i) ⊗ₜ[k] (1 : U)) (fun i => (1 : B) ⊗ₜ[k] φ i) m =
      quasiConv q C (fun i => α i ⊗ₜ[k] (1 : U)) (fun i => α' i ⊗ₜ[k] (1 : U))
        (fun i => (1 : B) ⊗ₜ[k] φ i) m := by
  have h₃ : IsPreRep (preDatum q R) (fun i => (1 : B) ⊗ₜ[k] ε i) (fun i => (1 : B) ⊗ₜ[k] φ i)
      (fun μ => (1 : B) ⊗ₜ[k] γ μ) :=
    isPreRep_map (Algebra.TensorProduct.includeRight : U →ₐ[k] B ⊗[k] U) h
  have hkill : ∀ β : I → B, (∀ y ∈ radical q C, evalRev β y = 0) →
      ∀ y ∈ radical q C, evalRev (fun i => β i ⊗ₜ[k] (1 : U)) y = 0 := fun β hβ y hy => by
    rw [evalRev_tmul_one, hβ y hy, TensorProduct.zero_tmul]
  have hkill₃ : ∀ x ∈ radical q C, evalRev (fun i => (1 : B) ⊗ₜ[k] φ i) x = 0 := fun x hx => by
    rw [evalRev_one_tmul, hφ x hx, TensorProduct.tmul_zero]
  induction m with
  | zero => rw [quasiLevel_zero, quasiConv_zero]
  | succ m ih =>
    rw [← sub_eq_zero]
    refine eq_zero_of_mem_tensorSpan_of_commute (huniq (m + 1) (Nat.succ_ne_zero m))
      (Submodule.sub_mem _ (quasiLevel_mem_tensorSpan _ φ (m + 1))
        (quasiConv_mem_tensorSpan α α' φ (m + 1))) fun i => ?_
    have h1 := e_mul_quasiLevel_succ (q := q) (C := C) (R := R)
      (e₁ := fun i => (α i + α' i) ⊗ₜ[k] (1 : U)) h₃
      (fun i j => commute_one_tmul_tmul_one _ _) (fun μ j => commute_one_tmul_tmul_one _ _)
      (fun i j => (commute_one_tmul_tmul_one _ _).symm) (hkill _ hrs) hkill₃ (hc i) m
    have h2 := e_mul_quasiConv_succ (q := q) (C := C) (R := R)
      (a := fun i => α i ⊗ₜ[k] (1 : U)) (a' := fun i => α' i ⊗ₜ[k] (1 : U)) h₃
      (fun i j => commute_one_tmul_tmul_one _ _) (fun i j => commute_one_tmul_tmul_one _ _)
      (fun μ j => commute_one_tmul_tmul_one _ _) (fun μ j => commute_one_tmul_tmul_one _ _)
      (fun i j => (commute_one_tmul_tmul_one _ _).symm)
      (fun i j => (commute_one_tmul_tmul_one _ _).symm)
      (fun i j => by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hqc,
          TensorProduct.smul_tmul'])
      (hkill _ hr) (hkill _ hr') hkill₃ (hc i) m
    rw [ih, TensorProduct.add_tmul] at h1
    rw [mul_sub, sub_mul]
    exact sub_eq_sub_iff_sub_eq_sub.mpr (h1.trans h2.symm)

/-- **Multiplicativity of the quasi-R-matrix in the second family.**  Under the hypotheses of
`Words.quasiLevel_add_eq_quasiConv`, the quasi-R-matrix of `φ` against `α + α'` is the
convolution of the quasi-R-matrices of `φ` against `α` and against `α'`:
`Θ(φ, α + α')⁽ᵐ⁾ = ∑_{p + r = m} Θ(φ, α)⁽ᵖ⁾ Θ(φ, α')⁽ʳ⁾`. -/
theorem quasiLevel_add_right (h : IsPreRep (preDatum q R) ε φ γ)
    (hqc : ∀ i j, α' i * α j = ((q ^ C.pairing j i : kˣ) : k) • (α j * α' i))
    (hr : ∀ y ∈ radical q C, evalRev α y = 0) (hr' : ∀ y ∈ radical q C, evalRev α' y = 0)
    (hrs : ∀ y ∈ radical q C, evalRev (fun i => α i + α' i) y = 0)
    (hφ : ∀ x ∈ radical q C, evalRev φ x = 0) (hc : ∀ i, cst q C i ≠ 0)
    (huniq : ∀ n, n ≠ 0 → ∀ u ∈ wordSpan (k := k) φ n, (∀ i, ε i * u = u * ε i) → u = 0)
    (m : ℕ) :
    quasiLevel q C (fun i => (1 : B) ⊗ₜ[k] φ i) (fun i => (α i + α' i) ⊗ₜ[k] (1 : U)) m =
      ∑ p ∈ Finset.antidiagonal m,
        quasiLevel q C (fun i => (1 : B) ⊗ₜ[k] φ i) (fun i => α i ⊗ₜ[k] (1 : U)) p.1 *
          quasiLevel q C (fun i => (1 : B) ⊗ₜ[k] φ i) (fun i => α' i ⊗ₜ[k] (1 : U)) p.2 := by
  have hkill : ∀ β : I → B, (∀ y ∈ radical q C, evalRev β y = 0) →
      ∀ y ∈ radical q C, evalRev (fun i => β i ⊗ₜ[k] (1 : U)) y = 0 := fun β hβ y hy => by
    rw [evalRev_tmul_one, hβ y hy, TensorProduct.zero_tmul]
  have hkill₃ : ∀ x ∈ radical q C, evalRev (fun i => (1 : B) ⊗ₜ[k] φ i) x = 0 := fun x hx => by
    rw [evalRev_one_tmul, hφ x hx, TensorProduct.tmul_zero]
  rw [quasiLevel_comm (fun i j => commute_one_tmul_tmul_one _ _) hkill₃ (hkill _ hrs),
    quasiLevel_add_eq_quasiConv h hqc hr hr' hrs hφ hc huniq m]
  unfold quasiConv
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [quasiLevel_comm (fun i j => commute_one_tmul_tmul_one _ _) hkill₃ (hkill _ hr),
    quasiLevel_comm (fun i j => commute_one_tmul_tmul_one _ _) hkill₃ (hkill _ hr')]

end multiplicative

end Words

end QuantumGroup
