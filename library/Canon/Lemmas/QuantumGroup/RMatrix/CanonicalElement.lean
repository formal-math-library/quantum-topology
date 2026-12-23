/-
The canonical element of the form on words in a tensor square, and its commutation with the
generators.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.CasimirLocal

/-!
# The canonical element of the form and the generators

Let `T` be an algebra with two triples `(e₁, f₁, g₁)`, `(e₂, f₂, g₂)` of families satisfying the
relations of `U_q(𝔤)` other than the Serre relations, such that the elements of the first triple
commute with those of the second (for instance the two copies of the generators in a tensor
square), and assume that the radical of the form on words acts by zero through the `e₁` and
through the `f₂`.

For a dual pair `b`, `b'` of weight `ν` (`Words.IsDualPair`) the element
`Words.canonSum e₁ f₂ b b' = ∑ s, (b s)° (b' s)°`, where `x°` is the reverse evaluation at the
`e₁` and `y°` the reverse evaluation at the `f₂`, does not depend on the pair
(`Words.canonSum_eq_of_isDualPair`).  With the sign `(-1) ^ |ν|` it is the component
`Θ_ν = Words.quasiR q C e₁ f₂ ν` of weight `ν` of the quasi-R-matrix, and
`Θ⁽ᵐ⁾ = Words.quasiLevel q C e₁ f₂ m` is the sum of the components of the weights with `m`
letters.

## Main results

* `Words.e_mul_quasiR_cons`, `Words.quasiR_cons_mul_f`: the commutation relations
  `e₂_i Θ_{i+ν} - Θ_{i+ν} e₂_i = Θ_ν e₁_i g₂_i⁻¹ - e₁_i g₂_i Θ_ν` and
  `Θ_{i+ν} f₁_i - f₁_i Θ_{i+ν} = g₁_i⁻¹ f₂_i Θ_ν - Θ_ν g₁_i f₂_i`;
  `Words.e_mul_quasiR_of_notMem`, `Words.quasiR_mul_f_of_notMem`: `e₂ i` and `f₁ i` commute
  with `Θ_ν` when `i` is not a letter of `ν`.
* `Words.e_mul_quasiLevel_succ`, `Words.quasiLevel_succ_mul_f`, `Words.quasiLevel_zero`: the
  same relations for the parts `Θ⁽ᵐ⁾`, between consecutive degrees, and `Θ⁽⁰⁾ = 1`.  Summed
  over `m` they say that `Θ = ∑ Θ⁽ᵐ⁾` intertwines
  `e₁_i g₂_i⁻¹ + e₂_i` with `e₁_i g₂_i + e₂_i` and `f₁_i + g₁_i f₂_i` with
  `f₁_i + g₁_i⁻¹ f₂_i`.
* `Words.isDualPair_of_orthogonal`, `Words.quasiR_eq_of_orthogonal`: an orthogonal family
  spanning a weight space modulo the radical gives a dual pair, and
  `Θ_ν = (-1) ^ |ν| ∑ s, (N s)⁻¹ (b s)° (b s)°` for its norms `N s`.
-/

namespace QuantumGroup

namespace Words

open Finsupp Triangular

section canon

variable {I : Type*} {k : Type*} [Field k] {T : Type*} [Ring T] [Algebra k T]

/-- The bilinear map `(y, x) ↦ y° z x°` on linear combinations of words, where `y°` is the
reverse evaluation of `y` at the family `a` and `x°` the reverse evaluation of `x` at `a'`. -/
noncomputable def revSandwich (a a' : I → T) (z : T) :
    (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] T :=
  LinearMap.mk₂ k (fun y x => evalRev a y * z * evalRev a' x)
    (fun y₁ y₂ x => by simp only [map_add, add_mul])
    (fun c y x => by simp only [map_smul, smul_mul_assoc])
    (fun y x₁ x₂ => by simp only [map_add, mul_add])
    (fun c y x => by simp only [map_smul, mul_smul_comm])

/-- The value of the bilinear map `revSandwich`. -/
theorem revSandwich_apply (a a' : I → T) (z : T) (y x : List I →₀ k) :
    revSandwich a a' z y x = evalRev a y * z * evalRev a' x :=
  rfl

/-- The sum `∑ s, (b s)° (b' s)°` attached to two families of linear combinations of words,
with the reverse evaluations at the families `a` and `a'`; for a dual pair of weight `ν` this is
the canonical element of weight `ν` of the form. -/
noncomputable def canonSum (a a' : I → T) {n : ℕ} (b b' : Fin n → List I →₀ k) : T :=
  ∑ s, evalRev a (b s) * evalRev a' (b' s)

/-- An element that commutes with all members of a family commutes with its reverse
evaluations. -/
theorem commute_evalRev {a : I → T} {z : T} (hz : ∀ j, Commute z (a j)) (y : List I →₀ k) :
    Commute z (evalRev a y) := by
  induction y using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Commute.zero_right z
  | add x y hx hy =>
    rw [map_add]
    exact hx.add_right hy
  | single w c =>
    rw [evalRev_single]
    refine Commute.smul_right (Commute.list_prod_right _ _ fun x hx => ?_) c
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    exact hz j

/-- Algebra maps commute with the canonical sums. -/
theorem map_canonSum {T' : Type*} [Ring T'] [Algebra k T'] (f : T →ₐ[k] T') (a a' : I → T)
    {n : ℕ} (b b' : Fin n → List I →₀ k) :
    f (canonSum a a' b b') = canonSum (fun i => f (a i)) (fun i => f (a' i)) b b' := by
  unfold canonSum
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [map_mul, map_evalRev, map_evalRev]

end canon

section relations

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k]
  {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {T : Type*} [Ring T] [Algebra k T]
  {e₁ f₁ e₂ f₂ : I → T} {g₁ g₂ : Λ → T}

/-- The canonical element of weight zero is `1`. -/
theorem canonSum_zero (a a' : I → T) {n : ℕ} {b b' : Fin n → List I →₀ k}
    (hb : IsDualPair q C 0 b b') : canonSum a a' b b' = 1 := by
  have h1 : ∀ s, evalRev a (b s) * evalRev a' (b' s) = (b s [] * b' s []) • (1 : T) := by
    intro s
    have e1 : evalRev a (b s) = b s [] • (1 : T) := by
      conv_lhs => rw [eq_single_nil_of_mem_wt_zero (hb.mem s)]
      rw [evalRev_single, List.reverse_nil, List.map_nil, List.prod_nil]
    have e2 : evalRev a' (b' s) = b' s [] • (1 : T) := by
      conv_lhs => rw [eq_single_nil_of_mem_wt_zero (hb.mem' s)]
      rw [evalRev_single, List.reverse_nil, List.map_nil, List.prod_nil]
    rw [e1, e2, smul_mul_assoc, one_mul, smul_smul]
  have h0 : (single [] 1 : List I →₀ k) ∈ wt k (0 : Multiset I) := single_mem_wt [] 1
  have hr := (mem_radical q C).mp (hb.expand _ h0) (single [] 1)
  rw [form_apply_nil, one_mul, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.finsetSum_apply, sub_eq_zero] at hr
  have h2 : ∑ s, b s [] * b' s [] = 1 := by
    rw [hr]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_apply, form_nil, one_mul, smul_eq_mul, mul_comm]
  unfold canonSum
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.sum_smul, h2, one_smul]

/-- The canonical element does not depend on the dual pair, if the radical acts by zero. -/
theorem canonSum_eq_of_isDualPair (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0) {ν : Multiset I} {n n' : ℕ}
    {b b' : Fin n → List I →₀ k} {d d' : Fin n' → List I →₀ k} (hb : IsDualPair q C ν b b')
    (hd : IsDualPair q C ν d d') : canonSum e₁ f₂ b b' = canonSum e₁ f₂ d d' := by
  have h := hb.sum_eq hd (revSandwich e₁ f₂ 1)
    (fun y _ hr x => by rw [revSandwich_apply, hr₁ y hr, zero_mul, zero_mul])
    (fun y x _ hr => by rw [revSandwich_apply, hr₂ x hr, mul_zero])
  unfold canonSum
  simpa only [revSandwich_apply, mul_one] using h

/-- Commutation of `e₂ i` with the canonical element of weight `i + ν`:
`e₂_i θ_{i+ν} - θ_{i+ν} e₂_i = e₁_i g₂_i θ_ν - θ_ν e₁_i g₂_i⁻¹`. -/
theorem e_mul_canonSum_cons (h₂ : IsPreRep (preDatum q R) e₂ f₂ g₂)
    (hee : ∀ i j, Commute (e₂ i) (e₁ j)) (hge : ∀ μ j, Commute (g₂ μ) (e₁ j))
    (hef : ∀ i j, Commute (e₁ i) (f₂ j)) (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0) {i : I} (hc : cst q C i ≠ 0) {ν : Multiset I}
    {n n' : ℕ} {b b' : Fin n → List I →₀ k} {d d' : Fin n' → List I →₀ k}
    (hb : IsDualPair q C (i ::ₘ ν) b b') (hd : IsDualPair q C ν d d') :
    e₂ i * canonSum e₁ f₂ b b' - canonSum e₁ f₂ b b' * e₂ i =
      e₁ i * g₂ (R.root i) * canonSum e₁ f₂ d d' -
        canonSum e₁ f₂ d d' * (e₁ i * g₂ (-R.root i)) := by
  -- the two sums over the dual pair of weight `i + ν`, moved to the pair of weight `ν`
  have hR := hb.sum_derR' hd hc (revSandwich e₁ f₂ (g₂ (R.root i)))
    (fun y _ hr x => by rw [revSandwich_apply, hr₁ y hr, zero_mul, zero_mul])
    (fun y x _ hr => by rw [revSandwich_apply, hr₂ x hr, mul_zero])
  have hL := hb.sum_derL' hd hc (revSandwich e₁ f₂ 1)
    (fun y _ hr x => by rw [revSandwich_apply, hr₁ y hr, zero_mul, zero_mul])
    (fun y x _ hr => by rw [revSandwich_apply, hr₂ x hr, mul_zero])
  simp only [revSandwich_apply, mul_one, evalRev_snocR, evalRev_consL] at hR hL
  -- termwise commutation
  have hterm : ∀ s, e₂ i * (evalRev e₁ (b s) * evalRev f₂ (b' s)) -
      evalRev e₁ (b s) * evalRev f₂ (b' s) * e₂ i =
      cst q C i • (evalRev e₁ (b s) * g₂ (R.root i) * evalRev f₂ (derR q C i (b' s)) -
        evalRev e₁ (b s) * evalRev f₂ (derL q C i (b' s)) * g₂ (-R.root i)) := by
    intro s
    have hcomm := commute_evalRev (fun j => hee i j) (b s)
    rw [← mul_assoc, hcomm.eq, mul_assoc, mul_assoc, ← mul_sub, e_mul_evalRev_f h₂,
      mul_smul_comm, mul_sub, mul_assoc, mul_assoc]
  have hg : ∀ t, Commute (g₂ (R.root i)) (evalRev e₁ (d t)) := fun t =>
    commute_evalRev (fun j => hge _ j) (d t)
  have he : ∀ t, Commute (e₁ i) (evalRev f₂ (d' t)) := fun t =>
    commute_evalRev (fun j => hef i j) (d' t)
  unfold canonSum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun s _ => hterm s, ← Finset.smul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hR, hL, smul_sub, smul_mul_assoc, smul_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul, one_smul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc (e₁ i), ← (hg t).eq]
    simp only [mul_assoc]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc (evalRev e₁ (d t)), (he t).eq]
    simp only [mul_assoc]

/-- Commutation of `f₁ i` with the canonical element of weight `i + ν`:
`θ_{i+ν} f₁_i - f₁_i θ_{i+ν} = θ_ν g₁_i f₂_i - g₁_i⁻¹ f₂_i θ_ν`. -/
theorem canonSum_cons_mul_f (h₁ : IsPreRep (preDatum q R) e₁ f₁ g₁)
    (hff : ∀ i j, Commute (f₁ i) (f₂ j)) (hgf : ∀ μ j, Commute (g₁ μ) (f₂ j))
    (hef : ∀ i j, Commute (e₁ i) (f₂ j)) (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0) {i : I} (hc : cst q C i ≠ 0) {ν : Multiset I}
    {n n' : ℕ} {b b' : Fin n → List I →₀ k} {d d' : Fin n' → List I →₀ k}
    (hb : IsDualPair q C (i ::ₘ ν) b b') (hd : IsDualPair q C ν d d') :
    canonSum e₁ f₂ b b' * f₁ i - f₁ i * canonSum e₁ f₂ b b' =
      canonSum e₁ f₂ d d' * (g₁ (R.root i) * f₂ i) -
        g₁ (-R.root i) * f₂ i * canonSum e₁ f₂ d d' := by
  have hL := hb.sum_derL hd hc (revSandwich e₁ f₂ (g₁ (R.root i)))
    (fun y _ hr x => by rw [revSandwich_apply, hr₁ y hr, zero_mul, zero_mul])
    (fun y x _ hr => by rw [revSandwich_apply, hr₂ x hr, mul_zero])
  have hR := hb.sum_derR hd hc (revSandwich e₁ f₂ 1)
    (fun y _ hr x => by rw [revSandwich_apply, hr₁ y hr, zero_mul, zero_mul])
    (fun y x _ hr => by rw [revSandwich_apply, hr₂ x hr, mul_zero])
  simp only [revSandwich_apply, mul_one, evalRev_snocR, evalRev_consL] at hR hL
  -- termwise commutation, from the commutator of `f₁ i` with a reversed word in the `e₁`
  have hterm : ∀ s, evalRev e₁ (b s) * evalRev f₂ (b' s) * f₁ i -
      f₁ i * (evalRev e₁ (b s) * evalRev f₂ (b' s)) =
      cst q C i • (evalRev e₁ (derL q C i (b s)) * g₁ (R.root i) * evalRev f₂ (b' s) -
        g₁ (-R.root i) * (evalRev e₁ (derR q C i (b s)) * evalRev f₂ (b' s))) := by
    intro s
    have hcomm := commute_evalRev (fun j => hff i j) (b' s)
    have hsw := e_mul_evalRev_f h₁.swap i (b s)
    rw [neg_neg] at hsw
    rw [mul_assoc, ← hcomm.eq, ← mul_assoc, ← mul_assoc, ← sub_mul, ← neg_sub, hsw,
      ← smul_neg, neg_sub, smul_mul_assoc, sub_mul, mul_assoc (g₁ (-R.root i))]
  have hg : ∀ t, Commute (g₁ (R.root i)) (evalRev f₂ (d' t)) := fun t =>
    commute_evalRev (fun j => hgf _ j) (d' t)
  have hf : ∀ t, Commute (evalRev e₁ (d t)) (f₂ i) := fun t =>
    (commute_evalRev (fun j => (hef j i).symm) (d t)).symm
  unfold canonSum
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun s _ => hterm s, ← Finset.smul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hR, hL, smul_sub, mul_smul_comm, smul_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul, one_smul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc (evalRev e₁ (d t)), ← mul_assoc (g₁ (R.root i)), (hg t).eq]
    simp only [mul_assoc]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc (evalRev e₁ (d t)), (hf t).eq]
    simp only [mul_assoc]

/-- `e₂ i` commutes with the canonical element of a weight that does not contain `i`. -/
theorem e_mul_canonSum_of_notMem (h₂ : IsPreRep (preDatum q R) e₂ f₂ g₂)
    (hee : ∀ i j, Commute (e₂ i) (e₁ j)) {i : I} {ν : Multiset I} (hi : i ∉ ν) {n : ℕ}
    {b b' : Fin n → List I →₀ k} (hb : IsDualPair q C ν b b') :
    e₂ i * canonSum e₁ f₂ b b' = canonSum e₁ f₂ b b' * e₂ i := by
  unfold canonSum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcomm := commute_evalRev (fun j => hee i j) (b s)
  have hz := e_mul_evalRev_f h₂ i (b' s)
  rw [derR_eq_zero_of_notMem q C (hb.mem' s) hi, derL_eq_zero_of_notMem q C (hb.mem' s) hi,
    map_zero, mul_zero, zero_mul, sub_zero, smul_zero, sub_eq_zero] at hz
  rw [← mul_assoc, hcomm.eq, mul_assoc, hz, mul_assoc]

/-- `f₁ i` commutes with the canonical element of a weight that does not contain `i`. -/
theorem canonSum_mul_f_of_notMem (h₁ : IsPreRep (preDatum q R) e₁ f₁ g₁)
    (hff : ∀ i j, Commute (f₁ i) (f₂ j)) {i : I} {ν : Multiset I} (hi : i ∉ ν) {n : ℕ}
    {b b' : Fin n → List I →₀ k} (hb : IsDualPair q C ν b b') :
    canonSum e₁ f₂ b b' * f₁ i = f₁ i * canonSum e₁ f₂ b b' := by
  unfold canonSum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcomm := commute_evalRev (fun j => hff i j) (b' s)
  have hz := e_mul_evalRev_f h₁.swap i (b s)
  rw [derR_eq_zero_of_notMem q C (hb.mem s) hi, derL_eq_zero_of_notMem q C (hb.mem s) hi,
    map_zero, mul_zero, zero_mul, sub_zero, smul_zero, sub_eq_zero] at hz
  rw [mul_assoc, ← hcomm.eq, ← mul_assoc, ← hz, mul_assoc]

end relations

section orthogonal

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- An orthogonal family of weight `ν` with nonzero norms that spans the weight space modulo the
radical forms a dual pair with the family of its multiples by the inverse norms. -/
theorem isDualPair_of_orthogonal {ν : Multiset I} {n : ℕ} {b : Fin n → List I →₀ k}
    {N : Fin n → k} (hb : ∀ s, b s ∈ wt k ν) (hN : ∀ s, N s ≠ 0)
    (horth : ∀ s t, form q C (b s) (b t) = if s = t then N s else 0)
    (hspan : ∀ x ∈ wt k ν, ∃ c : Fin n → k, x - ∑ s, c s • b s ∈ radical q C) :
    IsDualPair q C ν b fun s => (N s)⁻¹ • b s where
  mem := hb
  mem' s := Submodule.smul_mem _ _ (hb s)
  expand x hx := by
    obtain ⟨c, hc⟩ := hspan x hx
    have hcoef : ∀ t, form q C x ((N t)⁻¹ • b t) = c t := by
      intro t
      have h1 := (mem_radical q C).mp hc ((N t)⁻¹ • b t)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
      rw [h1, map_sum, LinearMap.sum_apply, Finset.sum_eq_single t]
      · simp only [map_smul, LinearMap.smul_apply, horth, if_pos, smul_eq_mul]
        rw [mul_left_comm, inv_mul_cancel₀ (hN t), mul_one]
      · intro s _ hst
        simp only [map_smul, LinearMap.smul_apply, horth, if_neg hst, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ t) h
    simp_rw [hcoef]
    exact hc
  expand' x hx := by
    obtain ⟨c, hc⟩ := hspan x hx
    have hcoef : ∀ t, form q C (b t) x • ((N t)⁻¹ • b t) = c t • b t := by
      intro t
      have h1 := (mem_radical q C).mp hc (b t)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
      have h2 : form q C x (b t) = c t * N t := by
        rw [h1, map_sum, LinearMap.sum_apply, Finset.sum_eq_single t]
        · simp only [map_smul, LinearMap.smul_apply, horth, if_pos, smul_eq_mul]
        · intro s _ hst
          simp only [map_smul, LinearMap.smul_apply, horth, if_neg hst, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ t) h
      rw [form_symm, h2, smul_smul, mul_assoc, mul_inv_cancel₀ (hN t), mul_one]
    simp_rw [hcoef]
    exact hc

end orthogonal

section quasi

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k]
  (q : kˣ) (C : CartanDatum I) {R : LatticeDatum C Λ} {T : Type*} [Ring T] [Algebra k T]
  {e₁ f₁ e₂ f₂ : I → T} {g₁ g₂ : Λ → T}

/-- The component of weight `ν` of the quasi-R-matrix attached to two families `a`, `a'`:
`(-1) ^ |ν| ∑ s, (b s)° (b' s)°` for a dual pair `b`, `b'` of weight `ν` of the form on words,
with the reverse evaluations at `a` and at `a'`. -/
noncomputable def quasiR (a a' : I → T) (ν : Multiset I) : T :=
  (-1 : k) ^ ν.card • canonSum a a' (exists_isDualPair q C (k := k) ν).choose_spec.choose
    (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose

variable {q C}

/-- The component of weight `ν` of the quasi-R-matrix can be computed with any dual pair, if the
radical acts by zero. -/
theorem quasiR_eq (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0) {ν : Multiset I} {n : ℕ}
    {b b' : Fin n → List I →₀ k} (hb : IsDualPair q C ν b b') :
    quasiR q C e₁ f₂ ν = (-1 : k) ^ ν.card • canonSum e₁ f₂ b b' := by
  unfold quasiR
  rw [canonSum_eq_of_isDualPair hr₁ hr₂
    (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec hb]

/-- The component of weight zero of the quasi-R-matrix is `1`. -/
theorem quasiR_zero (a a' : I → T) : quasiR q C a a' 0 = 1 := by
  unfold quasiR
  rw [canonSum_zero a a' (exists_isDualPair q C (k := k) 0).choose_spec.choose_spec.choose_spec,
    Multiset.card_zero, pow_zero, one_smul]

/-- Commutation of `e₂ i` with the components of the quasi-R-matrix:
`e₂_i Θ_{i+ν} - Θ_{i+ν} e₂_i = Θ_ν e₁_i g₂_i⁻¹ - e₁_i g₂_i Θ_ν`. -/
theorem e_mul_quasiR_cons (h₂ : IsPreRep (preDatum q R) e₂ f₂ g₂)
    (hee : ∀ i j, Commute (e₂ i) (e₁ j)) (hge : ∀ μ j, Commute (g₂ μ) (e₁ j))
    (hef : ∀ i j, Commute (e₁ i) (f₂ j)) (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0) {i : I} (hc : cst q C i ≠ 0)
    (ν : Multiset I) :
    e₂ i * quasiR q C e₁ f₂ (i ::ₘ ν) - quasiR q C e₁ f₂ (i ::ₘ ν) * e₂ i =
      quasiR q C e₁ f₂ ν * (e₁ i * g₂ (-R.root i)) -
        e₁ i * g₂ (R.root i) * quasiR q C e₁ f₂ ν := by
  obtain ⟨n, b, b', hb⟩ := exists_isDualPair q C (k := k) (i ::ₘ ν)
  obtain ⟨n', d, d', hd⟩ := exists_isDualPair q C (k := k) ν
  rw [quasiR_eq hr₁ hr₂ hb, quasiR_eq hr₁ hr₂ hd, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    e_mul_canonSum_cons h₂ hee hge hef hr₁ hr₂ hc hb hd, Multiset.card_cons, pow_succ,
    mul_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_one_smul, neg_sub]

/-- Commutation of `f₁ i` with the components of the quasi-R-matrix:
`Θ_{i+ν} f₁_i - f₁_i Θ_{i+ν} = g₁_i⁻¹ f₂_i Θ_ν - Θ_ν g₁_i f₂_i`. -/
theorem quasiR_cons_mul_f (h₁ : IsPreRep (preDatum q R) e₁ f₁ g₁)
    (hff : ∀ i j, Commute (f₁ i) (f₂ j)) (hgf : ∀ μ j, Commute (g₁ μ) (f₂ j))
    (hef : ∀ i j, Commute (e₁ i) (f₂ j)) (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0) {i : I} (hc : cst q C i ≠ 0)
    (ν : Multiset I) :
    quasiR q C e₁ f₂ (i ::ₘ ν) * f₁ i - f₁ i * quasiR q C e₁ f₂ (i ::ₘ ν) =
      g₁ (-R.root i) * f₂ i * quasiR q C e₁ f₂ ν -
        quasiR q C e₁ f₂ ν * (g₁ (R.root i) * f₂ i) := by
  obtain ⟨n, b, b', hb⟩ := exists_isDualPair q C (k := k) (i ::ₘ ν)
  obtain ⟨n', d, d', hd⟩ := exists_isDualPair q C (k := k) ν
  rw [quasiR_eq hr₁ hr₂ hb, quasiR_eq hr₁ hr₂ hd, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    canonSum_cons_mul_f h₁ hff hgf hef hr₁ hr₂ hc hb hd, Multiset.card_cons, pow_succ,
    mul_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_one_smul, neg_sub]

/-- `e₂ i` commutes with the components of the quasi-R-matrix whose weight does not contain
`i`. -/
theorem e_mul_quasiR_of_notMem (h₂ : IsPreRep (preDatum q R) e₂ f₂ g₂)
    (hee : ∀ i j, Commute (e₂ i) (e₁ j)) {i : I} {ν : Multiset I} (hi : i ∉ ν) :
    e₂ i * quasiR q C e₁ f₂ ν = quasiR q C e₁ f₂ ν * e₂ i := by
  unfold quasiR
  rw [mul_smul_comm, smul_mul_assoc, e_mul_canonSum_of_notMem h₂ hee hi
    (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec]

/-- `f₁ i` commutes with the components of the quasi-R-matrix whose weight does not contain
`i`. -/
theorem quasiR_mul_f_of_notMem (h₁ : IsPreRep (preDatum q R) e₁ f₁ g₁)
    (hff : ∀ i j, Commute (f₁ i) (f₂ j)) {i : I} {ν : Multiset I} (hi : i ∉ ν) :
    quasiR q C e₁ f₂ ν * f₁ i = f₁ i * quasiR q C e₁ f₂ ν := by
  unfold quasiR
  rw [mul_smul_comm, smul_mul_assoc, canonSum_mul_f_of_notMem h₁ hff hi
    (exists_isDualPair q C (k := k) ν).choose_spec.choose_spec.choose_spec]

/-- The component of weight `ν` of the quasi-R-matrix in an orthogonal family: if `b` is an
orthogonal family of weight `ν` with nonzero norms `N s` that spans the weight space modulo the
radical, then `Θ_ν = (-1) ^ |ν| ∑ s, (N s)⁻¹ (b s)° (b s)°`. -/
theorem quasiR_eq_of_orthogonal (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0)
    {ν : Multiset I} {n : ℕ} {b : Fin n → List I →₀ k} {N : Fin n → k}
    (hb : ∀ s, b s ∈ wt k ν) (hN : ∀ s, N s ≠ 0)
    (horth : ∀ s t, form q C (b s) (b t) = if s = t then N s else 0)
    (hspan : ∀ x ∈ wt k ν, ∃ c : Fin n → k, x - ∑ s, c s • b s ∈ radical q C) :
    quasiR q C e₁ f₂ ν =
      (-1 : k) ^ ν.card • ∑ s, (N s)⁻¹ • (evalRev e₁ (b s) * evalRev f₂ (b s)) := by
  rw [quasiR_eq hr₁ hr₂ (isDualPair_of_orthogonal hb hN horth hspan)]
  unfold canonSum
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, mul_smul_comm]

/-- Algebra maps commute with the components of the quasi-R-matrix. -/
theorem map_quasiR {T' : Type*} [Ring T'] [Algebra k T'] (f : T →ₐ[k] T') (a a' : I → T)
    (ν : Multiset I) :
    f (quasiR q C a a' ν) = quasiR q C (fun i => f (a i)) (fun i => f (a' i)) ν := by
  unfold quasiR
  rw [map_smul, map_canonSum]

/-- The component of weight `ν` of the quasi-R-matrix of two families that commute with each
other does not depend on the order of the families, if the radical acts by zero. -/
theorem quasiR_comm {a a' : I → T} (hcomm : ∀ i j, Commute (a i) (a' j))
    (hr : ∀ y ∈ radical q C, evalRev a y = 0) (hr' : ∀ x ∈ radical q C, evalRev a' x = 0)
    (ν : Multiset I) : quasiR q C a a' ν = quasiR q C a' a ν := by
  obtain ⟨n, b, b', hb⟩ := exists_isDualPair q C (k := k) ν
  rw [quasiR_eq hr hr' hb, quasiR_eq hr' hr hb.symm]
  unfold canonSum
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (commute_evalRev (fun j => (commute_evalRev (fun i => (hcomm i j).symm) (b s)).symm)
    (b' s)).eq

end quasi

section level

variable {I : Type*} [Finite I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*}
  [Field k] (q : kˣ) (C : CartanDatum I) {R : LatticeDatum C Λ} {T : Type*} [Ring T] [Algebra k T]
  {e₁ f₁ e₂ f₂ : I → T} {g₁ g₂ : Λ → T}

/-- The part of degree `m` of the quasi-R-matrix: the sum of its components over the weights
with `m` letters. -/
noncomputable def quasiLevel (a a' : I → T) (m : ℕ) : T :=
  ∑ ν ∈ level I m, quasiR q C a a' ν

variable {q C}

/-- The part of degree zero of the quasi-R-matrix is `1`. -/
theorem quasiLevel_zero (a a' : I → T) : quasiLevel q C a a' 0 = 1 := by
  unfold quasiLevel
  rw [level_zero, Finset.sum_singleton, quasiR_zero]

/-- Commutation of `e₂ i` with the parts of the quasi-R-matrix:
`e₂_i Θ⁽ᵐ⁺¹⁾ - Θ⁽ᵐ⁺¹⁾ e₂_i = Θ⁽ᵐ⁾ e₁_i g₂_i⁻¹ - e₁_i g₂_i Θ⁽ᵐ⁾`. -/
theorem e_mul_quasiLevel_succ (h₂ : IsPreRep (preDatum q R) e₂ f₂ g₂)
    (hee : ∀ i j, Commute (e₂ i) (e₁ j)) (hge : ∀ μ j, Commute (g₂ μ) (e₁ j))
    (hef : ∀ i j, Commute (e₁ i) (f₂ j)) (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0) {i : I} (hc : cst q C i ≠ 0) (m : ℕ) :
    e₂ i * quasiLevel q C e₁ f₂ (m + 1) - quasiLevel q C e₁ f₂ (m + 1) * e₂ i =
      quasiLevel q C e₁ f₂ m * (e₁ i * g₂ (-R.root i)) -
        e₁ i * g₂ (R.root i) * quasiLevel q C e₁ f₂ m := by
  unfold quasiLevel
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← sum_level_succ i m]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hi
  · have h := e_mul_quasiR_cons h₂ hee hge hef hr₁ hr₂ hc (ν.erase i)
    rwa [Multiset.cons_erase hi] at h
  · rw [e_mul_quasiR_of_notMem h₂ hee hi, sub_self]

/-- Commutation of `f₁ i` with the parts of the quasi-R-matrix:
`Θ⁽ᵐ⁺¹⁾ f₁_i - f₁_i Θ⁽ᵐ⁺¹⁾ = g₁_i⁻¹ f₂_i Θ⁽ᵐ⁾ - Θ⁽ᵐ⁾ g₁_i f₂_i`. -/
theorem quasiLevel_succ_mul_f (h₁ : IsPreRep (preDatum q R) e₁ f₁ g₁)
    (hff : ∀ i j, Commute (f₁ i) (f₂ j)) (hgf : ∀ μ j, Commute (g₁ μ) (f₂ j))
    (hef : ∀ i j, Commute (e₁ i) (f₂ j)) (hr₁ : ∀ y ∈ radical q C, evalRev e₁ y = 0)
    (hr₂ : ∀ x ∈ radical q C, evalRev f₂ x = 0) {i : I} (hc : cst q C i ≠ 0) (m : ℕ) :
    quasiLevel q C e₁ f₂ (m + 1) * f₁ i - f₁ i * quasiLevel q C e₁ f₂ (m + 1) =
      g₁ (-R.root i) * f₂ i * quasiLevel q C e₁ f₂ m -
        quasiLevel q C e₁ f₂ m * (g₁ (R.root i) * f₂ i) := by
  unfold quasiLevel
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← sum_level_succ i m]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs with hi
  · have h := quasiR_cons_mul_f h₁ hff hgf hef hr₁ hr₂ hc (ν.erase i)
    rwa [Multiset.cons_erase hi] at h
  · rw [quasiR_mul_f_of_notMem h₁ hff hi, sub_self]

/-- Algebra maps commute with the parts of the quasi-R-matrix. -/
theorem map_quasiLevel {T' : Type*} [Ring T'] [Algebra k T'] (f : T →ₐ[k] T') (a a' : I → T)
    (m : ℕ) :
    f (quasiLevel q C a a' m) = quasiLevel q C (fun i => f (a i)) (fun i => f (a' i)) m := by
  unfold quasiLevel
  rw [map_sum]
  exact Finset.sum_congr rfl fun ν _ => map_quasiR f a a' ν

/-- The part of degree `m` of the quasi-R-matrix of two families that commute with each other
does not depend on the order of the families, if the radical acts by zero. -/
theorem quasiLevel_comm {a a' : I → T} (hcomm : ∀ i j, Commute (a i) (a' j))
    (hr : ∀ y ∈ radical q C, evalRev a y = 0) (hr' : ∀ x ∈ radical q C, evalRev a' x = 0)
    (m : ℕ) : quasiLevel q C a a' m = quasiLevel q C a' a m := by
  unfold quasiLevel
  exact Finset.sum_congr rfl fun ν _ => quasiR_comm hcomm hr hr' ν

end level

end Words

end QuantumGroup
