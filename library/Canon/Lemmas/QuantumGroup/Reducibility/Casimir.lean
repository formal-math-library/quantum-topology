/-
The quantum Casimir element of a quantised enveloping algebra.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.Ideal.Span

/-!
# The quantum Casimir element

Let `e f : I → A`, `g : Λ → A` be families in an algebra that satisfy the relations of
`U_q(𝔤)` other than the Serre relations, and assume that the radical of the form on words acts
by zero, both through the `e`s and through the elements `f_j g_j` (`g_j = g (root j)`).

For a weight `ν` and families `b`, `b'` of elements of weight `ν` that are dual to each other
modulo the radical (`Words.IsDualPair`), the element
`∑ s, evalRev (f g) (b s) * eval e (b' s)` does not depend on the choice; it is the component of
weight `ν` of the quantum Casimir element (Lusztig, *Introduction to quantum groups*, 6.1).
We prove the termwise commutation formulas of these components with `e_i`, `f_i` and `g μ`
(`e_mul_pairSum_cons`, `pairSum_mul_f_cons`, `g_mul_pairSum`), and sum them over the weights
with fewer than `M` letters (`casimirSum`).  The partial sums `S_M` satisfy, without any
nilpotency assumption, the telescoped identities

`g μ S_M = S_M g μ`, `e_i S_{M+1} = g_i ^ 2 S_M e_i + (top level)`,
`S_{M+1} f_i = f_i S_M g_i ^ 2 + (top level)`, `S_{M+1} - 1 ∈ ∑ A e_j`

(`g_mul_casimirSum`, `e_mul_casimirSum_succ`, `casimirSum_succ_mul_f`,
`casimirSum_succ_sub_one_mem`), in which the terms of the top level contain a word of length `M`
in the `e`s.  If all long words in the `e`s vanish, `Ω = S_M` for `M` large is an element with

`g μ Ω = Ω g μ`, `e_i Ω = g_i ^ 2 Ω e_i`, `Ω f_i = f_i Ω g_i ^ 2`, `Ω - 1 ∈ ∑ A e_j`

(`exists_casimir`).
-/

namespace QuantumGroup

namespace Words

open Finsupp Triangular

section dual

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- Two finite families `b`, `b'` of elements of weight `ν` that are dual to each other for the
form, modulo its radical: every `x` of weight `ν` is congruent modulo the radical to
`∑ s, (x, b' s) b s` and to `∑ s, (b s, x) b' s`. -/
structure IsDualPair (ν : Multiset I) {n : ℕ} (b b' : Fin n → List I →₀ k) : Prop where
  /-- The elements of the first family have weight `ν`. -/
  mem : ∀ s, b s ∈ wt k ν
  /-- The elements of the second family have weight `ν`. -/
  mem' : ∀ s, b' s ∈ wt k ν
  /-- Expansion in the first family. -/
  expand : ∀ x ∈ wt k ν, x - ∑ s, form q C x (b' s) • b s ∈ radical q C
  /-- Expansion in the second family. -/
  expand' : ∀ x ∈ wt k ν, x - ∑ s, form q C (b s) x • b' s ∈ radical q C

/-- Every weight has a dual pair of families. -/
theorem exists_isDualPair (ν : Multiset I) :
    ∃ (n : ℕ) (b b' : Fin n → List I →₀ k), IsDualPair q C ν b b' := by
  obtain ⟨n, b, b', h1, h2, h3, h4⟩ := exists_dual_families q C (k := k) ν
  exact ⟨n, b, b', h1, h2, h3, h4⟩

variable {q C}

/-- The two families of a dual pair can be exchanged. -/
theorem IsDualPair.symm {ν : Multiset I} {n : ℕ} {b b' : Fin n → List I →₀ k}
    (h : IsDualPair q C ν b b') : IsDualPair q C ν b' b where
  mem := h.mem'
  mem' := h.mem
  expand x hx := by
    simp_rw [form_symm q C x]
    exact h.expand' x hx
  expand' x hx := by
    simp_rw [form_symm q C _ x]
    exact h.expand x hx

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- Transport of the canonical element of the form along a pair of adjoint maps: if `D` maps
weight `ν` to weight `ν'`, `T` maps weight `ν'` to weight `ν` and `(D y, x) = (y, T x)`, then
`∑ s, B (D (b s)) (b' s) = ∑ t, B (d t) (T (d' t))` for dual pairs `(b, b')` of weight `ν` and
`(d, d')` of weight `ν'` and every bilinear map `B` that kills the radical in each variable. -/
theorem IsDualPair.sum_adjoint {ν ν' : Multiset I} {n n' : ℕ} {b b' : Fin n → List I →₀ k}
    {d d' : Fin n' → List I →₀ k} (hb : IsDualPair q C ν b b') (hd : IsDualPair q C ν' d d')
    {D T : (List I →₀ k) →ₗ[k] (List I →₀ k)} (hD : ∀ x ∈ wt k ν, D x ∈ wt k ν')
    (hT : ∀ x ∈ wt k ν', T x ∈ wt k ν) (hDT : ∀ y x, form q C (D y) x = form q C y (T x))
    (B : (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] M)
    (hB : ∀ y ∈ wt k ν', y ∈ radical q C → ∀ x, B y x = 0)
    (hB' : ∀ y, ∀ x ∈ wt k ν, x ∈ radical q C → B y x = 0) :
    ∑ s, B (D (b s)) (b' s) = ∑ t, B (d t) (T (d' t)) := by
  have h1 : ∀ s, B (D (b s)) (b' s) = ∑ t, form q C (b s) (T (d' t)) • B (d t) (b' s) := by
    intro s
    have hmem := hD _ (hb.mem s)
    have hz := hB _ (Submodule.sub_mem _ hmem (Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (hd.mem t))) (hd.expand _ hmem) (b' s)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
    rw [hz, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, LinearMap.smul_apply, hDT]
  have h2 : ∀ t, B (d t) (T (d' t)) = ∑ s, form q C (b s) (T (d' t)) • B (d t) (b' s) := by
    intro t
    have hmem := hT _ (hd.mem' t)
    have hz := hB' (d t) _ (Submodule.sub_mem _ hmem (Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (hb.mem' s))) (hb.expand' _ hmem)
    rw [map_sub, sub_eq_zero] at hz
    rw [hz, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- The canonical element does not depend on the dual pair. -/
theorem IsDualPair.sum_eq {ν : Multiset I} {n n' : ℕ} {b b' : Fin n → List I →₀ k}
    {d d' : Fin n' → List I →₀ k} (hb : IsDualPair q C ν b b') (hd : IsDualPair q C ν d d')
    (B : (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] M)
    (hB : ∀ y ∈ wt k ν, y ∈ radical q C → ∀ x, B y x = 0)
    (hB' : ∀ y, ∀ x ∈ wt k ν, x ∈ radical q C → B y x = 0) :
    ∑ s, B (b s) (b' s) = ∑ t, B (d t) (d' t) :=
  hb.sum_adjoint hd (D := LinearMap.id) (T := LinearMap.id) (fun _ hx => hx) (fun _ hx => hx)
    (fun _ _ => rfl) B hB hB'

/-- The canonical element of weight `i + ν` with `derR i` applied in the first variable. -/
theorem IsDualPair.sum_derR {i : I} {ν : Multiset I} {n n' : ℕ} {b b' : Fin n → List I →₀ k}
    {d d' : Fin n' → List I →₀ k} (hb : IsDualPair q C (i ::ₘ ν) b b')
    (hd : IsDualPair q C ν d d') (hc : cst q C i ≠ 0)
    (B : (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] M)
    (hB : ∀ y ∈ wt k ν, y ∈ radical q C → ∀ x, B y x = 0)
    (hB' : ∀ y, ∀ x ∈ wt k (i ::ₘ ν), x ∈ radical q C → B y x = 0) :
    ∑ s, B (derR q C i (b s)) (b' s) = (cst q C i)⁻¹ • ∑ t, B (d t) (snocR i (d' t)) := by
  rw [hb.sum_adjoint hd (D := derR q C i) (T := (cst q C i)⁻¹ • snocR i)
    (fun x hx => derR_mem_wt q C hx)
    (fun x hx => Submodule.smul_mem _ _ (snocR_mem_wt hx i)) ?_ B hB hB', Finset.smul_sum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [LinearMap.smul_apply, map_smul]
  · intro y x
    rw [LinearMap.smul_apply, map_smul, form_apply_snocR, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]

/-- The canonical element of weight `i + ν` with `derL i` applied in the first variable. -/
theorem IsDualPair.sum_derL {i : I} {ν : Multiset I} {n n' : ℕ} {b b' : Fin n → List I →₀ k}
    {d d' : Fin n' → List I →₀ k} (hb : IsDualPair q C (i ::ₘ ν) b b')
    (hd : IsDualPair q C ν d d') (hc : cst q C i ≠ 0)
    (B : (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] M)
    (hB : ∀ y ∈ wt k ν, y ∈ radical q C → ∀ x, B y x = 0)
    (hB' : ∀ y, ∀ x ∈ wt k (i ::ₘ ν), x ∈ radical q C → B y x = 0) :
    ∑ s, B (derL q C i (b s)) (b' s) = (cst q C i)⁻¹ • ∑ t, B (d t) (consL i (d' t)) := by
  rw [hb.sum_adjoint hd (D := derL q C i) (T := (cst q C i)⁻¹ • consL i)
    (fun x hx => derL_mem_wt q C hx)
    (fun x hx => Submodule.smul_mem _ _ (consL_mem_wt hx i)) ?_ B hB hB', Finset.smul_sum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [LinearMap.smul_apply, map_smul]
  · intro y x
    rw [LinearMap.smul_apply, map_smul, form_apply_consL, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]

/-- The canonical element of weight `i + ν` with `derR i` applied in the second variable. -/
theorem IsDualPair.sum_derR' {i : I} {ν : Multiset I} {n n' : ℕ} {b b' : Fin n → List I →₀ k}
    {d d' : Fin n' → List I →₀ k} (hb : IsDualPair q C (i ::ₘ ν) b b')
    (hd : IsDualPair q C ν d d') (hc : cst q C i ≠ 0)
    (B : (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] M)
    (hB : ∀ y ∈ wt k (i ::ₘ ν), y ∈ radical q C → ∀ x, B y x = 0)
    (hB' : ∀ y, ∀ x ∈ wt k ν, x ∈ radical q C → B y x = 0) :
    ∑ s, B (b s) (derR q C i (b' s)) = (cst q C i)⁻¹ • ∑ t, B (snocR i (d t)) (d' t) :=
  hb.symm.sum_derR hd.symm hc B.flip (fun y hy hr x => hB' x y hy hr)
    (fun y x hx hr => hB x hx hr y)

/-- The canonical element of weight `i + ν` with `derL i` applied in the second variable. -/
theorem IsDualPair.sum_derL' {i : I} {ν : Multiset I} {n n' : ℕ} {b b' : Fin n → List I →₀ k}
    {d d' : Fin n' → List I →₀ k} (hb : IsDualPair q C (i ::ₘ ν) b b')
    (hd : IsDualPair q C ν d d') (hc : cst q C i ≠ 0)
    (B : (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] M)
    (hB : ∀ y ∈ wt k (i ::ₘ ν), y ∈ radical q C → ∀ x, B y x = 0)
    (hB' : ∀ y, ∀ x ∈ wt k ν, x ∈ radical q C → B y x = 0) :
    ∑ s, B (b s) (derL q C i (b' s)) = (cst q C i)⁻¹ • ∑ t, B (consL i (d t)) (d' t) :=
  hb.symm.sum_derL hd.symm hc B.flip (fun y hy hr x => hB' x y hy hr)
    (fun y x hx hr => hB x hx hr y)

end dual

section pairSum

variable {I : Type*} {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- The bilinear map `(y, x) ↦ y° z x⁺` on linear combinations of words, where `y°` is the
reverse evaluation of `y` at the family `a` and `x⁺` the evaluation of `x` at `a'`. -/
noncomputable def sandwich (a a' : I → A) (z : A) :
    (List I →₀ k) →ₗ[k] (List I →₀ k) →ₗ[k] A :=
  LinearMap.mk₂ k (fun y x => evalRev a y * z * eval a' x)
    (fun y₁ y₂ x => by simp only [map_add, add_mul])
    (fun c y x => by simp only [map_smul, smul_mul_assoc])
    (fun y x₁ x₂ => by simp only [map_add, mul_add])
    (fun c y x => by simp only [map_smul, mul_smul_comm])

/-- The value of the bilinear map `sandwich`. -/
theorem sandwich_apply (a a' : I → A) (z : A) (y x : List I →₀ k) :
    sandwich a a' z y x = evalRev a y * z * eval a' x :=
  rfl

/-- The sum `∑ s, (b s)° z (b' s)⁺` attached to two families of linear combinations of words;
for a dual pair of weight `ν` and `z = 1` this is the component of weight `ν` of the Casimir
element. -/
noncomputable def pairSum (a a' : I → A) (z : A) {n : ℕ} (b b' : Fin n → List I →₀ k) : A :=
  ∑ s, evalRev a (b s) * z * eval a' (b' s)

/-- An element of weight zero is a multiple of the empty word. -/
theorem eq_single_nil_of_mem_wt_zero {x : List I →₀ k} (hx : x ∈ wt k (0 : Multiset I)) :
    x = single [] (x []) := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain rfl : w = [] := (Multiset.coe_eq_zero w).mp hw
    simp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Finsupp.add_apply, Finsupp.single_add, ← hx, ← hy]
  | smul c x _ hx =>
    rw [Finsupp.smul_apply, smul_eq_mul, ← Finsupp.smul_single', ← hx]

/-- Words that are long enough to act by zero: the evaluation vanishes on their span. -/
theorem eval_eq_zero_of_card_le {a : I → A} {N : ℕ}
    (hN : ∀ w : List I, N ≤ w.length → (w.map a).prod = 0) {ν : Multiset I} (hν : N ≤ ν.card)
    {x : List I →₀ k} (hx : x ∈ wt k ν) : eval a x = 0 := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain rfl : (w : Multiset I) = ν := hw
    rw [eval_single, hN w (by simpa using hν), smul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- A nonempty product of members of a family lies in the left ideal that the family spans. -/
theorem prod_map_mem_span (a : I → A) {w : List I} (hw : w ≠ []) :
    (w.map a).prod ∈ Ideal.span (Set.range a) := by
  induction w with
  | nil => exact absurd rfl hw
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hw' : w = []
    · subst hw'
      rw [List.map_nil, List.prod_nil, mul_one]
      exact Ideal.subset_span ⟨j, rfl⟩
    · exact Ideal.mul_mem_left _ _ (ih hw')

/-- The evaluation of an element of nonzero weight lies in the left ideal spanned by the
family. -/
theorem eval_mem_span (a : I → A) {ν : Multiset I} (hν : ν ≠ 0) {x : List I →₀ k}
    (hx : x ∈ wt k ν) : eval a x ∈ Ideal.span (Set.range a) := by
  unfold wt at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain rfl : (w : Multiset I) = ν := hw
    have hw' : w ≠ [] := fun hnil => hν (by rw [hnil]; rfl)
    rw [eval_single, one_smul]
    exact prod_map_mem_span a hw'
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul, ← algebraMap_smul A c (eval a x)]
    exact Submodule.smul_mem _ _ hx

end pairSum

section termwise

variable {I : Type*} [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k]
  {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {A : Type*} [Ring A] [Algebra k A]
  {e f : I → A} {g : Λ → A}

/-- The component of weight zero of the Casimir element is `1`. -/
theorem pairSum_zero (a a' : I → A) {n : ℕ} {b b' : Fin n → List I →₀ k}
    (hb : IsDualPair q C 0 b b') : pairSum a a' 1 b b' = 1 := by
  have h1 : ∀ s, evalRev a (b s) * 1 * eval a' (b' s) = (b s [] * b' s []) • (1 : A) := by
    intro s
    have e1 : evalRev a (b s) = b s [] • (1 : A) := by
      conv_lhs => rw [eq_single_nil_of_mem_wt_zero (hb.mem s)]
      rw [evalRev_single, List.reverse_nil, List.map_nil, List.prod_nil]
    have e2 : eval a' (b' s) = b' s [] • (1 : A) := by
      conv_lhs => rw [eq_single_nil_of_mem_wt_zero (hb.mem' s)]
      rw [eval_single, List.map_nil, List.prod_nil]
    rw [e1, e2, mul_one, smul_mul_assoc, one_mul, smul_smul]
  have h0 : (single [] 1 : List I →₀ k) ∈ wt k (0 : Multiset I) := single_mem_wt [] 1
  have hr := (mem_radical q C).mp (hb.expand _ h0) (single [] 1)
  rw [form_apply_nil, one_mul, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.finsetSum_apply, sub_eq_zero] at hr
  have h2 : ∑ s, b s [] * b' s [] = 1 := by
    rw [hr]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_apply, form_nil, one_mul, smul_eq_mul, mul_comm]
  unfold pairSum
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.sum_smul, h2, one_smul]

variable (h : IsPreRep (preDatum q R) e f g)
include h

/-- The components of the Casimir element commute with the group-like elements. -/
theorem g_mul_pairSum (μ : Λ) {ν : Multiset I} {n : ℕ} {b b' : Fin n → List I →₀ k}
    (hb : IsDualPair q C ν b b') :
    g μ * pairSum (fun j => f j * g (R.root j)) e 1 b b' =
      pairSum (fun j => f j * g (R.root j)) e 1 b b' * g μ := by
  unfold pairSum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_one, ← mul_assoc, g_mul_evalRev_fg_of_mem_wt h μ (hb.mem s), smul_mul_assoc, mul_assoc,
    g_mul_eval_e_of_mem_wt h μ (hb.mem' s), mul_smul_comm, smul_smul, ← Units.val_mul,
    ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul, mul_assoc]

/-- Commutation of `e_i` with a component of the Casimir element whose weight does not contain
`i`. -/
theorem e_mul_pairSum_of_notMem {i : I} {ν : Multiset I} (hi : i ∉ ν) {n : ℕ}
    {b b' : Fin n → List I →₀ k} (hb : IsDualPair q C ν b b') :
    e i * pairSum (fun j => f j * g (R.root j)) e 1 b b' =
      ((q ^ (-pairM C i ν) : kˣ) : k) • pairSum (fun j => f j * g (R.root j)) e (e i) b b' := by
  unfold pairSum
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_one, ← mul_assoc, e_mul_evalRev_fg_of_mem_wt h i (hb.mem s),
    derR_eq_zero_of_notMem q C (hb.mem s) hi, derL_eq_zero_of_notMem q C (hb.mem s) hi]
  simp only [map_zero, mul_zero, smul_zero, sub_zero, add_zero, smul_mul_assoc]

/-- Multiplication of a component of the Casimir element whose weight does not contain `i` by
`f_i`. -/
theorem pairSum_mul_f_of_notMem {i : I} {ν : Multiset I} (hi : i ∉ ν) {n : ℕ}
    {b b' : Fin n → List I →₀ k} (hb : IsDualPair q C ν b b') :
    pairSum (fun j => f j * g (R.root j)) e 1 b b' * f i =
      pairSum (fun j => f j * g (R.root j)) e (f i) b b' := by
  unfold pairSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 := eval_e_mul_f h i (b' s)
  rw [derR_eq_zero_of_notMem q C (hb.mem' s) hi, derL_eq_zero_of_notMem q C (hb.mem' s) hi,
    map_zero, zero_mul, mul_zero, sub_zero, smul_zero, sub_eq_zero] at h1
  rw [mul_one, mul_assoc, h1, mul_assoc]

/-- Commutation of `e_i` with the component of weight `i + ν` of the Casimir element, in terms
of the component of weight `ν`. -/
theorem e_mul_pairSum_cons
    (hre : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C → eval e x = 0)
    (hrf : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C →
      evalRev (fun j => f j * g (R.root j)) x = 0)
    {i : I} (hc : cst q C i ≠ 0) {ν : Multiset I} {n n' : ℕ}
    {b b' : Fin n → List I →₀ k} {d d' : Fin n' → List I →₀ k}
    (hb : IsDualPair q C (i ::ₘ ν) b b') (hd : IsDualPair q C ν d d') :
    e i * pairSum (fun j => f j * g (R.root j)) e 1 b b' =
      ((q ^ (-pairM C i (i ::ₘ ν)) : kˣ) : k) •
          pairSum (fun j => f j * g (R.root j)) e (e i) b b' +
        g (R.root i) * g (R.root i) * pairSum (fun j => f j * g (R.root j)) e 1 d d' * e i -
      ((q ^ (-pairM C i ν) : kˣ) : k) • pairSum (fun j => f j * g (R.root j)) e (e i) d d' := by
  have hB : ∀ y ∈ wt k ν, y ∈ radical q C → ∀ x,
      sandwich (fun j => f j * g (R.root j)) e 1 y x = 0 := fun y hy hr x => by
    rw [sandwich_apply, hrf ν y hy hr, zero_mul, zero_mul]
  have hB' : ∀ y, ∀ x ∈ wt k (i ::ₘ ν), x ∈ radical q C →
      sandwich (fun j => f j * g (R.root j)) e 1 y x = 0 := fun y x hx hr => by
    rw [sandwich_apply, hre _ x hx hr, mul_zero]
  have hR := hb.sum_derR hd hc (sandwich (fun j => f j * g (R.root j)) e 1) hB hB'
  have hL := hb.sum_derL hd hc (sandwich (fun j => f j * g (R.root j)) e 1) hB hB'
  simp only [sandwich_apply, mul_one, eval_snocR, eval_consL] at hR hL
  have hY : ∑ t, evalRev (fun j => f j * g (R.root j)) (d t) * (eval e (d' t) * e i) =
      pairSum (fun j => f j * g (R.root j)) e 1 d d' * e i := by
    unfold pairSum
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [mul_one, mul_assoc]
  have hZ : ∑ t, evalRev (fun j => f j * g (R.root j)) (d t) * (e i * eval e (d' t)) =
      pairSum (fun j => f j * g (R.root j)) e (e i) d d' :=
    Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [hY] at hR
  rw [hZ] at hL
  have hp : C.pairing i i - pairM C i (i ::ₘ ν) = -pairM C i ν := by
    simp [pairM]
  have key : ∀ s, e i * (evalRev (fun j => f j * g (R.root j)) (b s) * 1 * eval e (b' s)) =
      ((q ^ (-pairM C i (i ::ₘ ν)) : kˣ) : k) •
          (evalRev (fun j => f j * g (R.root j)) (b s) * e i * eval e (b' s)) +
        cst q C i • (g (R.root i) * g (R.root i) *
          (evalRev (fun j => f j * g (R.root j)) (derR q C i (b s)) * eval e (b' s))) -
        (cst q C i * ((q ^ (-pairM C i ν) : kˣ) : k)) •
          (evalRev (fun j => f j * g (R.root j)) (derL q C i (b s)) * eval e (b' s)) := by
    intro s
    rw [mul_one, ← mul_assoc, e_mul_evalRev_fg_of_mem_wt h i (hb.mem s), hp]
    simp only [add_mul, smul_mul_assoc, sub_mul, smul_sub, mul_assoc, smul_smul]
    abel
  have hsum : e i * pairSum (fun j => f j * g (R.root j)) e 1 b b' =
      ((q ^ (-pairM C i (i ::ₘ ν)) : kˣ) : k) •
          pairSum (fun j => f j * g (R.root j)) e (e i) b b' +
        cst q C i • (g (R.root i) * g (R.root i) *
          ∑ s, evalRev (fun j => f j * g (R.root j)) (derR q C i (b s)) * eval e (b' s)) -
        (cst q C i * ((q ^ (-pairM C i ν) : kˣ) : k)) •
          ∑ s, evalRev (fun j => f j * g (R.root j)) (derL q C i (b s)) * eval e (b' s) := by
    unfold pairSum
    rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => key s, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
      ← Finset.mul_sum]
  rw [hsum, hR, hL, mul_smul_comm, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    mul_right_comm, mul_inv_cancel₀ hc, one_mul, mul_assoc (g (R.root i) * g (R.root i))]

/-- Multiplication of the component of weight `i + ν` of the Casimir element by `f_i`, in terms
of the component of weight `ν`. -/
theorem pairSum_mul_f_cons
    (hre : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C → eval e x = 0)
    (hrf : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C →
      evalRev (fun j => f j * g (R.root j)) x = 0)
    {i : I} (hc : cst q C i ≠ 0) {ν : Multiset I} {n n' : ℕ}
    {b b' : Fin n → List I →₀ k} {d d' : Fin n' → List I →₀ k}
    (hb : IsDualPair q C (i ::ₘ ν) b b') (hd : IsDualPair q C ν d d') :
    pairSum (fun j => f j * g (R.root j)) e 1 b b' * f i =
      pairSum (fun j => f j * g (R.root j)) e (f i) b b' +
        f i * pairSum (fun j => f j * g (R.root j)) e 1 d d' * (g (R.root i) * g (R.root i)) -
      pairSum (fun j => f j * g (R.root j)) e (f i) d d' := by
  have hB : ∀ z : A, ∀ y ∈ wt k (i ::ₘ ν), y ∈ radical q C → ∀ x,
      sandwich (fun j => f j * g (R.root j)) e z y x = 0 := fun z y hy hr x => by
    rw [sandwich_apply, hrf _ y hy hr, zero_mul, zero_mul]
  have hB' : ∀ z : A, ∀ y, ∀ x ∈ wt k ν, x ∈ radical q C →
      sandwich (fun j => f j * g (R.root j)) e z y x = 0 := fun z y x hx hr => by
    rw [sandwich_apply, hre _ x hx hr, mul_zero]
  have hR := hb.sum_derR' hd hc (sandwich (fun j => f j * g (R.root j)) e 1) (hB 1) (hB' 1)
  have hL := hb.sum_derL' hd hc (sandwich (fun j => f j * g (R.root j)) e (g (-R.root i)))
    (hB _) (hB' _)
  simp only [sandwich_apply, mul_one, evalRev_snocR, evalRev_consL] at hR hL
  have hY : ∑ t, f i * g (R.root i) * evalRev (fun j => f j * g (R.root j)) (d t) *
      eval e (d' t) = f i * (g (R.root i) * pairSum (fun j => f j * g (R.root j)) e 1 d d') := by
    unfold pairSum
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by simp only [mul_one, mul_assoc]
  have hZ : ∑ t, evalRev (fun j => f j * g (R.root j)) (d t) * (f i * g (R.root i)) *
      g (-R.root i) * eval e (d' t) = pairSum (fun j => f j * g (R.root j)) e (f i) d d' := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc _ (f i * g (R.root i)), mul_assoc (f i), g_mul_g_neg h, mul_one]
  rw [hY, g_mul_pairSum h (R.root i) hd] at hR
  rw [hZ] at hL
  have key : ∀ s, evalRev (fun j => f j * g (R.root j)) (b s) * 1 * eval e (b' s) * f i =
      evalRev (fun j => f j * g (R.root j)) (b s) * f i * eval e (b' s) +
        cst q C i • (evalRev (fun j => f j * g (R.root j)) (b s) *
          eval e (derR q C i (b' s)) * g (R.root i)) -
        cst q C i • (evalRev (fun j => f j * g (R.root j)) (b s) * g (-R.root i) *
          eval e (derL q C i (b' s))) := by
    intro s
    have h1 := eval_e_mul_f h i (b' s)
    rw [sub_eq_iff_eq_add] at h1
    rw [mul_one, mul_assoc, h1]
    simp only [mul_add, mul_sub, mul_smul_comm, smul_sub, mul_assoc]
    abel
  have hsum : pairSum (fun j => f j * g (R.root j)) e 1 b b' * f i =
      pairSum (fun j => f j * g (R.root j)) e (f i) b b' +
        cst q C i • ((∑ s, evalRev (fun j => f j * g (R.root j)) (b s) *
          eval e (derR q C i (b' s))) * g (R.root i)) -
        cst q C i • ∑ s, evalRev (fun j => f j * g (R.root j)) (b s) * g (-R.root i) *
          eval e (derL q C i (b' s)) := by
    unfold pairSum
    rw [Finset.sum_mul, Finset.sum_congr rfl fun s _ => key s, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_mul]
  rw [hsum, hR, hL, smul_mul_assoc, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, one_smul,
    mul_assoc (f i), mul_assoc (f i), mul_assoc _ (g (R.root i)) (g (R.root i))]

end termwise

section level

variable {I : Type*} [Finite I]

/-- There are finitely many multisets of a given cardinality on a finite type. -/
theorem finite_card_eq (m : ℕ) : {ν : Multiset I | ν.card = m}.Finite := by
  refine ((List.finite_length_eq I m).image Multiset.ofList).subset ?_
  intro ν hν
  exact ⟨ν.toList, by simpa using hν, by simp⟩

/-- The finite set of the multisets of cardinality `m` on a finite type. -/
noncomputable def level (I : Type*) [Finite I] (m : ℕ) : Finset (Multiset I) :=
  (finite_card_eq (I := I) m).toFinset

/-- Membership in a level. -/
theorem mem_level {m : ℕ} {ν : Multiset I} : ν ∈ level I m ↔ ν.card = m := by
  simp [level]

/-- The only multiset of cardinality zero is the empty one. -/
theorem level_zero : level I 0 = {0} := by
  ext ν
  rw [mem_level, Finset.mem_singleton, Multiset.card_eq_zero]

variable [DecidableEq I]

/-- Reindexing a sum over the multisets of cardinality `m + 1` that contain `i` by the
multisets of cardinality `m`. -/
theorem sum_level_succ {M : Type*} [AddCommMonoid M] (i : I) (m : ℕ) (G : Multiset I → M) :
    ∑ ν ∈ level I (m + 1), (if i ∈ ν then G (ν.erase i) else 0) = ∑ ν ∈ level I m, G ν := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun ν => ν.erase i) (fun ν => i ::ₘ ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    rw [Finset.mem_filter, mem_level] at hν
    rw [mem_level, Multiset.card_erase_of_mem hν.2, hν.1]
    rfl
  · intro ν hν
    rw [mem_level] at hν
    rw [Finset.mem_filter, mem_level, Multiset.card_cons, hν]
    exact ⟨rfl, Multiset.mem_cons_self i ν⟩
  · intro ν hν
    rw [Finset.mem_filter] at hν
    exact Multiset.cons_erase hν.2
  · intro ν _
    exact Multiset.erase_cons_head i ν
  · intro ν _
    rfl

end level

section casimir

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] {k : Type*}
  [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ} {A : Type*} [Ring A] [Algebra k A]
  {e f : I → A} {g : Λ → A}

/-- The partial sums of the quantum Casimir element attached to a choice `b ν`, `b' ν` of dual
families for every weight `ν`: the sum of the components
`∑ₛ (b ν s)° · (b' ν s)⁺` (`Words.pairSum` with middle term `1`) over all weights `ν` with fewer
than `M` letters. -/
noncomputable def casimirSum (R : LatticeDatum C Λ) (e f : I → A) (g : Λ → A) {n : Multiset I → ℕ}
    (b b' : ∀ ν, Fin (n ν) → List I →₀ k) (M : ℕ) : A :=
  ∑ m ∈ Finset.range M, ∑ ν ∈ level I m,
    pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν)

variable {n : Multiset I → ℕ} {b b' : ∀ ν, Fin (n ν) → List I →₀ k}

omit [DecidableEq I] in
/-- The partial sums of the Casimir element grow by one level at a time. -/
theorem casimirSum_succ (M : ℕ) :
    casimirSum R e f g b b' (M + 1) = casimirSum R e f g b b' M +
      ∑ ν ∈ level I M, pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν) :=
  Finset.sum_range_succ _ _

/-- The partial sums of the Casimir element commute with the group-like elements. -/
theorem g_mul_casimirSum (h : IsPreRep (preDatum q R) e f g)
    (hb : ∀ ν, IsDualPair q C ν (b ν) (b' ν)) (μ : Λ) (M : ℕ) :
    g μ * casimirSum R e f g b b' M = casimirSum R e f g b b' M * g μ := by
  unfold casimirSum
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ => g_mul_pairSum h μ (hb ν)

/-- The telescoped commutation of `e i` with the partial sums of the Casimir element: up to the
terms of the top level, with `e i` in the middle, `e_i S_{M+1} = g_i ^ 2 S_M e_i`.  No
nilpotency is assumed. -/
theorem e_mul_casimirSum_succ (h : IsPreRep (preDatum q R) e f g) {i : I}
    (hc : cst q C i ≠ 0)
    (hre : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C → eval e x = 0)
    (hrf : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C →
      evalRev (fun j => f j * g (R.root j)) x = 0)
    (hb : ∀ ν, IsDualPair q C ν (b ν) (b' ν)) (M : ℕ) :
    e i * casimirSum R e f g b b' (M + 1) =
      ∑ ν ∈ level I M, ((q ^ (-pairM C i ν) : kˣ) : k) •
        pairSum (fun j => f j * g (R.root j)) e (e i) (b ν) (b' ν) +
      g (R.root i) * g (R.root i) * casimirSum R e f g b b' M * e i := by
  have hterm : ∀ ν : Multiset I,
      e i * pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν) =
        ((q ^ (-pairM C i ν) : kˣ) : k) •
          pairSum (fun j => f j * g (R.root j)) e (e i) (b ν) (b' ν) +
        if i ∈ ν then g (R.root i) * g (R.root i) *
            pairSum (fun j => f j * g (R.root j)) e 1 (b (ν.erase i)) (b' (ν.erase i)) * e i -
          ((q ^ (-pairM C i (ν.erase i)) : kˣ) : k) •
            pairSum (fun j => f j * g (R.root j)) e (e i) (b (ν.erase i)) (b' (ν.erase i))
        else 0 := by
    intro ν
    split_ifs with hi
    · have hb' : IsDualPair q C (i ::ₘ ν.erase i) (b ν) (b' ν) := by
        rw [Multiset.cons_erase hi]
        exact hb ν
      have h1 := e_mul_pairSum_cons h hre hrf hc hb' (hb (ν.erase i))
      rw [Multiset.cons_erase hi] at h1
      rw [add_sub_assoc] at h1
      exact h1
    · rw [add_zero]
      exact e_mul_pairSum_of_notMem h hi (hb ν)
  have hlevel0 : e i * ∑ ν ∈ level I 0, pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν) =
      ∑ ν ∈ level I 0, ((q ^ (-pairM C i ν) : kˣ) : k) •
        pairSum (fun j => f j * g (R.root j)) e (e i) (b ν) (b' ν) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hν0 : ν = 0 := Multiset.card_eq_zero.mp (mem_level.mp hν)
    rw [hterm ν, if_neg (by rw [hν0]; exact Multiset.notMem_zero i), add_zero]
  have hlevel : ∀ m,
      e i * ∑ ν ∈ level I (m + 1), pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν) =
        ∑ ν ∈ level I (m + 1), ((q ^ (-pairM C i ν) : kˣ) : k) •
          pairSum (fun j => f j * g (R.root j)) e (e i) (b ν) (b' ν) +
        (g (R.root i) * g (R.root i) *
            (∑ ν ∈ level I m, pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν)) * e i -
          ∑ ν ∈ level I m, ((q ^ (-pairM C i ν) : kˣ) : k) •
            pairSum (fun j => f j * g (R.root j)) e (e i) (b ν) (b' ν)) := by
    intro m
    rw [Finset.mul_sum, Finset.sum_congr rfl fun ν _ => hterm ν, Finset.sum_add_distrib,
      sum_level_succ i m fun ν => g (R.root i) * g (R.root i) *
          pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν) * e i -
        ((q ^ (-pairM C i ν) : kˣ) : k) •
          pairSum (fun j => f j * g (R.root j)) e (e i) (b ν) (b' ν),
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  induction M with
  | zero =>
    rw [casimirSum_succ, mul_add, hlevel0]
    unfold casimirSum
    simp only [Finset.sum_range_zero, mul_zero, zero_mul, zero_add, add_zero]
  | succ M ih =>
    rw [casimirSum_succ, mul_add, ih, hlevel M, casimirSum_succ (M := M)]
    noncomm_ring

/-- The telescoped commutation of the partial sums of the Casimir element with `f i`: up to the
terms of the top level, with `f i` in the middle, `S_{M+1} f_i = f_i S_M g_i ^ 2`.  No nilpotency
is assumed. -/
theorem casimirSum_succ_mul_f (h : IsPreRep (preDatum q R) e f g) {i : I}
    (hc : cst q C i ≠ 0)
    (hre : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C → eval e x = 0)
    (hrf : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C →
      evalRev (fun j => f j * g (R.root j)) x = 0)
    (hb : ∀ ν, IsDualPair q C ν (b ν) (b' ν)) (M : ℕ) :
    casimirSum R e f g b b' (M + 1) * f i =
      ∑ ν ∈ level I M, pairSum (fun j => f j * g (R.root j)) e (f i) (b ν) (b' ν) +
      f i * casimirSum R e f g b b' M * (g (R.root i) * g (R.root i)) := by
  have hterm : ∀ ν : Multiset I,
      pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν) * f i =
        pairSum (fun j => f j * g (R.root j)) e (f i) (b ν) (b' ν) +
        if i ∈ ν then f i *
            pairSum (fun j => f j * g (R.root j)) e 1 (b (ν.erase i)) (b' (ν.erase i)) *
              (g (R.root i) * g (R.root i)) -
          pairSum (fun j => f j * g (R.root j)) e (f i) (b (ν.erase i)) (b' (ν.erase i))
        else 0 := by
    intro ν
    split_ifs with hi
    · have hb' : IsDualPair q C (i ::ₘ ν.erase i) (b ν) (b' ν) := by
        rw [Multiset.cons_erase hi]
        exact hb ν
      have h1 := pairSum_mul_f_cons h hre hrf hc hb' (hb (ν.erase i))
      rw [add_sub_assoc] at h1
      exact h1
    · rw [add_zero]
      exact pairSum_mul_f_of_notMem h hi (hb ν)
  have hlevel0 : (∑ ν ∈ level I 0, pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν)) * f i =
      ∑ ν ∈ level I 0, pairSum (fun j => f j * g (R.root j)) e (f i) (b ν) (b' ν) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hν0 : ν = 0 := Multiset.card_eq_zero.mp (mem_level.mp hν)
    rw [hterm ν, if_neg (by rw [hν0]; exact Multiset.notMem_zero i), add_zero]
  have hlevel : ∀ m,
      (∑ ν ∈ level I (m + 1), pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν)) * f i =
        ∑ ν ∈ level I (m + 1), pairSum (fun j => f j * g (R.root j)) e (f i) (b ν) (b' ν) +
        (f i * (∑ ν ∈ level I m, pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν)) *
            (g (R.root i) * g (R.root i)) -
          ∑ ν ∈ level I m, pairSum (fun j => f j * g (R.root j)) e (f i) (b ν) (b' ν)) := by
    intro m
    rw [Finset.sum_mul, Finset.sum_congr rfl fun ν _ => hterm ν, Finset.sum_add_distrib,
      sum_level_succ i m fun ν => f i *
          pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν) *
            (g (R.root i) * g (R.root i)) -
        pairSum (fun j => f j * g (R.root j)) e (f i) (b ν) (b' ν),
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  induction M with
  | zero =>
    rw [casimirSum_succ, add_mul, hlevel0]
    unfold casimirSum
    simp only [Finset.sum_range_zero, mul_zero, zero_mul, zero_add, add_zero]
  | succ M ih =>
    rw [casimirSum_succ, add_mul, ih, hlevel M, casimirSum_succ (M := M)]
    noncomm_ring

/-- The partial sums of the Casimir element start with `1`; the other components are the sums
over the weights with at least one letter. -/
theorem casimirSum_succ_sub_one (hb : ∀ ν, IsDualPair q C ν (b ν) (b' ν)) (M : ℕ) :
    casimirSum R e f g b b' (M + 1) - 1 = ∑ m ∈ Finset.range M, ∑ ν ∈ level I (m + 1),
      pairSum (fun j => f j * g (R.root j)) e 1 (b ν) (b' ν) := by
  unfold casimirSum
  rw [Finset.sum_range_succ', level_zero, Finset.sum_singleton, pairSum_zero _ _ (hb 0),
    add_sub_cancel_right]

/-- The partial sums of the Casimir element are congruent to `1` modulo the left ideal generated
by the `e j`. -/
theorem casimirSum_succ_sub_one_mem (hb : ∀ ν, IsDualPair q C ν (b ν) (b' ν)) (M : ℕ) :
    casimirSum R e f g b b' (M + 1) - 1 ∈ Ideal.span (Set.range e) := by
  rw [casimirSum_succ_sub_one hb]
  refine Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun ν hν => ?_
  have hν0 : ν ≠ 0 := by
    intro h0
    rw [mem_level, h0, Multiset.card_zero] at hν
    exact absurd hν (Nat.succ_ne_zero m).symm
  exact Submodule.sum_mem _ fun s _ =>
    Ideal.mul_mem_left _ _ (eval_mem_span e hν0 ((hb ν).mem' s))

/-- Existence of the quantum Casimir element.  Let `e`, `f`, `g` satisfy the relations of
`U_q(𝔤)` other than the Serre relations, with `q_i ^ 2 ≠ 1`; assume that the radical of the form
acts by zero through the `e`s and through the `f_j g_j`, and that all words of length at least
`N` in the `e`s vanish.  Then there is an element `Ω` that commutes with the `g μ`, satisfies
`e_i Ω = g_i ^ 2 Ω e_i` and `Ω f_i = f_i Ω g_i ^ 2`, and is congruent to `1` modulo the left
ideal generated by the `e_j`. -/
theorem exists_casimir (h : IsPreRep (preDatum q R) e f g) (hc : ∀ i, cst q C i ≠ 0)
    (hre : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C → eval e x = 0)
    (hrf : ∀ (ν : Multiset I) (x : List I →₀ k), x ∈ wt k ν → x ∈ radical q C →
      evalRev (fun j => f j * g (R.root j)) x = 0)
    (N : ℕ) (hN : ∀ w : List I, N ≤ w.length → (w.map e).prod = 0) :
    ∃ Ω : A, (∀ μ, g μ * Ω = Ω * g μ) ∧
      (∀ i, e i * Ω = g (R.root i) * g (R.root i) * Ω * e i) ∧
      (∀ i, Ω * f i = f i * Ω * (g (R.root i) * g (R.root i))) ∧
      Ω - 1 ∈ Ideal.span (Set.range e) := by
  choose n b b' hb using fun ν : Multiset I => exists_isDualPair q C (k := k) ν
  -- components of large weight vanish
  have hz : ∀ (z : A) (ν : Multiset I), N ≤ ν.card →
      pairSum (fun j => f j * g (R.root j)) e z (b ν) (b' ν) = 0 := by
    intro z ν hν
    unfold pairSum
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [eval_eq_zero_of_card_le hN hν ((hb ν).mem' s), mul_zero]
  have hS : casimirSum R e f g b b' (N + 1) = casimirSum R e f g b b' N := by
    rw [casimirSum_succ, add_eq_left]
    exact Finset.sum_eq_zero fun ν hν => hz 1 ν (le_of_eq (mem_level.mp hν).symm)
  refine ⟨casimirSum R e f g b b' (N + 1), fun μ => g_mul_casimirSum h hb μ _, fun i => ?_,
    fun i => ?_, casimirSum_succ_sub_one_mem hb N⟩
  · rw [e_mul_casimirSum_succ h (hc i) hre hrf hb, hS, add_eq_right]
    exact Finset.sum_eq_zero fun ν hν => by
      rw [hz (e i) ν (le_of_eq (mem_level.mp hν).symm), smul_zero]
  · rw [casimirSum_succ_mul_f h (hc i) hre hrf hb, hS, add_eq_right]
    exact Finset.sum_eq_zero fun ν hν => hz (f i) ν (le_of_eq (mem_level.mp hν).symm)

end casimir

end Words

end QuantumGroup
