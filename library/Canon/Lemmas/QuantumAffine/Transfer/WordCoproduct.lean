/-
The twisted coproduct of words, its adjunction with concatenation, and coproducts of monomials.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The twisted coproduct of words

On the span of the words in the simple roots let `comulW` be `Δ 1 = 1 ⊗ 1`,
`Δ (θ_j x) = (θ_j ⊗ τ_j + 1 ⊗ θ_j) Δ x`.  It is adjoint to concatenation for the form of
`Words.form`, `(x, y ++ z) = ((x₁, z) (x₂, y))`, and it computes the coproduct of monomials: for
an algebra map with `Δ e_i = e_i ⊗ 1 + g_i ⊗ e_i`, `Δ g = g ⊗ g` the coproduct of `x°` is
`x₁° g_{|x₂|} ⊗ x₂°`, `x°` the reversed evaluation at the `e_i`.

## Main statements

* `QuantumGroup.Words.form_concat`: the adjunction.
* `QuantumGroup.Words.map_evalRev_eq_evalPair`: the coproduct of a monomial.
-/

namespace QuantumGroup.Words

open Finsupp TensorProduct

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The step of the twisted coproduct at a letter. -/
noncomputable def comulStep (j : I) :
    ((List I →₀ k) ⊗[k] (List I →₀ k)) →ₗ[k] (List I →₀ k) ⊗[k] (List I →₀ k) :=
  TensorProduct.map (consL j) (twist q C j) + TensorProduct.map LinearMap.id (consL j)

/-- The twisted coproduct of a word. -/
noncomputable def comulWWord : List I → (List I →₀ k) ⊗[k] (List I →₀ k)
  | [] => single [] 1 ⊗ₜ single [] 1
  | j :: w => comulStep q C j (comulWWord w)

/-- The twisted coproduct on the span of the words. -/
noncomputable def comulW : (List I →₀ k) →ₗ[k] (List I →₀ k) ⊗[k] (List I →₀ k) :=
  Finsupp.linearCombination k (comulWWord q C)

/-- Left multiplication by a word. -/
noncomputable def prependL (v : List I) : (List I →₀ k) →ₗ[k] (List I →₀ k) :=
  lmapDomain k k (fun w => v ++ w)

variable {q C}

/-- The step on a pure tensor. -/
theorem comulStep_tmul (j : I) (a b : List I →₀ k) :
    comulStep q C j (a ⊗ₜ b) = consL j a ⊗ₜ twist q C j b + a ⊗ₜ consL j b := rfl

/-- The twisted coproduct of a word. -/
theorem comulW_single (w : List I) (c : k) :
    comulW q C (single w c) = c • comulWWord q C w := by
  simp [comulW]

/-- The twisted coproduct of a left multiple. -/
theorem comulW_consL (j : I) (x : List I →₀ k) :
    comulW q C (consL j x) = comulStep q C j (comulW q C x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c => simp [comulW_single, comulWWord]

/-- Left multiplication by the empty word. -/
@[simp]
theorem prependL_nil (x : List I →₀ k) : prependL ([] : List I) x = x := by
  simp [prependL]
  exact Finsupp.mapDomain_id

/-- Left multiplication by a word beginning with a letter. -/
theorem prependL_cons (j : I) (v : List I) (x : List I →₀ k) :
    prependL (j :: v) x = consL j (prependL v x) := by
  simp [prependL, consL, ← Finsupp.mapDomain_comp, Function.comp_def]

/-- Evaluation reversed turns left multiplication by a word into right multiplication. -/
theorem evalRev_prependL {A : Type*} [Ring A] [Algebra k A] (a : I → A) (v : List I)
    (x : List I →₀ k) : evalRev a (prependL v x) = evalRev a x * (v.reverse.map a).prod := by
  induction v with
  | nil => simp
  | cons j v ih =>
    rw [prependL_cons, evalRev_consL, ih, List.reverse_cons, List.map_append, List.prod_append,
      mul_assoc, List.map_singleton, List.prod_singleton]

variable [DecidableEq I]

omit [DecidableEq I] in
/-- The counit law on the right. -/
theorem comulW_counit (x : List I →₀ k) :
    TensorProduct.rid k _ (TensorProduct.map LinearMap.id (lapply []) (comulW q C x)) = x := by
  suffices h : ∀ w : List I,
      TensorProduct.rid k _ (TensorProduct.map LinearMap.id (lapply []) (comulWWord q C w)) =
        single w (1 : k) by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single w c => rw [comulW_single, map_smul, map_smul, h, smul_single, smul_eq_mul, mul_one]
  intro w
  induction w with
  | nil => simp [comulWWord]
  | cons j w ih =>
    have key : ∀ z : (List I →₀ k) ⊗[k] (List I →₀ k),
        TensorProduct.rid k _ (TensorProduct.map LinearMap.id (lapply []) (comulStep q C j z)) =
          consL j (TensorProduct.rid k _ (TensorProduct.map LinearMap.id (lapply []) z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [comulStep_tmul, twist_apply_nil, consL_apply_nil]
      | add a b ha hb => simp [map_add, ha, hb]
    rw [comulWWord, key, ih, consL_single]

/-- Coassociativity at a letter. -/
theorem comulW_derL (i : I) (x : List I →₀ k) :
    comulW q C (derL q C i x) =
      TensorProduct.map LinearMap.id (derL q C i) (comulW q C x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    induction w generalizing c with
    | nil => simp [comulW_single, comulWWord, derLWord]
    | cons j w ih =>
      rw [← consL_single, derL_consL, map_add, map_smul, comulW_consL, comulW_consL, ih]
      have key : ∀ z : (List I →₀ k) ⊗[k] (List I →₀ k),
          TensorProduct.map LinearMap.id (derL q C i) (comulStep q C j z) =
            (if j = i then z else 0) + ((q ^ C.pairing i j : kˣ) : k) •
              comulStep q C j (TensorProduct.map LinearMap.id (derL q C i) z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a b =>
          simp only [comulStep_tmul, map_add, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
            derL_twist, derL_consL, TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_add,
            pairing_comm C j i]
          split_ifs <;> simp <;> abel
        | add a b ha hb =>
          simp only [map_add, ha, hb, smul_add]
          split_ifs <;> abel
      rw [key]
      split_ifs <;> simp

/-- The pairing of two tensors of words by the form in each factor. -/
noncomputable def formPair (y z : List I →₀ k) :
    ((List I →₀ k) ⊗[k] (List I →₀ k)) →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ TensorProduct.map ((form q C).flip z) ((form q C).flip y)

/-- The pairing of pure tensors. -/
theorem formPair_tmul (y z a b : List I →₀ k) :
    formPair (q := q) (C := C) y z (a ⊗ₜ b) = form q C a z * form q C b y := by
  simp [formPair]

/-- **The form against a concatenation.** -/
theorem form_concat (x : List I →₀ k) (v : List I) (z : List I →₀ k) :
    form q C x (prependL v z) =
      formPair (q := q) (C := C) (single v 1) z (comulW q C x) := by
  induction v generalizing x with
  | nil =>
    rw [prependL_nil]
    conv_lhs => rw [← comulW_counit (q := q) (C := C) x]
    induction comulW q C x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [formPair_tmul, form_apply_nil, mul_comm]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | cons l v ih =>
    rw [prependL_cons, form_apply_consL, ih, comulW_derL]
    induction comulW q C x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.map_tmul, LinearMap.id_apply, formPair_tmul, formPair_tmul,
        ← consL_single, form_apply_consL]
      ring
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]

section Algebra

variable {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ} {B : Type*} [Ring B] [Algebra k B]
  (e : I → B) (g : Λ → B)

/-- The element of the lattice of a word. -/
def rootSum (R : LatticeDatum C Λ) (w : List I) : Λ := (w.map R.root).sum

variable (R) in
/-- `a ⊗ b ↦ a° g_{|b|} ⊗ b°` on the tensors of words. -/
noncomputable def evalPair :
    ((List I →₀ k) ⊗[k] (List I →₀ k)) →ₗ[k] B ⊗[k] B :=
  TensorProduct.lift <| LinearMap.flip <| Finsupp.linearCombination k fun w =>
    (TensorProduct.mk k B B).flip ((w.reverse.map e).prod) ∘ₗ
      LinearMap.mulRight k (g (rootSum R w)) ∘ₗ evalRev e

omit [DecidableEq I] in
/-- The value on pure tensors. -/
theorem evalPair_tmul_single (a : List I →₀ k) (w : List I) (c : k) :
    evalPair R e g (a ⊗ₜ single w c) =
      c • ((evalRev e a * g (rootSum R w)) ⊗ₜ (w.reverse.map e).prod) := by
  simp [evalPair]

variable (hgadd : ∀ μ ν, g (μ + ν) = g μ * g ν) (hg0 : g 0 = 1)
  (hge : ∀ μ i, g μ * e i = ((q ^ R.pairing i μ : kˣ) : k) • (e i * g μ))
  (Δ : B →ₐ[k] B ⊗[k] B) (he : ∀ i, Δ (e i) = e i ⊗ₜ 1 + g (R.root i) ⊗ₜ e i)
include hgadd hg0 hge he

omit [DecidableEq I] in
/-- **The coproduct of a monomial.** -/
theorem map_evalRev_eq_evalPair (x : List I →₀ k) :
    Δ (evalRev e x) = evalPair R e g (comulW q C x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    induction w generalizing c with
    | nil =>
      rw [comulW_single, comulWWord, map_smul, evalPair_tmul_single]
      simp [rootSum, hg0, Algebra.TensorProduct.one_def]
    | cons j w ih =>
      rw [← consL_single, evalRev_consL, map_mul, ih, he, comulW_consL]
      induction comulW q C (single w c) using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction b using Finsupp.induction_linear with
        | zero => simp
        | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, add_mul, hb, hb',
            map_add, map_add]
        | single v d =>
          have hpair : R.pairing j (rootSum R v) = pair C j v := by
            rw [rootSum, map_list_sum, List.map_map, pair]
            congr 1
            refine List.map_congr_left fun i _ => ?_
            rw [Function.comp_apply, R.pairing_root, pairing_comm]
            rfl
          simp only [comulStep_tmul, twist_single, TensorProduct.tmul_smul, map_add, map_smul,
            consL_single, evalPair_tmul_single, evalRev_consL, mul_add, smul_mul_assoc,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, List.reverse_cons, List.map_append,
            List.map_singleton, List.prod_append, List.prod_singleton]
          congr 1
          · rw [mul_assoc, hge, hpair, mul_smul_comm, ← TensorProduct.smul_tmul', smul_comm,
              mul_assoc]
          · rw [show rootSum R (j :: v) = rootSum R v + R.root j by simp [rootSum, add_comm],
              hgadd, mul_assoc]
      | add a b ha hb => simp only [map_add, add_mul, ha, hb]

end Algebra

end QuantumGroup.Words
