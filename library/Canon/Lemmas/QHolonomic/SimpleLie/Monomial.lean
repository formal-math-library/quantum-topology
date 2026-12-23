/-
Monomial operators on a module of a quantum group: a scalar depending on the weight times a word
in the divided powers of the generators.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.Word
import Canon.Lemmas.QHolonomic.ProperSum
import Canon.Lemmas.QuantumInvariant.DiagFactor

/-!
# Monomial operators on a module of a quantum group

Let `ρ` be a matrix module of the quantum group `Uq K (s ^ D) (RootDatum.rootLattice C)` which is
the sum of its weight spaces.  For a function `g` of a weight `ν : I → ℤ` and of parameters
`κ : V → ℤ`, and a parametrised word `w` in the divided powers of the generators, the *monomial
operator* `monoOp C s ρ g w κ` multiplies each vector of weight `ν` by the scalar `g (ν, κ)` and
then applies the word `w` at `κ`.

The monomial operators with the same parameters are closed under products: the word of the
product is the concatenation and its scalar is `g₂ (ν, κ) * g₁ (ν + wt (w₂ κ), κ)`
(`monoOp_mul_monoOp`); this scalar is a `q`-proper function of `(ν, κ)` when `g₁` and `g₂` are and
the exponents of `w₂` are affine forms (`isQProper_mulCoeff`).

## Main definitions

* `QuantumGroup.monoOp`: the monomial operator.
* `QuantumGroup.mulCoeff`: the scalar of a product of two monomial operators.
-/

open scoped TensorProduct

noncomputable section

namespace QuantumGroup

open QHolonomic

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
variable {V : Type*}

/-- The monomial operator of the scalar function `g` and the parametrised word `w` at the
parameters `κ`: the sum over the weights `ν` of `g (ν, κ) • w(κ) P_ν`, where `P_ν` is the
projection onto the weight space of `ν`.  On a module which is the sum of its weight spaces it
sends a vector `y` of weight `ν` to `g (ν, κ) • w(κ) y`. -/
def monoOp (g : (I ⊕ V → ℤ) → K) (w : PWord I V) (κ : V → ℤ) : Matrix ι ι K :=
  ∑ᶠ ν : I → ℤ, g (Sum.elim ν κ) • (ρ (wordElt C s (w.eval κ)) * weightProj C s ρ ν)

variable {C s ρ}

/-- Two matrices that agree after multiplication on the right by every weight projection are
equal. -/
theorem matrix_ext_of_mul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {X Y : Matrix ι ι K}
    (h : ∀ ν, X * weightProj C s ρ ν = Y * weightProj C s ρ ν) : X = Y := by
  have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
  have h1 : ∑ μ ∈ hfin.toFinset, weightProj C s ρ μ = 1 := by
    rw [← finsum_weightProj hq hW]
    refine (finsum_eq_sum_of_support_subset _ fun μ hμ => ?_).symm
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact hμ
  rw [← mul_one X, ← mul_one Y, ← h1, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => h ν

/-- A monomial operator times the projection onto the weight space of `ν` is the scalar at `ν`
times the word times the projection. -/
theorem monoOp_mul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (g : (I ⊕ V → ℤ) → K) (w : PWord I V) (κ : V → ℤ)
    (ν : I → ℤ) :
    monoOp C s ρ g w κ * weightProj C s ρ ν =
      g (Sum.elim ν κ) • (ρ (wordElt C s (w.eval κ)) * weightProj C s ρ ν) := by
  classical
  have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
  have h1 : monoOp C s ρ g w κ = ∑ μ ∈ hfin.toFinset,
      g (Sum.elim μ κ) • (ρ (wordElt C s (w.eval κ)) * weightProj C s ρ μ) := by
    refine finsum_eq_sum_of_support_subset _ fun μ hμ => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h0
    apply hμ
    change g (Sum.elim μ κ) • (ρ (wordElt C s (w.eval κ)) * weightProj C s ρ μ) = 0
    rw [h0, mul_zero, smul_zero]
  rw [h1, Finset.sum_mul]
  have h2 : ∀ μ ∈ hfin.toFinset,
      g (Sum.elim μ κ) • (ρ (wordElt C s (w.eval κ)) * weightProj C s ρ μ) *
          weightProj C s ρ ν =
        if μ = ν then g (Sum.elim ν κ) • (ρ (wordElt C s (w.eval κ)) * weightProj C s ρ ν)
        else 0 := by
    intro μ _
    rw [smul_mul_assoc, mul_assoc, weightProj_mul hq hW]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, smul_zero]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' hfin.toFinset ν]
  split_ifs with h
  · rfl
  · have h' : weightProj C s ρ ν = 0 := by
      by_contra hne
      exact h ((Set.Finite.mem_toFinset _).2 hne)
    rw [h', mul_zero, smul_zero]

/-- A monomial operator sends a vector `y` of weight `ν` to the scalar at `ν` times the image of
`y` under the word. -/
theorem monoOp_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (g : (I ⊕ V → ℤ) → K) (w : PWord I V) (κ : V → ℤ)
    {ν : I → ℤ} {y : ι → K} (hy : y ∈ weightVectors C s ρ ν) :
    (monoOp C s ρ g w κ).mulVec y =
      g (Sum.elim ν κ) • (ρ (wordElt C s (w.eval κ))).mulVec y := by
  have h := congrArg (fun M : Matrix ι ι K => M.mulVec y) (monoOp_mul_weightProj hq hW g w κ ν)
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, weightProj_mulVec_of_mem hq hW hy] at h
  exact h

/-- A word shifts the weight projections by its weight. -/
theorem wordElt_mul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (l : List (Letter I)) (ν : I → ℤ) :
    ρ (wordElt C s l) * weightProj C s ρ ν =
      weightProj C s ρ (ν + wordWeight C l) * ρ (wordElt C s l) := by
  refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
  have hwx := wordElt_mulVec_mem_weightVectors C s ρ hx l
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases h : μ = ν
  · subst h
    rw [weightProj_mulVec_of_mem hq hW hx, weightProj_mulVec_of_mem hq hW hwx]
  · have h' : μ + wordWeight C l ≠ ν + wordWeight C l := fun e => h (add_right_cancel e)
    rw [weightProj_mulVec_of_mem_of_ne hq hW hx h, Matrix.mulVec_zero,
      weightProj_mulVec_of_mem_of_ne hq hW hwx h']

variable (C)

/-- The scalar function of the product of two monomial operators: with `w₂` the word of the
second (right) factor, `(ν, κ) ↦ g₂ (ν, κ) * g₁ (ν + wt (w₂ κ), κ)`. -/
def mulCoeff (g₁ g₂ : (I ⊕ V → ℤ) → K) (w₂ : PWord I V) : (I ⊕ V → ℤ) → K :=
  fun z => g₂ z *
    g₁ (Sum.elim (z ∘ Sum.inl + wordWeight C (w₂.eval (z ∘ Sum.inr))) (z ∘ Sum.inr))

variable {C}

/-- The product of two monomial operators with the same parameters is a monomial operator: its
word is the concatenation of the two words. -/
theorem monoOp_mul_monoOp (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (g₁ g₂ : (I ⊕ V → ℤ) → K) (w₁ w₂ : PWord I V)
    (κ : V → ℤ) :
    monoOp C s ρ g₁ w₁ κ * monoOp C s ρ g₂ w₂ κ =
      monoOp C s ρ (mulCoeff C g₁ g₂ w₂) (w₁ ++ w₂) κ := by
  refine matrix_ext_of_mul_weightProj hq hW fun ν => ?_
  rw [mul_assoc, monoOp_mul_weightProj hq hW g₂, mul_smul_comm, wordElt_mul_weightProj hq hW,
    ← mul_assoc, monoOp_mul_weightProj hq hW g₁, smul_mul_assoc, mul_assoc,
    ← wordElt_mul_weightProj hq hW, ← mul_assoc, ← map_mul, ← wordElt_append,
    ← PWord.eval_append, smul_smul, monoOp_mul_weightProj hq hW]
  simp [mulCoeff]

/-- A monomial operator whose parameters are read through a map of parameter lattices. -/
theorem monoOp_comap {V' : Type*} (g : (I ⊕ V → ℤ) → K) (w : PWord I V)
    (φ : (V' → ℤ) → V → ℤ) (κ : V' → ℤ) :
    monoOp C s ρ (fun z => g (Sum.elim (z ∘ Sum.inl) (φ (z ∘ Sum.inr)))) (w.comap φ) κ =
      monoOp C s ρ g w (φ κ) := by
  simp [monoOp, PWord.eval_comap]

/-- The monomial operator of the empty word and of a scalar function that does not depend on the
weight is a scalar matrix. -/
theorem monoOp_nil_const (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (c : (V → ℤ) → K) (κ : V → ℤ) :
    monoOp C s ρ (fun z => c (z ∘ Sum.inr)) ([] : PWord I V) κ = c κ • (1 : Matrix ι ι K) := by
  refine matrix_ext_of_mul_weightProj hq hW fun ν => ?_
  rw [monoOp_mul_weightProj hq hW]
  simp [PWord.eval]

/-- A monomial operator vanishes at parameters where its word has a negative exponent. -/
theorem monoOp_eq_zero_of_neg (g : (I ⊕ V → ℤ) → K) (w : PWord I V) (κ : V → ℤ)
    {l : Bool × I × ((V → ℤ) → ℤ)} (hl : l ∈ w) (h : l.2.2 κ < 0) : monoOp C s ρ g w κ = 0 := by
  have h1 : wordElt C s (w.eval κ) = 0 :=
    wordElt_eq_zero_of_neg C s (l := (l.1, l.2.1, l.2.2 κ)) (List.mem_map.2 ⟨l, hl, rfl⟩) h
  simp [monoOp, h1]

end QuantumGroup

namespace QHolonomic

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- The composition of a `q`-proper function with a map of lattices each of whose coordinates
is an affine form is `q`-proper. -/
theorem IsQProper.comp_isAff {v : Kˣ} {F : (ι → ℤ) → K} (hF : IsQProper v F)
    {φ : (ι' → ℤ) → ι → ℤ} (hφ : ∀ i, IsAff fun y => φ y i) :
    IsQProper v (fun y => F (φ y)) := by
  choose ℓ t h using hφ
  have h1 := hF.comp_affine (AddMonoidHom.pi ℓ) t
  have h2 : (fun y => F (φ y)) = fun y => F (AddMonoidHom.pi ℓ y + t) := by
    funext y
    congr 1
    funext i
    simp [h i y]
  rw [h2]
  exact h1

end QHolonomic

namespace QuantumGroup

open QHolonomic

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
/-- The coordinates of the weight of a parametrised word with affine exponents are affine forms
in the parameters. -/
theorem isAff_wordWeight_eval {w : PWord I V} (hw : w.IsAff) (i : I) :
    IsAff fun κ : V → ℤ => wordWeight C (w.eval κ) i := by
  induction w with
  | nil => simpa [PWord.eval] using isAff_const (ι := V) 0
  | cons l w ih =>
    have hl : IsAff l.2.2 := hw l (List.mem_cons_self ..)
    have h1 := ih fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')
    have h2 : IsAff fun κ : V → ℤ => letterWeight C (l.1, l.2.1, l.2.2 κ) i := by
      rcases hb : l.1 with _ | _
      · have e : (fun κ : V → ℤ => letterWeight C (false, l.2.1, l.2.2 κ) i) =
            fun κ => C.cartan i l.2.1 * -l.2.2 κ := by
          funext κ
          simp [letterWeight, CartanDatum.simpleRoot, mul_comm]
        rw [e]
        exact hl.neg.const_mul (C.cartan i l.2.1)
      · have e : (fun κ : V → ℤ => letterWeight C (true, l.2.1, l.2.2 κ) i) =
            fun κ => C.cartan i l.2.1 * l.2.2 κ := by
          funext κ
          simp [letterWeight, CartanDatum.simpleRoot, mul_comm]
        rw [e]
        exact hl.const_mul (C.cartan i l.2.1)
    have h3 := h2.add h1
    have e : (fun κ : V → ℤ => wordWeight C (PWord.eval (l :: w) κ) i) =
        fun κ => letterWeight C (l.1, l.2.1, l.2.2 κ) i + wordWeight C (PWord.eval w κ) i := by
      funext κ
      simp [PWord.eval]
    rw [e]
    exact h3

/-- The scalar function of a product of monomial operators is `q`-proper when the two scalar
functions are and the exponents of the second word are affine forms. -/
theorem isQProper_mulCoeff {g₁ g₂ : (I ⊕ V → ℤ) → K} (h₁ : IsQProper s g₁)
    (h₂ : IsQProper s g₂) {w₂ : PWord I V} (hw : w₂.IsAff) :
    IsQProper s (mulCoeff C g₁ g₂ w₂) := by
  have h3 : IsQProper s (fun z : I ⊕ V → ℤ =>
      g₁ (Sum.elim (z ∘ Sum.inl + wordWeight C (w₂.eval (z ∘ Sum.inr))) (z ∘ Sum.inr))) := by
    refine h₁.comp_isAff (φ := fun z : I ⊕ V → ℤ =>
      Sum.elim (z ∘ Sum.inl + wordWeight C (w₂.eval (z ∘ Sum.inr))) (z ∘ Sum.inr)) fun j => ?_
    rcases j with i | x
    · obtain ⟨ℓ, t, h⟩ := isAff_wordWeight_eval C hw i
      have h4 : IsAff fun z : I ⊕ V → ℤ => wordWeight C (w₂.eval (z ∘ Sum.inr)) i :=
        ⟨ℓ.comp (LinearMap.funLeft ℤ ℤ Sum.inr).toAddMonoidHom, t, fun z => by
          simpa [LinearMap.funLeft] using h (z ∘ Sum.inr)⟩
      simpa using (isAff_coord (ι := I ⊕ V) (Sum.inl i)).add h4
    · simpa using isAff_coord (ι := I ⊕ V) (Sum.inr x)
  exact h₂.mul h3

end QuantumGroup

end
