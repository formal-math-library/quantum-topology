/-
Finite sums of tensors of two monomial operators, presented by data that do not depend on the
module.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.Monomial
import Canon.Lemmas.QHolonomic.MultisumAffine

/-!
# Schemes: sums of tensors of two monomial operators

A *scheme* consists of a finite type `V` of parameters and, for each of the two tensor factors, a
scalar function of a weight and of the parameters and a parametrised word in the divided powers
of the generators of a quantum group.  In a matrix module `ρ` which is the sum of its weight
spaces, a scheme `S` gives for each value `κ` of the parameters the tensor `S.term C s ρ κ` of
the two monomial operators (`QuantumGroup.monoOp`), and it *represents* an element `X` of the
tensor square of the matrix algebra when these tensors vanish for all but finitely many `κ` and
sum to `X`.

The point of the notion is that the scheme does not depend on the module.  Schemes are closed
under products (`Scheme.mul`, `Scheme.Represents.mul`), and the product keeps the `q`-properness
of the scalar functions and the affineness of the exponents (`Scheme.IsProper.mul`).

## Main definitions

* `QuantumGroup.Scheme`, `QuantumGroup.Scheme.term`, `QuantumGroup.Scheme.Represents`,
  `QuantumGroup.Scheme.IsProper`.
* `QuantumGroup.Scheme.mul`, `QuantumGroup.Scheme.one`, `QuantumGroup.Scheme.prod`.
-/

open scoped TensorProduct

noncomputable section

namespace QHolonomic

/-- The product of two sums over lattices, of functions with finite support, is the sum over the
product lattice of the products. -/
theorem finsum_mul_finsum_sumElim {R : Type*} [Semiring R] {α β : Type*} (f : (α → ℤ) → R)
    (g : (β → ℤ) → R) (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support fun z : α ⊕ β → ℤ => f (z ∘ Sum.inl) * g (z ∘ Sum.inr)).Finite ∧
      (∑ᶠ a, f a) * (∑ᶠ b, g b) = ∑ᶠ z : α ⊕ β → ℤ, f (z ∘ Sum.inl) * g (z ∘ Sum.inr) := by
  have hfin : (Function.support fun z : α ⊕ β → ℤ => f (z ∘ Sum.inl) * g (z ∘ Sum.inr)).Finite := by
    refine ((hf.prod hg).preimage
      (Equiv.sumArrowEquivProdArrow α β ℤ).injective.injOn).subset fun z hz => ?_
    rw [Function.mem_support] at hz
    refine ⟨?_, ?_⟩
    · intro h0
      exact hz (by rw [show z ∘ Sum.inl = ((Equiv.sumArrowEquivProdArrow α β ℤ) z).1 from rfl,
        h0, zero_mul])
    · intro h0
      exact hz (by rw [show z ∘ Sum.inr = ((Equiv.sumArrowEquivProdArrow α β ℤ) z).2 from rfl,
        h0, mul_zero])
  refine ⟨hfin, ?_⟩
  rw [finsum_sumElim _ hfin, finsum_mul' _ _ hf]
  refine finsum_congr fun a => ?_
  rw [mul_finsum' _ _ hg]
  refine finsum_congr fun b => ?_
  simp

end QHolonomic

namespace QuantumGroup

open QHolonomic

/-- The data of a finite sum of tensors of two monomial operators: a finite type of parameters
and, for each tensor factor, a scalar function of a weight and of the parameters and a
parametrised word. -/
structure Scheme (I : Type*) (K : Type*) where
  /-- The type of the parameters. -/
  V : Type
  /-- The parameters are finite in number. -/
  [fintypeV : Fintype V]
  /-- The parameters have decidable equality. -/
  [decEqV : DecidableEq V]
  /-- The scalar function of the first tensor factor. -/
  gA : (I ⊕ V → ℤ) → K
  /-- The word of the first tensor factor. -/
  wA : PWord I V
  /-- The scalar function of the second tensor factor. -/
  gB : (I ⊕ V → ℤ) → K
  /-- The word of the second tensor factor. -/
  wB : PWord I V

/-- The parameters of a scheme are finite in number. -/
instance Scheme.instFintypeV {I K : Type*} (S : Scheme I K) : Fintype S.V :=
  S.fintypeV

/-- The parameters of a scheme have decidable equality. -/
instance Scheme.instDecidableEqV {I K : Type*} (S : Scheme I K) : DecidableEq S.V :=
  S.decEqV

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The term of a scheme at the parameters `κ` in the module `ρ`: the tensor of the two monomial
operators. -/
def Scheme.term (S : Scheme I K) (κ : S.V → ℤ) : Matrix ι ι K ⊗[K] Matrix ι ι K :=
  monoOp C s ρ S.gA S.wA κ ⊗ₜ[K] monoOp C s ρ S.gB S.wB κ

/-- The scheme `S` represents the element `X` of the tensor square of the matrix algebra of the
module `ρ`: its terms vanish for all but finitely many values of the parameters, and `X` is their
sum. -/
def Scheme.Represents (S : Scheme I K) (X : Matrix ι ι K ⊗[K] Matrix ι ι K) : Prop :=
  (Function.support (S.term C s ρ)).Finite ∧ X = ∑ᶠ κ, S.term C s ρ κ

/-- A scheme is proper when its two scalar functions are `q`-proper and the exponents of its two
words are affine forms in the parameters. -/
def Scheme.IsProper (S : Scheme I K) : Prop :=
  IsQProper s S.gA ∧ IsQProper s S.gB ∧ S.wA.IsAff ∧ S.wB.IsAff

/-- The product of two schemes: the parameters are those of both, the words are concatenated and
the scalar functions are those of the products of the monomial operators. -/
def Scheme.mul (S S' : Scheme I K) : Scheme I K where
  V := S.V ⊕ S'.V
  gA := mulCoeff C (fun z => S.gA (Sum.elim (z ∘ Sum.inl) ((z ∘ Sum.inr) ∘ Sum.inl)))
    (fun z => S'.gA (Sum.elim (z ∘ Sum.inl) ((z ∘ Sum.inr) ∘ Sum.inr)))
    (S'.wA.comap fun κ => κ ∘ Sum.inr)
  wA := (S.wA.comap fun κ => κ ∘ Sum.inl) ++ S'.wA.comap fun κ => κ ∘ Sum.inr
  gB := mulCoeff C (fun z => S.gB (Sum.elim (z ∘ Sum.inl) ((z ∘ Sum.inr) ∘ Sum.inl)))
    (fun z => S'.gB (Sum.elim (z ∘ Sum.inl) ((z ∘ Sum.inr) ∘ Sum.inr)))
    (S'.wB.comap fun κ => κ ∘ Sum.inr)
  wB := (S.wB.comap fun κ => κ ∘ Sum.inl) ++ S'.wB.comap fun κ => κ ∘ Sum.inr

variable {C s ρ}

/-- The term of a product of schemes is the product of the terms. -/
theorem Scheme.term_mul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (S S' : Scheme I K) (z : S.V ⊕ S'.V → ℤ) :
    (S.mul C S').term C s ρ z = S.term C s ρ (z ∘ Sum.inl) * S'.term C s ρ (z ∘ Sum.inr) := by
  unfold Scheme.term
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  dsimp only [Scheme.mul]
  rw [← monoOp_mul_monoOp hq hW, ← monoOp_mul_monoOp hq hW,
    monoOp_comap S.gA S.wA (fun κ : S.V ⊕ S'.V → ℤ => κ ∘ Sum.inl) z,
    monoOp_comap S'.gA S'.wA (fun κ : S.V ⊕ S'.V → ℤ => κ ∘ Sum.inr) z,
    monoOp_comap S.gB S.wB (fun κ : S.V ⊕ S'.V → ℤ => κ ∘ Sum.inl) z,
    monoOp_comap S'.gB S'.wB (fun κ : S.V ⊕ S'.V → ℤ => κ ∘ Sum.inr) z]

/-- The product of two schemes represents the product of the elements they represent. -/
theorem Scheme.Represents.mul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {S S' : Scheme I K}
    {X X' : Matrix ι ι K ⊗[K] Matrix ι ι K} (h : S.Represents C s ρ X)
    (h' : S'.Represents C s ρ X') : (S.mul C S').Represents C s ρ (X * X') := by
  obtain ⟨hfin, hX⟩ := h
  obtain ⟨hfin', hX'⟩ := h'
  obtain ⟨h1, h2⟩ := finsum_mul_finsum_sumElim _ _ hfin hfin'
  have e : (S.mul C S').term C s ρ = fun z : S.V ⊕ S'.V → ℤ =>
      S.term C s ρ (z ∘ Sum.inl) * S'.term C s ρ (z ∘ Sum.inr) :=
    funext fun z => Scheme.term_mul hq hW S S' z
  refine ⟨?_, ?_⟩
  · rw [e]
    exact h1
  · rw [hX, hX', h2, e]
    rfl

/-- The product of two proper schemes is proper. -/
theorem Scheme.IsProper.mul {S S' : Scheme I K} (h : S.IsProper s) (h' : S'.IsProper s) :
    (S.mul C S').IsProper s := by
  obtain ⟨hA, hB, hwA, hwB⟩ := h
  obtain ⟨hA', hB', hwA', hwB'⟩ := h'
  have el : ∀ g : (I ⊕ S.V → ℤ) → K,
      (fun z : I ⊕ (S.V ⊕ S'.V) → ℤ => g (Sum.elim (z ∘ Sum.inl) ((z ∘ Sum.inr) ∘ Sum.inl))) =
        fun z => g (z ∘ Sum.map id Sum.inl) := by
    intro g
    funext z
    congr 1
    funext j
    rcases j with j | j <;> rfl
  have er : ∀ g : (I ⊕ S'.V → ℤ) → K,
      (fun z : I ⊕ (S.V ⊕ S'.V) → ℤ => g (Sum.elim (z ∘ Sum.inl) ((z ∘ Sum.inr) ∘ Sum.inr))) =
        fun z => g (z ∘ Sum.map id Sum.inr) := by
    intro g
    funext z
    congr 1
    funext j
    rcases j with j | j <;> rfl
  have hwl : ∀ {w : PWord I S.V}, w.IsAff →
      (w.comap fun κ : S.V ⊕ S'.V → ℤ => κ ∘ Sum.inl).IsAff := by
    intro w hw l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact (hw l' hl').comp_reindex Sum.inl
  have hwr : ∀ {w : PWord I S'.V}, w.IsAff →
      (w.comap fun κ : S.V ⊕ S'.V → ℤ => κ ∘ Sum.inr).IsAff := by
    intro w hw l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact (hw l' hl').comp_reindex Sum.inr
  have happ : ∀ {w w' : PWord I (S.V ⊕ S'.V)}, w.IsAff → w'.IsAff → (w ++ w').IsAff := by
    intro w w' hw hw' l hl
    rcases List.mem_append.1 hl with h | h
    · exact hw l h
    · exact hw' l h
  unfold Scheme.IsProper
  dsimp only [Scheme.mul]
  refine ⟨?_, ?_, happ (hwl hwA) (hwr hwA'), happ (hwl hwB) (hwr hwB')⟩
  · refine isQProper_mulCoeff C s ?_ ?_ (hwr hwA')
    · rw [el]
      exact hA.comp_reindex _
    · rw [er]
      exact hA'.comp_reindex _
  · refine isQProper_mulCoeff C s ?_ ?_ (hwr hwB')
    · rw [el]
      exact hB.comp_reindex _
    · rw [er]
      exact hB'.comp_reindex _

/-- The scheme of the unit element: no parameters, empty words and the constant scalar `1`. -/
def Scheme.one (I : Type*) (K : Type*) [Field K] : Scheme I K where
  V := PEmpty
  gA := fun _ => 1
  wA := []
  gB := fun _ => 1
  wB := []

/-- The unit scheme represents the unit element. -/
theorem Scheme.represents_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    (Scheme.one I K).Represents C s ρ (1 : Matrix ι ι K ⊗[K] Matrix ι ι K) := by
  have : Unique ((Scheme.one I K).V → ℤ) := (inferInstance : Unique (PEmpty → ℤ))
  refine ⟨Set.subsingleton_of_subsingleton.finite, ?_⟩
  rw [finsum_unique]
  have h : ∀ κ : PEmpty → ℤ,
      monoOp C s ρ (fun _ : I ⊕ PEmpty → ℤ => (1 : K)) ([] : PWord I PEmpty) κ = 1 := by
    intro κ
    have h0 := monoOp_nil_const (C := C) (s := s) (ρ := ρ) hq hW
      (fun _ : PEmpty → ℤ => (1 : K)) κ
    rwa [one_smul] at h0
  unfold Scheme.term
  dsimp only [Scheme.one]
  rw [h]
  rfl

/-- The unit scheme is proper. -/
theorem Scheme.isProper_one : (Scheme.one I K).IsProper s :=
  ⟨isQProper_const s 1, isQProper_const s 1, fun _ h => absurd h (List.not_mem_nil),
    fun _ h => absurd h (List.not_mem_nil)⟩

variable (C)

/-- The product of a list of schemes, the first on the left. -/
def Scheme.prod (L : List (Scheme I K)) : Scheme I K :=
  L.foldr (Scheme.mul C) (Scheme.one I K)

variable {C}

/-- The product of a list of schemes represents the product of the elements that they
represent. -/
theorem Scheme.represents_prod (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {L : List (Scheme I K)}
    {Xs : List (Matrix ι ι K ⊗[K] Matrix ι ι K)}
    (h : List.Forall₂ (fun S X => S.Represents C s ρ X) L Xs) :
    (Scheme.prod C L).Represents C s ρ Xs.prod := by
  induction h with
  | nil => simpa [Scheme.prod] using Scheme.represents_one hq hW
  | cons h _ ih =>
    rw [List.prod_cons]
    exact h.mul hq hW ih

/-- The product of a list of proper schemes is proper. -/
theorem Scheme.isProper_prod {L : List (Scheme I K)} (h : ∀ S ∈ L, S.IsProper s) :
    (Scheme.prod C L).IsProper s := by
  induction L with
  | nil => exact Scheme.isProper_one
  | cons S L ih =>
    exact (h S (List.mem_cons_self ..)).mul (ih fun S' hS' => h S' (List.mem_cons_of_mem _ hS'))

end QuantumGroup

end
