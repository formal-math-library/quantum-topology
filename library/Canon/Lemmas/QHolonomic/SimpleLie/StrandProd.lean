/-
Products of lists of monomial operators with the same parameters.
-/
import Canon.Lemmas.QHolonomic.SimpleLie.Monomial

/-!
# Products of lists of monomial operators

The product of a list of monomial operators (`QuantumGroup.monoOp`) with the same parameters is
one monomial operator: its word is the concatenation of the words and its scalar function is
`QuantumGroup.prodCoeff` of the list (`QuantumGroup.prod_map_monoOp`).  The scalar function is
`q`-proper when the scalar functions of the factors are and the exponents of the words are affine
forms (`QuantumGroup.isQProper_prodCoeff`).

The file also writes the operator of `K_{-2ρ}` as a monomial operator
(`QuantumGroup.map_K_neg_twoRho_eq_monoOp`) and records how a monomial operator in the parameters
`V` is read in the parameters `α × V` through one value of `α` (`QuantumGroup.paramSlice`).

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QuantumGroup

open QHolonomic

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
variable {W : Type*}

/-! ### The product of a list -/

/-- The scalar function of the product of a list of monomial operators, each given by its scalar
function and its word, the first on the left. -/
def prodCoeff : List (((I ⊕ W → ℤ) → K) × PWord I W) → (I ⊕ W → ℤ) → K
  | [] => fun _ => 1
  | f :: fs => mulCoeff C f.1 (prodCoeff fs) (fs.map Prod.snd).flatten

variable {C s ρ}

/-- The product of a list of monomial operators with the same parameters is the monomial
operator of the concatenation of the words, with scalar function `prodCoeff`. -/
theorem prod_map_monoOp (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (fs : List (((I ⊕ W → ℤ) → K) × PWord I W))
    (κ : W → ℤ) :
    (fs.map fun f => monoOp C s ρ f.1 f.2 κ).prod =
      monoOp C s ρ (prodCoeff C fs) (fs.map Prod.snd).flatten κ := by
  induction fs with
  | nil =>
    have h := monoOp_nil_const (C := C) (s := s) (ρ := ρ) hq hW (fun _ : W → ℤ => (1 : K)) κ
    rw [one_smul] at h
    simpa [prodCoeff] using h.symm
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons, ih, monoOp_mul_monoOp hq hW, List.map_cons,
      List.flatten_cons]
    rfl

omit [Fintype I] [DecidableEq I] [Field K] in
/-- The concatenation of words with affine exponents has affine exponents. -/
theorem isAff_flatten (fs : List (((I ⊕ W → ℤ) → K) × PWord I W)) (h : ∀ f ∈ fs, f.2.IsAff) :
    PWord.IsAff (fs.map Prod.snd).flatten := by
  intro l hl
  obtain ⟨w, hw, hlw⟩ := List.mem_flatten.1 hl
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact h f hf l hlw

variable (C s)

/-- The scalar function of a product of a list of monomial operators is `q`-proper when the
scalar functions of the factors are and the exponents of their words are affine forms. -/
theorem isQProper_prodCoeff [Fintype W] [DecidableEq W]
    (fs : List (((I ⊕ W → ℤ) → K) × PWord I W))
    (h : ∀ f ∈ fs, IsQProper s f.1 ∧ f.2.IsAff) : IsQProper s (prodCoeff C fs) := by
  induction fs with
  | nil => exact isQProper_const s 1
  | cons f fs ih =>
    have h1 := ih fun f' hf' => h f' (List.mem_cons_of_mem _ hf')
    exact isQProper_mulCoeff C s (h f (List.mem_cons_self ..)).1 h1
      (isAff_flatten fs fun f' hf' => (h f' (List.mem_cons_of_mem _ hf')).2)

/-! ### The operator of `K_{-2ρ}` -/

/-- The eigenvalue of `K_{-2ρ}` on the vectors of a weight, as a function of the weight and of
parameters on which it does not depend: `s` to the power `D (-2ρ, ν)`. -/
def twoRhoCoeff : (I ⊕ W → ℤ) → K :=
  fun z => ((s ^ (C.index * C.form (⇑(-C.twoRho)) (z ∘ Sum.inl)) : Kˣ) : K)

/-- The eigenvalue of `K_{-2ρ}` is a `q`-proper function of the weight. -/
theorem isQProper_twoRhoCoeff [Fintype W] [DecidableEq W] :
    IsQProper s (twoRhoCoeff C s : (I ⊕ W → ℤ) → K) := by
  refine isQProper_exp_aff s ⟨AddMonoidHom.mk' (fun z : I ⊕ W → ℤ =>
    C.index * C.form (⇑(-C.twoRho)) (z ∘ Sum.inl)) fun x y => ?_, 0, fun z => ?_⟩
  · rw [show (x + y) ∘ Sum.inl = x ∘ Sum.inl + y ∘ Sum.inl from rfl, CartanDatum.form_add_right,
      mul_add]
  · simp

variable {C s}

/-- In a module which is the sum of its weight spaces, the operator of `K_{-2ρ}` is the monomial
operator of the empty word whose scalar function is the eigenvalue `twoRhoCoeff`. -/
theorem map_K_neg_twoRho_eq_monoOp (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (κ : W → ℤ) :
    ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) =
      monoOp C s ρ (twoRhoCoeff C s) ([] : PWord I W) κ := by
  refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
  rw [monoOp_mulVec hq hW _ _ _ hx, K_mulVec_of_mem_weightVectors hx]
  have hw : ρ (wordElt C s (PWord.eval ([] : PWord I W) κ)) = 1 := by simp [PWord.eval]
  rw [hw, Matrix.one_mulVec, ← zpow_mul]
  rfl

/-! ### Reading parameters through a slice -/

/-- The parameters indexed by `V` read off from parameters indexed by `α × V` at one value of
the first index. -/
def paramSlice {α V : Type*} (a : α) (κ : α × V → ℤ) : V → ℤ :=
  fun x => κ (a, x)

omit [Fintype I] [DecidableEq I] in
/-- A word with affine exponents, read through a slice, has affine exponents. -/
theorem isAff_comap_paramSlice {α V : Type*} (a : α) {w : PWord I V} (hw : w.IsAff) :
    (w.comap (paramSlice a)).IsAff := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  obtain ⟨ℓ, t, h⟩ := hw l' hl'
  exact ⟨ℓ.comp (LinearMap.funLeft ℤ ℤ fun x : V => (a, x)).toAddMonoidHom, t, fun κ => h _⟩

/-- A `q`-proper function of a weight and of parameters, read through a slice of the parameters,
is `q`-proper. -/
theorem isQProper_comp_paramSlice {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V]
    [DecidableEq V] (a : α) {g : (I ⊕ V → ℤ) → K} (hg : IsQProper s g) :
    IsQProper s fun z : I ⊕ α × V → ℤ => g (Sum.elim (z ∘ Sum.inl) (paramSlice a (z ∘ Sum.inr))) := by
  have e : (fun z : I ⊕ α × V → ℤ => g (Sum.elim (z ∘ Sum.inl) (paramSlice a (z ∘ Sum.inr)))) =
      fun z => g (z ∘ Sum.map id fun x : V => (a, x)) := by
    funext z
    congr 1
    funext j
    rcases j with j | j <;> rfl
  rw [e]
  exact hg.comp_reindex _

end QuantumGroup

end
