import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.List

/-!
# The normed algebra of a functional on words

A function `σ` on the words in a finite alphabet that vanishes on the words longer than `m` gives
a finite-dimensional space of functions `v ↦ σ (v ++ w)`, on which the letters act by nilpotent
operators. Products of letters satisfy every linear relation that `σ` satisfies inside all words,
and the value of `σ` at a word can be read off from the product of its letters.
-/

noncomputable section

namespace Canon.Kontsevich

variable {L V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A functional on words that vanishes on words longer than `m`. -/
structure BoundedWordMap (L V : Type*) [AddCommGroup V] [Module ℂ V] (m : ℕ) where
  /-- The value at a word. -/
  toFun : List L → V
  /-- Long words are sent to zero. -/
  eq_zero : ∀ w, m < w.length → toFun w = 0

namespace BoundedWordMap

variable {m : ℕ} (σ : BoundedWordMap L V m)

/-- The function `v ↦ σ (v ++ w)` of the words put in front of `w`. -/
def context (w : List L) : List L → V := fun v => σ.toFun (v ++ w)

/-- The span of the contexts. -/
def Space : Submodule ℂ (List L → V) := Submodule.span ℂ (Set.range σ.context)

/-- The contexts span a space of finite dimension. -/
instance finiteDimensional_space [Finite L] : FiniteDimensional ℂ σ.Space := by
  have h : Set.range σ.context ⊆ insert 0 (σ.context '' {w | w.length ≤ m}) := by
    rintro _ ⟨w, rfl⟩
    rcases le_or_gt w.length m with hw | hw
    · exact .inr ⟨w, hw, rfl⟩
    · exact .inl (funext fun v => σ.eq_zero _ (by simp; omega))
  exact FiniteDimensional.span_of_finite ℂ
    ((((List.finite_length_le L m).image _).insert 0).subset h)

/-- Putting a letter between the argument and the context. -/
def prepend (l : L) : σ.Space →ₗ[ℂ] σ.Space :=
  LinearMap.codRestrict σ.Space
    ((LinearMap.funLeft ℂ V fun v => v ++ [l]).comp σ.Space.subtype) fun x => by
      refine (Submodule.span_le (p := σ.Space.comap (LinearMap.funLeft ℂ V fun v => v ++ [l]))).2
        ?_ x.2
      rintro _ ⟨w, rfl⟩
      exact Submodule.subset_span ⟨l :: w, funext fun v => by simp [context]⟩

variable [Finite L]

/-- The contexts in coordinates. -/
def coord : σ.Space ≃ₗ[ℂ] (Fin (Module.finrank ℂ σ.Space) → ℂ) :=
  (Module.finBasis ℂ σ.Space).equivFun

/-- The algebra of operators on the contexts. -/
abbrev Operator : Type :=
  (Fin (Module.finrank ℂ σ.Space) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ σ.Space) → ℂ)

/-- The operator of a letter. -/
def op (l : L) : σ.Operator :=
  LinearMap.toContinuousLinearMap (σ.coord.conj (σ.prepend l))

/-- A product of letters puts the word between the argument and the context. -/
theorem prod_op_apply (u : List L) (x : σ.Space) (v : List L) :
    (σ.coord.symm ((u.map σ.op).prod (σ.coord x)) : List L → V) v = (x : List L → V) (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons l u ih =>
    rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      op, LinearMap.coe_toContinuousLinearMap', LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    show (σ.coord.symm ((u.map σ.op).prod (σ.coord x)) : List L → V) (v ++ [l]) = _
    rw [ih]
    simp

/-- The vector of the empty context. -/
def root : Fin (Module.finrank ℂ σ.Space) → ℂ :=
  σ.coord ⟨σ.context [], Submodule.subset_span ⟨[], rfl⟩⟩

/-- Reading off the value at the empty word. -/
def readOff : σ.Operator →ₗ[ℂ] V :=
  ((LinearMap.proj (R := ℂ) (φ := fun _ : List L => V) []).comp
    (σ.Space.subtype.comp σ.coord.symm.toLinearMap)).comp
      (ContinuousLinearMap.apply ℂ _ σ.root).toLinearMap

/-- The product of the letters of a word reads off as the value at the word. -/
theorem readOff_prod (u : List L) : σ.readOff (u.map σ.op).prod = σ.toFun u := by
  show (σ.coord.symm ((u.map σ.op).prod σ.root) : List L → V) [] = _
  rw [root, prod_op_apply]
  simp [context]

/-- A combination of products of letters vanishes if `σ` kills it inside every word. -/
theorem sum_prod_eq_zero {ι : Type*} (s : Finset ι) (c : ι → ℂ) (W : ι → List L)
    (h : ∀ v w, ∑ i ∈ s, c i • σ.toFun (v ++ W i ++ w) = 0) :
    ∑ i ∈ s, c i • ((W i).map σ.op).prod = 0 := by
  refine ContinuousLinearMap.ext fun y => σ.coord.symm.injective (Subtype.ext (funext fun v => ?_))
  obtain ⟨x, rfl⟩ := σ.coord.surjective y
  simp only [sum_apply, smul_apply, map_sum, map_smul,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, prod_op_apply,
    zero_apply, map_zero, Submodule.coe_zero, Pi.zero_apply]
  obtain ⟨x, hx⟩ := x
  simp only
  induction hx using Submodule.span_induction with
  | mem F hF => obtain ⟨w, rfl⟩ := hF; exact h v w
  | zero => simp
  | add F G _ _ hF hG => simp [Finset.sum_add_distrib, hF, hG]
  | smul r F _ hF =>
    simp only [Pi.smul_apply, smul_comm (c _) r, ← Finset.smul_sum, hF, smul_zero]

/-- The span of the letters. -/
def letters : Submodule ℂ σ.Operator := Submodule.span ℂ (Set.range σ.op)

/-- The letters lie in their span. -/
theorem op_mem_letters (l : L) : σ.op l ∈ σ.letters := Submodule.subset_span ⟨l, rfl⟩

/-- Products of more than `m` letters vanish. -/
theorem letters_pow_eq_bot : σ.letters ^ (m + 1) = ⊥ := by
  rw [letters, Submodule.span_pow, Submodule.span_eq_bot]
  intro T hT
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hT
  choose l hl using fun i => (f i).2
  have := σ.sum_prod_eq_zero {()} (fun _ => 1) (fun _ => List.ofFn l) fun v w => by
    rw [Finset.sum_singleton, σ.eq_zero _ (by simp; omega), smul_zero]
  simpa [List.map_ofFn, Function.comp_def, hl] using this

end BoundedWordMap

end Canon.Kontsevich
