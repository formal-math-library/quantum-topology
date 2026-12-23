/-
Real algebraic sets in coordinates, and the functions they generate.
-/
import Canon.Lemmas.RealAlgebraic.Homology
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Algebraic sets and constructible functions

An algebraic set of `σ → ℝ` is the zero set of one polynomial; finitely many equations reduce to
one by a sum of squares.  The constructible functions are the integral combinations of the
indicators of algebraic sets; a set is constructible when its indicator is.  On a closed algebraic
set the compactly supported Euler characteristic is `χ` of the one-point compactification less
one, and it is extended by linearity to constructible functions.

## Main definitions

* `SkeinStructure.Constructible.IsAlgebraic`, `SkeinStructure.Constructible.IsConstructible`.
* `SkeinStructure.Constructible.IsRegularOn`: maps that pull algebraic sets back to algebraic
  ones.
* `SkeinStructure.Constructible.closedValue`, `SkeinStructure.Constructible.integral`,
  `SkeinStructure.Constructible.chi`.
-/

open Set MvPolynomial AlgebraicTopology

noncomputable section

namespace SkeinStructure.Constructible

variable {σ τ : Type}

/-- The set `S` is the zero set of a polynomial. -/
def IsAlgebraic (S : Set (σ → ℝ)) : Prop :=
  ∃ p : MvPolynomial σ ℝ, S = {x | eval x p = 0}

/-- The compactly supported Euler characteristic of a closed set: `χ` of its one-point
compactification, less one. -/
def closedValue (A : Set (σ → ℝ)) : ℤ :=
  eulerCharacteristic (OnePoint A) - 1

variable (σ) in
/-- The indicators of algebraic sets, combined linearly. -/
def combination : ({A : Set (σ → ℝ) // IsAlgebraic A} →₀ ℤ) →ₗ[ℤ] ((σ → ℝ) → ℤ) :=
  Finsupp.linearCombination ℤ fun A => A.1.indicator 1

variable (σ) in
/-- The constructible functions: the integral combinations of indicators of algebraic sets. -/
def constructibleFunctions : Submodule ℤ ((σ → ℝ) → ℤ) :=
  LinearMap.range (combination σ)

/-- The set `S` is constructible: its indicator is a constructible function. -/
def IsConstructible (S : Set (σ → ℝ)) : Prop :=
  S.indicator 1 ∈ constructibleFunctions σ

/-- A map is regular on `X` when it is continuous there and pulls algebraic sets back to sets
algebraic relatively to `X`. -/
def IsRegularOn (f : (σ → ℝ) → τ → ℝ) (X : Set (σ → ℝ)) : Prop :=
  ContinuousOn f X ∧
    ∀ A : Set (τ → ℝ), IsAlgebraic A → ∃ B, IsAlgebraic B ∧ X ∩ f ⁻¹' A = X ∩ B

open scoped Classical in
/-- The integral of a constructible function against the compactly supported Euler
characteristic; zero on the other functions. -/
def integral (φ : (σ → ℝ) → ℤ) : ℤ :=
  if h : φ ∈ constructibleFunctions σ then
    Finsupp.linearCombination ℤ (fun A => closedValue A.1) (LinearMap.mem_range.1 h).choose
  else 0

/-- The compactly supported Euler characteristic of a constructible set. -/
def chi (S : Set (σ → ℝ)) : ℤ :=
  integral (S.indicator 1)

/-- The whole space is algebraic. -/
theorem isAlgebraic_univ : IsAlgebraic (univ : Set (σ → ℝ)) :=
  ⟨0, by simp⟩

/-- The empty set is algebraic. -/
theorem isAlgebraic_empty : IsAlgebraic (∅ : Set (σ → ℝ)) :=
  ⟨1, by simp⟩

/-- A union of two algebraic sets is algebraic. -/
theorem IsAlgebraic.union {A B : Set (σ → ℝ)} (hA : IsAlgebraic A) (hB : IsAlgebraic B) :
    IsAlgebraic (A ∪ B) := by
  obtain ⟨p, rfl⟩ := hA
  obtain ⟨q, rfl⟩ := hB
  exact ⟨p * q, Set.ext fun x => by simp⟩

/-- An intersection of two algebraic sets is algebraic. -/
theorem IsAlgebraic.inter {A B : Set (σ → ℝ)} (hA : IsAlgebraic A) (hB : IsAlgebraic B) :
    IsAlgebraic (A ∩ B) := by
  obtain ⟨p, rfl⟩ := hA
  obtain ⟨q, rfl⟩ := hB
  refine ⟨p ^ 2 + q ^ 2, Set.ext fun x => ?_⟩
  simp only [mem_inter_iff, mem_ofPred_eq, map_add, map_pow]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp

/-- A finite intersection of algebraic sets is algebraic. -/
theorem IsAlgebraic.iInter_finset {ι : Type*} (T : Finset ι) {A : ι → Set (σ → ℝ)}
    (h : ∀ i ∈ T, IsAlgebraic (A i)) : IsAlgebraic (⋂ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isAlgebraic_univ
  | insert a t _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a t)).inter
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- An algebraic set is closed. -/
theorem IsAlgebraic.isClosed {A : Set (σ → ℝ)} (hA : IsAlgebraic A) : IsClosed A := by
  obtain ⟨p, rfl⟩ := hA
  exact isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

/-- An algebraic set of coordinates indexed by a finite type is a neighbourhood retract. -/
theorem IsAlgebraic.isNbhdRetract [Fintype σ] {A : Set (σ → ℝ)} (hA : IsAlgebraic A) :
    RealAlgebraic.IsNbhdRetract A := by
  obtain ⟨p, rfl⟩ := hA
  let e : (σ → ℝ) ≃ₜ (Fin (Fintype.card σ) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ => ℝ) (Fintype.equivFin σ)
  obtain ⟨U, hU, hAU, r, hr, hrm, hrid⟩ :=
    RealAlgebraic.isNbhdRetract_zeroSet {rename (Fintype.equivFin σ) p}
  have he : ∀ x, eval (e x) (rename (Fintype.equivFin σ) p) = eval x p := fun x => by
    rw [eval_rename]
    congr 2
    ext i
    show Equiv.piCongrLeft (fun _ => ℝ) (Fintype.equivFin σ) x (Fintype.equivFin σ i) = x i
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (Fintype.equivFin σ) x i
  refine ⟨e ⁻¹' U, hU.preimage e.continuous, fun x hx => hAU ?_,
    fun x => e.symm (r (e x)), e.symm.continuous.comp_continuousOn
      (hr.comp e.continuous.continuousOn fun x hx => hx), fun x hx => ?_, fun x hx => ?_⟩
  · simpa [he] using hx
  · have h := hrm (show e x ∈ U from hx)
    simp only [Finset.mem_singleton, forall_eq, mem_ofPred_eq] at h ⊢
    rwa [← he, Homeomorph.apply_symm_apply]
  · show e.symm (r (e x)) = x
    rw [hrid (show e x ∈ _ by simpa [he] using hx)]
    exact e.symm_apply_apply x

/-- The indicator of an algebraic set is constructible. -/
theorem IsAlgebraic.isConstructible {A : Set (σ → ℝ)} (hA : IsAlgebraic A) : IsConstructible A :=
  ⟨Finsupp.single ⟨A, hA⟩ 1, by simp [combination]⟩

/-- A product of constructible functions is constructible. -/
theorem mul_mem_constructibleFunctions {φ ψ : (σ → ℝ) → ℤ} (hφ : φ ∈ constructibleFunctions σ)
    (hψ : ψ ∈ constructibleFunctions σ) : φ * ψ ∈ constructibleFunctions σ := by
  rw [constructibleFunctions, combination, Finsupp.range_linearCombination] at hφ hψ ⊢
  induction hφ using Submodule.span_induction with
  | zero => simp
  | add a b _ _ iha ihb => simpa [add_mul] using Submodule.add_mem _ iha ihb
  | smul k a _ iha =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ k iha
  | mem a ha =>
    induction hψ using Submodule.span_induction with
    | zero => simp
    | add b b' _ _ ihb ihb' => simpa [mul_add] using Submodule.add_mem _ ihb ihb'
    | smul k b _ ihb =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ k ihb
    | mem b hb =>
      obtain ⟨A, rfl⟩ := ha
      obtain ⟨B, rfl⟩ := hb
      refine Submodule.subset_span ⟨⟨A.1 ∩ B.1, A.2.inter B.2⟩, ?_⟩
      exact Set.inter_indicator_one

/-- The whole space is constructible. -/
theorem isConstructible_univ : IsConstructible (univ : Set (σ → ℝ)) :=
  isAlgebraic_univ.isConstructible

/-- The empty set is constructible. -/
theorem isConstructible_empty : IsConstructible (∅ : Set (σ → ℝ)) :=
  isAlgebraic_empty.isConstructible

/-- An intersection of two constructible sets is constructible. -/
theorem IsConstructible.inter {S T : Set (σ → ℝ)} (hS : IsConstructible S)
    (hT : IsConstructible T) : IsConstructible (S ∩ T) := by
  rw [IsConstructible, Set.inter_indicator_one]
  exact mul_mem_constructibleFunctions hS hT

/-- A difference of constructible sets is constructible. -/
theorem IsConstructible.diff {S T : Set (σ → ℝ)} (hS : IsConstructible S)
    (hT : IsConstructible T) : IsConstructible (S \ T) := by
  have h : (S \ T).indicator (1 : (σ → ℝ) → ℤ) = S.indicator 1 - S.indicator 1 * T.indicator 1 := by
    ext x
    by_cases h₁ : x ∈ S <;> by_cases h₂ : x ∈ T <;> simp [h₁, h₂]
  rw [IsConstructible, h]
  exact Submodule.sub_mem _ hS (mul_mem_constructibleFunctions hS hT)

/-- The complement of a constructible set is constructible. -/
theorem IsConstructible.compl {S : Set (σ → ℝ)} (hS : IsConstructible S) : IsConstructible Sᶜ := by
  rw [compl_eq_univ_sdiff]
  exact isConstructible_univ.diff hS

/-- A union of two constructible sets is constructible. -/
theorem IsConstructible.union {S T : Set (σ → ℝ)} (hS : IsConstructible S)
    (hT : IsConstructible T) : IsConstructible (S ∪ T) := by
  simpa [compl_inter] using (hS.compl.inter hT.compl).compl

/-- A finite union of constructible sets is constructible. -/
theorem IsConstructible.iUnion_finset {ι : Type*} (T : Finset ι) {S : ι → Set (σ → ℝ)}
    (h : ∀ i ∈ T, IsConstructible (S i)) : IsConstructible (⋃ i ∈ T, S i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isConstructible_empty
  | insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a t)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The intersection of finitely many constructible sets is constructible. -/
theorem IsConstructible.iInter_fintype {α : Type*} [Fintype α] {S : α → Set (σ → ℝ)}
    (h : ∀ a, IsConstructible (S a)) : IsConstructible (⋂ a, S a) := by
  rw [← compl_compl (⋂ a, S a), compl_iInter]
  simpa using (IsConstructible.iUnion_finset Finset.univ fun a _ => (h a).compl).compl

/-- A regular map pulls constructible sets back to constructible sets. -/
theorem IsRegularOn.isConstructible_preimage {f : (σ → ℝ) → τ → ℝ} {X : Set (σ → ℝ)}
    (hf : IsRegularOn f X) (hX : IsConstructible X) {S : Set (τ → ℝ)} (hS : IsConstructible S) :
    IsConstructible (X ∩ f ⁻¹' S) := by
  have key : ∀ φ ∈ constructibleFunctions τ,
      X.indicator (φ ∘ f) ∈ constructibleFunctions σ := by
    intro φ hφ
    rw [constructibleFunctions, combination, Finsupp.range_linearCombination] at hφ
    induction hφ using Submodule.span_induction with
    | zero => simp
    | add a b _ _ iha ihb =>
      rw [show X.indicator ((a + b) ∘ f) = X.indicator (a ∘ f) + X.indicator (b ∘ f) from
        Set.indicator_add X (a ∘ f) (b ∘ f)]
      exact Submodule.add_mem _ iha ihb
    | smul k a _ iha =>
      rw [show X.indicator ((k • a) ∘ f) = k • X.indicator (a ∘ f) from
        Set.indicator_const_smul X k (a ∘ f)]
      exact Submodule.smul_mem _ k iha
    | mem a ha =>
      obtain ⟨A, rfl⟩ := ha
      obtain ⟨B, hB, hAB⟩ := hf.2 A.1 A.2
      have h : X.indicator ((A.1.indicator (1 : (τ → ℝ) → ℤ)) ∘ f) =
          (X ∩ B).indicator 1 := by
        ext x
        rw [← hAB]
        by_cases hx : x ∈ X <;> by_cases hfx : f x ∈ A.1 <;> simp [hx, hfx]
      rw [h]
      exact hX.inter hB.isConstructible
  have h : (X ∩ f ⁻¹' S).indicator (1 : (σ → ℝ) → ℤ) =
      X.indicator ((S.indicator (1 : (τ → ℝ) → ℤ)) ∘ f) := by
    ext x
    by_cases hx : x ∈ X <;> by_cases hfx : f x ∈ S <;> simp [hx, hfx]
  rw [IsConstructible, h]
  exact key _ hS

/-- A polynomial map is regular on every set. -/
theorem isRegularOn_of_polynomial {f : (σ → ℝ) → τ → ℝ} {X : Set (σ → ℝ)}
    (P : τ → MvPolynomial σ ℝ) (hf : ∀ x ∈ X, ∀ i, f x i = eval x (P i)) : IsRegularOn f X := by
  refine ⟨(continuous_pi fun i => MvPolynomial.continuous_eval (P i)).continuousOn.congr
    fun x hx => funext (hf x hx), fun A ⟨p, hA⟩ => ?_⟩
  refine ⟨{x | eval x (bind₁ P p) = 0}, ⟨_, rfl⟩, ?_⟩
  ext x
  refine and_congr_right fun hx => ?_
  have h : f x = fun i => eval x (P i) := funext (hf x hx)
  rw [mem_preimage, hA, h]
  exact iff_of_eq (congrArg (· = 0) (eval₂Hom_bind₁ (RingHom.id ℝ) x P p).symm)

end SkeinStructure.Constructible

end
