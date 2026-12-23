import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LargeDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedRestrictions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SupportStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LatticeStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ProductEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.TriangulatedComplexes
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# The weights of a complex and its stalks

The weights of a complex bound the eigenvalues of Frobenius on its stalks with coefficients in the
algebraic closure of the `ℓ`-adic numbers.

## Main results

* `WebsterWilliamson.isKilledBy_of_hasWeightLE`: the stalks of the complex.
* `WebsterWilliamson.hasEigenvaluesIn_of_hasWeightGE`: the stalks of the dual complex.
-/

open CategoryTheory Limits TensorProduct DerivedCategory

noncomputable section

namespace WebsterWilliamson

section

variable {K : Type} [Field K] {A : Set K}

theorem injective_of_retract {X Y : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)}
    (r : Retract X Y) : Function.Injective r.i.hom :=
  Function.LeftInverse.injective (g := r.r.hom) fun v ↦ congr(Rep.Hom.hom $(r.retract) v)

instance : (IsKilledBy A).IsStableUnderRetracts where
  of_retract {X Y} r := by
    rintro ⟨p, hp, hp', h⟩
    refine ⟨p, hp, hp', LinearMap.ext fun v ↦ injective_of_retract r ?_⟩
    exact (congr($(comp_aeval_eq (r.i.hom.isIntertwining' (.ofAdd 1, 1)) p) v)).trans
      (congr($h (r.i.hom v)).trans (map_zero r.i.hom).symm)

instance : (HasEigenvaluesIn A).IsStableUnderRetracts where
  of_retract {X Y} r h α v hv h₁ h₂ := by
    have h₃ (g) (v : X) : Y.ρ g (r.i.hom v) = r.i.hom (X.ρ g v) :=
      congr($(r.i.hom.isIntertwining' g) v).symm
    refine h α (r.i.hom v) (fun h₀ ↦ hv (injective_of_retract r
      (h₀.trans (map_zero r.i.hom).symm))) ?_ ?_
    · rw [h₃, h₁]
    · rw [h₃, h₂, map_smul]

/-- The eigenvalues over a larger field. -/
theorem withEigenvalue_algHom {O K' : Type} [CommRing O] [Field K'] [Algebra O K] [Algebra O K']
    (σ : K →ₐ[O] K') {α : K} {X : Endofunctor.Algebra (𝟭 (ModuleCat.{0} O))}
    (h : withEigenvalue α X) : withEigenvalue (σ α) X := by
  let : Algebra K K' := σ.toRingHom.toAlgebra
  have : IsScalarTower O K K' := .of_algebraMap_eq fun r ↦ (σ.commutes r).symm
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap K K').exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap K K').injective)
  obtain ⟨v, hv, hv₀⟩ := Module.End.HasEigenvalue.exists_hasEigenvector h
  let f : Module.End O X.a := X.str.hom
  let s : K ⊗[O] X.a →ₗ[O] K' ⊗[O] X.a := σ.toLinearMap.rTensor X.a
  have hs : Function.Injective s :=
    Function.LeftInverse.injective (g := (ρ.restrictScalars O).rTensor X.a) fun v ↦ by
      induction v with
      | zero => simp
      | add v w hv hw => rw [map_add, map_add, hv, hw]
      | tmul c x => exact congrArg (· ⊗ₜ x) congr($hρ c)
  have h₁ (v : K ⊗[O] X.a) : f.baseChange K' (s v) = s (f.baseChange K v) := by
    induction v with
    | zero => simp
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
    | tmul c x => rfl
  have h₂ (v : K ⊗[O] X.a) : s (α • v) = σ α • s v := by
    induction v with
    | zero => simp
    | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, smul_add]
    | tmul c x => exact congrArg (· ⊗ₜ x) (map_mul σ α c)
  exact Module.End.hasEigenvalue_of_hasEigenvector (x := s v) ⟨Module.End.mem_eigenspace_iff.2
    ((h₁ v).trans ((congrArg s (Module.End.mem_eigenspace_iff.1 hv)).trans (h₂ v))),
      fun h₀ ↦ hv₀ (hs (h₀.trans (map_zero s).symm))⟩

theorem isWeilNumber_of_algHom [CharZero K] {K' : Type} [Field K'] [CharZero K'] (σ : K →+* K')
    {q : ℕ} {u : ℤ} {α : K} (h : IsWeilNumber q u (σ α)) : IsWeilNumber q u α := by
  have h₁ : minpoly ℚ (σ α) = minpoly ℚ α := minpoly.algHom_eq σ.toRatAlgHom σ.injective α
  exact ⟨(isAlgebraic_algHom_iff σ.toRatAlgHom σ.injective).1 h.1, h₁ ▸ h.2⟩

end

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The eigenvalues in the algebraic closure of the `ℓ`-adic numbers. -/
theorem HasStalkWeights.exists_isWeilNumber {V : WeilSystem S F (IntegerRing E)} {U : Set ℤ}
    (hV : HasStalkWeights V U) {P : GeometricPoint S F} {r : ℕ}
    (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hr : r ≠ 0) {α : AlgebraicClosure ℚ_[ℓ]}
    (hα : withEigenvalue α ((mapEndomorphism lim).obj ((systemStalk f).obj V))) :
    ∃ u ∈ U, IsWeilNumber (Nat.card k ^ r) u α := by
  have : FaithfulSMul (IntegerRing E) (AlgebraicClosure (FractionRing (IntegerRing E))) :=
    .trans _ (FractionRing (IntegerRing E)) _
  let σ : AlgebraicClosure ℚ_[ℓ] →ₐ[IntegerRing E]
    AlgebraicClosure (FractionRing (IntegerRing E)) := IsAlgClosed.lift
  have h := withEigenvalue_algHom σ hα
  obtain ⟨u, hu, h⟩ := hV P r f hr _ h
  exact ⟨u, hu, isWeilNumber_of_algHom σ.toRingHom h⟩

variable [S.IsAlgebraic] [NeZero (ℓ : k)] {X : RationalComplex S F E} {v : ℤ}

/-- Frobenius on the stalks of a complex of weights at most `v`. -/
theorem isKilledBy_of_hasWeightLE (h : HasWeightLE v X) {P : GeometricPoint S F} {r : ℕ}
    (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hr : r ≠ 0) (j : ℤ) :
    IsKilledBy {α | ∃ u ≤ v + j, IsWeilNumber (Nat.card k ^ r) u α}
      ((largeCohomology f j).obj ((toLarge S F E).obj X)) := by
  obtain ⟨_, ⟨L, hL, ⟨e⟩⟩, ⟨t⟩⟩ := h
  refine prop_largeCohomology (t.trans (.ofIso e.symm)) f (isKilledBy_productRep
    (a := (ℓ : IntegerRing E)) ?_ (isNearlyAdic_homology L.property j P) fun α hα ↦
      (hL j).hasStalkWeights.exists_isWeilNumber f hr hα)
  rw [map_natCast]
  exact Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

/-- Frobenius on the stalks of the dual of a complex of weights at least `v`. -/
theorem hasEigenvaluesIn_of_hasWeightGE [Fact S.HasSmoothSpace] (h : HasWeightGE v X)
    {P : GeometricPoint S F} {r : ℕ} (f : frobeniusPoint^[r] P.toPoint ≅ P.toPoint) (hr : r ≠ 0)
    (j : ℤ) :
    HasEigenvaluesIn {α | ∃ u ≤ -v + j, IsWeilNumber (Nat.card k ^ r) u α}
      ((largeDual E f j).obj ((toLarge S F E).obj X)).unop := by
  obtain ⟨_, ⟨L, hL, ⟨e⟩⟩, ⟨t⟩⟩ := h
  have := flat_algebraicClosure (E := E)
  exact prop_largeDual (t.trans (.ofIso e.symm)) f (hasEigenvaluesIn_productRep fun α hα ↦
    (hL j).hasStalkWeights.exists_isWeilNumber f hr hα)

end WebsterWilliamson
