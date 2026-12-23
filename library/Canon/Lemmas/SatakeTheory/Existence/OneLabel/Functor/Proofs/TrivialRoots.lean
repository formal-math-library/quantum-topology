import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.IdleRoots
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialFibres

/-!
# The roots of square one of trivial chains

The runs of a chain of trivial bundles are idle, and its roots of square one have the unit of the
algebra as generator, naturally in the tuple of points.

## Main definitions and results

* `SatakeTheory.isIdleRun_trivialChain`
* `SatakeTheory.trivialGenerators`, `SatakeTheory.trivialIdleRoots`: the generators.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra SSet
  LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.UnitSection
open LanglandsStatement.FactorisationOperation (colour Label)
open scoped TensorProduct

namespace SatakeTheory

section EqualLattices

open LanglandsStatement.RankedDet

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ : Type u} [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {E : Type u} [AddCommGroup E]
  [Module R E]

/-- The scalar of an element is its value at the stage of all agreeing pairs. -/
theorem Tori.equalScalar_comp (h : Tori.IsFull Γ) (s : IsStage R J Γ Γ 0)
    (f : E →ₗ[R] Family R J Γ) : Tori.equalScalar h ∘ₗ f =
      value _ _ ∘ₗ LinearMap.proj (⟨(Γ, 0), s⟩ : Stage R J Γ) ∘ₗ f :=
  rfl

end EqualLattices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Free

variable [IsProper X.hom] (A : ChainPoint.{u, u + 1} X (hopfGroup k H))
  (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
  (hs : ∀ D, Function.Bijective (s D))

/-- The unit of the algebra has square one. -/
theorem isOne_freeSquare {D : RootSet A.operation} (hD : IsIdleRun A D) (h : hD.scalar = s D) :
    hD.IsOne (freeSquare A s hs D ((1 : A.algebra) ⊗ₜ (1 : A.algebra))) := by
  rw [IsIdleRun.IsOne, h, scalar_freeSquare, mul_one]

variable (hmul : ∀ {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) a₁ a₂ a₃,
    s D₃ a₃ = s D₁ a₁ * s D₂ a₂ → A.IsRunComposite h a₁ a₂ a₃)

/-- The unit of the algebra generates the free roots of an idle chain. -/
def IdleGenerators.ofScalar (hA : ∀ D, IsIdleRun A D) (h : ∀ D, (hA D).scalar = s D) :
    IdleGenerators (multiplicativeRoots A s hs hmul) where
  isIdleRun := hA
  root _ := (1 : A.algebra)
  isOne_square D := isOne_freeSquare A s hs (hA D) (h D)

end Free

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [IsSmoothProjectiveCurve X.hom]

section Chain

variable {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{u + 1})
  (x : Label ρ → (testScheme R ⟶ X)) (hx : IsClusterDisjoint X (colour ρ) x)

omit [Algebra.FiniteType k H] in
/-- **The runs of a trivial chain are idle.** -/
theorem isIdleRun_trivialChain (D : RootSet (trivialChain H ρ x hx).operation) :
    IsIdleRun (trivialChain H ρ x hx) D :=
  ⟨ChainPoint.Sanity.trivialMap _, ChainPoint.Sanity.trivialMap_comp
    (ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id _))⟩

/-- Their relative determinants are the algebra in the same way. -/
theorem scalar_trivialChain (D : RootSet (trivialChain H ρ x hx).operation) :
    (isIdleRun_trivialChain ρ x hx D).scalar = runScalar H ρ x hx D :=
  Tori.equalScalar_comp _ (isStage_runPairs ρ x hx D) _

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

/-- The unit of the algebra generates the roots of square one. -/
def trivialGenerators : IdleGenerators (trivialRoots ρ x hx hH) :=
  IdleGenerators.ofScalar (trivialChain H ρ x hx) (fun D => runScalar H ρ x hx D)
    (fun D => runScalar_bijective hH ρ x hx D)
    (fun h _ _ _ e => isRunComposite_of_runScalar_eq_mul ρ x hx hH h e)
    (isIdleRun_trivialChain ρ x hx) (scalar_trivialChain ρ x hx)

end Chain

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **These generators are natural** in the tuple of points. -/
def trivialIdleRoots (ρ : FactorisationOperation.{u + 1}) :
    IdleRoots ((trivialFibre hL hH ρ).toFunctor ⋙ Functor.Fiber.fiberInclusion) where
  generators z := trivialGenerators ρ z.2.1 z.2.2 hH
  isMap φ _ _ _ := map_one φ.1.hom

end SatakeTheory

end
