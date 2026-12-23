import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.ForgetBundles
import Canon.Lemmas.SatakeTheory.Tori.DetRatio.RunScalar

/-!
# Forgetting the bundles of a torus

For a torus the relative determinants of runs are free, as for the trivial group.  So a chain with
roots for a torus gives one for the trivial group, at the same points and with the same roots.

## Main definitions

* `SatakeTheory.FreeRuns k H X`: identifications of the relative determinants of runs with the
  algebra, compatible with composites and morphisms.
* `SatakeTheory.FreeRuns.rootedOf`: the chain with free roots.
* `SatakeTheory.FreeRuns.forgetBundles`: the functor.

## Main results

* `SatakeTheory.FreeRuns.nonempty_torus`: a torus has such identifications.
* `SatakeTheory.FreeRuns.bareRooted_rootedOf`: free roots go to free roots.
-/

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.TrivialGroupChain (runEquiv isRunPushed_iff square)
open scoped TensorProduct

noncomputable section

-- the linter unfolds the relative determinants
set_option linter.unusedSectionVars false

namespace SatakeTheory

/-- Identifications of the relative determinants of the runs of the chains of a group with the
algebra, compatible with composites and with morphisms of chains. -/
structure FreeRuns (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] where
  /-- The identification for a run. -/
  line (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    A.RunDet D ≃ₗ[A.algebra] A.algebra
  isRunComposite_iff (A : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {a : A.RunDet D₁} {b : A.RunDet D₂} {c : A.RunDet D₃} :
    A.IsRunComposite h a b c ↔ line A D₃ c = line A D₁ a * line A D₂ b
  line_of_isRunPushed {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D')
    {a : A.RunDet D} {b : B.RunDet D'} (hab : ChainPoint.IsRunPushed f h a b) :
    line B D' b = f.map.hom (line A D a)

namespace FreeRuns

/-- **The relative determinants of the runs of a torus are free.** -/
theorem nonempty_torus {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    Nonempty (FreeRuns.{u, w} k H X) :=
  ⟨{ line := fun A D => .ofBijective (Tori.runScalar A D) (Tori.runScalar_bijective hH D)
     isRunComposite_iff := fun _ _ _ _ h _ _ _ => ⟨Tori.runScalar_eq_mul_of_isRunComposite hH h,
       Tori.isRunComposite_of_runScalar_eq_mul hH h⟩
     line_of_isRunPushed := fun f _ _ h _ _ => Tori.runScalar_of_isRunPushed hH f h }⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (F : FreeRuns.{u, w} k H X)

section Runs

variable (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)

/-- The relative determinant of a run is that of the trivial group. -/
def compareRuns : A.RunDet D ≃ₗ[A.algebra] (bareChain A).RunDet D :=
  (F.line A D).trans (runEquiv (bareChain A) D).symm

/-- The comparison keeps values. -/
theorem runEquiv_compareRuns (ω : A.RunDet D) :
    runEquiv (bareChain A) D (F.compareRuns A D ω) = F.line A D ω :=
  LinearEquiv.apply_symm_apply _ _

/-- The square of the free line. -/
def freeSquare : A.SquareMap D (ModuleCat.of A.algebra A.algebra) :=
  (F.line A D).symm.toLinearMap ∘ₗ (TensorProduct.lid A.algebra A.algebra).toLinearMap

/-- The value of a square. -/
theorem line_freeSquare (u v : A.algebra) : F.line A D (F.freeSquare A D (u ⊗ₜ v)) = u * v :=
  ((F.line A D).apply_symm_apply _).trans (TensorProduct.lid_tmul v u)

/-- The comparison takes squares of free roots to such squares. -/
theorem compareRuns_freeSquare :
    (F.compareRuns A D).toLinearMap ∘ₗ F.freeSquare A D = square (bareChain A) D :=
  LinearMap.ext fun _ => congrArg (runEquiv (bareChain A) D).symm
    ((F.line A D).apply_symm_apply _)

end Runs

/-- **The free roots** of a chain. -/
abbrev rootedOf (A : ChainPoint.{u, w} X (hopfGroup k H)) : RootedChainPoint.{u, w} k H X where
  chain := A
  root _ := ModuleCat.of A.algebra A.algebra
  invertible _ := inferInstanceAs (Module.Invertible A.algebra A.algebra)
  square D := F.freeSquare A D
  square_bijective D :=
    (F.line A D).symm.bijective.comp (TensorProduct.lid A.algebra A.algebra).bijective
  mul _ := (TensorProduct.lid A.algebra A.algebra).toLinearMap
  mul_bijective _ := (TensorProduct.lid A.algebra A.algebra).bijective
  square_mul {D₁ D₂ D₃} h x₁ y₁ x₂ y₂ := (F.isRunComposite_iff A h).2 <|
    (F.line_freeSquare A D₃ _ _).trans
      ((congrArg₂ (· * ·) (TensorProduct.lid_tmul x₂ x₁) (TensorProduct.lid_tmul y₂ y₁)).trans
        ((mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·)
          (F.line_freeSquare A D₁ x₁ y₁).symm (F.line_freeSquare A D₂ x₂ y₂).symm)))
  mul_mul _ _ _ _ x y z := (congrArg (· * z) (TensorProduct.lid_tmul y x)).trans (mul_assoc x y z)
  mul_swap _ _ x y := mul_comm y x

/-- A chain with roots, as one of the trivial group. -/
abbrev bareRooted (A : RootedChainPoint.{u, w} k H X) : RootedChainPoint.{u, w} k k X where
  chain := bareChain A.chain
  root := A.root
  invertible := A.invertible
  square D := (F.compareRuns A.chain D).toLinearMap ∘ₗ A.square D
  square_bijective D := (F.compareRuns A.chain D).bijective.comp (A.square_bijective D)
  mul := A.mul
  mul_bijective := A.mul_bijective
  square_mul {D₁ D₂ D₃} h x₁ y₁ x₂ y₂ :=
    (TrivialGroupChain.isRunComposite_iff (A := bareChain A.chain) h).2
      ((F.runEquiv_compareRuns A.chain D₃ _).trans
        (((F.isRunComposite_iff A.chain h).1 (A.square_mul h x₁ y₁ x₂ y₂)).trans
          (congrArg₂ (· * ·) (F.runEquiv_compareRuns A.chain D₁ _).symm
            (F.runEquiv_compareRuns A.chain D₂ _).symm)))
  mul_mul := A.mul_mul
  mul_swap := A.mul_swap

/-- It has the same roots and products. -/
private theorem bareRooted_mk (A : ChainPoint.{u, w} X (hopfGroup k H))
    (M : ∀ _ : RootSet A.operation, ModuleCat.{u} A.algebra) (hM) (s) (hs)
    (μ : ∀ {D₁ D₂ D₃ : RootSet A.operation}, RootSet.IsSplit D₁ D₂ D₃ →
      (M D₁ ⊗[A.algebra] M D₂ →ₗ[A.algebra] M D₃)) (hμ) (h₁) (h₂) (h₃)
    (s' : ∀ D, (bareChain A).SquareMap D (M D)) (hs') (h₁')
    (h : ∀ D, (F.compareRuns A D).toLinearMap ∘ₗ s D = s' D) :
    F.bareRooted (⟨A, M, hM, s, hs, μ, hμ, h₁, h₂, h₃⟩ : RootedChainPoint.{u, w} k H X) =
      ⟨bareChain A, M, hM, s', hs', μ, hμ, h₁', h₂, h₃⟩ := by
  obtain rfl := funext h
  dsimp only [bareRooted]

/-- **Free roots go to free roots.** -/
theorem bareRooted_rootedOf (A : ChainPoint.{u, w} X (hopfGroup k H)) :
    F.bareRooted (F.rootedOf A) = TrivialGroupChain.rootedOf (bareChain A) := by
  delta TrivialGroupChain.rootedOf rootedOf
  exact F.bareRooted_mk A _ _ _ _ _ _ _ _ _ _ _ _ fun D => F.compareRuns_freeSquare A D

/-- Its morphisms. -/
def bareRootedMap {A B : RootedChainPoint.{u, w} k H X} (f : A ⟶ B) :
    F.bareRooted A ⟶ F.bareRooted B where
  chain := bareMap f.chain
  root := f.root
  span_root := f.span_root
  root_square h x y := (isRunPushed_iff (bareMap f.chain) h).2
    ((F.runEquiv_compareRuns B.chain _ _).trans
      ((F.line_of_isRunPushed f.chain h (f.root_square h x y)).trans
        (congrArg _ (F.runEquiv_compareRuns A.chain _ _).symm)))
  root_mul := f.root_mul

/-- Identities. -/
theorem bareRootedMap_id (A : RootedChainPoint.{u, w} k H X) :
    F.bareRootedMap (𝟙 A) = 𝟙 (F.bareRooted A) :=
  RootedChainPoint.Hom.ext' (bareChain_hom_ext rfl rfl) fun _ _ _ => rfl

/-- Composites. -/
theorem bareRootedMap_comp {A B C : RootedChainPoint.{u, w} k H X} (f : A ⟶ B) (g : B ⟶ C) :
    F.bareRootedMap (f ≫ g) = F.bareRootedMap f ≫ F.bareRootedMap g :=
  RootedChainPoint.Hom.ext' (bareMap_comp f.chain g.chain) fun {_ D} h h' x => by
    have h₂ : RootSet.IsComap g.chain.operation (RootSet.comap g.chain.operation D) D :=
      RootSet.isComap_comap _ _
    exact (RootedChainPoint.Hom.comp_root f g h (RootSet.IsComap.of_comp h) h₂ x).trans
      (RootedChainPoint.Hom.comp_root (F.bareRootedMap f) (F.bareRootedMap g) h'
        (RootSet.IsComap.of_comp h) h₂ x).symm

/-- **Forgetting the bundles** of the chains with roots. -/
def forgetBundles : RootedChainPoint.{u, w} k H X ⥤ RootedChainPoint.{u, w} k k X where
  obj := F.bareRooted
  map := F.bareRootedMap
  map_id := F.bareRootedMap_id
  map_comp := F.bareRootedMap_comp

end FreeRuns

end SatakeTheory

end
