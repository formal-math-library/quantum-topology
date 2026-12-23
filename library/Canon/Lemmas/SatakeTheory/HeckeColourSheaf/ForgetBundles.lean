import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian
import Canon.Lemmas.LanglandsStatement.ZeroSections

/-!
# Forgetting the bundles of a group without Lie algebra

For a group without Lie algebra the relative determinants of runs are free, as for the trivial
group.  So a chain with roots for such a group gives one for the trivial group, at the same points
and with the same roots.

## Main definitions

* `SatakeTheory.forgetBundles`: the functor.

## Main results

* `SatakeTheory.bareRooted_rootedOf`: free roots go to free roots.
-/

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.TrivialGroupChain
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Chains

/-- The chain of the trivial group at the points of a chain. -/
abbrev bareChain (A : ChainPoint.{u, w} X (hopfGroup k H)) : ChainPoint.{u, w} X (hopfGroup k k) :=
  { TrivialGroupChain.chain A.operation A.points A.disjoint with
    operation := A.operation
    algebra := A.algebra
    points := A.points
    disjoint := A.disjoint }

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)}

/-- Its morphisms. -/
def bareMap (f : ChainPoint.Hom A B) : ChainPoint.Hom (bareChain A) (bareChain B) where
  operation := f.operation
  map := f.map
  points_eq := f.points_eq
  torsor _ := mapOver _
  naturality _ := (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl).trans
    (Eq.trans (ChainPoint.functionsTestHom_congr
      ((Category.comp_id f.map).trans (Category.id_comp f.map).symm))
        (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl).symm)

/-- Maps of chains of the trivial group are determined by those of operations and algebras. -/
theorem bareChain_hom_ext {f g : ChainPoint.Hom (bareChain A) (bareChain B)}
    (ho : f.operation = g.operation) (hm : f.map = g.map) : f = g := by
  have key : ∀ (f : ChainPoint.Hom (bareChain A) (bareChain B)) (n : ChainNode B.operation),
      (f.torsor n).hom =
        functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) := fun f n =>
    (Category.comp_id _).symm.trans ((f.torsor n).isPullback.w.trans (Category.id_comp _))
  exact ChainPoint.Hom.ext' ho hm fun n => (congrArg (· ≫ _) (key f n)).trans
    ((ChainPoint.functionsTestHom_comp _ _ _ ((Category.id_comp _).trans hm)).trans (key g n).symm)

/-- Composites. -/
theorem bareMap_comp {C : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    (g : ChainPoint.Hom B C) :
    bareMap (ChainPoint.Hom.comp f g) = ChainPoint.Hom.comp (bareMap f) (bareMap g) :=
  bareChain_hom_ext rfl rfl

end Chains

variable [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)]

section Runs

variable (A : ChainPoint.{u, w} X (hopfGroup k H))

/-- The relative determinants of a run of both chains are the free line. -/
def compareRuns (D : RootSet A.operation) : A.RunDet D ≃ₗ[A.algebra] (bareChain A).RunDet D :=
  (runEquiv A D).trans (runEquiv (bareChain A) D).symm

/-- The comparison keeps values. -/
private theorem runEquiv_compareRuns (D : RootSet A.operation) (ω : A.RunDet D) :
    runEquiv (bareChain A) D (compareRuns A D ω) = runEquiv A D ω :=
  LinearEquiv.apply_symm_apply _ _

/-- The comparison takes squares of free roots to such squares. -/
private theorem compareRuns_square (D : RootSet A.operation) :
    (compareRuns A D).toLinearMap ∘ₗ square A D = square (bareChain A) D :=
  LinearMap.ext fun _ => congrArg (runEquiv (bareChain A) D).symm
    ((runEquiv A D).apply_symm_apply _)

variable {A} {B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)

/-- The comparison respects maps of chains. -/
private theorem isRunPushed_compareRuns {D : RootSet A.operation} {D' : RootSet B.operation}
    (h : RootSet.IsComap f.operation D D') {ω : A.RunDet D} {ω' : B.RunDet D'}
    (hω : ChainPoint.IsRunPushed f h ω ω') :
    ChainPoint.IsRunPushed (bareMap f) h (compareRuns A D ω) (compareRuns B D' ω') :=
  (isRunPushed_iff (bareMap f) h).2 ((runEquiv_compareRuns B D' ω').trans
    (((isRunPushed_iff f h).1 hω).trans (congrArg _ (runEquiv_compareRuns A D ω).symm)))

end Runs

/-- A chain with roots, as one of the trivial group. -/
abbrev bareRooted (A : RootedChainPoint.{u, w} k H X) : RootedChainPoint.{u, w} k k X where
  chain := bareChain A.chain
  root := A.root
  invertible := A.invertible
  square D := (compareRuns A.chain D).toLinearMap ∘ₗ A.square D
  square_bijective D := (compareRuns A.chain D).bijective.comp (A.square_bijective D)
  mul := A.mul
  mul_bijective := A.mul_bijective
  square_mul {D₁ D₂ D₃} h x₁ y₁ x₂ y₂ := (isRunComposite_iff (A := bareChain A.chain) h).2
    ((runEquiv_compareRuns A.chain D₃ _).trans
      (((isRunComposite_iff (A := A.chain) h).1 (A.square_mul h x₁ y₁ x₂ y₂)).trans
        (congrArg₂ (· * ·) (runEquiv_compareRuns A.chain D₁ _).symm
          (runEquiv_compareRuns A.chain D₂ _).symm)))
  mul_mul := A.mul_mul
  mul_swap := A.mul_swap

/-- It has the same roots and products. -/
private theorem bareRooted_mk (A : ChainPoint.{u, w} X (hopfGroup k H))
    (M : ∀ _ : RootSet A.operation, ModuleCat.{u} A.algebra) (hM) (s) (hs)
    (μ : ∀ {D₁ D₂ D₃ : RootSet A.operation}, RootSet.IsSplit D₁ D₂ D₃ →
      (M D₁ ⊗[A.algebra] M D₂ →ₗ[A.algebra] M D₃)) (hμ) (h₁) (h₂) (h₃)
    (s' : ∀ D, (bareChain A).SquareMap D (M D)) (hs') (h₁')
    (h : ∀ D, (compareRuns A D).toLinearMap ∘ₗ s D = s' D) :
    bareRooted (⟨A, M, hM, s, hs, μ, hμ, h₁, h₂, h₃⟩ : RootedChainPoint.{u, w} k H X) =
      ⟨bareChain A, M, hM, s', hs', μ, hμ, h₁', h₂, h₃⟩ := by
  obtain rfl := funext h
  dsimp only [bareRooted]

/-- **Free roots go to free roots.** -/
theorem bareRooted_rootedOf (A : ChainPoint.{u, w} X (hopfGroup k H)) :
    bareRooted (rootedOf A) = rootedOf (bareChain A) := by
  delta rootedOf
  exact bareRooted_mk A _ _ _ _ _ _ _ _ _ _ _ _ fun D => compareRuns_square A D

/-- Its morphisms. -/
def bareRootedMap {A B : RootedChainPoint.{u, w} k H X} (f : A ⟶ B) :
    bareRooted A ⟶ bareRooted B where
  chain := bareMap f.chain
  root := f.root
  span_root := f.span_root
  root_square h x y := isRunPushed_compareRuns f.chain h (f.root_square h x y)
  root_mul := f.root_mul

/-- Identities. -/
theorem bareRootedMap_id (A : RootedChainPoint.{u, w} k H X) :
    bareRootedMap (𝟙 A) = 𝟙 (bareRooted A) :=
  RootedChainPoint.Hom.ext' (bareChain_hom_ext rfl rfl) fun _ _ _ => rfl

/-- Composites. -/
theorem bareRootedMap_comp {A B C : RootedChainPoint.{u, w} k H X} (f : A ⟶ B) (g : B ⟶ C) :
    bareRootedMap (f ≫ g) = bareRootedMap f ≫ bareRootedMap g :=
  RootedChainPoint.Hom.ext' (bareMap_comp f.chain g.chain) fun {_ D} h h' x => by
    have h₂ : RootSet.IsComap g.chain.operation (RootSet.comap g.chain.operation D) D :=
      RootSet.isComap_comap _ _
    exact (RootedChainPoint.Hom.comp_root f g h (RootSet.IsComap.of_comp h) h₂ x).trans
      (RootedChainPoint.Hom.comp_root (bareRootedMap f) (bareRootedMap g) h'
        (RootSet.IsComap.of_comp h) h₂ x).symm

variable (k H X) in
/-- **Forgetting the bundles** of the chains with roots of a group without Lie algebra. -/
def forgetBundles : RootedChainPoint.{u, w} k H X ⥤ RootedChainPoint.{u, w} k k X where
  obj := bareRooted
  map := bareRootedMap
  map_id := bareRootedMap_id
  map_comp := bareRootedMap_comp

end SatakeTheory

end
