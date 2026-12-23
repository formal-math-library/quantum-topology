import Canon.Geometry.Manifold.Symplectic.ExactLagrangian
import Canon.MicrolocalSheaf.OpenGenerators
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

/-!
# Micro-support of complexes of sheaves

For a complex of sheaves `F` of modules on a manifold `M`, the micro-support of Kashiwara and
Schapira is the closed set of covectors in whose direction the cohomology of `F` does not
propagate. We define it on the unbounded derived category, together with the locally bounded
objects and the derived inverse image.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- An object of the derived category of sheaves on `X` is locally bounded if every point has a
neighbourhood on which its cohomology sheaves vanish outside a finite range of degrees. These
objects form the category `D^lb(k_X)`.

See more: standard notion (Guillermou–Kashiwara–Schapira, Sheaf quantization of Hamiltonian isotopies and
applications to non-displaceability problems, Duke Math. J. 161 (2012), §1).
Convention: the source asks for boundedness on each relatively compact open set of a manifold; on locally compact spaces that is this condition, which is used on every space. Coefficients may be any ring. -/
def IsLocallyBounded : ObjectProperty (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) :=
  fun F => ∀ x : X, ∃ U ∈ 𝓝 x, ∃ a b : ℤ, ∀ y ∈ U, ∀ i, (i < a ∨ b < i) →
    IsZero (((DerivedCategory.homologyFunctor _ i).obj F).presheaf.stalk y)

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))]

/-- The micro-support `SS(F) ⊆ T*M` of an object `F` of the derived category of sheaves on a
manifold `M`. A covector `p` lies outside it when it has a neighbourhood `U` such that, for every
point `x` and every `C¹` function `φ` near `x` with `φ x = 0` and `dφ(x) ∈ U`, the stalk at `x` of
`RΓ_{φ ≥ 0} F` is zero.

See more: standard notion (Guillermou, Kashiwara, Schapira, Sheaf quantization of Hamiltonian isotopies,
arXiv:1005.1517, Definition 1.1).
Convention: test functions are `C¹`. The definition is used for every object of the unbounded derived category and every coefficient ring, the usual case being bounded objects over a field or a ring of finite global dimension. -/
def microSupport [FiniteDimensional ℝ E] [I.Boundaryless]
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of M))) :
    Set (Manifold.CotangentBundle I M) :=
  {p | ∀ U ∈ 𝓝 p, ∃ (x : M) (φ : M → ℝ) (O : Opens (TopCat.of M))
      (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) 1 φ O),
    x ∈ O ∧ φ x = 0 ∧ (⟨x, mfderiv I 𝓘(ℝ, ℝ) φ x⟩ : Manifold.CotangentBundle I M) ∈ U ∧
      ¬ SupportStalkVanishes
        (⟨(O : Set M) ∩ φ ⁻¹' Iio 0, hφ.continuousOn.isOpen_inter_preimage O.2 isOpen_Iio⟩ :
          Opens (TopCat.of M)) x F}

end Manifold

section InverseImage

variable {Y : TopCat.{u}}

omit [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- Inverse image of sheaves of modules along a continuous map is left exact. -/
theorem pullback_preservesFiniteLimits (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{u} k) f) := by
  have : PreservesFiniteLimits ((Opens.map f).op.lan : (_ ⥤ _ ⥤ ModuleCat.{u} k)) :=
    lan_preservesFiniteLimits_of_flat (ModuleCat.{u} k) (Opens.map f)
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

omit [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)] in
/-- Inverse image of sheaves of modules along a continuous map is additive. -/
theorem pullback_additive (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback (ModuleCat.{u} k) f).Additive :=
  have : (TopCat.Sheaf.pushforward (ModuleCat.{u} k) f).Additive :=
    { map_add := fun {F G φ ψ} ↦ (sheafToPresheaf _ _).map_injective (by ext; rfl) }
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f).left_adjoint_additive

attribute [local instance] pullback_preservesFiniteLimits pullback_additive

variable (k) [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)] (f : X ⟶ Y)

/-- The derived inverse image `f⁻¹ : D(k_Y) ⥤ D(k_X)` along a continuous map, induced by the exact
inverse image of sheaves.

Original citation: Kashiwara, Schapira, Sheaves on Manifolds.
See more: standard notion (Schnell, Algebraic D-modules (lecture notes)). -/
def derivedInverseImage :
    DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y) ⥤
      DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X) :=
  (TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedCategory

end InverseImage

end MicrolocalSheaf
