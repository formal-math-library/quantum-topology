/-
Differential operators between bundles in terms of modules over the smooth functions.
-/
import Canon.DerivedGeometry.DifferentialOperator
import Canon.Geometry.Manifold.DifferentialOperator

/-!
# Differential operators over the algebra of smooth functions

The smooth sections of a vector bundle form a module over the smooth real functions, and a linear
map between the sections of two bundles is a differential operator of order at most `m` if and only
if it is one in the sense of Grothendieck, for maps of modules over the smooth functions.  Iterated
commutators are symmetric in the functions.

## Main results

* `Manifold.contMDiffSections.functionModule`: the module of smooth sections.
* `Manifold.isDifferentialOperator_iff_isDifferentialOperatorLE`: the two notions agree.
* `Manifold.commutatorFun_commutatorFun_comm`: iterated commutators are symmetric.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- The commutators of an operator with two functions can be taken in either order. -/
theorem commutatorFun_commutatorFun_comm
    (D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W)
    (f h : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    commutatorFun (commutatorFun D f) h = commutatorFun (commutatorFun D h) f := by
  have hfh (s : contMDiffSections I 𝕜 F V) :
      contMDiffSections.smulFun f (contMDiffSections.smulFun h s) =
        contMDiffSections.smulFun h (contMDiffSections.smulFun f s) :=
    Subtype.ext (funext fun x => smul_comm (f x : 𝕜) (h x : 𝕜) (s.1 x))
  refine LinearMap.ext fun s => Subtype.ext (funext fun x => ?_)
  simp only [commutatorFun, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hfh,
    Submodule.coe_sub, Pi.sub_apply, contMDiffSections.smulFun_apply]
  rw [smul_comm (h x : 𝕜) (f x : 𝕜)]
  abel

/-- The smooth sections of a vector bundle as a module over the smooth real functions. -/
@[reducible]
def contMDiffSections.functionModule :
    Module C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ (contMDiffSections I 𝕜 F V) where
  smul f s := contMDiffSections.smulFun f s
  one_smul s := Subtype.ext (funext fun x => by
    show ((1 : ℝ) : 𝕜) • s.1 x = s.1 x
    rw [RCLike.ofReal_one, one_smul])
  mul_smul f g s := Subtype.ext (funext fun x => by
    show ((f x * g x : ℝ) : 𝕜) • s.1 x = (f x : 𝕜) • (g x : 𝕜) • s.1 x
    rw [RCLike.ofReal_mul, mul_smul])
  smul_zero f := map_zero _
  smul_add f := map_add _
  add_smul f g s := Subtype.ext (funext fun x => by
    show ((f x + g x : ℝ) : 𝕜) • s.1 x = (f x : 𝕜) • s.1 x + (g x : 𝕜) • s.1 x
    rw [RCLike.ofReal_add, add_smul])
  zero_smul s := Subtype.ext (funext fun x => by
    show ((0 : ℝ) : 𝕜) • s.1 x = 0
    rw [RCLike.ofReal_zero, zero_smul])

attribute [local instance] contMDiffSections.functionModule

variable [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ 𝕜 (V x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ 𝕜 (W x)]

/-- Real scalars act on the smooth sections as constant functions. -/
theorem contMDiffSections.isScalarTower_function :
    IsScalarTower ℝ C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ (contMDiffSections I 𝕜 F V) where
  smul_assoc c f s := Subtype.ext (funext fun x => by
    show ((c * f x : ℝ) : 𝕜) • s.1 x = c • (f x : 𝕜) • s.1 x
    rw [RCLike.ofReal_mul, mul_smul, ← RCLike.real_smul_eq_coe_smul])

attribute [local instance] contMDiffSections.isScalarTower_function

/-- A linear map between the smooth sections of two bundles is a differential operator of order at
most `m` if and only if it is one for the modules over the algebra of smooth functions. -/
theorem isDifferentialOperator_iff_isDifferentialOperatorLE {m : ℕ}
    {D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W} :
    IsDifferentialOperator m D ↔
      DerivedGeometry.IsDifferentialOperatorLE C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ m (D.restrictScalars ℝ) := by
  induction m generalizing D with
  | zero =>
    exact ⟨fun h f s => sub_eq_zero.1 (LinearMap.congr_fun (h f) s),
      fun h f => LinearMap.ext fun s => sub_eq_zero.2 (h f s)⟩
  | succ m ih => exact forall_congr' fun f => ih

end Manifold

end
