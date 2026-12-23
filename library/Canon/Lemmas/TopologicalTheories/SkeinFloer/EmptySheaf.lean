import Canon.MicrolocalSheaf.MicroSupport
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Sheaves of modules on an empty space

Every sheaf of modules, every complex of them and every object of the derived category that such
a complex gives is zero on an empty space.
-/

open CategoryTheory Limits Opposite TopologicalSpace

namespace FarTopology.SkeinFloer

attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k] {X : TopCat.{0}} [IsEmpty X]

/-- A sheaf of modules on an empty space is zero. -/
theorem isZero_sheaf_of_isEmpty (F : X.Sheaf (ModuleCat.{0} k)) : IsZero F := by
  have h : IsZero F.obj := (Functor.isZero_iff _).2 fun U => by
    have hU : U.unop = (⊥ : Opens X) := Opens.ext (Subsingleton.elim _ _)
    obtain ⟨V⟩ := U
    simp only at hU
    subst hU
    exact F.isTerminalOfEmpty.isZero
  refine (IsZero.iff_id_eq_zero _).2 ?_
  apply CategoryTheory.Sheaf.hom_ext
  exact h.eq_of_src _ _

/-- A complex of sheaves of modules on an empty space is zero in the derived category. -/
theorem isZero_derivedCategory_of_isEmpty (K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ) :
    IsZero (DerivedCategory.Q.obj K) := by
  refine Functor.map_isZero _ ((IsZero.iff_id_eq_zero _).2 ?_)
  ext i
  exact (isZero_sheaf_of_isEmpty (K.X i)).eq_of_src _ _

end FarTopology.SkeinFloer
