/-
Equivariantizations of solvable fusion categories by finite solvable groups are solvable.
-/
import Canon.Lemmas.Bimod.Transitivity
import Canon.Lemmas.Ostrik.Morita
import Canon.Lemmas.TensorCat.EquivariantFusion.Extension
import Canon.Lemmas.TensorCat.SolvableExtension

/-!
# Equivariantizations of solvable fusion categories

Let `T` be an action of a finite solvable group `G` on a solvable fusion category `C` over an
algebraically closed field `k` of characteristic zero, by `k`-linear functors. The bimodules
over the algebra of functions on `G`, in the equivariantization, form a fusion category graded
by `G` with component of degree `1` tensor equivalent to `C`
(`TensorCat.Equivariant.exists_grading_bimodCat`), so they form a solvable category
(`TensorCat.IsSolvable.of_grading`); hence the equivariantization has a solvable algebra, and is
solvable.

* `TensorCat.Equivariant.isSolvable`: the statement.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Equivariant

variable (k : Type w') [Field k] [IsAlgClosed k] [CharZero k] {G : Type w} [Group G] [Finite G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  (T : GroupAction G C) [∀ g, (T.F g).Additive] [∀ g, (T.F g).Linear k]

/-- The equivariantization of a solvable fusion category by an action of a finite solvable
group is solvable. -/
theorem isSolvable (hG : Group.IsSolvable G) (hC : IsSolvable k C) :
    IsSolvable k (Equivariant T) := by
  have hfus : IsFusion k (Equivariant T) := isFusion k T
  obtain ⟨hmp, hml, hco, hL, hR, A, hfrob, -, hbim, γ, e⟩ := exists_grading_bimodCat k T
  have h1 : IsSolvable k (γ.component 1).FullSubcategory := hC.of_isTensorEquivalent' k e.symm
  have h2 : IsSolvable k (BimodCatB A) := IsSolvable.of_grading k hG γ h1
  exact isSolvable_of_hasSolvableAlgebra k (Equivariant T) (Equivariant T)
    (IsTensorEquivalent.refl k _)
    (HasSolvableAlgebra.of_bimodCat k A hfrob hbim
      (hasSolvableAlgebra_of_isSolvable k (BimodCatB A) (BimodCatB A)
        (IsTensorEquivalent.refl k _) h2))

end Equivariant

end TensorCat
