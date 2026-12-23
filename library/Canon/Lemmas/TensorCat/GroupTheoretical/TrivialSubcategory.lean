/-
The trivial Tannakian subcategory of the centre of Vec_G^ω.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterTrivial
import Canon.Lemmas.TensorCat.GroupTheoretical.RepLagrangian

/-!
# A Tannakian subcategory of the centre of `Vec_G^ω` that is not Lagrangian

The central objects of degree `1` on which the group acts trivially are the multiples of the
unit object. They form a Tannakian fusion subcategory, equivalent to `Rep(1)`, which every
object centralizes; so it is Lagrangian only for the trivial group
(`TensorCat.VecG.not_isLagrangianSubcategory_centerTrivial`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter

variable {k : Type u} [Field k] {G : Type} [Group G] {ω : mulCocycles₃ G kˣ}

variable [Finite G]

/-- For a nontrivial group the trivial objects satisfy every condition on a Lagrangian
subcategory but that of being their own centralizer, and so are not Lagrangian. -/
theorem not_isLagrangianSubcategory_centerTrivial [Nontrivial G] :
    ¬ IsLagrangianSubcategory k (centerTrivial k ω) := fun h => by
  have htop : centerTrivial k ω = ⊤ :=
    h.centralizer_eq.symm.trans centralizer_centerTrivial
  have hR : centerTrivial k ω (centerOfMat (ω := ω) (regularMat k G)) := by rw [htop]; trivial
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg ((regularMat_eq_one_iff g).1
    ((centerNormMat_centerOfMat (ω := ω) (regularMat k G) g).symm.trans (hR.2 g)))

end VecG

end TensorCat
