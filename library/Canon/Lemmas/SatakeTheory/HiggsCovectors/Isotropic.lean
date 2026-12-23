import Canon.Lemmas.DerivedGeometry.Covectors.Pullback
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Basic

/-!
# Nilpotent covectors are isotropic

A covector at a point with values in an algebra is isotropic if it vanishes on the tangent vectors
that come from derivations of the algebra.  Nilpotent covectors of the stack of bundles are.

## Main definition and result

* `DerivedGeometry.ClassicalPrestack.Covector.IsIsotropic`
* `SatakeTheory.MainEquivalence.IsNilpotent.isIsotropic`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k} {x : X.obj} {ξ : Covector x}

variable (ξ) in
/-- A covector is isotropic if it vanishes on the tangent vectors that come from derivations of the
algebra of its point. -/
def IsIsotropic : Prop :=
  ∀ D, ξ.toFun (𝟙 x) D = 0

/-- A covector that vanishes along a map is isotropic. -/
theorem VanishesAlong.isIsotropic {F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (h : ξ.VanishesAlong F) : ξ.IsIsotropic := by
  obtain ⟨z, m, hm, h⟩ := h
  intro D
  have h₁ := ξ.map_comp (F.map (𝟙 z) ≫ m) (𝟙 x) D
  rw [← h₁]
  refine Eq.trans (toFun_congr ξ (Category.comp_id _) rfl) (h (𝟙 z) ⟨_, ?_⟩)
  have := comp_mem_tangentVectors (F.map (𝟙 z) ≫ m) (𝟙 x) D.2
  rwa [Category.comp_id] at this

end DerivedGeometry.ClassicalPrestack.Covector

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.ClassicalPrestack Tori

/-- Nilpotent covectors are isotropic. -/
theorem IsNilpotent.isIsotropic {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
    {L : StackLine (bunStack X (hopfGroup k H))} {x : (squareRootGerbe L).obj} {ξ : Covector x}
    (h : IsNilpotent ξ) : ξ.IsIsotropic := by
  obtain ⟨H', _, _, π, -, h⟩ := h
  exact h.isIsotropic

end SatakeTheory.MainEquivalence

end
