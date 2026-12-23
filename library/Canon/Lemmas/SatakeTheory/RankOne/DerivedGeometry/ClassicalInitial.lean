import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# The ground ring among classical points

An animated algebra from a dg algebra with homology in degree zero only is discrete, and the
discrete animated algebras are the commutative algebras, of which the ground ring is the initial
one.  So a prestack with a point over the ground ring that is initial among its points, such as a
fibre at a point over the ground ring, has an affine classical truncation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The homotopy groups of the animated algebra of a dg algebra vanish where its homology
does. -/
theorem subsingleton_homotopyGroup_toAnimated [Algebra ℚ k] {m : SimplexCategoryᵒᵖ}
    (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1)) (n : ℕ)
    (h : (DGModule.self (simplexAlgebra σ i).1.obj).HomologyVanishes n) :
    Subsingleton (animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) i) := by
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨z, rfl⟩ := surjective_homotopyClass σ i n c
  exact (homotopyClass_eq_zero_iff σ i n z).2 (h ⟨z.2.1, z.2.2⟩)

/-- A dg algebra with homology in degree zero only gives a discrete animated algebra. -/
theorem toAnimated_mem_discreteAnimatedObjects [Algebra ℚ k] {R : (DGAlgebra k) _⦋0⦌}
    (h : ∀ i : ℤ, i ≠ 0 → (DGModule.self (algebraOf R).1.obj).HomologyVanishes i) :
    (toAnimated k).app _ R ∈ discreteAnimatedObjects k := by
  refine (mem_discreteAnimatedObjects_iff k _).2
    ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ((toAnimated k).app _ R).2,
      (animatedAlgebras.isTruncated_zero_iff _).1 fun n hn => ?_⟩
  exact subsingleton_homotopyGroup_toAnimated R 0 n (h n (by omega))

end SatakeTheory.RankOne.DerivedGeometry

end
