import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action
import Canon.Lemmas.StatementNotions.SatakeTorus.DeRhamDegree

/-!
# Translates of points of the affine Grassmannian

A point of `LG/L⁺G` has exactly one translate by a loop, that given by the action of the loop group
on the quotient sheaf.  For a torus the degree of the translate is the sum of the degrees, so the
arcs fix every point, and a point of the convolution Grassmannian is the class of a loop and a
point exactly when the degrees of its two images are those of the loop and of the translate.

## Main results

* `StatementNotions.SatakeTorus.isTranslate_iff`: the translate is that of the action.
* `StatementNotions.SatakeTorus.isTranslate_iff_degree`: for a torus it is given by the degrees.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement

namespace StatementNotions.SatakeTorus

section General

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {R S : CommAlgCat.{u} k}

/-- **A point has exactly one translate by a loop.** -/
theorem isTranslate_iff {g : LoopGroup k H R} {y z : (loopQuotient k H).obj R} :
    IsTranslate g y z ↔ z = loopSMul g y := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨T, hT, hy⟩ := exists_cover_loopQuotientPoint y
    refine loopQuotient_ext_of_cover hT fun S f hf => ?_
    obtain ⟨l, hl⟩ := hy S f hf
    rw [h f _ l rfl hl, loopSMul_map, hl]
    exact (loopSMul_point _ l).symm
  · rintro rfl S f g' l rfl hl
    rw [loopSMul_map, hl]
    exact loopSMul_point _ l

/-- Translates are carried to translates by maps of algebras. -/
theorem IsTranslate.map {g : LoopGroup k H R} {y z : (loopQuotient k H).obj R}
    (h : IsTranslate g y z) (f : R ⟶ S) :
    IsTranslate (R := S) ((loopGroupPresheaf k H).map f g) ((loopQuotient k H).map f y)
      ((loopQuotient k H).map f z) := by
  intro T f' g' l hg hl
  rw [← Functor.map_comp_apply]
  refine h (f ≫ f') g' l ?_ ?_
  · rw [← hg]
    exact Functor.map_comp_apply (loopGroupPresheaf k H ⋙ forget _) f f' g
  · rw [Functor.map_comp_apply, hl]

end General

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {R S : CommAlgCat.{u} k}

/-- An arc fixes the class of every loop of a torus. -/
theorem loopSMul_arc (g : ArcGroup k (AddMonoidAlgebra k M) R)
    (y : (loopQuotient k (AddMonoidAlgebra k M)).obj R) :
    loopSMul (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) R g) y = y := by
  obtain ⟨l, rfl⟩ := loopQuotientPoint_torus_surjective k M R y
  rw [loopSMul_point]
  exact congrArg cosetPoint (arc_smul_coset g (AffineGrassmannian.ofLoop k _ R l))

/-- **The arcs fix every point.** -/
theorem isTranslate_arc_iff {g : ArcGroup k (AddMonoidAlgebra k M) R}
    {y z : (loopQuotient k (AddMonoidAlgebra k M)).obj R} :
    IsTranslate (ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) R g) y z ↔ y = z := by
  rw [isTranslate_iff, loopSMul_arc, eq_comm]

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The degree of a translate is the sum of the degrees. -/
theorem degree_loopSMul (g : LoopGroup k (AddMonoidAlgebra k M) (Red R)) (y : DRPoint k M R)
    (p : PrimeSpectrum R) :
    degree (loopSMul g y) p = degree (loopQuotientPoint k _ _ g) p + degree y p := by
  obtain ⟨l, rfl⟩ := loopQuotientPoint_torus_surjective k M (Red R) y
  rw [loopSMul_point]
  exact degree_smul g (AffineGrassmannian.ofLoop k _ _ l) p

/-- **For a torus a translate is given by the degrees.** -/
theorem isTranslate_iff_degree {g : LoopGroup k (AddMonoidAlgebra k M) (Red R)}
    {y z : DRPoint k M R} :
    IsTranslate g y z ↔
      ∀ p, degree z p = degree (loopQuotientPoint k _ _ g) p + degree y p := by
  rw [isTranslate_iff]
  refine ⟨?_, fun h => degree_injective (LocallyConstant.ext fun p => ?_)⟩
  · rintro rfl p
    exact degree_loopSMul g y p
  · rw [h, degree_loopSMul]

end StatementNotions.SatakeTorus

end
