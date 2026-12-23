import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus
import Canon.Lemmas.SatakeTheory.HeckeKernel.ImageRoots

/-!
# Gerbes of square roots over covered loci

Let a line on a prestack be the inverse image of another line.  A cover of a set of points of the
base is covered by the gerbes of square roots of the two lines in the same way, and maps of square
roots are those of their images if this holds for the points.

## Main results

* `SatakeTheory.MainEquivalence.coversLocus_squareRootGerbeMap`: covers of a locus.
* `SatakeTheory.MainEquivalence.bijective_map_squareRootGerbeMap`: maps of square roots.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open SatakeTheory (CoversLocus)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {A B : ClassicalPrestack k}
  {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {L : StackLine B} {K : StackLine A}

/-- **Covers of a locus lift to gerbes of square roots.** -/
theorem coversLocus_squareRootGerbeMap (e : K.Iso (L.pullback F)) {S : Set B.obj}
    (h : CoversLocus F S) :
    CoversLocus (squareRootGerbeMap F e) {y | SquareRootPoint.point y ∈ S} where
  mem P hP := h.mem (SquareRootPoint.point P) hP
  exists_smooth a ha hR p := by
    obtain ⟨b, m, hm, hp⟩ := h.exists_smooth (SquareRootPoint.point a) ha hR p
    obtain ⟨Q, rfl, n, hn⟩ := HeckeKernel.exists_hom_image F e a b m
    rw [eqToHom_refl, F.map_id] at hn
    obtain rfl : SquareRootPoint.Hom.point n = m := (Category.comp_id _).symm.trans hn
    exact ⟨Q, n, hm, hp⟩

/-- **Maps of square roots** are those of their images if this holds for the points. -/
theorem bijective_map_squareRootGerbeMap (e : K.Iso (L.pullback F)) {P Q : (squareRootGerbe K).obj}
    (h : Function.Bijective
      (F.map : (SquareRootPoint.point P ⟶ SquareRootPoint.point Q) → _)) :
    Function.Bijective ((squareRootGerbeMap F e).map : (P ⟶ Q) → _) := by
  refine ⟨fun f g hfg => SquareRootPoint.Hom.ext (h.1 (congrArg SquareRootPoint.Hom.point hfg))
    (AddMonoidHom.ext fun x => DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root hfg) x),
    fun m => ?_⟩
  obtain ⟨χ, hχ⟩ := h.2 (SquareRootPoint.Hom.point m)
  obtain ⟨n, -, hn⟩ := HeckeKernel.exists_imageMap F e χ m hχ.symm
  exact ⟨n, hn⟩

end SatakeTheory.MainEquivalence
