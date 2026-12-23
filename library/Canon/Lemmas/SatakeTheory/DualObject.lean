import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.SatakeTheory.DualObject

/-!
# Duals and inverses

An object of a symmetric monoidal infinity-category is a dual of another exactly if the two form an
exact pairing in the symmetric monoidal homotopy category.  So a dual is unique up to isomorphism, and
the duals of an invertible object are its inverses.

## Main results

* `SatakeTheory.isDualObject_iff_exactPairing`, `SatakeTheory.IsDualObject.nonempty_iso`,
  `SatakeTheory.IsDualObject.symm`, `SatakeTheory.IsDualObject.map`;
* `SatakeTheory.isDualObject_iff_isTensorOf`: duals of an invertible object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat InfinityCat.Operators

namespace SatakeTheory

variable {C : SymmetricMonoidalInfinityCategory.{u}} {x y y' : (underlying C.proj : SSet.{u}) _⦋0⦌}

/-- Duals are exact pairings in the symmetric monoidal homotopy category. -/
theorem isDualObject_iff_exactPairing : IsDualObject C.proj x y ↔
    Nonempty (ExactPairing (underlyingColour x) (underlyingColour y)) :=
  ⟨fun h => nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C) _ _ h,
    fun ⟨_⟩ => isDualPair_of_exactPairing (isOperatorCategory_homotopyIndex C)
      (underlyingColour x) (underlyingColour y)⟩

/-- If `y` is a dual of `x`, then `x` is a dual of `y`. -/
theorem IsDualObject.symm (h : IsDualObject C.proj x y) : IsDualObject C.proj y x := by
  obtain ⟨_⟩ := isDualObject_iff_exactPairing.1 h
  exact isDualObject_iff_exactPairing.2 ⟨BraidedCategory.exactPairing_swap _ _⟩

/-- Two duals of one object are isomorphic in the homotopy category. -/
theorem IsDualObject.nonempty_iso (h : IsDualObject C.proj x y) (h' : IsDualObject C.proj x y') :
    Nonempty (hoObj y ≅ hoObj y') := by
  obtain ⟨e⟩ := isDualObject_iff_exactPairing.1 h
  obtain ⟨e'⟩ := isDualObject_iff_exactPairing.1 h'
  have := isEquivalence_underlyingToColours C
  exact ⟨(underlyingToColours C).preimageIso (rightDualIso e e')⟩

/-- A symmetric monoidal functor sends duals to duals. -/
theorem IsDualObject.map {D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
    (hF : IsSymMonFunctor C.proj D.proj F) (h : IsDualObject C.proj x y) :
    IsDualObject D.proj ((underlyingMap F hF.1).app _ x) ((underlyingMap F hF.1).app _ y) := by
  let Φ := Truncated.mapHomotopyCategory ((truncation 2).map F)
  have hΦ : Φ ⋙ homotopyIndex D.proj = homotopyIndex C.proj :=
    (mapHomotopyCategory_comp_indexFunctor (projNerve D) F).trans
      (congrArg (fun g => indexFunctor (D := FinPtd.{u}) g) hF.1)
  change IsDualPair (homotopyIndex C.proj) _ _ at h
  refine isDualPair_map Φ (fun {R S} f {a b} φ hφ => ?_) (hΦ.symm ▸ h)
  rw [hΦ] at hφ
  exact isStronglyCocartesian_map (p := projNerve C) (p' := projNerve D)
    C.isSymmetricMonoidal.isCoCartesianFibration F hF.1 hF.2 f φ hφ

/-- A dual of an invertible object is an inverse of it. -/
theorem isDualObject_iff_isTensorOf
    (hx : ∃ (x' : (underlying C.proj : SSet.{u}) _⦋0⦌) (o : C.total _⦋0⦌),
      IsTensorOf C.proj ![x.1, x'.1] o ∧ IsTensorOf C.proj ![] o) :
    IsDualObject C.proj x y ↔
      ∃ o, IsTensorOf C.proj ![x.1, y.1] o ∧ IsTensorOf C.proj ![] o := by
  have lies : ∀ {o}, IsTensorOf C.proj ![] o → o ∈ (underlying C.proj).obj (Opposite.op ⦋0⦌) := by
    rintro o ⟨_, -, e, -, he⟩
    exact (vertex_mem_fibre_iff C.proj _ o).2 ((e.map C.proj).tgt_eq.symm.trans
      ((congrArg _ he).trans (NFin.fold.{u} 0).tgt_eq))
  have inverse : ∀ {x' o}, IsTensorOf C.proj ![x.1, x'.1] o → IsTensorOf C.proj ![] o →
      IsDualObject C.proj x x' := by
    intro x' o h h₀
    obtain ⟨i⟩ := isTensorOf_pair_iff (t := ⟨o, lies h₀⟩).1 h
    obtain ⟨j⟩ := nonempty_iso_unit_of_isTensorOf h₀ (underlyingColour (C := C) ⟨o, lies h₀⟩).2
    obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso (j.symm ≪≫ i) (β_ _ _ ≪≫ i.symm ≪≫ j)
    exact isDualObject_iff_exactPairing.2 ⟨p⟩
  refine ⟨fun h => ?_, fun ⟨o, h, h₀⟩ => inverse h h₀⟩
  obtain ⟨x', o, h', h₀⟩ := hx
  obtain ⟨i⟩ := (inverse h' h₀).nonempty_iso h
  obtain ⟨j⟩ := isTensorOf_pair_iff (t := ⟨o, lies h₀⟩).1 h'
  exact ⟨o, isTensorOf_pair_iff (t := ⟨o, lies h₀⟩).2
    ⟨j ≪≫ whiskerLeftIso _ ((underlyingToColours C).mapIso i)⟩, h₀⟩

end SatakeTheory
