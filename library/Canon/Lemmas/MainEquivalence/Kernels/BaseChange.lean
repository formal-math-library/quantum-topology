import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Base change of functors with kernels

Let `a : X ⥤ H` and `b : Y ⥤ H` be functors to a monoidal category and `K` an object of `H`.  To `x`
belongs the object `y` with a universal arrow from `a x ⊗ K` to `b y`.  With pullbacks of sheaves as
functors this is pullback, tensor product with the kernel `K` and pushforward.  It commutes with
pullback along a map of correspondences that keeps the universal arrows.

## Main results

* `CategoryTheory.KernelFunctor.nonempty_iso_pullback`: base change.
-/

noncomputable section

namespace CategoryTheory.KernelFunctor

open MonoidalCategory Functor.IsUniversalArrowTo

variable {X Y X' Y' H H' : Type*} [Category* X] [Category* Y] [Category* X'] [Category* Y']
  [Category* H] [Category* H'] [MonoidalCategory H] [MonoidalCategory H'] {a : X ⥤ H} {b : Y ⥤ H}
  {a' : X' ⥤ H'} {b' : Y' ⥤ H'} {h : H ⥤ H'} [h.Monoidal] {x : X ⥤ X'} {y : Y ⥤ Y'} {K : H}
  {K' : H'} {Φ : X ⥤ Y} {Ψ : X' ⥤ Y'}

/-- **Functors with kernels commute with base change.** -/
theorem nonempty_iso_pullback (i : a ⋙ h ≅ x ⋙ a') (j : b ⋙ h ≅ y ⋙ b') (e : h.obj K ≅ K')
    {η : a ⋙ tensorRight K ⟶ Φ ⋙ b} {ζ : a' ⋙ tensorRight K' ⟶ Ψ ⋙ b'}
    (hη : ∀ A, b'.IsUniversalArrowTo (h.map (η.app A) ≫ j.hom.app (Φ.obj A)))
    (hζ : ∀ A, b'.IsUniversalArrowTo (ζ.app A)) : Nonempty (Φ ⋙ y ≅ x ⋙ Ψ) := by
  let s : (a ⋙ tensorRight K) ⋙ h ≅ x ⋙ a' ⋙ tensorRight K' :=
    Functor.isoWhiskerLeft a (Functor.Monoidal.commTensorRight h K).symm ≪≫
      Functor.isoWhiskerRight i (tensorRight (h.obj K)) ≪≫
      Functor.isoWhiskerLeft (x ⋙ a') ((tensoringRight H').mapIso e)
  obtain ⟨r, -⟩ := exists_natIso s (J := Φ ⋙ y) (J' := x ⋙ Ψ)
    (η := (Functor.whiskerRight η h ≫ Functor.whiskerLeft Φ j.hom : _ ⟶ (Φ ⋙ y) ⋙ b')) hη
    (η' := (Functor.whiskerLeft x ζ : _ ⟶ (x ⋙ Ψ) ⋙ b')) fun A => hζ (x.obj A)
  exact ⟨r⟩

end CategoryTheory.KernelFunctor

end
