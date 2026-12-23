import Canon.Lemmas.StableHomotopy.Basic

/-!
# Maps of spectra that are homotopic level by level

Two maps of spectra that are on every level homotopic, relative to the base point, induce the same
maps on the homotopy groups, although the homotopies need not commute with the structure maps.

## Main statements

* `SequentialSpectrum.homotopyGroupMap_eq_of_levelHomotopy`
-/

universe u

open CategoryTheory
open scoped unitInterval

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}}

/-- Maps that are based homotopic on every level agree on the homotopy groups. -/
theorem homotopyGroupMap_eq_of_levelHomotopy {f g : X ⟶ Y}
    (H : ∀ k, C(X.space k × I, Y.space k)) (h0 : ∀ k x, H k (x, 0) = Hom.app f k x)
    (h1 : ∀ k x, H k (x, 1) = Hom.app g k x) (hb : ∀ k t, H k (X.base k, t) = Y.base k) (p : ℤ) :
    f.homotopyGroupMap p = g.homotopyGroupMap p := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨j, x, rfl⟩ := homotopyGroupOf_surjective X p x
  induction x using Quotient.inductionOn with
  | _ γ =>
    refine (Hom.homotopyGroupMap_of _ _ _ _).trans
      (Eq.trans ?_ (Hom.homotopyGroupMap_of _ _ _ _).symm)
    refine congrArg _ (Quotient.sound ?_)
    exact ⟨{
      toFun := fun q => H _ (γ q.2, q.1)
      continuous_toFun := (H _).continuous.comp
        ((γ.1.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun y => h0 _ _
      map_one_left := fun y => h1 _ _
      prop' := fun t y hy => by
        show H _ (γ y, t) = Hom.app f _ (γ y)
        rw [show γ y = X.base _ from γ.2 y hy, hb, f.app_base] }⟩

end SequentialSpectrum
