/-
The shadows of the kinked cores have no triple points.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Shadow
import Canon.Lemmas.Skein.MarkedReidemeister.Framed

/-!
# The kinked cores have no triple points

Let `b` be a family of bands realising a marked diagram `D`, with a system of windows, and let
`c'` be the cores of `b` with kinks in the windows (`Skein.FramedKink.IsKinked`).  The shadows
of the curves `c'` have no triple points: far from the windows they are the curves of `D`, which
has none; a point of the shadow of a window is not on the shadow of a parameter far from the
windows nor of another window; and inside one window the shadow is the plane kink, whose only
double point is passed at two opposite coordinates.

## Main result

* `Skein.FramedKink.IsKinked.sameParam_or_of_proj_eq`: of three parameters of the kinked cores
  with the same shadow two are the same.
-/

open scoped Manifold ContDiff

namespace Skein.FramedKink

open Diagram Diagram.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {b : Fin n → ℝ × ℝ → M} {W : Type*}
  {win : W → Window n M F} {h : W → ℤ} {c' : Fin n → ℝ → M}

/-- **The kinked cores have no triple points.**  Of three parameters at which the kinked cores
of a family of bands realising a marked diagram have the same shadow, two are the same parameter
of the same curve. -/
theorem IsKinked.sameParam_or_of_proj_eq (hk : IsKinked b win h c')
    (hw : IsWindowSystem o p b win) {D : MarkedDiagram J F n} (hb : IsRealizationBand D o p b)
    {i j k : Fin n} {u u' u'' : ℝ} (h1 : p (c' i u) = p (c' j u'))
    (h2 : p (c' j u') = p (c' k u'')) :
    SameParam i j u u' ∨ SameParam j k u' u'' ∨ SameParam i k u u'' := by
  rcases inWindow_or_far hw i u with ⟨w, t, hI⟩ | hF
  · rcases inWindow_or_far hw j u' with ⟨w', t', hI'⟩ | hF'
    · rcases inWindow_or_far hw k u'' with ⟨w'', t'', hI''⟩ | hF''
      · -- three parameters of windows: one window, and two coordinates are equal
        obtain ⟨rfl, ht⟩ := hk.eq_of_proj_eq hw hI hI' h1
        obtain ⟨rfl, ht'⟩ := hk.eq_of_proj_eq hw hI' hI'' h2
        rcases ht with rfl | ⟨rfl, -⟩
        · exact Or.inl (hI.sameParam hI')
        · rcases ht' with rfl | ⟨rfl, -⟩
          · exact Or.inr (Or.inl (hI'.sameParam hI''))
          · rw [neg_neg] at hI''
            exact Or.inr (Or.inr (hI.sameParam hI''))
      · exact absurd h2 (hk.proj_ne_of_far hw hI' hF'')
    · exact absurd h1 (hk.proj_ne_of_far hw hI hF')
  · rcases inWindow_or_far hw j u' with ⟨w', t', hI'⟩ | hF'
    · exact absurd h1.symm (hk.proj_ne_of_far hw hI' hF)
    · rcases inWindow_or_far hw k u'' with ⟨w'', t'', hI''⟩ | hF''
      · exact absurd h2.symm (hk.proj_ne_of_far hw hI'' hF')
      · -- three parameters far from the windows: the curves of the diagram
        rw [hk.apply_eq_of_far hF, hk.apply_eq_of_far hF', hb.2.1, hb.2.1] at h1
        rw [hk.apply_eq_of_far hF', hk.apply_eq_of_far hF'', hb.2.1, hb.2.1] at h2
        exact D.no_triple h1 h2

end Skein.FramedKink
