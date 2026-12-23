/-
Canonical systems of orientations on windings with a joined basepoint.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.JoinedValues
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.IntegralLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.WoundOverlay
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundSystems

/-!
# Canonical systems at a joined point

The values of periodic domains at a point joined to the basepoint of a frame do not depend on the
winding.  If they are the pairings with the first Chern class of a class of fields, then this class
has a canonical system of orientations on all windings by many turns with this basepoint (Ozsváth
and Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Section 10).

## Main result

* `RefinedNotions.OpenBookClass.holdsForWindings_isCanonicalOrientation`
-/

open scoped Manifold ContDiff Matrix
open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerTheory.TorsionNonvanishing FloerTheory.TwistedInfinity

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Canonical systems at a joined point**: let the value there of the periodic domain of each
wound direction be the opposite of the pairing of `s` with it.  Then `s` has a canonical system of
orientations on all windings by many turns with this basepoint. -/
theorem holdsForWindings_isCanonicalOrientation (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {v : Fin (D.genus + 1 - 1) → ℤ}
    (hv : IsChernVector D s v) {k : ℕ} {F : WindFrame D.Surface (D.genus + 1 - 1) k}
    (hFl : F.lower = D.lower) {w : D.Surface} (hj : F.IsJoined w) {r : ℕ} (e₀ : Fin r ↪ Fin k)
    (hwv : ∀ i x, (∀ l θ, F.lower l (Circle.exp θ) ∉ circleSet F.core →
      HasJump (F.periodic (e₀ i)) (F.lower l) θ (x l)) → F.periodic (e₀ i) w = -(x ⬝ᵥ v)) :
    HoldsForWindings F fun N h _ =>
      ∀ E e, IsOverlay D (F.family (Finset.univ.map e₀) (-(N : ℤ)) h) w E e →
        ∃ or, E.IsCanonicalOrientation or s := by
  obtain ⟨N₁, h₁⟩ := (hasIntegralLines F hd e₀).and
    (holdsForWindings_of_values D hd hv hFl (Finset.univ.map e₀))
  refine ⟨N₁ + 1, fun N hN => ?_⟩
  obtain ⟨δ, hδ, h₁⟩ := h₁ N (by omega)
  refine ⟨min δ (1 / 2), lt_min hδ one_half_pos, fun h hflat hw E e hE => ?_⟩
  obtain ⟨hlines, H⟩ := h₁ h (hflat.mono (min_le_left _ _)) hw
  have hh (q s) : |h q s| ≤ 1 / 2 := ((hflat q).2.2 s).1.trans (min_le_right _ _)
  have hn : -(N : ℤ) ≠ 0 := by omega
  obtain ⟨hinf, x, hx, r, hxr, y, hy, hyr⟩ := H w
    (fun h => h.elim hj.notMem_lower (hj.apply_eq_sum hw hh (f := 0)
      SpinAdmissible.isPeriodicDomain_zero).1) (fun f x hf hx => by
      rw [(hj.apply_eq_sum hw hh hf).2, dotProduct_eq_sum_exponent hw
        (c := fun b => -F.periodic b w) (fun b hb x hx => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
          rw [hwv i x hx, neg_neg]) hf hx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring) E e hE
  obtain ⟨Δ⟩ := Diag.nonempty_analyticData (windDiagram hd (Finset.univ.map e₀) hw)
  have hnot (i) := hw.turn_notMem hn (Finset.univ.map e₀) i
  have hel : range (fun i => range (e ∘ F.lower i)) = range (range ∘ E.lower) :=
    hFl ▸ hE.range_lower
  exact exists_isCanonicalOrientation_of_lines (P := windDiagram hd (Finset.univ.map e₀) hw) rfl
    (hw.isAdmissible hd hn _) (hE.genus_eq ▸ hd) e hE.isOrientationPreservingOn
    hel hE.range_upper hx hxr hyr hy hinf (fun i => (hnot _).1)
    (fun i => (hnot _).2) (arePeriodicCoordinates_turn F hw e₀) (hlines Δ)

end RefinedNotions.OpenBookClass

end
