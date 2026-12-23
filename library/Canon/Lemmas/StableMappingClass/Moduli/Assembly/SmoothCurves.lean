/-
Stable curves from connected surfaces with marked points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# Smooth curves

A connected compact surface of genus `g` with `n` distinct marked points, `2 < 2 g + n`, is a
smooth stable curve.

## Main results

* `exists_smooth_of_connected`: the curve.
-/

open Function Set

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [CompactSpace X] [ConnectedSpace X]

/-- **A connected surface with marked points gives a smooth curve.** -/
theorem exists_smooth_of_connected (hg : Surface.genus X = g) (h : 2 < 2 * g + n)
    (mark : Fin n → X) (hmark : Injective mark) :
    ∃ (C : StableNodalCurve g n) (e : RiemannSurface.Biholomorph X C.carrier),
      C.nodes = 0 ∧ ∀ j, C.mark j = e.toEquiv (mark j) := by
  have : Nonempty X := ConnectedSpace.toNonempty
  obtain ⟨hsum, hcard⟩ := sum_genus_of_connected (X := X)
  obtain ⟨C, e, hP, hm⟩ := exists_stableNodalCurve g (∅ : Set (Sym2 X)) finite_empty
    (fun _ h => h.elim) (fun _ h => h.elim) mark hmark (fun _ _ h => h.elim)
    (fun F hF _ x y => PreconnectedSpace.constant inferInstance hF)
    (by rw [hsum, hcard, hg, ncard_empty]) fun x => by
      rw [PreconnectedSpace.connectedComponent_eq_univ x,
        genus_eq_of_homeomorph (Homeomorph.Set.univ X), hg]
      simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, union_empty,
        inter_univ]
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hmark, Nat.card_fin]
      omega
  exact ⟨C, e, by rw [← ncard_nodePairs, ← hP, image_empty, ncard_empty], hm⟩

end StableMappingClass.Moduli
