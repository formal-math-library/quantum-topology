/-
The Euler characteristic of a pattern drawn on the sphere.
-/
import Canon.Lemmas.Manifold3.Pattern.SphereCount
import Canon.Lemmas.SphereArcs.Count

/-!
# Patterns drawn on the sphere

A connected finite pattern drawn on the sphere by places and arcs, one region for each triangle and
each square, has Euler characteristic two, by Euler's formula for arcs between pieces of the
sphere.

## Main results

* `Manifold3.Pattern.patternEuler_eq_two_of_arcSystem`: the characteristic.
-/

noncomputable section

namespace Manifold3.Pattern

/-- **A pattern drawn on the sphere has Euler characteristic two**: pieces at the faces, arcs
along the edges, and as many regions as triangles and squares. -/
theorem patternEuler_eq_two_of_arcSystem {G F : Type} [Group G] [MulAction G F] [Subsingleton G]
    [Finite F] [DecidableEq F] {D : SimpleGraph F} (hconn : D.Connected) [Fintype D.edgeSet]
    (A : SphereArcs.ArcSystem F D.edgeSet) (hends : ∀ e, s(A.first e, A.last e) = e.1)
    (hregions : (A.regions Finset.univ).ncard = Nat.card {t : Finset F // D.IsNClique 3 t} +
      Nat.card {s : Finset F // IsSquareSet D s}) :
    patternEuler G D = 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨f, S, hS, hA, -, hcard, -⟩ := A.exists_count Finset.univ
  have hconst : ∀ u v, f u = f v := fun u v => by
    obtain ⟨w⟩ := hconn.preconnected u v
    induction w with
    | nil => rfl
    | @cons x y z h _ ih =>
      refine Eq.trans ?_ ih
      have e := hA ⟨s(x, y), h⟩ (Finset.mem_univ _)
      rcases Sym2.eq_iff.1 (hends ⟨s(x, y), h⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at e
      · rw [h1, h2] at e
        exact e.symm
  obtain ⟨u⟩ := hconn.nonempty
  rw [Finset.card_eq_one.2 ⟨f u, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_image_of_mem f (Finset.mem_univ u), fun x hx => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      exact hconst v u⟩⟩, Finset.card_univ, ← Set.ncard_coe_finset, hS, hregions,
    ← Nat.card_eq_fintype_card (α := D.edgeSet)] at hcard
  rw [patternEuler_eq]
  have h := congrArg (Nat.cast : ℕ → ℚ) hcard
  push_cast at h
  linarith

end Manifold3.Pattern
