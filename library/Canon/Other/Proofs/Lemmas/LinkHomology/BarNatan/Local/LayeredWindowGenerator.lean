import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LayeredExtremum
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LayeredSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.StripChain
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowValue

/-!
# Generators over the discs of layered Morse windows

Codes presented by one list of strips from crossingless codes, joined alike with one circle in all
or as before and after a saddle, have a generator of characteristic one, respectively minus one.
Fillings of the disc of a layered window at its two times have such presentations, so the maps
of the degree of the critical point between them have a generator.

## Main results

* `VirtualTangleDiagram.HavePresentations.hasGenerator_of_alike`,
  `VirtualTangleDiagram.HavePresentations.hasGenerator_of_saddle`;
* `LinkCobordism.hasMorseGenerators`.
-/

noncomputable section

open Set

namespace Canon

open CategoryTheory BarNatan UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

variable {n : ℕ} {T T' : VirtualTangleDiagram n}

/-- Codes presented from crossingless ones joined alike with one circle in all have a generator
of characteristic one. -/
theorem HavePresentations.hasGenerator_of_alike (h : HavePresentations AreAlikeJoined T T') :
    T.HasGenerator T' 1 := by
  obtain ⟨D₀, D₀', D, D', Bs, hD, hD', hc, hc', -, ⟨hfree, hedge⟩, hBs, hs, hs', he, he'⟩ := h
  have : IsEmpty (Fin D₀.numCrossings) := hc ▸ Fin.isEmpty'
  have : IsEmpty (Fin D₀'.numCrossings) := hc' ▸ Fin.isEmpty'
  have key : D₀.HasGenerator D₀' 1 := by
    rw [show (1 : ℤ) = D₀.numFreeCircles + D₀'.numFreeCircles by exact_mod_cast hfree.symm]
    exact hasGenerator_of_matching_eq hD hD' (matching_eq_of_forall_edge hD hD' hedge)
  exact (key.stripChain hBs hs hs').moveEquiv (.symm _ _ he) (.symm _ _ he')

/-- Codes presented from crossingless ones joined as before and after a saddle have a generator
of characteristic minus one. -/
theorem HavePresentations.hasGenerator_of_saddle (h : HavePresentations AreSaddleJoined T T') :
    T.HasGenerator T' (-1) := by
  obtain ⟨D₀, D₀', D, D', Bs, hD, hD', hc, hc', -,
    ⟨hf, hf', i₀, i₁, j₀, j₁, h₀, h₁, hi, hj, hi', -, hrest⟩, hBs, hs, hs', he, he'⟩ := h
  have : IsEmpty (Fin D₀.numCrossings) := hc ▸ Fin.isEmpty'
  have : IsEmpty (Fin D₀'.numCrossings) := hc' ▸ Fin.isEmpty'
  have key := VirtualTangleDiagram.hasGenerator_of_saddle hD hD' h₀
    (by rwa [arc_eq_of_edge hD hi]) (arc_eq_of_edge hD' hi') fun x hx₀ hx₁ hy₀ hy₁ => by
      rw [arc_eq_of_edge hD hi] at hx₁
      rw [arc_eq_of_edge hD hj] at hy₁
      obtain ⟨y, hy, hy'⟩ := hrest x hx₀ hx₁ hy₀ hy₁
      rw [arc_eq_of_edge hD hy, arc_eq_of_edge hD' hy']
  rw [hf, hf', Nat.cast_zero, zero_add, zero_sub] at key
  exact (key.stripChain hBs hs hs').moveEquiv (.symm _ _ he) (.symm _ _ he')

end VirtualTangleDiagram

namespace LinkCobordism

variable {L₀ L₁ : Link}

open VirtualTangleDiagram in
/-- **Morse windows have generators**: the maps of the degree of the critical point between
fillings of the disc of a layered window at its two times have one. -/
theorem hasMorseGenerators (G : LinkCobordism L₀ L₁) : G.HasMorseGenerators := by
  intro c r a b h d hdeg U V hU hUg hV hVg n e e' F F' hrim
  obtain ⟨p, hp, hnd, hall, -⟩ := h.exists_critical
  have key : F.code.HasGenerator F'.code d := by
    rcases hdeg p hp hnd.1 with ⟨rfl, hpe⟩ | ⟨rfl, hps⟩
    · exact (h.havePresentations_of_extremum (fun q hq hqc => hall q hq hqc ▸ hpe)
        hU hUg hV hVg F F' hrim).hasGenerator_of_alike
    · exact (h.havePresentations_of_saddle (fun q hq hqc => hall q hq hqc ▸ hps)
        hU hUg hV hVg F F' hrim).hasGenerator_of_saddle
  obtain ⟨hD, hD', f, hf⟩ := key
  exact ⟨f, hf⟩

end LinkCobordism

end Canon

end
