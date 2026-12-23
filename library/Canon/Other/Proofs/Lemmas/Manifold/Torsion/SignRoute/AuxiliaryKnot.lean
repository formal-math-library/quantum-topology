import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.LinkingKnot

/-!
# An auxiliary knot linking every component once

A link has a knot beside it, off any finitely many points, that links each of its components once;
together they form a link with that knot as the last component.

## Main results

* `Canon.Link.exists_knot_linking_one`
* `Canon.Link.exists_snoc_component`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- A knot off a link and finitely many points has linking number one with each component. -/
theorem Link.exists_knot_linking_one (L : SpatialFramedLink)
    (p : Set (EuclideanSpace ℝ (Fin 3))) (hp : p.Finite) :
    ∃ U : SpatialFramedLink, U.numComponents = 1 ∧ Disjoint U.toLink.image (L.toLink.image ∪ p) ∧
      ∀ j i, ∃ h : AreDisjointLoops (U.curve j) (L.curve i), Canon.linkingNumber h = 1 := by
  let G : SpaceRibbonGraph 2 := ClosedEmbeddedRibbonGraph.empty _ _ _ _
  have hG : G.1.image = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => by
    simp only [EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hy
    rcases hy with ⟨e | e, -⟩ | ⟨k, -⟩
    exacts [e.elim0, e.elim0, k.elim0]
  let M : Link :=
    { numComponents := 0
      curve := fun i => i.elim0
      smooth := fun i => i.elim0
      periodic := fun i => i.elim0
      deriv_ne_zero := fun i => i.elim0
      eq_imp := fun i => i.elim0 }
  have hM : M.image = ∅ := iUnion_of_empty _
  obtain ⟨U, hn, hd, hlk⟩ := exists_knot_linking_eq G L M (by rw [hG]; exact disjoint_empty _)
    (by rw [hM]; exact empty_disjoint _) p hp fun _ => 1
  refine ⟨U, hn, hd.mono_right ?_, fun j i => (hlk j).2.1 i⟩
  simp [hM, hG]

/-- A component of a second link that misses a link, as one more component at its end. -/
theorem Link.exists_snoc_component (L U : Link) (u : Fin U.numComponents)
    (hne : ∀ i s t, L.curve i s ≠ U.curve u t) :
    ∃ (L' : Link) (h : L'.numComponents = L.numComponents + 1),
      (∀ i : Fin L.numComponents, L'.curve (i.castSucc.cast h.symm) = L.curve i) ∧
      L'.curve ((Fin.last _).cast h.symm) = U.curve u := by
  refine ⟨{ numComponents := L.numComponents + 1
            curve := Fin.lastCases (U.curve u) L.curve
            smooth := fun i => Fin.lastCases (by simpa using U.smooth u)
              (fun j => by simpa using L.smooth j) i
            periodic := fun i => Fin.lastCases (by simpa using U.periodic u)
              (fun j => by simpa using L.periodic j) i
            deriv_ne_zero := fun i t => Fin.lastCases
              (motive := fun i => deriv (Fin.lastCases (U.curve u) L.curve i) t ≠ 0)
              (by simpa using U.deriv_ne_zero u t) (fun j => by simpa using L.deriv_ne_zero j t) i
            eq_imp := fun i j s t => ?_ }, rfl, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa using fun h => (U.eq_imp u u s t h).2
      | cast j => simpa using fun h => absurd h.symm (hne j t s)
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using fun h => absurd h (hne i s t)
      | cast j => simpa using fun h => L.eq_imp i j s t h
  · exact Fin.lastCases_castSucc (motive := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) i
  · exact Fin.lastCases_last (motive := fun _ => ℝ → EuclideanSpace ℝ (Fin 3))

end Canon

end
