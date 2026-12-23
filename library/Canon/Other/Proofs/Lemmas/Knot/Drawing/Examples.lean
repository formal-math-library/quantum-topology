import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.ProjectionExamples
import Canon.Other.Proofs.Lemmas.Knot.Trefoil.Curve

/-!
# Drawings of the standard examples

The free circles drawn on the standard unlink, the negative curl drawn on the knot over the
figure-eight curve, the Hopf code drawn on the Hopf link in its two numberings, and the trefoil
code drawn on the trefoil knot.
-/

noncomputable section

open scoped Real

namespace Canon.KnotExample

/-- The free circle numbered `i` drawn on the component `i` of the standard unlink. -/
def circlesDrawing (n : ℕ) : (LinkDiagram.circles n).Drawing (Link.unlink n) where
  generic := unlink_isGeneric n
  strand x := x.1.elim0
  injective x := x.1.elim0
  mem_range p := ⟨fun ⟨x, _⟩ => x.1.elim0, fun h => absurd h.2 (unlink_not_isDoublePoint n p)⟩
  meets c := c.elim0
  higher c := c.elim0
  positive c := c.elim0
  next c := c.elim0
  free := by
    show n = _
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => fun x => x.1.elim0)]
    simp [Link.unlink]
  freeCircle := (Equiv.subtypeUnivEquiv fun i => fun x => x.1.elim0).symm

/-- Every drawing of the negative curl on its knot has the upper strand at parameter `0` and the
lower one at `1/2`. -/
lemma curl_strand_snd (V : LinkDiagram.curl.mirror.Drawing curlKnot)
    (c : Fin LinkDiagram.curl.mirror.numCrossings) (b : Bool) :
    (V.strand (c, b)).2 = if b then 0 else 1 / 2 := by
  have hz : ∀ x, (V.strand x).2 = 0 ∨ (V.strand x).2 = 1 / 2 := fun x =>
    (curl_isDoublePoint ((V.mem_range _).1 ⟨x, rfl⟩).1).1 ((V.mem_range _).1 ⟨x, rfl⟩).2
  have h := V.higher c
  rcases hz (c, true) with a | a <;> rcases hz (c, false) with a' | a' <;>
    simp [curlKnot, curlCurve, a, a', two_pi_half] at h <;>
    first
    | (exfalso; linarith)
    | (cases b <;> simp [a, a'])

lemma curl_component (i : Fin curlKnot.numComponents) : i = ⟨0, Nat.zero_lt_one⟩ :=
  Fin.ext (Nat.lt_one_iff.1 i.2)

/-- The drawing given by a placing of the strands, the free circles numbered in some order. -/
def drawingOfVia {D : LinkDiagram} {L : Link}
    {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hg : L.IsGeneric) (h : D.IsProjectionVia L strand) : D.Drawing L where
  generic := hg
  strand := strand
  injective := h.1
  mem_range := h.2.1
  meets c := (h.2.2.1 c).1
  higher c := (h.2.2.1 c).2.1
  positive c := (h.2.2.1 c).2.2
  next := h.2.2.2.1
  free := h.2.2.2.2
  freeCircle := ((Finite.equivFin _).trans (finCongr h.2.2.2.2.symm)).symm

/-- The negative curl drawn on the knot over the figure-eight curve. -/
def curlDrawing : LinkDiagram.curl.mirror.Drawing curlKnot :=
  drawingOfVia curlKnot_isGeneric curlMirror_isProjectionVia_curlKnot

lemma exists_curlDrawing : Nonempty (LinkDiagram.curl.mirror.Drawing curlKnot) := ⟨curlDrawing⟩

/-- The Hopf code drawn on the Hopf link. -/
def hopfDrawing : LinkDiagram.hopfLink.Drawing hopfLink :=
  drawingOfVia hopfLink_isGeneric hopfDiagram_isProjectionVia_hopfLink

/-- The trefoil code drawn on the trefoil knot. -/
def trefoilDrawing : LinkDiagram.trefoil.Drawing trefoilKnot :=
  drawingOfVia trefoilKnot_isGeneric trefoil_isProjectionVia

lemma hopfStrand_swap_isProjectionVia : LinkDiagram.hopfLink.IsProjectionVia hopfLink
    (fun x : Fin 2 × Bool => hopfStrand (x.1 + 1, x.2)) := by
  obtain ⟨hinj, hrange, hc, hnext, hfree⟩ := hopfDiagram_isProjectionVia_hopfLink
  have hsurj : Function.Surjective (fun x : Fin 2 × Bool => (x.1 + 1, x.2)) := by decide
  have hbij : Function.Injective (fun x : Fin 2 × Bool => (x.1 + 1, x.2)) := by decide
  refine ⟨hinj.comp hbij, fun p => ?_, fun (c : Fin 2) => hc (c + 1 : Fin 2), fun (c : Fin 2) b => ?_, ?_⟩
  · rw [← hrange]
    exact Iff.of_eq (congrArg (p ∈ ·) (hsurj.range_comp hopfStrand))
  · obtain ⟨c', b', he, hrest⟩ := hnext (c + 1 : Fin 2) b
    change Fin 2 at c'
    refine ⟨(c' + 1 : Fin 2), b', ?_, ?_⟩
    · clear hrest
      revert he
      revert c c' b b'
      decide
    · dsimp only
      rw [(by decide : ∀ d : Fin 2, d + 1 + 1 = d) c']
      exact hrest
  · rw [hfree]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      (hsurj.forall (p := fun x => (hopfStrand x).1 ≠ i)))

/-- The Hopf code drawn on the Hopf link with its two crossings numbered the other way round. -/
def hopfDrawingSwapped : LinkDiagram.hopfLink.Drawing hopfLink :=
  drawingOfVia hopfLink_isGeneric hopfStrand_swap_isProjectionVia

end Canon.KnotExample
