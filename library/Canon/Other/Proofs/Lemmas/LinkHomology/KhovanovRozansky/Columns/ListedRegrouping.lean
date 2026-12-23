import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ApartRefinement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Regrouped

/-!
# Cuts along a listed picture and a coarser one are regrouped

Drawn diagrams cut along listings of a picture and of a coarser one, with the same filling of the
disc, are regrouped, by one reindexing for all links that agree outside the disc.

## Main results

* `OuterPicture.Grouping.exists_isRegrouped_sections`;
* `OuterPicture.Grouping.Fits.isDirected`.
-/

noncomputable section

open Set Function

namespace Canon.OuterPicture.Grouping

open BarNatan LinkHomology.KhovanovRozansky

variable {n : ℕ} {P Q : OuterPicture n} {G : Grouping P Q} {L : Link} {c : ℝ × ℝ} {r ρ : ℝ}

/-- The gathering holes run as the fillings of the two pictures. -/
theorem Fits.isDirected (hG : G.Fits L) (hP : P.Fits L c r ρ) (hQ : Q.Fits L c r ρ)
    (i : Fin Q.numHoles) :
    (G.code i).IsDirected (fun j => (P.tangle (G.incl i j)).isInward) (Q.tangle i).isInward := by
  convert (hG.refines i).isDirected using 1
  · funext j o
    exact (hP.isFilling (G.incl i j)).isInward_eq o
  · funext o
    exact (hQ.isFilling i).isInward_eq o

/-- Cuts along a picture and a coarser one in the terms of the two pictures. -/
private theorem isRegrouped_of_cuts {h : ArcCode.Reindexing (k := Fin.cons n P.size) G.flatten
      (Q.code.comp G.allCodes) P.code} {l : P.Listing} {l' : Q.Listing} {D : LinkDiagram}
    {C : DiscCut l.code D} {C' : DiscCut l'.code D} {U : VirtualTangleDiagram n}
    {TP : ∀ j, VirtualTangleDiagram (Fin.cons (α := fun _ => ℕ) n P.size j)}
    {TQ : ∀ j, VirtualTangleDiagram (Fin.cons (α := fun _ => ℕ) n Q.size j)}
    {cl : Cut l.code (fun i => TP (P.discFirst i)) (VirtualTangleDiagram.ofLinkDiagram D)}
    {cl' : Cut l'.code (fun i => TQ (Q.discFirst i)) (VirtualTangleDiagram.ofLinkDiagram D)}
    {cP : Cut P.code TP (VirtualTangleDiagram.ofLinkDiagram D)}
    {cC : Cut (Q.code.comp G.allCodes) (flatPieces fun i j => TP (G.index i j))
      (VirtualTangleDiagram.ofLinkDiagram D)}
    {cA : Cut Q.code TQ (VirtualTangleDiagram.ofLinkDiagram D)}
    {cE : ∀ i, Cut (G.allCodes i) (fun j => TP (G.index i j)) (TQ i)}
    (eP : TP = P.pieces U) (eQ : TQ = Q.pieces U) (eE : ∀ i, HEq (cE i) (G.cutsWith U i))
    (et : C.tangle = fun i => TP (P.discFirst i)) (ec : HEq C.cut cl)
    (eu : C'.tangle = fun i => TQ (Q.discFirst i)) (eb : HEq C'.cut cl')
    (r₁ : Cut.IsReindexing (T := TP) l.reindexing cl cP)
    (r₂ : Cut.IsReindexing (T := TP) h cC cP) (r₃ : Cut.IsRefinement cA cE cC)
    (r₄ : Cut.IsReindexing (T := TQ) l'.reindexing cl' cA) : G.IsRegrouped h l l' C C' := by
  subst eP eQ
  obtain rfl : cE = G.cutsWith U := funext fun i => eq_of_heq (eE i)
  exact ⟨U, cl, cl', cP, cC, cA, et, ec, eu, eb, r₁, r₂, r₃, r₄⟩

/-- **Cuts along a picture and along a coarser one are regrouped**, by one reindexing for all
links that agree outside the disc and all fillings of it that are the same at both levels. -/
theorem exists_isRegrouped_sections (hG : G.Fits L) (hP : P.Fits L c r ρ) (hQ : Q.Fits L c r ρ)
    (hrim : P.rim = Q.rim) :
    ∃ h : ArcCode.Reindexing (k := Fin.cons n P.size) G.flatten (Q.code.comp G.allCodes) P.code,
      ∀ {l : P.Listing} {l' : Q.Listing} {X : DrawnDiagram} (S : P.ListedSection l c r ρ X)
        (S' : Q.ListedSection l' c r ρ X), L.AgreesOn X.link (openRoundDisc c r)ᶜ →
        ∀ hcode : S.filling.code = S'.filling.code,
          (∀ x, S'.filling.point (Fin.cast (congrArg (·.numCrossings) hcode) x) =
            S.filling.point x) →
          (∀ q, S'.filling.circle (Fin.cast (congrArg (·.numFreeCircles) hcode) q) =
            S.filling.circle q) →
          G.IsRegrouped h l l' S.discCut S'.discCut := by
  obtain ⟨h, hh⟩ := exists_reindexing hG hP hQ hrim
  refine ⟨h, fun {l l' X} S S' hag hcode hpoint hcirc => ?_⟩
  obtain ⟨fP, hdisc, ⟨U, p, e, ci, hU, hf⟩, cS, hS, hS'⟩ := S
  obtain ⟨fQ, _, ⟨V, p', e', ci', hV, hf'⟩, cS', hT, hT'⟩ := S'
  dsimp only at hcode
  subst hcode
  obtain rfl : p' = p := funext hpoint
  obtain rfl : ci' = ci := funext hcirc
  set F : X.link.HoleFilling (.disc c r) P.rim := ⟨U, p', e, ci', hU, hf⟩
  set F' : X.link.HoleFilling (.disc c r) Q.rim := ⟨U, p', e', ci', hV, hf'⟩
  have hG' := hG.of_agreesOn hP hQ hag
  have hr := isRefinedPiece hG' fQ hrim
  have hD := X.drawing.isTangleIn_ofLinkDiagram fP.radius_pos hdisc
  have hfill := fun j => (fP.parts F j).isFilling
  obtain ⟨cP, hcP, hcP'⟩ := X.drawing.exists_cut
    (R := ⟨((0 : ℝ), (0 : ℝ)), ρ, P.holes c r⟩) hdisc fP.isPiece
    (fun j => (fP.parts F j).isPlanar) hfill
  obtain ⟨cA, hcA, hcA'⟩ := X.drawing.exists_cut
    (R := ⟨((0 : ℝ), (0 : ℝ)), ρ, Q.holes c r⟩) hdisc fQ.isPiece
    (fun i => (fQ.parts F' i).isPlanar) fun i => (fQ.parts F' i).isFilling
  let cE : ∀ i, Cut (G.allCodes i) (fun j => (fP.parts F (G.index i j)).code)
      (fQ.parts F' i).code :=
    Fin.cases (motive := fun i => Cut (G.allCodes i) (fun j => (fP.parts F (G.index i j)).code)
      (fQ.parts F' i).code) (Cut.keptSelf U) G.cut
  obtain ⟨cC, hC, hC'⟩ := hr.exists_cut (fun i j => (fP.parts F (G.index i j)).isPlanar)
    (fun i j => hfill (G.index i j)) hD
  have href : Cut.IsRefinement cA cE cC := by
    refine hr.isRefinement (circleT := fun i => (fQ.parts F' i).circle)
      (fun i j => hfill (G.index i j)) hD hcA hcA'
      (Fin.cases (fun j x => congrArg p' (Cut.keptSelf_crossing j x)) fun i =>
        G.crossingPoint_cut i) (Fin.cases (fun z => ?_) fun i => hG'.circle_cut i) hC hC'
    rcases z with (a | ⟨j, q⟩) | z
    · exact (Fin.cast rfl a : Fin 0).elim0
    · exact congrArg ci' (Cut.keptSelf_circle j q)
    · exact (ArcCode.isEmpty_edgeLoop_kept (S := fun _ => U.toUnorientedVirtualTangleDiagram)
        fun _ => rfl).elim z
  have r₁ := fP.isPiece.isReindexing hfill hD (h := l.reindexing) (fun _ => rfl) hS hS' hcP hcP'
  have r₂ := fP.isPiece.isReindexing hfill hD (h := h) (hh X.link hag) hC hC' hcP hcP'
  have r₄ := fQ.isPiece.isReindexing (fun i => (fQ.parts F' i).isFilling) hD (h := l'.reindexing)
    (fun _ => rfl) hT hT' hcA hcA'
  exact isRegrouped_of_cuts (U := U) (funext (Fin.cases rfl fun _ => rfl))
    (funext (Fin.cases rfl fun _ => rfl)) (cE := cE) (Fin.cases HEq.rfl fun _ => HEq.rfl)
    rfl HEq.rfl rfl HEq.rfl r₁ r₂ href r₄

end Canon.OuterPicture.Grouping

end
