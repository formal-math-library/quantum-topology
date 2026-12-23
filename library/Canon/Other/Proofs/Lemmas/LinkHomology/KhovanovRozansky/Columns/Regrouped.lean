import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ListedPicture
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CutExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RegroupedReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Carried

/-!
# Cuts round a disc along listed pictures with the holes outside regrouped

A diagram cut round a disc along a listing of an outer picture and along one of a coarser picture
is regrouped when both cuts come from one cut along the composite. Two regrouped diagrams with
the same outside give replacements over the disc that induce alike for both pictures.

## Main definitions

* `OuterPicture.Grouping.IsRegrouped`.

## Main results

* `OuterPicture.inducesAlike_listed`: a listing induces alike with the picture;
* `OuterPicture.Grouping.IsRegrouped.exists_carriesMap`;
* `OuterPicture.exists_discCut`, `OuterPicture.Grouping.exists_isRegrouped`.
-/

noncomputable section

namespace Canon

namespace BarNatan.Cut

open UnorientedVirtualTangleDiagram

/-- What is cut into planar pieces is planar. -/
theorem isPlanar_of_pieces {d l : ℕ} {k : Fin d → ℕ} {A : ArcCode k l}
    {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l} (c : Cut A T D)
    (hT : ∀ i, (T i).IsPlanar) : D.IsPlanar := by
  have hiso : IsIso (A.fill c.pieces) D.toUnorientedVirtualTangleDiagram := by
    refine ⟨(Fin.equiv_iff_eq.1 ⟨c.freeEquiv⟩), c.renumber, fun _ => false, fun x => ?_⟩
    have hmap : ∀ y : Fin (A.fill c.pieces).numCrossings × Fin 4 ⊕ Fin l,
        Sum.map (fun q : Fin (A.fill c.pieces).numCrossings × Fin 4 =>
          (c.renumber q.1, q.2 + if false then 2 else 0)) id y =
        renumberPlace (D' := D.toUnorientedVirtualTangleDiagram) c.renumber y := by
      rintro (⟨q, t⟩ | o)
      · exact congrArg Sum.inl (Prod.ext rfl (by simp))
      · rfl
    exact (hmap _).trans ((c.isRenumbering x).trans (congrArg _ (hmap x).symm))
  exact hiso.isPlanar_iff.1 (A.isPlanar_fill hT)

end BarNatan.Cut

namespace OuterPicture

open BarNatan LinkHomology.KhovanovRozansky

variable {n : ℕ} {P Q : OuterPicture n}

section Listed

variable {W W' : VirtualTangleDiagram n} {D D' : LinkDiagram} {l : P.Listing}

/-- A listing of a picture gives a replacement that induces alike with that of the picture. -/
theorem inducesAlike_listed
    {cl : Cut l.code (fun i => P.pieces W (P.discFirst i)) (VirtualTangleDiagram.ofLinkDiagram D)}
    {cl' : Cut l.code (fun i => P.pieces W' (P.discFirst i))
      (VirtualTangleDiagram.ofLinkDiagram D')}
    {dl : l.code.IsDirected (fun i => (P.pieces W (P.discFirst i)).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward}
    {dl' : l.code.IsDirected (fun i => (P.pieces W' (P.discFirst i)).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D').isInward}
    {cP : Cut P.code (P.pieces W) (VirtualTangleDiagram.ofLinkDiagram D)}
    {cP' : Cut P.code (P.pieces W') (VirtualTangleDiagram.ofLinkDiagram D')}
    {hd : P.code.IsDirected (fun i => (P.pieces W i).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward}
    {hd' : P.code.IsDirected (fun i => (P.pieces W' i).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D').isInward}
    (F : FilledMarking cP hd fun i => Marking.minimal (P.pieces W i))
    (F' : FilledMarking cP' hd' fun i => Marking.minimal (P.pieces W' i))
    (hre : Cut.IsReindexing (T := P.pieces W) l.reindexing cl cP)
    (hre' : Cut.IsReindexing (T := P.pieces W') l.reindexing cl' cP')
    (hW : W.IsPlanar) (hW' : W'.IsPlanar)
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (hin : W'.isInward = W.isInward)
    (h : (⟨_, cl, dl⟩ : DiscCut l.code D).SharesPieces ⟨_, cl', dl'⟩) :
    (DiscCut.innerTangle h).InducesAlike (pictureTangle hin F F') := by
  obtain ⟨G⟩ := nonempty_filledMarking cl dl (fun i => Marking.minimal (P.pieces W (P.discFirst i)))
    fun _ _ => Nat.one_pos
  obtain ⟨G'⟩ := nonempty_filledMarking cl' dl'
    (fun i => Marking.minimal (P.pieces W' (P.discFirst i))) fun _ _ => Nat.one_pos
  set C : DiscCut l.code D := ⟨_, cl, dl⟩
  set C' : DiscCut l.code D' := ⟨_, cl', dl'⟩
  have hM : HEq (DiscCut.pieceMatchings h)
      (fun i => P.pictureMatchings W W' (P.discFirst i)) := by
    refine Function.hfunext rfl fun i j hij => ?_
    obtain rfl := eq_of_heq hij
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      exact HEq.rfl
    | right x =>
      rw [DiscCut.pieceMatchings, atDisc_outside]
      refine (cast_heq _ _).trans ?_
      have key : ∀ j : Fin (P.numHoles + 1), j ≠ 0 → ∀ e : P.pieces W' j = P.pieces W j,
          HEq (MarkingMatching.minimal e) (P.pictureMatchings W W' j) := by
        intro j hj e
        cases j using Fin.cases with
        | zero => exact absurd rfl hj
        | succ j => exact HEq.rfl
      exact key _ (fun e => Fin.succ_ne_zero x ((P.discFirst_natAdd x).symm.trans e)) _
  have h' : ∀ i, i ≠ Fin.castAdd P.numHoles 0 →
      (DiscCut.pieceMatchings h i).IsFull ∧ (DiscCut.pieceMatchings h i).symm.IsFull := by
    intro i hi
    induction i using Fin.addCases with
    | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
    | right x =>
      rw [DiscCut.pieceMatchings, atDisc_outside]
      exact MarkingMatching.isFull_cast _ (atDisc_outside _ _ x) (atDisc_outside _ _ x) _
        (MarkingMatching.isFull_minimal _)
  refine InnerTangle.InducesAlike.trans ?_ (FilledMarking.inducesAlike_reindex G G' F F' hre hre'
    (P.isPlanar_pieces hW) (P.isPlanar_pieces hW') hD hD' (isInward_pieces hin)
    (funext fun o => o.elim0) (M := P.pictureMatchings W W') (i₀ := Fin.castAdd P.numHoles 0) rfl
    (Fin.cases (fun h => absurd rfl h) fun _ _ => MarkingMatching.isFull_refl _)).symm
  exact FilledMarking.inducesAlike_refill C.filling C'.filling G G'
    (fun i => isInward_pieces hin (P.discFirst i)) (funext fun o => o.elim0)
    (funext fun i => DiscCut.pieceMarkings_eq C i) (funext fun i => DiscCut.pieceMarkings_eq C' i)
    hM rfl h' rfl _ _ HEq.rfl

end Listed

/-- A picture and a piece for its disc whose strands run as its rim asks form a diagram cut along
a listing of the picture. -/
theorem exists_discCut {L : Link} {c : ℝ × ℝ} {r ρ : ℝ} {W : VirtualTangleDiagram n}
    (hP : P.Fits L c r ρ) (l : P.Listing) (hW : W.IsPlanar)
    (hflag : ∀ o, W.isInward o = !(P.rim o).2) :
    ∃ (D : LinkDiagram) (C : DiscCut l.code D),
      C.tangle = fun i => P.pieces W (P.discFirst i) := by
  obtain ⟨D, -, ⟨cP⟩⟩ := hP.exists_diagram_cut hW hflag
  obtain ⟨cl, -⟩ := Cut.exists_isReindexing_of_cut l.reindexing cP
  refine ⟨D, ⟨_, cl, ?_⟩, rfl⟩
  convert (hP.isPiece.of_reindexing l.reindexing).isDirected using 1
  · funext i o
    show (P.pieces W (P.discFirst i)).isInward o = !(P.lists (P.discFirst i) o).2
    generalize P.discFirst i = j at o ⊢
    cases j using Fin.cases with
    | zero => exact hflag o
    | succ j => exact (hP.isFilling j).isInward_eq o

namespace Grouping

/-- The two cuts of a diagram, along listings of a picture and of a coarser one, have one piece
over the disc, are those of the pictures off it, and come from one cut along the composite. -/
def IsRegrouped (G : Grouping P Q)
    (h : ArcCode.Reindexing (k := Fin.cons n P.size) G.flatten (Q.code.comp G.allCodes) P.code)
    (l : P.Listing) (l' : Q.Listing) {D : LinkDiagram} (C : DiscCut l.code D)
    (C' : DiscCut l'.code D) : Prop :=
  ∃ (W : VirtualTangleDiagram n)
    (cl : Cut l.code (fun i => P.pieces W (P.discFirst i)) (VirtualTangleDiagram.ofLinkDiagram D))
    (cl' : Cut l'.code (fun i => Q.pieces W (Q.discFirst i))
      (VirtualTangleDiagram.ofLinkDiagram D))
    (cP : Cut P.code (P.pieces W) (VirtualTangleDiagram.ofLinkDiagram D))
    (cC : Cut (Q.code.comp G.allCodes) (flatPieces fun i j => P.pieces W (G.index i j))
      (VirtualTangleDiagram.ofLinkDiagram D))
    (cA : Cut Q.code (Q.pieces W) (VirtualTangleDiagram.ofLinkDiagram D)),
    C.tangle = (fun i => P.pieces W (P.discFirst i)) ∧ HEq C.cut cl ∧
    C'.tangle = (fun i => Q.pieces W (Q.discFirst i)) ∧ HEq C'.cut cl' ∧
    Cut.IsReindexing (T := P.pieces W) l.reindexing cl cP ∧
    Cut.IsReindexing (T := P.pieces W) h cC cP ∧ Cut.IsRefinement cA (G.cutsWith W) cC ∧
    Cut.IsReindexing (T := Q.pieces W) l'.reindexing cl' cA

section Carried

variable {G : Grouping P Q}
  {h : ArcCode.Reindexing (k := Fin.cons n P.size) G.flatten (Q.code.comp G.allCodes) P.code}
  {l : P.Listing} {l' : Q.Listing} {D D' : LinkDiagram} {C : DiscCut l.code D}
  {B : DiscCut l'.code D} {C' : DiscCut l.code D'} {B' : DiscCut l'.code D'}

/-- In two regrouped diagrams with the same outside a pure map over the disc along either picture
is carried to one along the other, with the same maps in homology. -/
theorem IsRegrouped.exists_carriesMap (hX : G.IsRegrouped h l l' C B)
    (hY : G.IsRegrouped h l l' C' B')
    (hcode : ∀ i, (G.code i).IsDirected (fun j => (P.tangle (G.incl i j)).isInward)
      (Q.tangle i).isInward)
    (hC : C.disc.IsPlanar) (hC' : C'.disc.IsPlanar) (hs : C.SharesPieces C')
    (hs' : B.SharesPieces B') (m : ℕ) (q : ℤ) :
    (∀ f, DiscCut.IsPureMap m q hs f → ∃ g, DiscCut.CarriesMap m hs f hs' g ∧
      DiscCut.IsPureMap m q hs' g ∧ ∀ ψ : GradedMap m D D',
        (DiscCut.replacement hs').Induces m q g ψ ↔ (DiscCut.replacement hs).Induces m q f ψ) ∧
    ∀ g, DiscCut.IsPureMap m q hs' g → ∃ f, DiscCut.CarriesMap m hs' g hs f ∧
      DiscCut.IsPureMap m q hs f ∧ ∀ ψ : GradedMap m D D',
        (DiscCut.replacement hs).Induces m q f ψ ↔ (DiscCut.replacement hs').Induces m q g ψ := by
  obtain ⟨t, c, dC⟩ := C
  obtain ⟨t', c', dC'⟩ := C'
  obtain ⟨u, b, dB⟩ := B
  obtain ⟨u', b', dB'⟩ := B'
  obtain ⟨W, cl, cm, cP, cC, cA, et, ec, eu, eb, r₁, r₂, r₃, r₄⟩ := hX
  obtain ⟨W', cl', cm', cP', cC', cA', et', ec', eu', eb', s₁, s₂, s₃, s₄⟩ := hY
  dsimp only at et ec eu eb et' ec' eu' eb'
  subst et eu et' eu'
  obtain rfl := eq_of_heq ec
  obtain rfl := eq_of_heq eb
  obtain rfl := eq_of_heq ec'
  obtain rfl := eq_of_heq eb'
  have hin : W'.isInward = W.isInward := hs.2
  have hW : W.IsPlanar := hC
  have hW' : W'.IsPlanar := hC'
  have hD := c.isPlanar_of_pieces fun i => P.isPlanar_pieces hW _
  have hD' := c'.isPlanar_of_pieces fun i => P.isPlanar_pieces hW' _
  obtain ⟨F⟩ := nonempty_filledMarking cP
    (l.reindexing.isDirected_of (s := fun i => (P.pieces W i).isInward) dC)
    (fun i => Marking.minimal (P.pieces W i)) fun _ _ => Nat.one_pos
  obtain ⟨F'⟩ := nonempty_filledMarking cP'
    (l.reindexing.isDirected_of (s := fun i => (P.pieces W' i).isInward) dC')
    (fun i => Marking.minimal (P.pieces W' i)) fun _ _ => Nat.one_pos
  obtain ⟨E⟩ := nonempty_filledMarking cA
    (l'.reindexing.isDirected_of (s := fun i => (Q.pieces W i).isInward) dB)
    (fun i => Marking.minimal (Q.pieces W i)) fun _ _ => Nat.one_pos
  obtain ⟨E'⟩ := nonempty_filledMarking cA'
    (l'.reindexing.isDirected_of (s := fun i => (Q.pieces W' i).isInward) dB')
    (fun i => Marking.minimal (Q.pieces W' i)) fun _ _ => Nat.one_pos
  have hI : (DiscCut.innerTangle hs).InducesAlike (DiscCut.innerTangle hs') :=
    ((inducesAlike_listed F F' r₁ s₁ hW hW' hD hD' hin hs).trans
      (inducesAlike_levels hin G F F' E E' hcode hW hW' hD hD' r₂ s₂ r₃ s₃)).trans
      (inducesAlike_listed E E' r₄ s₄ hW hW' hD hD' hin hs').symm
  exact ⟨fun f hf => DiscCut.exists_carriesMap (T := W) (T' := W') rfl rfl rfl rfl HEq.rfl HEq.rfl
      hI hf,
    fun g hg => DiscCut.exists_carriesMap (T := W) (T' := W') rfl rfl rfl rfl HEq.rfl HEq.rfl
      hI.symm hg⟩

end Carried

/-- A diagram cut along a listing of a picture is cut along that of a coarser one, regrouped. -/
theorem exists_isRegrouped {G : Grouping P Q}
    (h : ArcCode.Reindexing (k := Fin.cons n P.size) G.flatten (Q.code.comp G.allCodes) P.code)
    {l : P.Listing} (l' : Q.Listing) {D : LinkDiagram} (C : DiscCut l.code D)
    {W : VirtualTangleDiagram n} (hC : C.tangle = fun i => P.pieces W (P.discFirst i))
    (hW : W.IsPlanar)
    (hcode : ∀ i, (G.code i).IsDirected (fun j => (P.tangle (G.incl i j)).isInward)
      (Q.tangle i).isInward)
    (hl' : l'.code.IsDirected (fun i => (Q.pieces W (Q.discFirst i)).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward) :
    ∃ B : DiscCut l'.code D, G.IsRegrouped h l l' C B := by
  obtain ⟨t, c, dC⟩ := C
  dsimp only at hC
  subst hC
  obtain ⟨cP, hP⟩ :=
    Cut.exists_isReindexing_of_reindexed (T := P.pieces W) l.reindexing c
  obtain ⟨cC, hcC⟩ := Cut.exists_isReindexing_of_cut h cP
  have hdP := l.reindexing.isDirected_of (s := fun i => (P.pieces W i).isInward) dC
  obtain ⟨cA, hcA⟩ := Cut.exists_isRefinement (G.cutsWith W) cC
    (l'.reindexing.isDirected_of (s := fun i => (Q.pieces W i).isInward) hl')
    (Fin.cases (isDirected_radial W) hcode) (h.isDirected hdP)
    (fun _ _ => P.isPlanar_pieces hW _) (Q.isPlanar_pieces hW)
    (cP.isPlanar_of_pieces (P.isPlanar_pieces hW))
  obtain ⟨cl', hl⟩ := Cut.exists_isReindexing_of_cut l'.reindexing cA
  exact ⟨⟨_, cl', hl'⟩, W, c, cl', cP, cC, cA, rfl, HEq.rfl, rfl, HEq.rfl, hP, hcC, hcA, hl⟩

end Grouping

end OuterPicture

end Canon

end
