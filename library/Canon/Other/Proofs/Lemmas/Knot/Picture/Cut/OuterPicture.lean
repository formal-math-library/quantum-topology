import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DrawingPiece
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut

/-!
# The picture outside one disc

The piece of a drawn diagram in a large disc outside one small disc, with fillings of all other
holes, is data that refer to no link, so two links which agree outside the small disc share them.
Together with a filling of the small disc these data cut the drawn diagram.

## Main definitions

* `OuterPicture`: a piece round one disc with fillings of the other holes, placed;
* `OuterPicture.Fits`: it is the picture of a link outside the disc;
* `OuterPicture.Section`: a drawn diagram cut along it;
* `OuterPicture.Fits.sectionOf`: the one with a given filling of the disc.

## Main results

* `Link.exists_piece_of_disc`, `OuterPicture.Fits.of_agreesOn`, `OuterPicture.exists_section`, `OuterPicture.exists_fits`.
-/

noncomputable section

open Set Function

namespace Canon

open BarNatan

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L) {c : ℝ × ℝ} {r : ℝ}

/-- The code of a drawn diagram, placed, fills a disc that holds the picture. -/
def holeFilling (hr : 0 < r) (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc c r) :
    L.HoleFilling (.disc c r) fun o : Fin 0 => o.elim0 where
  code := VirtualTangleDiagram.ofLinkDiagram D
  point := V.crossingPoint
  ends := V.slotEnd
  circle := V.circleSet
  isPlanar := V.isPlanar_ofLinkDiagram
  isFilling := (V.isTangleIn_ofLinkDiagram hr hdisc).isFilling

end LinkDiagram.Drawing

namespace Link

variable {L : Link}

/-- Between a disc with numbered rim and a smaller one with numbered rim the picture is a piece
whose other holes are the crossings there. -/
theorem exists_piece_of_disc (hL : L.IsGeneric) {C c : ℝ × ℝ} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    {l n : ℕ} {rim : Fin l → PictureEnd} (hrim : L.IsRimList C ρ rim) {e : Fin n → PictureEnd}
    (he : L.IsRimList c r e) (hsub : roundDisc c r ⊆ openRoundDisc C ρ) :
    ∃ (N : ℕ) (Q : Fin N → ℝ × ℝ) (x : Fin N → Fin 4 → PictureEnd)
      (A : ArcCode (Fin.cons n fun _ => 4 : Fin (N + 1) → ℕ) l)
      (circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      L.IsPiece ⟨C, ρ, Fin.cons (.disc c r) fun i => .crossing (Q i)⟩ (Fin.cases e x) rim circle
        A.arc := by
  obtain ⟨N, Q, hQ, hmem, hall⟩ := exists_crossingsIn hL (openRoundDisc C ρ \ roundDisc c r)
  choose x hx using fun i => (hmem i).2.2
  let H : Fin (N + 1) → PictureHole := Fin.cons (.disc c r) fun i => .crossing (Q i)
  have hR : PictureRegion.IsProper ⟨C, ρ, H⟩ := by
    refine ⟨hρ, fun i c' r' => ?_, fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases (fun h => ?_) (fun i h => ?_) i
      · obtain ⟨-, rfl⟩ : c = c' ∧ r = r' := by simpa [H] using h
        exact hr
      · simp [H] at h
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa [H, PictureHole.carrier] using hsub
      · simpa [H, PictureHole.carrier] using (hmem i).1.1
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
      · exact (hij rfl).elim
      · simpa [H, PictureHole.carrier] using (hmem j).1.2
      · simpa [H, PictureHole.carrier] using (hmem i).1.2
      · simpa [H, PictureHole.carrier, eq_comm] using hQ.ne fun e : i = j => hij (by rw [e])
  obtain ⟨A, circle, hA⟩ := exists_isPiece (k := (Fin.cons n fun _ => 4 : Fin (N + 1) → ℕ))
    (hole := Fin.cases e x) hR (Fin.cases he hx) hrim hL fun i j s t hin hst => by
      by_contra hne
      obtain ⟨y, hy⟩ := hall i j s t hst hne ⟨hin.1, fun h => hin.2 (mem_iUnion.2 ⟨0, h⟩)⟩
      exact hin.2 (mem_iUnion.2 ⟨y.succ, by simp [H, PictureHole.carrier, hy]⟩)
  exact ⟨N, Q, x, A, circle, hA⟩

end Link

/-- A piece round a first hole with `n` ends, and fillings of the other holes, by places. -/
structure OuterPicture (n : ℕ) where
  /-- The number of the other holes. -/
  numHoles : ℕ
  /-- Their numbers of ends. -/
  size : Fin numHoles → ℕ
  /-- The arc diagram, the first hole in front. -/
  code : ArcCode (Fin.cons n size) 0
  /-- The ends at the first hole. -/
  rim : Fin n → PictureEnd
  /-- The other holes. -/
  place : Fin numHoles → PictureHole
  /-- The ends at them. -/
  ends : ∀ i, Fin (size i) → PictureEnd
  /-- The circles of the piece. -/
  circle : Fin code.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  /-- The fillings of the other holes. -/
  tangle : ∀ i, VirtualTangleDiagram (size i)
  /-- Their crossings. -/
  point : ∀ i, Fin (tangle i).numCrossings → ℝ × ℝ
  /-- The ends at their crossings. -/
  crossingEnds : ∀ i, Fin (tangle i).numCrossings → Fin 4 → PictureEnd
  /-- Their circles. -/
  innerCircle : ∀ i, Fin (tangle i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  isPlanar : ∀ i, (tangle i).IsPlanar

namespace OuterPicture

variable {n : ℕ} (P : OuterPicture n)

/-- All the holes, for a first disc. -/
abbrev holes (c : ℝ × ℝ) (r : ℝ) : Fin (P.numHoles + 1) → PictureHole :=
  Fin.cons (.disc c r) P.place

/-- The ends at all the holes. -/
abbrev lists : ∀ i, Fin (Fin.cons (α := fun _ => ℕ) n P.size i) → PictureEnd :=
  Fin.cases (motive := fun i => Fin (Fin.cons (α := fun _ => ℕ) n P.size i) → PictureEnd)
    P.rim P.ends

/-- All the pieces, for one at the first hole. -/
abbrev pieces (U : VirtualTangleDiagram n) :
    ∀ i, VirtualTangleDiagram (Fin.cons (α := fun _ => ℕ) n P.size i) :=
  Fin.cases (motive := fun i => VirtualTangleDiagram (Fin.cons (α := fun _ => ℕ) n P.size i))
    U P.tangle

theorem isPlanar_pieces {U : VirtualTangleDiagram n} (hU : U.IsPlanar) :
    ∀ i, (P.pieces U i).IsPlanar :=
  Fin.cases hU P.isPlanar

/-- The data are the picture of the link in the disc about the origin outside a disc. -/
structure Fits (L : Link) (c : ℝ × ℝ) (r ρ : ℝ) : Prop where
  isPiece : L.IsPiece ⟨(0, 0), ρ, P.holes c r⟩ P.lists (fun o => o.elim0) P.circle P.code.arc
  isFilling : ∀ i, L.IsFilling (P.place i) (P.ends i) (P.tangle i) (P.point i) (P.crossingEnds i)
    (P.innerCircle i)

variable {P} {L L' : Link} {c : ℝ × ℝ} {r ρ : ℝ}

namespace Fits

variable (h : P.Fits L c r ρ)
include h

theorem isRimList : L.IsRimList c r P.rim :=
  h.isPiece.isHoleList 0

theorem radius_pos : 0 < ρ :=
  h.isPiece.proper.radius_pos

/-- The other holes lie off the first disc. -/
theorem place_disjoint (i : Fin P.numHoles) : Disjoint (P.place i).carrier (roundDisc c r) :=
  h.isPiece.proper.disjoint (i := i.succ) (j := 0) (Fin.succ_ne_zero i)

/-- A link that agrees outside the first disc has the same picture there. -/
theorem of_agreesOn (hag : L.AgreesOn L' (openRoundDisc c r)ᶜ) : P.Fits L' c r ρ where
  isPiece := hag.isPiece h.isPiece fun _ _ hout => hout 0 c r rfl
  isFilling i := hag.isFilling (h.isFilling i) fun _ hQ hopen =>
    disjoint_left.1 (h.place_disjoint i) hQ (le_of_lt (α := ℝ) hopen)

/-- The fillings, for one of the first disc. -/
abbrev parts (F : L.HoleFilling (.disc c r) P.rim) :
    ∀ i, L.HoleFilling (P.holes c r i) (P.lists i) :=
  Fin.cases (motive := fun i => L.HoleFilling (P.holes c r i) (P.lists i)) F fun i =>
    ⟨P.tangle i, P.point i, P.crossingEnds i, P.innerCircle i, P.isPlanar i, h.isFilling i⟩

end Fits

/-- A drawn diagram cut along an outer picture and a filling of the first disc. -/
structure Section (P : OuterPicture n) (c : ℝ × ℝ) (r ρ : ℝ) (X : DrawnDiagram) where
  fits : P.Fits X.link c r ρ
  shadow_mem : ∀ i s, X.link.shadow i s ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ
  /-- The filling of the disc. -/
  filling : X.link.HoleFilling (.disc c r) P.rim
  /-- The cut of the diagram. -/
  cut : Link.HoleCut (X.drawing.holeFilling fits.radius_pos shadow_mem) P.code (P.holes c r)
    P.lists (fits.parts filling)
  circle_cut : cut.circle = P.circle

/-- A drawn diagram cut along its outer picture and a given filling of the disc. -/
def Fits.sectionOf {X : DrawnDiagram} (h : P.Fits X.link c r ρ)
    (hdisc : ∀ i s, X.link.shadow i s ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (F : X.link.HoleFilling (.disc c r) P.rim) : P.Section c r ρ X :=
  have href : X.link.RefinesHole (.disc (0, 0) ρ) (fun o : Fin 0 => o.elim0) (P.holes c r) P.lists
      P.circle P.code.arc := .inl ⟨_, _, rfl, h.isPiece⟩
  have hcut := href.exists_cut (X.drawing.holeFilling h.radius_pos hdisc).isFilling
    (fun i => (h.parts F i).isPlanar) fun i => (h.parts F i).isFilling
  ⟨h, hdisc, F, ⟨P.circle, href, hcut.choose, hcut.choose_spec.1, hcut.choose_spec.2⟩, rfl⟩

/-- A drawn diagram is cut along its outer picture and any filling of the disc. -/
theorem exists_section {X : DrawnDiagram} (h : P.Fits X.link c r ρ)
    (hdisc : ∀ i s, X.link.shadow i s ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (F : X.link.HoleFilling (.disc c r) P.rim) :
    ∃ S : P.Section c r ρ X, S.filling = F :=
  ⟨h.sectionOf hdisc F, rfl⟩

/-- A picture in general position whose crossings avoid the rim has an outer picture round a disc
with numbered rim, in any larger disc, the other holes being its crossings outside. -/
theorem exists_fits (hL : L.IsGeneric)
    (hdisc : ∀ i s, L.shadow i s ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ) (hρ : 0 < ρ) (hr : 0 < r)
    (hsub : roundDisc c r ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ) {e : Fin n → PictureEnd}
    (he : L.IsRimList c r e) :
    ∃ P : OuterPicture n, P.Fits L c r ρ ∧ P.rim = e ∧ ∀ i, ∃ Q, P.place i = .crossing Q := by
  obtain ⟨N, Q, x, A, circle, hA⟩ := Link.exists_piece_of_disc hL hρ hr
    (rim := fun o : Fin 0 => o.elim0)
    ⟨fun o => o.elim0, fun i s hs => absurd hs (hdisc i s).ne, fun o => o.elim0, fun o => o.elim0,
      fun o => o.elim0, fun o => o.elim0⟩ he hsub
  choose T point ends inner hT hfill using fun i : Fin N =>
    Link.IsHoleList.exists_isFilling hL (H := .crossing (Q i))
      (fun _ _ h => PictureHole.noConfusion h) (hA.isHoleList i.succ)
  exact ⟨⟨N, fun _ => 4, A, e, fun i => .crossing (Q i), x, circle, T, point, ends, inner, hT⟩,
    ⟨hA, hfill⟩, rfl, fun i => ⟨Q i, rfl⟩⟩

end OuterPicture

end Canon

end
