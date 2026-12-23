import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Discs
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.KeptHole
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ReindexedPiece

/-!
# Cuts of a filled hole along further holes

A filling of a hole with its crossings and circles placed in the picture is cut along the code of
the piece between further holes, crossings and circles corresponding by places. Such cuts compose,
the composite being a refinement, and go along with maps of space.

## Main definitions

* `Link.HoleFilling`, `Link.HoleCut`: placed fillings and their cuts;
* `Link.HoleFilling.image`, `Link.HoleCut.image`: their images under a map of space.

## Main results

* `Link.RefinesHole.nonempty_holeCut`: a refined hole is cut;
* `Link.HoleCut.exists_refined_circle`: cuts of the parts of a cut give a cut along the composite.
-/

noncomputable section

open Set Function Sum

namespace Canon

open BarNatan

namespace BarNatan.Cut

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T : ∀ i, VirtualTangleDiagram (k i)} {D : VirtualTangleDiagram l}

/-- A diagram with one crossing at most and no free circle has one cut at most. -/
theorem eq_of_subsingleton [Subsingleton (Fin D.numCrossings)] [IsEmpty (Fin D.numFreeCircles)]
    (c c' : Cut A T D) : c = c' := by
  obtain ⟨cr, ci, hp, hr⟩ := c
  obtain ⟨cr', ci', hp', hr'⟩ := c'
  obtain rfl : cr = cr' := Equiv.ext fun _ => Subsingleton.elim _ _
  obtain rfl : ci = ci' := Equiv.ext fun x => isEmptyElim (ci x)
  rfl

end BarNatan.Cut

namespace Link

/-- A planar code that fills a hole, with the places of its crossings and circles. -/
structure HoleFilling (L : Link) {n : ℕ} (H : PictureHole) (e : Fin n → PictureEnd) where
  /-- The code. -/
  code : VirtualTangleDiagram n
  /-- The places of its crossings. -/
  point : Fin code.numCrossings → ℝ × ℝ
  /-- The ends at its crossings. -/
  ends : Fin code.numCrossings → Fin 4 → PictureEnd
  /-- Its circles. -/
  circle : Fin code.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  isPlanar : code.IsPlanar
  isFilling : L.IsFilling H e code point ends circle

variable {L L' : Link} {n : ℕ} {H H₁ : PictureHole} {e e₁ : Fin n → PictureEnd} {c : ℝ × ℝ}
  {r : ℝ}

namespace HoleFilling

/-- A filling of a disc is the tangle over it. -/
theorem isTangleIn (F : L.HoleFilling (.disc c r) e) :
    L.IsTangleIn c r F.code F.point F.ends e F.circle := by
  rcases F.isFilling.refines with ⟨c', r', hH, hp⟩ | ⟨hk, -⟩
  · obtain ⟨rfl, rfl⟩ : c = c' ∧ r = r' := by simpa using hH
    exact ⟨hp, F.isFilling.isPositive_eq, F.isFilling.isInward_eq⟩
  · exact absurd (hk.hole_eq (Fin.cast hk.eq_one.symm 0)) (by simp)

/-- A numbered hole of a picture in general position can be filled. -/
theorem nonempty (hL : L.IsGeneric) (hH : ∀ c r, H = .disc c r → 0 < r) (h : L.IsHoleList H e) :
    Nonempty (L.HoleFilling H e) :=
  let ⟨T, point, ends, circle, hT, hfill⟩ := h.exists_isFilling hL hH
  ⟨⟨T, point, ends, circle, hT, hfill⟩⟩

/-- The image of a filling under a map of space over one of the plane. -/
def image (F : L.HoleFilling H e) (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ × ℝ → ℝ × ℝ)
    (h : L'.IsFilling H₁ e₁ F.code (φ ∘ F.point) (fun x j => Prod.map ψ id (F.ends x j))
      fun a => ψ '' F.circle a) : L'.HoleFilling H₁ e₁ :=
  ⟨F.code, φ ∘ F.point, fun x j => Prod.map ψ id (F.ends x j), fun a => ψ '' F.circle a,
    F.isPlanar, h⟩

end HoleFilling

variable {d : ℕ} {k' : Fin d → ℕ}

/-- A cut of a filling along the code of the piece between further holes, by places. -/
structure HoleCut (F : L.HoleFilling H e) (A : ArcCode k' n) (H' : Fin d → PictureHole)
    (e' : ∀ i, Fin (k' i) → PictureEnd) (part : ∀ i, L.HoleFilling (H' i) (e' i)) where
  /-- The circles of the piece. -/
  circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  refines : L.RefinesHole H e H' e' circle A.arc
  /-- The cut. -/
  cut : BarNatan.Cut A (fun i => (part i).code) F.code
  crossingPoint_cut : ∀ i x, F.point (cut.crossing ⟨i, x⟩) = (part i).point x
  circle_cut : ∀ z, F.circle (cut.circle z) =
    L.filledCircle (fun i => (part i).ends) e' e circle (fun i => (part i).circle)
      (Equiv.sumAssoc _ _ _ z)

/-- A filling is cut along the code of any refinement of its hole. -/
theorem RefinesHole.nonempty_holeCut {A : ArcCode k' n} {H' : Fin d → PictureHole}
    {e' : ∀ i, Fin (k' i) → PictureEnd}
    {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
    (h : L.RefinesHole H e H' e' circle A.arc) (F : L.HoleFilling H e)
    (part : ∀ i, L.HoleFilling (H' i) (e' i)) : Nonempty (L.HoleCut F A H' e' part) :=
  let ⟨K, hK, hK'⟩ := h.exists_cut F.isFilling (fun i => (part i).isPlanar)
    fun i => (part i).isFilling
  ⟨⟨circle, h, K, hK, hK'⟩⟩

namespace HoleCut

variable {A : ArcCode k' n} {H' : Fin d → PictureHole} {e' : ∀ i, Fin (k' i) → PictureEnd}
  {part : ∀ i, L.HoleFilling (H' i) (e' i)}

/-- A cut of a disc along holes other than itself is along a piece. -/
theorem isPiece {F : L.HoleFilling (.disc c r) e} (C : L.HoleCut F A H' e' part)
    (hne : ∀ i, H' i ≠ .disc c r) : L.IsPiece ⟨c, r, H'⟩ e' e C.circle A.arc := by
  rcases C.refines with ⟨c', r', hH, hp⟩ | ⟨hk, -⟩
  · obtain ⟨rfl, rfl⟩ : c = c' ∧ r = r' := by simpa using hH
    exact hp
  · exact absurd (hk.hole_eq (Fin.cast hk.eq_one.symm 0)) (hne _)

/-- Cuts of the parts of a cut give a cut along the composite, which refines the two levels and
has the circles of the refined piece. -/
theorem exists_refined_circle {F : L.HoleFilling (.disc c r) e} (C : L.HoleCut F A H' e' part)
    (hne : ∀ i, H' i ≠ .disc c r) {d'' : Fin d → ℕ} {k'' : ∀ i, Fin (d'' i) → ℕ}
    {E : ∀ i, ArcCode (k'' i) (k' i)} {H'' : ∀ i, Fin (d'' i) → PictureHole}
    {e'' : ∀ i j, Fin (k'' i j) → PictureEnd} {S : ∀ i j, L.HoleFilling (H'' i j) (e'' i j)}
    (D : ∀ i, L.HoleCut (part i) (E i) (H'' i) (e'' i) (S i)) :
    ∃ C' : L.HoleCut F (A.comp E)
        (fun p => H'' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) (refinedEnds e'')
        (fun p => S (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2),
      C'.circle = L.refinedCircle e'' e' e C.circle (fun i => (D i).circle) ∘
        (A.compFreeEquiv E).trans (Equiv.sumAssoc _ _ _) ∧
      BarNatan.Cut.IsRefinement C.cut (fun i => (D i).cut) C'.cut := by
  have h : L.IsRefinedPiece ⟨c, r, H'⟩ A e' e C.circle H'' E e'' fun i => (D i).circle :=
    ⟨C.isPiece hne, fun i => (D i).refines⟩
  obtain ⟨K, hK, hK'⟩ := h.exists_cut (fun i j => (S i j).isPlanar)
    (fun i j => (S i j).isFilling) F.isTangleIn
  exact ⟨⟨_, .inl ⟨c, r, rfl, h.isPiece_comp ((A.compFreeEquiv E).trans (Equiv.sumAssoc _ _ _))⟩,
    K, hK, hK'⟩, rfl, h.isRefinement (fun i j => (S i j).isFilling) F.isTangleIn C.crossingPoint_cut
      C.circle_cut (fun i => (D i).crossingPoint_cut) (fun i => (D i).circle_cut) hK hK'⟩

/-- The image of a cut in which no loop closes up. -/
def image {F : L.HoleFilling H e} (C : L.HoleCut F A H' e' part)
    [IsEmpty {S // S ∈ A.loops fun i => (part i).code.edge}]
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (φ : ℝ × ℝ → ℝ × ℝ)
    (hF : L'.IsFilling H₁ e₁ F.code (φ ∘ F.point) (fun x j => Prod.map ψ id (F.ends x j))
      fun a => ψ '' F.circle a)
    {H₁' : Fin d → PictureHole} {e₁' : ∀ i, Fin (k' i) → PictureEnd}
    (hpart : ∀ i, L'.IsFilling (H₁' i) (e₁' i) (part i).code (φ ∘ (part i).point)
      (fun x j => Prod.map ψ id ((part i).ends x j)) fun a => ψ '' (part i).circle a)
    (href : L'.RefinesHole H₁ e₁ H₁' e₁' (fun a => ψ '' C.circle a) A.arc) :
    L'.HoleCut (F.image ψ φ hF) A H₁' e₁' fun i => (part i).image ψ φ (hpart i) where
  circle a := ψ '' C.circle a
  refines := href
  cut := C.cut
  crossingPoint_cut i x := congrArg φ (C.crossingPoint_cut i x)
  circle_cut z := by
    refine (congrArg (ψ '' ·) (C.circle_cut z)).trans ?_
    rcases z with (a | ⟨i, q⟩) | S
    · rfl
    · rfl
    · exact isEmptyElim (α := {S // S ∈ A.loops fun i => (part i).code.edge}) S

end HoleCut

end Link

end Canon

end
