import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Steps
import Canon.Other.Proofs.Lemmas.LinkHomology.CurlPoints

/-!
# Values of a first Reidemeister move at canonical colourings

Bar-Natan's map into a diagram with a curl has value zero unless the colours agree at the old
points. A canonical colouring of the diagram with the curl is determined by its colours there, as
the loop gets the colour that the strand has not, and where the colours agree the value is a unit:
of the two surfaces the saddle, which links loop and strand, has value zero.

## Main results

* `ReidemeisterOneData.colour_eq_of_formalEntry`,
  `ReidemeisterOneData.isUnit_colourEntry_formalEntry`;
* `ReidemeisterOneData.colour_unique`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

/-- The two slots of a strand at a crossing have different colours. -/
theorem IsCanonicalColour.ne_opposite {D : LinkDiagram} {B : Finset (Fin D.numCrossings)}
    {k : PointColouring D} (h : IsCanonicalColour D B k) (x : Fin D.numCrossings × Fin 4) :
    k (inl (D.opposite x)) ≠ k (inl x) := by
  obtain ⟨c, s⟩ := x
  have h₁ := h.smoothPartner (c, 0)
  have h₂ := h.smoothPartner (c, 2)
  have hne := h.ne c
  by_cases hS : c ∈ B <;> fin_cases s <;>
    simp_all [UnorientedDiagram.smoothPartner, UnorientedDiagram.opposite] <;>
    exact Ne.symm hne

namespace ReidemeisterOneData

variable {D D' : LinkDiagram} (M : ReidemeisterOneData D D') {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {k : PointColouring D} {k' : PointColouring D'}

/-- A canonical colouring cuts the loop off. -/
theorem crossing_mem_iff (hk' : IsCanonicalColour D' B' k') :
    M.crossing ∈ B' ↔ (M.s : ℕ) % 2 = 1 := by
  have h : k' (inl (M.crossing, M.s + 1)) = k' (inl (M.crossing, M.s)) :=
    (congrArg (k' ∘ inl) M.isKink).symm.trans (hk'.edge _)
  have h₁ := hk'.smoothPartner (M.crossing, 0)
  have h₂ := hk'.smoothPartner (M.crossing, 2)
  have hne := hk'.ne M.crossing
  generalize M.s = s at h ⊢
  by_cases hS : M.crossing ∈ B' <;> fin_cases s <;>
    simp_all [UnorientedDiagram.smoothPartner]

theorem state_eq (hk : IsCanonicalColour D B k) (hk' : IsCanonicalColour D' B' k')
    (e : ∀ p, k' (M.curlPoint p) = k p) :
    B' = if (M.s : ℕ) % 2 = 0 then B.image M.old else insert M.crossing (B.image M.old) := by
  classical
  have hnot : M.crossing ∉ B.image M.old := by
    rintro h
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
    exact (M.old_lt_crossing c).ne hc
  have hold : ∀ c, M.old c ∈ B' ↔ c ∈ B := fun c => hk.mem_iff_mem hk' fun s => e (inl (c, s))
  ext c
  rcases M.eq_crossing_or_exists_old c with rfl | ⟨c, rfl⟩
  · rw [M.crossing_mem_iff hk']
    split_ifs with hs <;> simp [hnot] <;> omega
  · rw [hold]
    split_ifs <;> simp [M.old_strictMono.injective.eq_iff, (M.old_lt_crossing c).ne]

/-- A value other than zero makes the colours agree at the old points. -/
theorem colour_eq_of_formalEntry (hk : IsColoured D B k) (hk' : IsColoured D' B' k')
    (h : colourEntry k k' (M.formalEntry ℤ hD hD' B B') ≠ 0) (p) :
    k' (M.curlPoint p) = k p := by
  by_contra hne
  refine h ?_
  rw [formalEntry]
  split_ifs
  · rw [map_sub, colourEntry_pointSurface_eq_zero hk hk' _ (p := p) (q := M.curlPoint p) rfl
      (Ne.symm hne), colourEntry_pointSurface_eq_zero hk hk' _ (p := p) (q := M.curlPoint p)
      (Or.inl rfl) (Ne.symm hne), sub_zero]
  · exact map_zero _
  · exact colourEntry_pointSurface_eq_zero hk hk' _ (p := p) (q := M.curlPoint p) rfl (Ne.symm hne)
  · exact map_zero _

theorem isUnit_colourEntry_formalEntry (hk : IsCanonicalColour D B k)
    (hk' : IsCanonicalColour D' B' k') (e : ∀ p, k' (M.curlPoint p) = k p) :
    IsUnit (colourEntry k k' (M.formalEntry ℤ hD hD' B B')) := by
  classical
  have hB := M.state_eq hk hk' e
  have hR : ∀ (p : MarkedPoint D.toUnorientedDiagram) q, q = M.curlPoint p → k p = k' q :=
    fun p q hq => (e p).symm.trans (congrArg k' hq.symm)
  rw [formalEntry]
  by_cases hs : (M.s : ℕ) % 2 = 0
  · rw [if_pos hs] at hB
    rw [if_pos hs, if_pos hB, map_sub]
    obtain ⟨p, hp⟩ := M.exists_strand hs
    have hstrand : k p = k' (inl (D'.opposite (M.crossing, M.s))) :=
      (e p).symm.trans (hk'.eq_of_closedCircleOf_eq (hD := hD')
        ((closedCircleOf_eq_iff hD' _ _).2 (hp B'))).symm
    rw [colourEntry_pointSurface_eq_zero hk.toIsColoured hk'.toIsColoured ∅ (p := p)
        (q := inl (M.crossing, M.s)) (Or.inr ⟨rfl, (hp B').symm⟩)
        (hstrand.trans_ne (hk'.ne_opposite _)), sub_zero]
    exact isUnit_colourEntry_pointSurface hk.toIsColoured hk'.toIsColoured _ hR
  · rw [if_neg hs] at hB
    rw [if_neg hs, if_pos hB]
    exact isUnit_colourEntry_pointSurface hk.toIsColoured hk'.toIsColoured _ hR

/-- The colours at the old points determine a canonical colouring. -/
theorem colour_unique (hD' : (ofLinkDiagram D').IsPlanar) (hk' : IsCanonicalColour D' B' k')
    {C : Finset (Fin D'.numCrossings)} {l : PointColouring D'} (hl : IsCanonicalColour D' C l)
    (e : ∀ p, k' (M.curlPoint p) = l (M.curlPoint p)) : k' = l := by
  have hon : ∀ {B' : Finset (Fin D'.numCrossings)} {k' : PointColouring D'},
      IsCanonicalColour D' B' k' → ∀ {p q},
        markedCircle p B' = markedCircle q B' → k' p = k' q :=
    fun h _ _ he => h.eq_of_closedCircleOf_eq (hD := hD') ((closedCircleOf_eq_iff hD' _ _).2 he)
  set strand : MarkedPoint D'.toUnorientedDiagram := inl (D'.opposite (M.crossing, M.s))
  have hstrand : k' strand = l strand := by
    rcases M.point_cases strand with ⟨p, hp⟩ | hq
    · rw [hon hk' (hp B'), hon hl (hp C), e p]
    · exact absurd (hon hk' (hq B')) (hk'.ne_opposite _)
  have hloop : k' M.loopPoint = l M.loopPoint := by
    have h₁ := hk'.ne_opposite (M.crossing, M.s)
    have h₂ := hl.ne_opposite (M.crossing, M.s)
    show k' (inl _) = l (inl _)
    revert h₁ h₂ hstrand
    cases k' (inl (M.crossing, M.s)) <;> cases l (inl (M.crossing, M.s)) <;>
      cases k' strand <;> cases l strand <;> simp
  funext q
  rcases M.point_cases q with ⟨p, hp⟩ | hq
  · rw [hon hk' (hp B'), hon hl (hp C), e p]
  · rw [hon hk' (hq B'), hon hl (hq C), hloop]

end ReidemeisterOneData

end Canon.LinkHomology
