import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Colour
import Canon.Other.Proofs.Lemmas.LinkHomology.Saddle.Move
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps

/-!
# Values of relabellings, births, deaths and saddles at canonical colourings

A map of a relabelling, a birth, a death or a saddle has value zero unless the colours agree at
the points that it carries along, and between canonical colourings that agree there it has a unit
as value.

## Main results

* `MovieStep.colour_eq_of_relabelEntry`, `MovieStep.isUnit_colourEntry_relabelEntry`, and the
  same for `birthEntry`, `deathEntry` and `saddleEntry`.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {k : PointColouring D} {k' : PointColouring D'}

/-- A canonical colouring says at each crossing which smoothing it colours. -/
theorem IsCanonicalColour.mem_iff (h : IsCanonicalColour D B k) (c : Fin D.numCrossings) :
    c ∈ B ↔ k (inl (c, 0)) = k (inl (c, 3)) := by
  have h₁ := h.smoothPartner (c, 0)
  have h₂ := h.smoothPartner (c, 2)
  have hne := h.ne c
  by_cases hS : c ∈ B <;> simp_all [UnorientedDiagram.smoothPartner]

/-- Crossings with the same colours have the same smoothing. -/
theorem IsCanonicalColour.mem_iff_mem (h : IsCanonicalColour D B k)
    (h' : IsCanonicalColour D' B' k') {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (e : ∀ s, k' (inl (c', s)) = k (inl (c, s))) : c' ∈ B' ↔ c ∈ B := by
  rw [h.mem_iff, h'.mem_iff, e, e]

namespace MovieStep

section Relabel

variable (M : D.Relabelling D')

theorem colour_eq_of_relabelEntry (hk : IsColoured D B k) (hk' : IsColoured D' B' k')
    (h : colourEntry k k' (relabelEntry ℤ hD hD' M B B') ≠ 0) (p) : k' (M.point p) = k p := by
  by_contra hne
  refine h ?_
  rw [relabelEntry]
  split_ifs
  · rw [map_zsmul, colourEntry_pointSurface_eq_zero hk hk' ∅ (p := p) (q := M.point p) rfl
      (Ne.symm hne), smul_zero]
  · exact map_zero _

theorem isUnit_colourEntry_relabelEntry (hk : IsCanonicalColour D B k)
    (hk' : IsCanonicalColour D' B' k') (e : ∀ p, k' (M.point p) = k p) :
    IsUnit (colourEntry k k' (relabelEntry ℤ hD hD' M B B')) := by
  have hB : B' = B.image M.crossing := Finset.ext fun c => by
    obtain ⟨c, rfl⟩ := M.crossing.surjective c
    simpa using hk.mem_iff_mem hk' fun s => e (inl (c, s))
  rw [relabelEntry, if_pos hB, map_zsmul, zsmul_eq_mul]
  refine IsUnit.mul ?_ (isUnit_colourEntry_pointSurface hk.toIsColoured hk'.toIsColoured ∅
    fun p q hq => (e p).symm.trans (congrArg k' hq.symm))
  push_cast
  exact (isUnit_one.neg).pow _

end Relabel

section Circle

variable {hE : (ofLinkDiagram D.addCircle).IsPlanar} {B₁ : Finset (Fin D.numCrossings)}
  {k₁ : PointColouring D.addCircle}

theorem colour_eq_of_birthEntry (hk : IsColoured D B k)
    (hk₁ : IsColoured D.addCircle B₁ k₁)
    (h : colourEntry k k₁ (birthEntry ℤ hD hE B B₁) ≠ 0) (p) : k₁ (keptPoint D p) = k p := by
  by_contra hne
  refine h ?_
  rw [birthEntry]
  split_ifs with hB
  · subst hB
    exact colourEntry_pointSurface_eq_zero hk hk₁ ∅ (p := p) (q := keptPoint D p) rfl (Ne.symm hne)
  · exact map_zero _

theorem colour_eq_of_deathEntry (hk : IsColoured D B k)
    (hk₁ : IsColoured D.addCircle B₁ k₁)
    (h : colourEntry k₁ k (deathEntry ℤ hD hE B₁ B) ≠ 0) (p) : k₁ (keptPoint D p) = k p := by
  by_contra hne
  refine h ?_
  rw [deathEntry]
  split_ifs with hB
  · subst hB
    exact colourEntry_pointSurface_eq_zero hk₁ hk ∅ (p := keptPoint D p) (q := p) rfl hne
  · exact map_zero _

theorem state_eq_of_keptPoint (hk : IsCanonicalColour D B k)
    (hk₁ : IsCanonicalColour D.addCircle B₁ k₁) (e : ∀ p, k₁ (keptPoint D p) = k p) : B₁ = B :=
  Finset.ext fun c => hk.mem_iff_mem (c' := c) hk₁ fun s => e (inl (c, s))

theorem isUnit_colourEntry_birthEntry (hk : IsCanonicalColour D B k)
    (hk₁ : IsCanonicalColour D.addCircle B₁ k₁) (e : ∀ p, k₁ (keptPoint D p) = k p) :
    IsUnit (colourEntry k k₁ (birthEntry ℤ hD hE B B₁)) := by
  obtain rfl := state_eq_of_keptPoint hk hk₁ e
  rw [birthEntry, if_pos rfl]
  exact isUnit_colourEntry_pointSurface hk.toIsColoured hk₁.toIsColoured ∅
    fun p q hq => (e p).symm.trans (congrArg k₁ hq.symm)

theorem isUnit_colourEntry_deathEntry (hk : IsCanonicalColour D B k)
    (hk₁ : IsCanonicalColour D.addCircle B₁ k₁) (e : ∀ p, k₁ (keptPoint D p) = k p) :
    IsUnit (colourEntry k₁ k (deathEntry ℤ hD hE B₁ B)) := by
  obtain rfl := state_eq_of_keptPoint hk hk₁ e
  rw [deathEntry, if_pos rfl]
  exact isUnit_colourEntry_pointSurface hk₁.toIsColoured hk.toIsColoured ∅
    fun p q hq => (congrArg k₁ hq).trans (e q)

end Circle

section Saddle

variable (band : D.SaddleBand) {hE : (ofLinkDiagram (D.saddle band)).IsPlanar}
  {B₁ : Finset (Fin D.numCrossings)} {k₁ : PointColouring (D.saddle band)}

theorem colour_eq_of_saddleEntry (hk : IsColoured D B k)
    (hk₁ : IsColoured (D.saddle band) B₁ k₁)
    (h : colourEntry k k₁ (saddleEntry ℤ hD band hE B B₁) ≠ 0) {p q}
    (hpq : q = band.point p ∨
      ((p = band.ends.1 ∨ p = band.ends.2) ∧ (q = band.newEnds.1 ∨ q = band.newEnds.2))) :
    k₁ q = k p := by
  by_contra hne
  refine h ?_
  rw [saddleEntry]
  split_ifs with hB
  · subst hB
    exact colourEntry_pointSurface_eq_zero hk hk₁ ∅ (p := p) (q := q) hpq (Ne.symm hne)
  · exact map_zero _

theorem isUnit_colourEntry_saddleEntry (hk : IsCanonicalColour D B k)
    (hk₁ : IsCanonicalColour (D.saddle band) B₁ k₁) (e : ∀ p, k₁ (band.point p) = k p)
    (ee : ∀ p q, (p = band.ends.1 ∨ p = band.ends.2) →
      (q = band.newEnds.1 ∨ q = band.newEnds.2) → k₁ q = k p) :
    IsUnit (colourEntry k k₁ (saddleEntry ℤ hD band hE B B₁)) := by
  obtain rfl : B₁ = B := Finset.ext fun c => hk.mem_iff_mem (c' := c) hk₁ fun s => by
    have := e (inl (c, s))
    rwa [point_inl] at this
  rw [saddleEntry, if_pos rfl]
  refine isUnit_colourEntry_pointSurface hk.toIsColoured hk₁.toIsColoured ∅ fun p q hpq => ?_
  rcases hpq with rfl | ⟨hp, hq⟩
  exacts [(e p).symm, (ee p q hp hq).symm]

end Saddle

end MovieStep

end Canon.LinkHomology
