import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateComparison

/-!
# The entries of the steps of a movie

Between comparisons that are coloured surfaces at two states, the surface of a relabelling, birth,
death or saddle there is a unit times what they make of the formal surface, if the colourings
agree at the points that the step keeps and, for a saddle, at the ends of the band.

## Main results

* `ClarkMorrisonWalker.FormalComparison.IsColouredAt.exists_unit_relabel` and the same for a
  birth, a death and a saddle.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.FormalComparison.IsColouredAt

open CategoryTheory BarNatan LinkHomology Sum DisorientedSurface UnorientedVirtualTangleDiagram
open MovieStep
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {κ : FormalComparison (plainFunctor R ω) hD} {κ' : FormalComparison (plainFunctor R ω) hD'}
  {k : PointColouring D} {k' : PointColouring D'} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- A coloured surface with units beside it and its links is a unit times their entry. -/
theorem exists_unit_smul (hω : (ω : R) ^ 2 = -1) (hκ : κ.IsColouredAt k B)
    (hκ' : κ'.IsColouredAt k' B')
    {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hu : Y.IsUndotted) (hsp : Y.Spans)
    (hc : Y.IsColouredBy (stateColour k B) (stateColour k' B'))
    (L : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (hlab : ∀ a b, Y.IsLabelledBy a b ↔ ∀ x y,
      Cobordism.linkClass (circleLink hD hD' L) (cellCircle hD hD' (B := B) (B' := B') x) =
        Cobordism.linkClass (circleLink hD hD' L) (cellCircle hD hD' y) →
      Sum.elim (cellLabel a) (cellLabel b) x = Sum.elim (cellLabel a) (cellLabel b) y)
    {d : ℤ} (hχ : Y.eulerChar = d)
    (hd : (linkSurface (hD := hD) (hD' := hD') B B' L).degree = d)
    {s t : R} (hs : IsUnit s) (ht : IsUnit t) :
    ∃ u : Rˣ, s • UndottedDisorientedCob.ofSurface (ω := ω)
        (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
        (Y := ⟨disorientedSmoothing D' B', stateShift D' B'⟩) Y hu =
      (u : R) • κ.entry κ' (t • pointSurface R hD hD' B B' L) := by
  obtain ⟨P, Q, hP, hhom, -⟩ := hκ
  obtain ⟨P', Q', hP', -, hinv⟩ := hκ'
  have hL : Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD' B')
      (circleLink hD hD' L) (fun _ => 0) = linkSurface B B' L := by
    refine congrArg (Cobordism.spanned _) (funext fun x => ?_)
    rcases x with x | x | x
    · rfl
    · show 0 = (Finset.filter (fun q => closedCircleOf hD' B' q = x)
        (∅ : Finset (MarkedPoint D'.toUnorientedDiagram))).card
      exact (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun q hq =>
        Finset.notMem_empty q (Finset.mem_filter.1 hq).1)).symm
    · rfl
  obtain ⟨u, h⟩ := κ.exists_unit_ofSurface_eq_entry κ' hω hP hP' hhom hinv hu hsp hc L hlab
    (hχ.trans (hd.symm.trans (congrArg Cobordism.degree hL).symm))
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨t, rfl⟩ := ht
  refine ⟨s * u * t⁻¹, ?_⟩
  rw [h, entry_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

/-- The surface of a relabelling is a unit times its formal entry. -/
theorem exists_unit_relabel (hω : (ω : R) ^ 2 = -1) (M : D.Relabelling D')
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ p, k' (M.point p) = k p) (hκ : κ.IsColouredAt k B)
    (hκ' : κ'.IsColouredAt k' (B.image M.crossing)) :
    ∃ u : Rˣ, disorientedRelabelEntry R ω M B (B.image M.crossing) =
      (u : R) • κ.entry κ' (relabelEntry R hD hD' M B (B.image M.crossing)) := by
  have hjoin : ∀ z z', alongMap M.point z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ some e = some P ∧ some (M.point e) = some Q :=
    fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨x, x, _, hz, hz', rfl, rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨P, hz, hz'.trans (congrArg inr
        ((Option.some.inj hQ).symm.trans (congrArg M.point (Option.some.inj hP))))⟩⟩
  obtain ⟨u, h⟩ := exists_unit_smul hω hκ hκ' (isUndotted_ofLinks _ _)
    (spans_stateSurface (h := isSeamPairing_crossingMate M.crossing B _))
    ((isCarried_relabel M).isColouredBy_stateSurface hk hk' (fun e P Q hP hQ => by
      obtain rfl := Option.some.inj hP
      obtain rfl := Option.some.inj hQ
      exact hkk e) hjoin B _) (fun p q => q = M.point p)
    ((isCarried_relabel M).isLabelledBy_iff hjoin fun P Q =>
      ⟨fun h => ⟨P, rfl, congrArg some h.symm⟩, fun ⟨e, hP, hQ⟩ =>
        (Option.some.inj hQ).symm.trans (congrArg M.point (Option.some.inj hP))⟩)
    (eulerChar_stateSurface_relabel M B) (degree_relabelSurface M B)
    (s := (relabelSign M.crossing B : R)) (t := (-1) ^ inversionsOn M.crossing B)
    ((IsUnit.pow _ (isUnit_one.neg : IsUnit (-1 : ℤ))).map (Int.castRingHom R))
    (isUnit_one.neg.pow _)
  exact ⟨u, (if_pos rfl).trans (h.trans (congrArg (fun x => (u : R) • κ.entry κ' x)
    (if_pos rfl).symm))⟩

variable {hE : (ofLinkDiagram D.addCircle).IsPlanar}
  {κE : FormalComparison (plainFunctor R ω) hE} {k₁ : PointColouring D.addCircle}

/-- The surface of a birth is a unit times its formal entry. -/
theorem exists_unit_birth (hω : (ω : R) ^ 2 = -1)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk₁ : IsCanonicalColour D.addCircle
      (Finset.univ.filter fun c => D.addCircle.isPositive c = false) k₁)
    (hkk : ∀ p, k₁ (keptPoint D p) = k p) (hκ : κ.IsColouredAt k B)
    (hκE : κE.IsColouredAt k₁ B) :
    ∃ u : Rˣ, sameStateEntry R ω (D := D) (D' := D.addCircle) rfl (birthJoin D) B B =
      (u : R) • κ.entry κE (birthEntry R hD hE B B) := by
  have hjoin : ∀ z z', birthJoin D z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ keptOf D e = some P ∧ some e = some Q :=
    fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨_, x, _, hz, hz', keptOf_eq_some_iff.2 rfl, rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨P, hz, hz'.trans (congrArg inr
        ((Option.some.inj hQ).symm.trans (keptOf_eq_some_iff.1 hP)))⟩⟩
  obtain ⟨u, h⟩ := exists_unit_smul hω hκ hκE (isUndotted_ofLinks _ _)
    (spans_stateSurface (D := D) (D' := D.addCircle)
      (h := isSeamPairing_crossingMate (D := D) (D' := D.addCircle) (Equiv.refl _) B B))
    ((isCarried_birth D).isColouredBy_stateSurface hk hk₁ (fun e P Q hP hQ => by
      obtain rfl := Option.some.inj hQ
      exact (congrArg k₁ (keptOf_eq_some_iff.1 hP)).trans (hkk P)) hjoin B B)
    (fun p q => q = keptPoint D p)
    ((isCarried_birth D).isLabelledBy_iff hjoin fun P Q =>
      ⟨fun h => ⟨Q, keptOf_eq_some_iff.2 h, rfl⟩, fun ⟨e, hP, hQ⟩ =>
        (Option.some.inj hQ).symm.trans (keptOf_eq_some_iff.1 hP)⟩)
    (eulerChar_stateSurface_birth B) (degree_birthSurface B) isUnit_one isUnit_one
  rw [one_smul, one_smul] at h
  exact ⟨u, (if_pos Finset.image_id.symm).trans (h.trans (congrArg
    (fun x => (u : R) • κ.entry κE x) (if_pos rfl).symm))⟩

/-- The surface of a death is a unit times its formal entry. -/
theorem exists_unit_death (hω : (ω : R) ^ 2 = -1)
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk₁ : IsCanonicalColour D.addCircle
      (Finset.univ.filter fun c => D.addCircle.isPositive c = false) k₁)
    (hkk : ∀ p, k₁ (keptPoint D p) = k p) (hκ : κ.IsColouredAt k B)
    (hκE : κE.IsColouredAt k₁ B) :
    ∃ u : Rˣ, sameStateEntry R ω (D := D.addCircle) (D' := D) rfl (deathJoin D) B B =
      (u : R) • κE.entry κ (deathEntry R hD hE B B) := by
  have hjoin : ∀ z z', deathJoin D z z' ↔
      ∃ e P Q, z = inl P ∧ z' = inr Q ∧ some e = some P ∧ keptOf D e = some Q :=
    fun z z' => ⟨fun ⟨x, hz, hz'⟩ => ⟨_, _, x, hz, hz', rfl, keptOf_eq_some_iff.2 rfl⟩,
      fun ⟨e, P, Q, hz, hz', hP, hQ⟩ => ⟨Q, hz.trans (congrArg inl
        ((Option.some.inj hP).symm.trans (keptOf_eq_some_iff.1 hQ))), hz'⟩⟩
  obtain ⟨u, h⟩ := exists_unit_smul hω hκE hκ (isUndotted_ofLinks _ _)
    (spans_stateSurface (D := D.addCircle) (D' := D)
      (h := isSeamPairing_crossingMate (D := D.addCircle) (D' := D) (Equiv.refl _) B B))
    ((isCarried_death D).isColouredBy_stateSurface hk₁ hk (fun e P Q hP hQ => by
      obtain rfl := Option.some.inj hP
      exact ((congrArg k₁ (keptOf_eq_some_iff.1 hQ)).trans (hkk Q)).symm) hjoin B B)
    (fun p q => p = keptPoint D q)
    ((isCarried_death D).isLabelledBy_iff hjoin fun P Q =>
      ⟨fun h => ⟨P, rfl, keptOf_eq_some_iff.2 h⟩, fun ⟨e, hP, hQ⟩ =>
        (Option.some.inj hP).symm.trans (keptOf_eq_some_iff.1 hQ)⟩)
    (eulerChar_stateSurface_death B) (degree_deathSurface B) isUnit_one isUnit_one
  rw [one_smul, one_smul] at h
  exact ⟨u, (if_pos Finset.image_id.symm).trans (h.trans (congrArg
    (fun x => (u : R) • κE.entry κ x) (if_pos rfl).symm))⟩

/-- The surface of a saddle is a unit times its formal entry. -/
theorem exists_unit_saddle (hω : (ω : R) ^ 2 = -1) (band : D.SaddleBand)
    {hS : (ofLinkDiagram (D.saddle band)).IsPlanar}
    {κS : FormalComparison (plainFunctor R ω) hS} {kS : PointColouring (D.saddle band)}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hkS : IsCanonicalColour (D.saddle band)
      (Finset.univ.filter fun c => (D.saddle band).isPositive c = false) kS)
    (hkk : ∀ p, kS (band.point p) = k p)
    (hends : ∀ p q, (p = band.ends.1 ∨ p = band.ends.2) →
      (q = band.newEnds.1 ∨ q = band.newEnds.2) → kS q = k p)
    (hκ : κ.IsColouredAt k B) (hκS : κS.IsColouredAt kS B) :
    ∃ u : Rˣ, sameStateEntry R ω (D := D) (D' := D.saddle band) rfl (saddleJoin band) B B =
      (u : R) • κ.entry κS (saddleEntry R hD band hS B B) := by
  obtain ⟨u, h⟩ := exists_unit_smul hω hκ hκS (isUndotted_ofLinks _ _)
    (spans_stateSurface (D := D) (D' := D.saddle band)
      (h := isSeamPairing_crossingMate (D := D) (D' := D.saddle band) (Equiv.refl _) B B))
    (BandStrands.isColouredBy_saddle hk hkS hkk hends B) (BandStrands.bandLink band)
    BandStrands.isLabelledBy_saddle_iff
    (eulerChar_stateSurface_saddle band B) (degree_saddleSurface band B) isUnit_one isUnit_one
  rw [one_smul, one_smul] at h
  exact ⟨u, (if_pos Finset.image_id.symm).trans (h.trans (congrArg
    (fun x => (u : R) • κ.entry κS x) (if_pos rfl).symm))⟩

end Canon.ClarkMorrisonWalker.FormalComparison.IsColouredAt

end
