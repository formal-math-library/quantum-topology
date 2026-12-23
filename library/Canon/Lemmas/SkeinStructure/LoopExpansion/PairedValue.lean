import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.Wheeling.Bijective
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Rings

/-!
# The value paired over the rings

Pairing the rings of a series of diagrams on circles gives a series on the circle of the knot.
If that series is the image of a series of chord diagrams, then the open diagrams behind the
latter are the pairing, over the rings, of the open diagrams behind the former.

## Main definitions

* `SkeinStructure.LoopExpansion.knotCircle k`: diagrams on one numbered circle as closed
  diagrams.
* `SkeinStructure.LoopExpansion.circlesPairing a N d`: the term of degree `d` of the pairing of
  a series of diagrams on circles.

## Main statements

* `SkeinStructure.LoopExpansion.eq_ringPairing_of_circlesPairing`: the comparison.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

/-- The numbered circle as the only circle. -/
theorem isColouredJoining_knotCircle :
    IsColouredJoining (allCircles (Fin 1)) (fun _ : Unit => SiteKind.circle)
      fun _ => [(0 : Fin 1)] :=
  ⟨⟨fun _ => List.nodup_singleton _, fun s s' h => absurd (Subsingleton.elim s s') h,
    fun t => ⟨(), List.mem_singleton.mpr (Subsingleton.elim t 0)⟩⟩,
    fun _ => Or.inl ⟨0, rfl, rfl, fun e => by cases e⟩⟩

section knotCircle

variable (k : Type*) [CommRing k]

/-- Diagrams on one numbered circle, as closed diagrams. -/
def knotCircle : TangleSpace k (allCircles (Fin 1)) →ₗ[k] ClosedSpace k :=
  joinColours k isColouredJoining_knotCircle

/-- The class of chord diagrams on one circle is their closed diagram. -/
theorem knotCircle_circleClass (x : ChordDiagram.Space k 1) :
    knotCircle k (circleClass k 1 x) = ofChordSpace k x := by
  refine LinearMap.congr_fun (ChordDiagram.Space.hom_ext
    (φ := knotCircle k ∘ₗ circleClass k 1) (ψ := ofChordSpace k) fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [LinearMap.comp_apply, circleClass_of_mk, knotCircle, joinColours_of, ofChordSpace_of_mk]
  have hmem : ∀ p : Σ c : Fin 1, Fin (w c).length, p ∈ codePlaces w 0 := fun p =>
    mem_codePlaces.mpr (Subsingleton.elim _ _)
  have hc : ∀ p, placeLetter w (codePartner w p) = placeLetter w p := fun p =>
    ((codePartner_spec hw p _).mp rfl).2
  have hv : ∀ a ∈ (codePlaces w 0).map (placeLetter w),
      ((codePlaces w 0).map (placeLetter w)).count a = 2 := by
    rw [map_placeLetter_codePlaces]
    exact count_eq_two_of_isCode hw
  refine (TangleSpace.of_iso (k := k) ((Iso.of_pair
    (D := (codeTangle w hw).join (fun _ => [0]) isColouredJoining_knotCircle.toIsCutting)
    (E := pairingTangle (codePartner w) (codePartner_involutive hw) (codePartner_ne hw)
      (codePlaces w 0) (codePlaces_nodup w 0) hmem)
    (Equiv.refl (Fin 0)) (Equiv.refl _) ?_ fun s => SiteKind.SameLegs.of_eq _ ?_).trans
      (pairingTangle_iso_chordTangle (codePartner_involutive hw) (codePartner_ne hw) _
        (codePlaces_nodup w 0) hmem (placeLetter w) hc hv))).symm.trans ?_
  · rintro (⟨v, -⟩ | i)
    · exact v.elim0
    · rfl
  · exact (List.map_id _).symm.trans (congrArg (List.map id) (List.flatMap_singleton ..).symm)
  · exact congrArg (of k _) (chordTangle_eq_of_eq (map_placeLetter_codePlaces w 0) _ _)

end knotCircle

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

/-- On the symmetrized colour of the knot it is the symmetrization to the circle. -/
theorem knotCircle_knotSymmetrization (f : OpenSpace k) :
    knotCircle k (knotSymmetrization k f) =
      symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk) (fun _ : Unit => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) f := by
  have hJ : IsColouredJoining (fun _ : Fin 1 => SiteKind.asterisk)
      (fun _ : Unit => SiteKind.asterisk) fun _ => [(0 : Fin 1)] :=
    ⟨isColouredJoining_knotCircle.toIsCutting,
      fun _ => Or.inl ⟨0, rfl, rfl, fun e => by cases e⟩⟩
  rw [knotCircle, knotSymmetrization, LinearMap.comp_apply,
    joinColours_symmetrizationAt k hJ isColouredJoining_knotCircle (s₀ := ()) rfl _ _
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)]
  refine congrArg _ ?_
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    rw [joinColours_of, joinColours_of]
    refine congrArg (of k _) (mk_legs_congr _ (funext fun t => ?_) ..)
    exact (List.flatMap_singleton ..).trans (List.flatMap_singleton ..)
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- The term of degree `d` of the pairing, with weights `a` and at most `N` struts at each ring,
of a series of diagrams on the circles of the knot and of `m` rings. -/
def circlesPairing (a : Fin m → k) (N d : ℕ) :
    (ℕ → TangleSpace k (allCircles (Fin (m + 1)))) →ₗ[k] TangleSpace k (allCircles (Fin 1)) :=
  ∑ n ∈ Fintype.piFinset fun _ : Fin m => Finset.range (N + 1),
    pairWeight a n • (ringsPairing k m n ∘ₗ LinearMap.proj (d + ∑ i, n i))

/-- The value of the pairing on circles. -/
theorem circlesPairing_apply (a : Fin m → k) (N d : ℕ)
    (c : ℕ → TangleSpace k (allCircles (Fin (m + 1)))) :
    circlesPairing a N d c =
      ∑ n ∈ Fintype.piFinset fun _ : Fin m => Finset.range (N + 1),
        pairWeight a n • ringsPairing k m n (c (d + ∑ i, n i)) := by
  rw [circlesPairing, LinearMap.sum_apply]
  rfl

/-- Pairing the closed symmetrizations of a series is symmetrizing its pairing over the
colours. -/
theorem circlesPairing_closedSymmetrization (a : Fin m → k) (N d : ℕ)
    (G : ℕ → TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :
    circlesPairing a N d (fun e => closedSymmetrization k m (G e)) =
      knotSymmetrization k (ringPairing SiteKind.asterisk (Or.inl rfl) a N d G) := by
  rw [circlesPairing_apply, ringPairing_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul, ringsPairing_closedSymmetrization]

/-- **The value paired over the rings.** If a series `c` on the circles of the knot and of the
rings comes from open diagrams `G` and pairs in degree `d` to the class of the chord diagrams `x`,
then the open diagrams behind `x` are the pairing of `G`. -/
theorem eq_ringPairing_of_circlesPairing (a : Fin m → k) (N d : ℕ) {g : OpenSpace k}
    {x : ChordDiagram.Space k 1} {c : ℕ → TangleSpace k (allCircles (Fin (m + 1)))}
    {G : ℕ → TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)}
    (hg : symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
        (fun _ : Unit => SiteKind.circle) (Or.inr ⟨Or.inl rfl, rfl⟩)
        (fun t ht => absurd (Subsingleton.elim t ()) ht) g = ofChordSpace k x)
    (hG : ∀ e, closedSymmetrization k m (G e) = c e)
    (hc : circlesPairing a N d c = circleClass k 1 x) :
    g = ringPairing SiteKind.asterisk (Or.inl rfl) a N d G := by
  refine (symmetrizationAt_bijective_of_circle (k := k) (s := ())
    (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
    ⟨Or.inl rfl, rfl⟩ (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)).1 ?_
  rw [hg, ← knotCircle_circleClass, ← hc, ← funext hG, circlesPairing_closedSymmetrization,
    knotCircle_knotSymmetrization]

end SkeinStructure.LoopExpansion

end
