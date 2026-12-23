import Canon.Lemmas.Jacobi.Wheeling.SiteEmb
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Lift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Regroup
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingBand

/-!
# The pieces of a ring as one piece

Among pieces `ι`, the pieces of a ring are those of a list `P`; the others are the `e t`. Joining
the pieces of the ring gives diagrams on the pieces `Option T`, `none` being the ring. A diagram
on the other pieces alone stays as it is, and reversing pieces passes this joining.

## Main definitions

* `SkeinStructure.LoopExpansion.IsRingPieces e p P`: the hypotheses.
* `SkeinStructure.LoopExpansion.ringPieces e P`: the list of pieces of each of `Option T`.

## Main statements

* `SkeinStructure.LoopExpansion.join_ringPieces_liftSites`: diagrams away from the ring.
* `SkeinStructure.LoopExpansion.join_ringPieces_reverseSites`: reversing.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {ι T : Type}

/-- The list `P` holds, each once, the pieces outside the range of `e`. -/
structure IsRingPieces (e : T → ι) (p : ι → Option T) (P : List ι) : Prop where
  /-- The map `p` is the partial inverse of `e`. -/
  partialInv : Function.IsPartialInv e p
  /-- The pieces are listed once. -/
  nodup : P.Nodup
  /-- They are the pieces outside the range. -/
  mem_iff : ∀ i, i ∈ P ↔ p i = none

/-- The pieces of the ring at `none`, the piece `e t` at `some t`. -/
def ringPieces (e : T → ι) (P : List ι) : Option T → List ι
  | none => P
  | some t => [e t]

variable {e : T → ι} {p : ι → Option T} {P : List ι}

/-- The pieces cut the skeleton. -/
theorem IsRingPieces.isCutting (h : IsRingPieces e p P) : IsCutting (ringPieces e P) := by
  refine ⟨fun s => ?_, fun s s' hs => ?_, fun i => ?_⟩
  · rcases s with _ | t
    exacts [h.nodup, List.nodup_singleton _]
  · intro i hi hi'
    have hp : ∀ s, i ∈ ringPieces e P s → p i = s := fun s hs => by
      rcases s with _ | t
      · exact (h.mem_iff i).1 hs
      · exact (h.partialInv t i).2 (List.mem_singleton.1 hs).symm
    exact hs ((hp s hi).symm.trans (hp s' hi'))
  · rcases hp : p i with _ | t
    · exact ⟨none, (h.mem_iff i).2 hp⟩
    · exact ⟨some t, List.mem_singleton.2 ((h.partialInv t i).1 hp).symm⟩

/-- Strands join to strands. -/
theorem IsRingPieces.isJoining (h : IsRingPieces e p P) :
    IsJoining (fun _ : ι => SiteKind.interval) (fun _ : Option T => SiteKind.interval)
      (ringPieces e P) :=
  ⟨h.isCutting, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩

variable (k : Type*) [CommRing k] [Fintype ι] [DecidableEq ι] [DecidableEq T]

omit [DecidableEq T] in
/-- The only lift of a leg along the partial inverse. -/
theorem exists_siteOf (D : TangleDiagram T) :
    ∃ σ : D.L → T, ∀ t, ∀ l ∈ D.legs t, σ l = t := by
  choose σ hσ using D.legs_cover
  exact ⟨σ, fun t l hl => by_contra fun hne => D.legs_disjoint _ _ hne (hσ l) hl⟩

/-- **Diagrams away from the ring** stay as they are. -/
theorem join_ringPieces_liftSites (h : IsRingPieces e p P)
    (f : TangleSpace k (fun _ : T => SiteKind.interval)) :
    TangleSpace.join k _ _ (ringPieces e P) h.isJoining
        (liftSites k (fun _ : T => SiteKind.interval) (fun _ : ι => SiteKind.interval) p
          (fun _ => Or.inl rfl) (fun _ _ _ => rfl) f) =
      embedSites k (fun _ : T => SiteKind.interval) (fun _ : Option T => SiteKind.interval)
        Beads.isPartialInv_some (fun _ => rfl) f := by
  classical
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    obtain ⟨σ, hσ⟩ := exists_siteOf D
    have hg : IsSiteLift p D (e ∘ σ) := fun t l hl => by
      rw [Function.comp_apply, hσ t l hl]
      exact (h.partialInv t _).2 rfl
    rw [liftSites_of, liftSum, Finset.sum_eq_single (e ∘ σ) (fun g _ hne => dif_neg fun hg' =>
      hne (funext fun l => by
        obtain ⟨t, ht⟩ := D.legs_cover l
        rw [Function.comp_apply, hσ t l ht]
        exact ((h.partialInv t _).1 (hg' t l ht)).symm)) fun hn =>
          absurd (Finset.mem_univ _) hn, dif_pos hg,
      TangleSpace.join_of, embedSites_of]
    · refine of_iso (Iso.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..)
      change (ringPieces e P s).flatMap (liftedLegs p D (e ∘ σ)) = s.elim [] D.legs
      rcases s with _ | t
      · refine List.flatMap_eq_nil_iff.2 fun i hi => ?_
        rw [liftedLegs, (h.mem_iff i).1 hi]
        rfl
      · rw [ringPieces, List.flatMap_singleton, liftedLegs, (h.partialInv t _).2 rfl]
        refine List.filter_eq_self.2 fun l hl => ?_
        simp [hσ t l hl]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

variable [Fintype T]

/-- The pieces off the ring that are reversed. -/
def reversedOffRing (e : T → ι) (up : ι → Bool) : Option T → Bool
  | none => false
  | some t => up (e t)

/-- The pieces of the ring that are reversed. -/
def reversedInRing (p : ι → Option T) (up : ι → Bool) (i : ι) : Bool :=
  up i && (p i).isNone

omit [DecidableEq T] in
/-- **Reversing passes the joining**: reverse the pieces in the ring, join, reverse the others. -/
theorem join_ringPieces_reverseSites (h : IsRingPieces e p P) (up : ι → Bool)
    (f : TangleSpace k (fun _ : ι => SiteKind.interval)) :
    TangleSpace.join k _ _ (ringPieces e P) h.isJoining
        (reverseSites k (fun _ : ι => SiteKind.interval) up
          (fun _ => by decide) f) =
      reverseSites k (fun _ : Option T => SiteKind.interval) (reversedOffRing e up)
        (fun _ => by decide)
        (TangleSpace.join k _ _ (ringPieces e P) h.isJoining
          (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p up)
            (fun _ => by decide) f)) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    have hsome : ∀ t, (reversedInRing p up (e t)) = false := fun t => by
      simp [reversedInRing, (h.partialInv t _).2 rfl]
    have hJ : reversedLegs (reversedOffRing e up)
        ((reverseDiagram (reversedInRing p up) D).join (ringPieces e P) h.isCutting) =
        ∑ t : T, if up (e t) then (D.legs (e t)).length else 0 := by
      rw [reversedLegs, Fintype.sum_option]
      simp only [reversedOffRing, Bool.false_eq_true, if_false, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [TangleDiagram.join, ringPieces, reverseDiagram, hsome]
    have hsum : reversedLegs up D = reversedLegs (reversedInRing p up) D +
        ∑ t : T, if up (e t) then (D.legs (e t)).length else 0 := by
      rw [reversedLegs, reversedLegs]
      have hinj : Function.Injective e := h.partialInv.injective
      rw [← Finset.sum_image (f := fun i => if up i then (D.legs i).length else 0) hinj.injOn,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i => p i = none))
          (f := fun i => if reversedInRing p up i then (D.legs i).length else 0)
          (fun i _ hi => by
            rw [Finset.mem_filter] at hi
            rcases hp : p i with _ | t
            · exact absurd ⟨Finset.mem_univ _, hp⟩ hi
            · simp [reversedInRing, hp]),
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => p i = none)]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
        (Finset.sum_congr ?_ fun _ _ => rfl)
      · simp [reversedInRing, (Finset.mem_filter.1 hi).2]
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        rcases hp : p i with _ | t
        · refine ⟨fun h' => absurd rfl h', fun ⟨t, ht⟩ _ => ?_⟩
          rw [← ht, (h.partialInv t _).2 rfl] at hp
          cases hp
        · exact ⟨fun _ => ⟨t, (h.partialInv t i).1 hp⟩, fun _ h' => by cases h'⟩
    rw [reverseSites_of, map_smul, reverseSites_of, map_smul, map_smul, TangleSpace.join_of,
      TangleSpace.join_of, reverseSites_of, smul_smul, ← pow_add, hJ, hsum]
    refine congrArg (_ • ·) (of_iso (Iso.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..))
    change (ringPieces e P s).flatMap (reverseDiagram up D).legs =
      (if reversedOffRing e up s then ((ringPieces e P s).flatMap
          (reverseDiagram (reversedInRing p up) D).legs).reverse
        else (ringPieces e P s).flatMap (reverseDiagram (reversedInRing p up) D).legs)
    rcases s with _ | t
    · refine List.flatMap_congr fun i hi => ?_
      simp [reverseDiagram, reversedInRing, (h.mem_iff i).1 hi]
    · simp [reversedOffRing, ringPieces, reverseDiagram, hsome]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

end SkeinStructure.LoopExpansion

end
