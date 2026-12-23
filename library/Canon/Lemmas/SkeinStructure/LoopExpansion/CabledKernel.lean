import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.BandKernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.JoinLift
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingCircle
import Canon.Lemmas.StrandChord.RationalPart

/-!
# The cabled element of a ring

An element on three places, a strand and the two sides of a ring, the side directed upwards
turned and the sides joined, may differ from the kernel of a ring round one strand by rotations
round the ring. Cabled to the edges, with the strand to a band, it is then the factor of a ring
whose series are the powers of the chord of the band.

## Main statements

* `SkeinStructure.LoopExpansion.isRingFactor_pull`: the factor of a ring.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram StrandChord GradedCompletion

section symmetrize

variable {k : Type*} [Field k] [CharZero k] {S T : Type} [DecidableEq S] [Fintype T]
  [DecidableEq T] {f : T → Option S} {x : S} {x' : T} {κ₁ κ₂ : S → SiteKind}
  {κ₁' κ₂' : T → SiteKind}

/-- Lifting commutes with symmetrizing at a site with a single copy. -/
theorem liftSites_symmetrizationAt (hfx : f x' = some x) (hux : ∀ t, f t = some x → t = x')
    (hκ₁ : ∀ s, κ₁ s = SiteKind.interval ∨ κ₁ s = SiteKind.asterisk)
    (hκ₂ : ∀ s, κ₂ s = SiteKind.interval ∨ κ₂ s = SiteKind.asterisk)
    (hf₁ : ∀ t s, f t = some s → κ₁' t = κ₁ s) (hf₂ : ∀ t s, f t = some s → κ₂' t = κ₂ s)
    (hs : PlacesAt x κ₁ κ₂) (hkeep : ∀ u, u ≠ x → κ₂ u = κ₁ u)
    (hs' : PlacesAt x' κ₁' κ₂') (hkeep' : ∀ u, u ≠ x' → κ₂' u = κ₁' u) (y : TangleSpace k κ₁) :
    liftSites k κ₂ κ₂' f hκ₂ hf₂ (symmetrizationAt k x κ₁ κ₂ hs hkeep y) =
      symmetrizationAt k x' κ₁' κ₂' hs' hkeep' (liftSites k κ₁ κ₁' f hκ₁ hf₁ y) := by
  classical
  induction y using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    have hterm : ∀ g : D.L → T,
        symmetrizationAt k x' κ₁' κ₂' hs' hkeep'
            (if h : IsSiteLift f D g then of k κ₁' (liftDiagram f D g h) else 0) =
          ((D.numLegs x).factorial : k)⁻¹ • ((D.legs x).permutations.map fun q =>
            if h : IsSiteLift f (D.setLegs x q) g then
              of k κ₂' (liftDiagram f (D.setLegs x q) g h) else 0).sum := by
      intro g
      have hiff : ∀ q ∈ (D.legs x).permutations,
          (IsSiteLift f (D.setLegs x q) g ↔ IsSiteLift f D g) := fun q hq =>
        forall_congr' fun s => forall_congr' fun a => imp_congr_left (by
          by_cases e : s = x
          · subst e
            rw [setLegs_legs_self D (List.mem_permutations.1 hq)]
            exact (List.mem_permutations.1 hq).mem_iff
          · rw [setLegs_legs_of_ne D q e]
            exact Iff.rfl)
      by_cases hg : IsSiteLift f D g
      · rw [dif_pos hg, symmetrizationAt_of_eq]
        have hlegs : (liftDiagram f D g hg).legs x' = D.legs x :=
          liftedLegs_eq_of_unique hfx hux hg
        rw [show (liftDiagram f D g hg).numLegs x' = D.numLegs x from congrArg List.length hlegs,
          hlegs]
        refine congrArg (_ • ·) (congrArg List.sum (List.map_congr_left fun q hq => ?_))
        rw [dif_pos ((hiff q hq).2 hg)]
        have hp : q.Perm ((liftDiagram f D g hg).legs x') :=
          hlegs.symm ▸ List.mem_permutations.1 hq
        refine congrArg (of k κ₂') (mk_legs_congr _ (funext fun t => ?_) ..)
        by_cases e : t = x'
        · subst e
          refine (setLegs_legs_self (liftDiagram f D g hg) hp).trans ?_
          exact ((liftedLegs_eq_of_unique hfx hux ((hiff q hq).2 hg)).trans
            (setLegs_legs_self D (List.mem_permutations.1 hq))).symm
        · refine (setLegs_legs_of_ne (liftDiagram f D g hg) q e).trans (Eq.symm ?_)
          show liftedLegs f (D.setLegs x q) g t = liftedLegs f D g t
          unfold liftedLegs
          rcases hft : f t with _ | s
          · rfl
          · show ((D.setLegs x q).legs s).filter _ = (D.legs s).filter _
            rw [setLegs_legs_of_ne D q fun h => e (hux t (by rw [hft, h]))]
            rfl
      · rw [dif_neg hg, map_zero, List.sum_eq_zero, smul_zero]
        intro z hz
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
        exact dif_neg fun h => hg ((hiff q hq).1 h)
    rw [symmetrizationAt_of_eq, map_smul, map_list_sum, List.map_map, liftSites_of, liftSum,
      map_sum, Finset.sum_congr rfl fun g _ => hterm g, ← Finset.smul_sum]
    refine congrArg (_ • ·) ?_
    rw [← list_sum_map_finset_sum]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    exact liftSites_of k hκ₂ hf₂ _

end symmetrize

section rotate

variable {k : Type*} [CommRing k] {ι T : Type} [DecidableEq T] {e : T → ι}
  {p : ι → Option T} {P Q : List ι}

omit [DecidableEq T] in
/-- Rotated lists of the pieces of a ring. -/
theorem IsRingPieces.of_isRotated (h : IsRingPieces e p P) (hPQ : P.IsRotated Q) :
    IsRingPieces e p Q :=
  ⟨h.partialInv, hPQ.nodup_iff.1 h.nodup, fun i => hPQ.mem_iff.symm.trans (h.mem_iff i)⟩

/-- Rotating the list of the pieces of a ring changes the joined class by rotations round it. -/
theorem join_ringPieces_sub_mem (h : IsRingPieces e p P) (hPQ : P.IsRotated Q)
    (f : TangleSpace k (fun _ : ι => SiteKind.interval)) :
    TangleSpace.join k _ _ (ringPieces e P) h.isJoining f -
        TangleSpace.join k _ _ (ringPieces e Q) (h.of_isRotated hPQ).isJoining f ∈
      rotationDefects k (fun _ : Option T => SiteKind.interval) none := by
  induction f using induction_on with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add, add_sub_add_comm]
    exact add_mem ha hb
  | hsmul c a ha =>
    simp only [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c ha
  | hof D =>
    have hrot : (Q.flatMap D.legs).IsRotated (P.flatMap D.legs) := by
      obtain ⟨n, rfl⟩ := hPQ
      rw [List.rotate_eq_drop_append_take_mod, List.flatMap_append]
      refine List.IsRotated.trans List.isRotated_append ?_
      rw [← List.flatMap_append, List.take_append_drop]
    rw [TangleSpace.join_of, TangleSpace.join_of]
    refine Submodule.subset_span
      ⟨D.join (ringPieces e P) h.isJoining.toIsCutting, Q.flatMap D.legs, hrot, ?_⟩
    refine congrArg (of k _ _ - ·) (congrArg (of k _) (mk_legs_congr _ (funext fun s => ?_) ..))
    rcases s with _ | t
    · exact (setLegs_legs_self (D.join (ringPieces e P) h.isJoining.toIsCutting)
        (show (Q.flatMap D.legs).Perm ((D.join (ringPieces e P) h.isJoining.toIsCutting).legs none)
          from hrot.perm)).symm
    · exact (setLegs_legs_of_ne (D.join (ringPieces e P) h.isJoining.toIsCutting) (Q.flatMap D.legs)
        (Option.some_ne_none t)).symm

end rotate

section cable

variable {k : Type*} [Field k] [CharZero k]

/-- The three places over the strand and the ring: at `none` the left side, then the right. -/
def threePlaces : Option (Fin 1) → List (Fin 3)
  | none => [1, 2]
  | some _ => [0]

/-- The three places are cut so. -/
theorem isJoining_threePlaces :
    IsJoining (fun _ : Fin 3 => SiteKind.interval) (fun _ : Option (Fin 1) => SiteKind.interval)
      threePlaces :=
  ⟨⟨by decide, fun s s' h => by fin_cases s <;> fin_cases s' <;> simp_all [threePlaces],
    by decide⟩, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩

/-- The class on the strand and the ring of an element on the three places, the right side
turned. -/
def ringClass : ChordAlgebra k (Fin 3) →ₗ[k]
    TangleSpace k (fun _ : Option (Fin 1) => SiteKind.interval) :=
  TangleSpace.join k _ _ threePlaces isJoining_threePlaces ∘ₗ
    reverseSites k (fun _ : Fin 3 => SiteKind.interval) ![false, false, true]
      (fun _ => by decide) ∘ₗ (strandClassHom k (Fin 3)).toLinearMap

variable {ι T : Type} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T] {e : T → ι}
  {p : ι → Option T} {l r : ι} {b : T → Option (Fin 1)} {cab : ι → Option (Fin 3)}
  {u : ι → Bool}

/-- **Cabling to a band**: the cabled element, turned and joined, is up to rotations the lift to
the band. -/
theorem join_reverseSites_pull_sub_mem (h : IsRingPieces e p [l, r]) (hul : u l = false)
    (hur : u r = true) (hcl : cab l = some 1) (hcr : cab r = some 2)
    (hce : ∀ t, cab (e t) = (b t).map fun _ => 0) (x : ChordAlgebra k (Fin 3))
    (g : TangleSpace k (besideColour (Fin 1)))
    (hx : ringClass x - colourToStrand g ∈
      rotationDefects k (fun _ : Option (Fin 1) => SiteKind.interval) none) :
    TangleSpace.join k _ _ (ringPieces e [l, r]) h.isJoining
        (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
          (fun _ => by decide) (strandClassHom k ι (ChordAlgebra.pull k cab x))) -
      colourToStrand (bandLift k b g) ∈
        rotationDefects k (fun _ : Option T => SiteKind.interval) none := by
  classical
  have hrev : ∀ (i : ι) (s : Fin 3), cab i = some s →
      reversedInRing p u i = ![false, false, true] s := by
    intro i s hs
    rcases hp : p i with _ | t
    · have hi : i = l ∨ i = r := by simpa using (h.mem_iff i).2 hp
      rcases hi with rfl | rfl
      · obtain rfl : 1 = s := Option.some.inj (hcl.symm.trans hs)
        simp [reversedInRing, hul]
      · obtain rfl : 2 = s := Option.some.inj (hcr.symm.trans hs)
        simp [reversedInRing, hur, hp]
    · rw [← (h.partialInv t i).1 hp, hce] at hs
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hs
      simp [reversedInRing, hp]
  have hpieces : ∀ v, (ringPieces e [l, r] v).filterMap cab =
      (bandSites b v).elim [] threePlaces := by
    intro v
    rcases v with _ | t
    · simp [ringPieces, bandSites, threePlaces, hcl, hcr]
    · rcases hb : b t with _ | i <;> simp [ringPieces, bandSites, threePlaces, hce, hb]
  rw [strandClassHom_pull, reverseSites_liftSites k (r₀ := ![false, false, true]) _ _ _
      (fun _ => by decide) hrev,
    join_liftSites k h.isJoining isJoining_threePlaces hpieces, colourToStrand, bandLift,
    ← liftSites_symmetrizationAt (f := bandSites b) (x := none) rfl (eq_none_of_bandSites b)
      (Beads.fact_withColour_interval (S := Fin 1)).out (fun _ => Or.inl rfl)
          (besideColour_bandSites b)
      (fun _ _ _ => rfl) (Or.inl ⟨besideColour_none (Fin 1), rfl⟩)
      (fun t ht => by cases t; exacts [absurd rfl ht, rfl]), ← map_sub]
  exact liftSites_mem_rotationDefects (f := bandSites b) (fun _ => Or.inl rfl) (fun _ _ _ => rfl)
    rfl (eq_none_of_bandSites b) hx

/-- **The turned and joined pieces of a cabled element** are, up to rotations round the ring,
the kernel of the band, for any list of the pieces of the ring. -/
theorem join_reverseSites_component_pull_sub_mem {P : List ι} (h : IsRingPieces e p P)
    (hP : P.IsRotated [l, r]) (hul : u l = false) (hur : u r = true) (hcl : cab l = some 1)
    (hcr : cab r = some 2) (hce : ∀ t, cab (e t) = (b t).map fun _ => 0)
    (X : CompletedChordAlgebra k (Fin 3))
    (hX : ∀ d, ringClass (component (ChordAlgebra.degreePart k (Fin 3)) d X) -
      colourToStrand (component (degreePart k (besideColour (Fin 1))) d
        (kernel k (besideColour (Fin 1)) (some 0) none (Option.some_ne_none 0)
          (besideColour_none (Fin 1)))) ∈
        rotationDefects k (fun _ : Option (Fin 1) => SiteKind.interval) none) (d : ℕ) :
    TangleSpace.join k _ _ (ringPieces e P) h.isJoining
        (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
          (fun _ => by decide) (strandClassHom k ι (component (ChordAlgebra.degreePart k ι) d
            (CompletedChordAlgebra.pull k cab X)))) -
      colourToStrand (component (degreePart k (besideColour T)) d (bandKernel k b)) ∈
        rotationDefects k (fun _ : Option T => SiteKind.interval) none := by
  rw [bandKernel, component_mapL, CompletedChordAlgebra.component_pull]
  have h1 := join_reverseSites_pull_sub_mem (h.of_isRotated hP) hul hur hcl hcr hce _ _ (hX d)
  have h2 := join_ringPieces_sub_mem h hP (reverseSites k (fun _ : ι => SiteKind.interval)
    (reversedInRing p u) (fun _ => by decide)
    (strandClassHom k ι (ChordAlgebra.pull k cab
      (component (ChordAlgebra.degreePart k (Fin 3)) d X))))
  simpa using add_mem h2 h1

variable {m : ℕ} {comp : ι → Fin (m + 1)} {o : Fin (m + 1) → List ι} {i : Fin m}

/-- **The factor of a ring round a band.** An element on the three places that is the kernel up to
rotations gives, cabled to the two edges of a ring and the band, the factor of the ring with the
powers of the chord of the band. -/
theorem isRingFactor_pull (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (h : IsRingPieces e p (o i.succ)) (hP : (o i.succ).IsRotated [l, r]) (hul : u l = false)
    (hur : u r = true) (hcl : cab l = some 1) (hcr : cab r = some 2)
    (hce : ∀ t, cab (e t) = (b t).map fun _ => 0) (X : CompletedChordAlgebra k (Fin 3))
    (hX : ∀ d, ringClass (component (ChordAlgebra.degreePart k (Fin 3)) d X) -
      colourToStrand (component (degreePart k (besideColour (Fin 1))) d
        (kernel k (besideColour (Fin 1)) (some 0) none (Option.some_ne_none 0)
          (besideColour_none (Fin 1)))) ∈
        rotationDefects k (fun _ : Option (Fin 1) => SiteKind.interval) none) :
    IsRingFactor u comp o i (CompletedChordAlgebra.pull k cab X) fun n =>
      CompletedChordAlgebra.pull k (fun s => (p s).bind b)
        (CompletedChordAlgebra.ofDiagram k ((Diagram.chord (0 : Fin 1) 0) ^ n)) := by
  refine isRingFactor_of_ringPieces hc ho h (CompletedChordAlgebra.pull k cab X)
    (fun n => CompletedChordAlgebra.pull k (fun s => (p s).bind b)
      (CompletedChordAlgebra.ofDiagram k ((Diagram.chord (0 : Fin 1) 0) ^ n)))
    (fun d => component (degreePart k (besideColour T)) d (bandKernel k b)) ?_ ?_ ?_ ?_
  · exact join_reverseSites_component_pull_sub_mem h hP hul hur hcl hcr hce X hX
  · intro n
    refine CompletedChordAlgebra.SupportedOn.mono ?_
      (CompletedChordAlgebra.supportedOn_pull (fun s => (p s).bind b) _)
    intro s hs hcs
    have hs' : (p s).bind b ≠ none := hs
    exact hs' (by rw [(h.mem_iff s).1 ((mem_ring_iff hc ho s).2 hcs)]; rfl)
  · intro n d hd
    rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_ofDiagram,
      if_neg (by rw [Diagram.degree_chord_pow]; exact hd), map_zero]
  · intro n d
    rw [strutPairing_component_bandKernel, CompletedChordAlgebra.component_pull,
      CompletedChordAlgebra.component_ofDiagram, if_pos (Diagram.degree_chord_pow 0 0 n).symm,
      ← ChordAlgebra.pull_pull, restrictSites_strandClassHom_pull h,
      ← map_pow (ChordAlgebra.of k (Fin 1))]

end cable

end SkeinStructure.LoopExpansion

end
