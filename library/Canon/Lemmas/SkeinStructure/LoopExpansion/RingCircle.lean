import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.LiftPairing
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.RingStep
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.PullLift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.RingPieces
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Rotation
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Turn
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingIteration

/-!
# A ring among edges

The pieces of a ring among the edges of a link are joined to one piece. If the series `Y`, the
pieces of the ring turned and joined, is up to rotations round the ring the symmetrization of a
series at the colour that pairs with `n` struts, in degree `2 n`, to diagrams `T n` of degree `n`
away from the ring, and otherwise to zero, then `Y` is the factor of a ring with these series.

## Main statements

* `SkeinStructure.LoopExpansion.circleClass_closures_glue_ring`: a product at a ring.
* `SkeinStructure.LoopExpansion.isRingFactor_of_ringPieces`: the factor of a ring.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram StrandChord GradedCompletion

section reverse

variable {k : Type*} [CommRing k] {S : Type} [Fintype S] {κ : S → SiteKind}
  [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {r : S → Bool}
  (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)

/-- Reversing a stack whose upper diagram has no legs on the reversed sites. -/
theorem reverseSites_mul_of (D E : TangleDiagram S)
    (h : ∀ s, r s = true → D.legs s = [] ∨ E.legs s = []) :
    reverseSites k κ r hκ (of k κ D * of k κ E) =
      reverseSites k κ r hκ (of k κ D) * reverseSites k κ r hκ (of k κ E) := by
  rw [of_mul_of, reverseSites_of, reverseSites_of, reverseSites_of, smul_mul_smul_comm, of_mul_of,
    ← pow_add]
  have hn : reversedLegs r (D.stack E) = reversedLegs r D + reversedLegs r E := by
    simp only [reversedLegs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp [TangleDiagram.stack]
    · rfl
  rw [hn]
  refine congrArg (_ • ·) (of_iso (Iso.of_same (V := D.V ⊕ E.V) (L := D.L ⊕ E.L) rfl (fun s => ?_)
    ..))
  change (if r s then ((D.legs s).map (Sum.inl (β := E.L)) ++
      (E.legs s).map (Sum.inr (α := D.L))).reverse
    else (D.legs s).map (Sum.inl (β := E.L)) ++ (E.legs s).map (Sum.inr (α := D.L))) =
    (if r s then (D.legs s).reverse else D.legs s).map (Sum.inl (β := E.L)) ++
      (if r s then (E.legs s).reverse else E.legs s).map (Sum.inr (α := D.L))
  by_cases hs : r s = true
  · simp only [if_pos hs, List.reverse_append, List.map_reverse]
    rcases h s hs with e | e <;> simp [e]
  · simp only [if_neg hs]

/-- Reversing passes a left and a right factor without legs on the reversed sites. -/
theorem reverseSites_mul_of_mem_legsOnly {A : Set S} (hA : ∀ s, r s = true → s ∉ A)
    {a : TangleSpace k κ} (ha : a ∈ legsOnly k κ A) (g : TangleSpace k κ) :
    reverseSites k κ r hκ (a * g) = a * reverseSites k κ r hκ g ∧
      reverseSites k κ r hκ (g * a) = reverseSites k κ r hκ g * a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    have hnil : ∀ s, r s = true → D.legs s = [] := fun s hs =>
      List.length_eq_zero_iff.mp (hD s (hA s hs))
    have hfix : reverseSites k κ r hκ (of k κ D) = of k κ D := by
      rw [reverseSites_of, reversedLegs, Finset.sum_eq_zero, pow_zero, one_smul]
      · refine congrArg (of k κ) (mk_legs_congr _ (funext fun s => ?_) ..)
        show (if r s then (D.legs s).reverse else D.legs s) = D.legs s
        split_ifs with hs
        · rw [hnil s hs, List.reverse_nil]
        · rfl
      · intro s _
        split_ifs with hs
        · rw [hnil s hs, List.length_nil]
        · rfl
    induction g using induction_on with
    | h0 => simp
    | hof E =>
      rw [reverseSites_mul_of hκ D E fun s hs => Or.inl (hnil s hs),
        reverseSites_mul_of hκ E D fun s hs => Or.inr (hnil s hs), hfix]
      exact ⟨rfl, rfl⟩
    | hadd a b ha hb => simp only [mul_add, add_mul, map_add, ha.1, ha.2, hb.1, hb.2, and_self]
    | hsmul c a ha => simp only [mul_smul_comm, smul_mul_assoc, map_smul, ha.1, ha.2, and_self]
  | zero => simp
  | add a b _ _ ha hb => simp only [mul_add, add_mul, map_add, ha.1, ha.2, hb.1, hb.2, and_self]
  | smul c a _ ha => simp only [mul_smul_comm, smul_mul_assoc, map_smul, ha.1, ha.2, and_self]

end reverse

section symmetrize

variable {k : Type*} [Field k] [CharZero k]

/-- Symmetrizing commutes with reversing other sites. -/
theorem reverseSites_symmetrizationAt {S : Type} [Fintype S] [DecidableEq S]
    {κ κ' : S → SiteKind} {r : S → Bool} {a : S} (ha : r a = false)
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk)
    (hκ' : ∀ s, κ' s ≠ SiteKind.circledAsterisk)
    (hs : PlacesAt a κ κ') (hkeep : ∀ u, u ≠ a → κ' u = κ u) (f : TangleSpace k κ) :
    reverseSites k κ' r hκ' (symmetrizationAt k a κ κ' hs hkeep f) =
      symmetrizationAt k a κ κ' hs hkeep (reverseSites k κ r hκ f) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    have hlegs : (reverseDiagram r D).legs a = D.legs a := by
      change (if r a then (D.legs a).reverse else D.legs a) = D.legs a
      simp [ha]
    have hterm : ∀ q ∈ (D.legs a).permutations,
        reverseSites k κ' r hκ' (of k κ' (D.setLegs a q)) =
          ((-1 : k) ^ reversedLegs r D) • of k κ' ((reverseDiagram r D).setLegs a q) := by
      intro q hq
      have hq' := List.mem_permutations.mp hq
      rw [reverseSites_of]
      have hn : reversedLegs r (D.setLegs a q) = reversedLegs r D := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases e : r s = true
        · rw [if_pos e, if_pos e]
          exact congrArg List.length (setLegs_legs_of_ne D q fun h => by simp [h, ha] at e)
        · rw [if_neg e, if_neg e]
      rw [hn]
      refine congrArg (_ • ·) (congrArg (of k κ') (mk_legs_congr _ (funext fun s => ?_) ..))
      by_cases e : s = a
      · subst e
        refine Eq.trans ?_ (setLegs_legs_self (reverseDiagram r D) (hlegs ▸ hq')).symm
        exact (if_neg (by simp [ha])).trans (setLegs_legs_self D hq')
      · refine Eq.trans ?_ (setLegs_legs_of_ne (reverseDiagram r D) q e).symm
        show (if r s then ((D.setLegs a q).legs s).reverse else (D.setLegs a q).legs s) = _
        rw [setLegs_legs_of_ne D q e]
        rfl
    rw [symmetrizationAt_of_eq, map_smul, map_list_sum, List.map_map]
    refine (congrArg (fun l => _ • List.sum l)
      (List.map_congr_left fun q hq => hterm q hq)).trans ?_
    rw [reverseSites_of, map_smul, symmetrizationAt_of_eq,
      show (reverseDiagram r D).numLegs a = D.numLegs a from congrArg List.length hlegs, hlegs,
      smul_comm ((-1 : k) ^ reversedLegs r D) ((D.numLegs a).factorial : k)⁻¹,
      List.smul_sum (r := (-1 : k) ^ reversedLegs r D), List.map_map]
    rfl
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

variable {T : Type} [DecidableEq T]

/-- The symmetrization at the colour beside strands. -/
def colourToStrand :
    TangleSpace k (besideColour T) →ₗ[k] TangleSpace k (fun _ : Option T => SiteKind.interval) :=
  symmetrizationAt k none (besideColour T) (fun _ : Option T => SiteKind.interval)
    (Or.inl ⟨besideColour_none T, rfl⟩) (fun t ht => by cases t; exacts [absurd rfl ht, rfl])

/-- On diagrams on the strands it changes nothing. -/
theorem colourToStrand_besideColourHom (g : TangleSpace k (fun _ : T => SiteKind.interval)) :
    colourToStrand (besideColourHom k T g) =
      embedSites k (fun _ : T => SiteKind.interval) (fun _ : Option T => SiteKind.interval)
        Beads.isPartialInv_some (fun _ => rfl) g := by
  change colourToStrand (embedSites k _ (besideColour T) Beads.isPartialInv_some
    besideColour_some g) = _
  induction g using induction_on with
  | h0 => simp
  | hof D =>
    rw [embedSites_of, embedSites_of, colourToStrand, symmetrizationAt_of_eq]
    have h : (D.embedSites Beads.isPartialInv_some).legs none = [] :=
      embedSites_legs_of_eq_none D Beads.isPartialInv_some rfl
    rw [show (D.embedSites Beads.isPartialInv_some).numLegs none = 0 from congrArg List.length h, h,
      List.permutations_nil, List.map_singleton, List.sum_singleton, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul]
    exact congrArg (of k _) ((congrArg _ h.symm).trans (setLegs_self _ _))
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

omit [CharZero k] [DecidableEq T] in
/-- Diagrams on the strands have legs there only. -/
theorem embedSites_some_mem_legsOnly {κ : Option T → SiteKind}
    {hκ : ∀ t, κ (some t) = SiteKind.interval}
    (g : TangleSpace k (fun _ : T => SiteKind.interval)) :
    embedSites k (fun _ : T => SiteKind.interval) κ Beads.isPartialInv_some hκ g ∈
      legsOnly k κ {s | s ≠ none} := by
  induction g using induction_on with
  | h0 => simp
  | hof D =>
    rw [embedSites_of]
    exact of_mem_legsOnly fun c hc => congrArg List.length
      (embedSites_legs_of_eq_none D Beads.isPartialInv_some
        (show (id c : Option T) = none from not_not.mp hc))
  | hadd a b ha hb => simpa only [map_add] using add_mem ha hb
  | hsmul r a ha => simpa only [map_smul] using Submodule.smul_mem _ r ha

/-- Symmetrizing passes factors on the strands. -/
theorem colourToStrand_mul_mul (a b : TangleSpace k (fun _ : T => SiteKind.interval))
    (f : TangleSpace k (besideColour T)) :
    colourToStrand (besideColourHom k T a * f * besideColourHom k T b) =
      embedSites k (fun _ : T => SiteKind.interval) (fun _ : Option T => SiteKind.interval)
          Beads.isPartialInv_some (fun _ => rfl) a * colourToStrand f *
        embedSites k (fun _ : T => SiteKind.interval) (fun _ : Option T => SiteKind.interval)
          Beads.isPartialInv_some (fun _ => rfl) b := by
  have hall : ∀ x : TangleSpace k (besideColour T), x ∈ legsOnly k (besideColour T) Set.univ := by
    intro x
    induction x using induction_on with
    | h0 => exact zero_mem _
    | hof D => exact of_mem_legsOnly fun c hc => absurd (Set.mem_univ c) hc
    | hadd a b ha hb => exact add_mem ha hb
    | hsmul r a ha => exact Submodule.smul_mem _ r ha
  rw [← colourToStrand_besideColourHom, ← colourToStrand_besideColourHom, colourToStrand,
    symmetrizationAt_mul_of_legFree_eq (besideColour_none T) rfl _
      (U := {s | s ≠ none}) (fun h => h rfl) (hall _)
      (show besideColourHom k T b ∈ legsOnly k (besideColour T) {s | s ≠ none} from
        embedSites_some_mem_legsOnly (hκ := besideColour_some) b),
    symmetrizationAt_mul_of_legFree_eq_left (besideColour_none T) rfl _
      (T := {s | s ≠ none}) (fun h => h rfl)
      (show besideColourHom k T a ∈ legsOnly k (besideColour T) {s | s ≠ none} from
        embedSites_some_mem_legsOnly (hκ := besideColour_some) a) (hall f)]

end symmetrize

section pieces

variable {k : Type*} [CommRing k] {ι T : Type} {e : T → ι} {p : ι → Option T} {P : List ι}

/-- The pieces off the ring lie in the range. -/
theorem IsRingPieces.exists_apply_eq (h : IsRingPieces e p P) {i : ι} (hi : i ∉ P) :
    ∃ t, e t = i := by
  rcases hp : p i with _ | t
  · exact absurd ((h.mem_iff i).2 hp) hi
  · exact ⟨t, (h.partialInv t i).1 hp⟩

variable [Fintype ι] [DecidableEq ι] [DecidableEq T]

omit [Fintype ι] in
/-- Chord diagrams with ends on some strands only have legs there only. -/
theorem strandClassHom_mem_legsOnly {A : Set ι} {x : ChordAlgebra k ι}
    (hx : x ∈ ChordAlgebra.supportedOn k A) :
    strandClassHom k ι x ∈ legsOnly k (fun _ : ι => SiteKind.interval) A := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [strandClassHom_of, diagramClass, chordTangleClass, dif_pos D.isValid_chords]
    refine of_mem_legsOnly fun c hc => List.length_eq_zero_iff.2
      (List.eq_nil_iff_forall_not_mem.2 fun z hz => hc (hD c ?_))
    have e := ((isStrandList_strandList
      (fun z : {z // z ∈ ChordDiagram.chordPoints D.chords} => z.1) Subtype.val_injective
      c).mem_iff z).1 hz
    have := (D.mem_points_iff z.1.1 z.1.2).1 z.2
    rw [e] at this
    omega
  | zero => simp
  | add a b _ _ ha hb => simpa only [map_add] using add_mem ha hb
  | smul r a _ ha => simpa only [map_smul] using Submodule.smul_mem _ r ha

omit [Fintype ι] [DecidableEq ι] [DecidableEq T] in
/-- **Diagrams off the ring** are diagrams on the other pieces. -/
theorem join_ringPieces_of_mem_legsOnly (h : IsRingPieces e p P)
    {f : TangleSpace k (fun _ : ι => SiteKind.interval)}
    (hf : f ∈ legsOnly k (fun _ : ι => SiteKind.interval) {i | i ∉ P}) :
    TangleSpace.join k _ _ (ringPieces e P) h.isJoining f =
      embedSites k (fun _ : T => SiteKind.interval) (fun _ : Option T => SiteKind.interval)
        Beads.isPartialInv_some (fun _ => rfl)
        (TangleSpace.restrictSites k (fun _ : T => SiteKind.interval) _ h.partialInv.injective
          (fun _ => rfl) f) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    have hcov : ∀ l, ∃ t, l ∈ D.legs (e t) := fun l => by
      obtain ⟨i, hi, hl⟩ := exists_mem_legs_of_forall_numLegs_eq_zero hD l
      obtain ⟨t, rfl⟩ := h.exists_apply_eq hi
      exact ⟨t, hl⟩
    rw [TangleSpace.join_of, restrictSites_of, dif_pos hcov, embedSites_of]
    refine of_iso (Iso.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..)
    change (ringPieces e P s).flatMap D.legs =
      (id s).elim [] fun t => D.legs (e t)
    rcases s with _ | t
    · exact List.flatMap_eq_nil_iff.2 fun i hi =>
        List.length_eq_zero_iff.1 (hD i fun h' => h' hi)
    · exact List.flatMap_singleton ..
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | smul r a _ ha => simp only [map_smul, ha]

/-- Forgetting the pieces of the ring undoes lifting from the other pieces. -/
theorem restrictSites_liftSites (h : IsRingPieces e p P)
    (f : TangleSpace k (fun _ : T => SiteKind.interval)) :
    TangleSpace.restrictSites k (fun _ : T => SiteKind.interval) _ h.partialInv.injective
        (fun _ => rfl)
        (liftSites k (fun _ : T => SiteKind.interval) (fun _ : ι => SiteKind.interval) p
          (fun _ => Or.inl rfl) (fun _ _ _ => rfl) f) = f := by
  classical
  have hmem : liftSites k (fun _ : T => SiteKind.interval) (fun _ : ι => SiteKind.interval) p
      (fun _ => Or.inl rfl) (fun _ _ _ => rfl) f ∈
        legsOnly k (fun _ : ι => SiteKind.interval) {i | i ∉ P} := by
    induction f using induction_on with
    | h0 => simp
    | hof D =>
      rw [liftSites_of, liftSum, sum_dite_eq_sum_subtype]
      refine Submodule.sum_mem _ fun g _ => of_mem_legsOnly fun c hc => ?_
      change (liftedLegs p D g.1 c).length = 0
      rw [liftedLegs, (h.mem_iff c).1 (not_not.mp hc)]
      rfl
    | hadd a b ha hb => simpa only [map_add] using add_mem ha hb
    | hsmul r a ha => simpa only [map_smul] using Submodule.smul_mem _ r ha
  have he := (join_ringPieces_of_mem_legsOnly h hmem).symm.trans (join_ringPieces_liftSites k h f)
  have := congrArg (TangleSpace.restrictSites k (fun _ : T => SiteKind.interval)
    (fun _ : Option T => SiteKind.interval) (Option.some_injective T) fun _ => rfl) he
  rwa [restrictSites_embedSites, restrictSites_embedSites] at this

/-- Chord diagrams cabled from the other pieces, read on these. -/
theorem restrictSites_strandClassHom_pull (h : IsRingPieces e p P) (x : ChordAlgebra k T) :
    TangleSpace.restrictSites k (fun _ : T => SiteKind.interval) _ h.partialInv.injective
        (fun _ => rfl) (strandClassHom k ι (ChordAlgebra.pull k p x)) = strandClassHom k T x := by
  rw [strandClassHom_pull, restrictSites_liftSites h]

end pieces

section ring

variable {k : Type*} [Field k] [CharZero k] {ι T : Type} [Fintype ι] [DecidableEq ι]
  [Fintype T] [DecidableEq T] {m : ℕ} {u : ι → Bool} {comp : ι → Fin (m + 1)}
  {o : Fin (m + 1) → List ι} {e : T → ι} {p : ι → Option T} {x : Fin (m + 1)}

/-- The circles over the pieces: the ring is one piece. -/
def circlePieces (o : Fin (m + 1) → List ι) (p : ι → Option T) (x j : Fin (m + 1)) :
    List (Option T) :=
  if j = x then [none] else (o j).map p

omit [Fintype ι] [Fintype T] [DecidableEq T] [DecidableEq ι] in
/-- The pieces of the ring are those that lie on its circle. -/
theorem mem_ring_iff (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s)) (s : ι) :
    s ∈ o x ↔ comp s = x :=
  ⟨comp_eq_of_mem hc ho, fun h => h ▸ ho s⟩

omit [Fintype ι] [Fintype T] [DecidableEq T] [DecidableEq ι] in
/-- The pieces on the circle of a ring and those off it. -/
theorem isRingPieces_offRing (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s)) (x : Fin (m + 1)) :
    IsRingPieces (Subtype.val : {s // comp s ≠ x} → ι)
      (fun s => if h : comp s ≠ x then some ⟨s, h⟩ else none) (o x) where
  partialInv t s := by
    dsimp only
    split_ifs with hs
    · exact ⟨fun h => (congrArg Subtype.val (Option.some.inj h)).symm,
        fun h => congrArg some (Subtype.ext h.symm)⟩
    · exact ⟨fun h => (nomatch h),
        fun h => absurd (h ▸ t.2 : comp s ≠ x) hs⟩
  nodup := hc.nodup x
  mem_iff s := by
    split_ifs with hs
    · exact iff_of_false (fun h => hs (comp_eq_of_mem hc ho h)) nofun
    · exact iff_of_true ((mem_ring_iff hc ho s).2 (not_not.mp hs)) rfl

omit [Fintype ι] [Fintype T] [DecidableEq T] [DecidableEq ι] in
/-- The pieces of the pieces of a circle are its pieces. -/
theorem flatMap_circlePieces (hc : IsCutting o) (h : IsRingPieces e p (o x))
    (j : Fin (m + 1)) : o j = (circlePieces o p x j).flatMap (ringPieces e (o x)) := by
  unfold circlePieces
  split_ifs with hj
  · rw [hj, List.flatMap_singleton]
    rfl
  · rw [List.flatMap_map]
    refine Eq.trans ?_ (List.flatMap_congr (g := fun s => [s]) fun s hs => ?_).symm
    · exact (List.flatMap_singleton' (o j)).symm
    · rcases hp : p s with _ | t
      · exact absurd ((h.mem_iff s).2 hp) (hc.disjoint j x hj hs)
      · change [e t] = [s]
        rw [(h.partialInv t s).1 hp]

omit [Fintype ι] [Fintype T] [DecidableEq T] [DecidableEq ι] in
/-- The circles over the pieces cut them. -/
theorem isCutting_circlePieces (hc : IsCutting o) (h : IsRingPieces e p (o x)) :
    IsCutting (circlePieces o p x) := by
  have hsome : ∀ j, j ≠ x → ∀ s ∈ o j, p s ≠ none := fun j hj s hs hp =>
    hc.disjoint j x hj hs ((h.mem_iff s).2 hp)
  have hinj : ∀ s s', p s = p s' → p s ≠ none → s = s' := fun s s' he hn => by
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hn
    rw [← (h.partialInv t s).1 ht, ← (h.partialInv t s').1 (he ▸ ht)]
  refine ⟨fun j => ?_, fun j j' hjj' y hx hx' => ?_, fun y => ?_⟩
  · unfold circlePieces
    split_ifs with hj
    · exact List.nodup_singleton _
    · exact (hc.nodup j).map_on fun s hs s' _ he => hinj s s' he (hsome j hj s hs)
  · unfold circlePieces at hx hx'
    split_ifs at hx hx' with hj hj'
    · exact hjj' (hj.trans hj'.symm)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx'
      exact hsome j' hj' s hs (List.mem_singleton.1 hx)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      exact hsome j hj s hs (List.mem_singleton.1 hx')
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨s', hs', he⟩ := List.mem_map.1 hx'
      exact hc.disjoint j j' hjj' hs (hinj s s' he.symm (hsome j hj s hs) ▸ hs')
  · rcases y with _ | t
    · exact ⟨x, by simp [circlePieces]⟩
    · obtain ⟨j, hj⟩ := hc.cover (e t)
      have hpt : p (e t) = some t := (h.partialInv t _).2 rfl
      refine ⟨j, ?_⟩
      unfold circlePieces
      split_ifs with hji
      · rw [hji, h.mem_iff, hpt] at hj
        cases hj
      · exact List.mem_map.2 ⟨e t, hj, hpt⟩

omit [Fintype ι] [Fintype T] [DecidableEq T] [DecidableEq ι] in
/-- Strands join to circles. -/
theorem isJoining_circlePieces (hc : IsCutting o) (h : IsRingPieces e p (o x)) :
    IsJoining (fun _ : Option T => SiteKind.interval) (allCircles (Fin (m + 1)))
      (circlePieces o p x) :=
  ⟨isCutting_circlePieces hc h, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩

omit [Fintype ι] [Fintype T] [DecidableEq T] [DecidableEq ι] in
/-- The colour stays beside circles. -/
theorem isColouredJoining_circlePieces (hc : IsCutting o) (h : IsRingPieces e p (o x)) :
    IsColouredJoining (besideColour T) (plainAt x) (circlePieces o p x) := by
  refine ⟨isCutting_circlePieces hc h, fun j => ?_⟩
  by_cases hj : j = x
  · refine Or.inl ⟨none, if_pos hj, ?_, ?_⟩
    · rw [hj, plainAt_self, besideColour_none]
    · rw [besideColour_none]
      exact fun e => by cases e
  · refine Or.inr ⟨fun t ht => ?_, Or.inr (plainAt_of_ne hj)⟩
    rw [circlePieces, if_neg hj] at ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    rcases hp : p s with _ | t
    · exact absurd ((h.mem_iff s).2 hp) (hc.disjoint j x hj hs)
    · exact besideColour_some t

/-- The reversal of the pieces off the ring, beside the colour. -/
def reverseOffRing (e : T → ι) (up : ι → Bool) :
    TangleSpace k (besideColour T) →ₗ[k] TangleSpace k (besideColour T) :=
  reverseSites k (besideColour T) (reversedOffRing e up)
    (fun s => by cases s <;> simp [besideColour, Beads.withColour])

/-- **A product at a ring.** If the terms on the ring of `y`, turned and joined, are those of `g`
symmetrized up to rotations, then the class on circles of `a * y * b`, for `a` and `b` off the
ring, is that of the product with `g` beside the colour, symmetrized and joined. -/
theorem circleClass_closures_glue_ring (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (h : IsRingPieces e p (o x)) {a b : ChordAlgebra k ι}
    (ha : a ∈ ChordAlgebra.supportedOn k {s | s ∉ o x})
    (hb : b ∈ ChordAlgebra.supportedOn k {s | s ∉ o x}) {y : ChordAlgebra k ι}
    {g : TangleSpace k (besideColour T)}
    (hy : TangleSpace.join k _ _ (ringPieces e (o x)) h.isJoining
        (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
          (fun _ => by decide) (strandClassHom k ι y)) - colourToStrand g ∈
      rotationDefects k (fun _ : Option T => SiteKind.interval) none) :
    circleClass k (m + 1) (ChordAlgebra.closures k comp o
        (ChordAlgebra.glue k (fun a => (a, 0)) u (a * y * b))) =
      joinColours k (IsColouredJoining.of_isJoining (isJoining_circlePieces hc h))
        (colourToStrand (reverseOffRing e u
          (besideColourHom k T (TangleSpace.restrictSites k (fun _ : T => SiteKind.interval) _
              h.partialInv.injective (fun _ => rfl) (strandClassHom k ι a)) * g *
            besideColourHom k T (TangleSpace.restrictSites k (fun _ : T => SiteKind.interval) _
              h.partialInv.injective (fun _ => rfl) (strandClassHom k ι b))))) := by
  have hJo : IsJoining (fun _ : ι => SiteKind.interval) (allCircles (Fin (m + 1))) o :=
    ⟨hc, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  have hrev : ∀ s, reversedInRing p u s = true → s ∉ {s | s ∉ o x} := fun s hs hs' =>
    hs' ((h.mem_iff s).2 (by simpa [reversedInRing] using (Bool.and_eq_true _ _ |>.mp hs).2))
  have hsep : ∀ s, ((ringPieces e (o x)) s).length ≤ 1 ∨
      ∀ t ∈ ringPieces e (o x) s, t ∉ {s | s ∉ o x} := fun s => by
    rcases s with _ | t
    · exact Or.inr fun t ht ht' => ht' ht
    · exact Or.inl le_rfl
  have ha' := strandClassHom_mem_legsOnly ha
  have hb' := strandClassHom_mem_legsOnly hb
  rw [circleClass_closures_glue hc ho hJo, joinColours_eq_join,
    ← join_join (flatMap_circlePieces hc h) h.isJoining (isJoining_circlePieces hc h) hJo,
    join_ringPieces_reverseSites k h u]
  change TangleSpace.join _ _ _ _ (isJoining_circlePieces hc h)
    (reverseSites _ _ _ _ (TangleSpace.join k _ _ _ _
    (reverseSites _ _ _ _ (strandClassHom k ι (a * y * b))))) = _
  rw [map_mul (strandClassHom k ι), map_mul (strandClassHom k ι),
    (reverseSites_mul_of_mem_legsOnly _ hrev hb' _).2,
    (reverseSites_mul_of_mem_legsOnly _ hrev ha' _).1,
    join_mul_of_mem_legsOnly_right h.isJoining hsep _ hb',
    join_mul_of_mem_legsOnly h.isJoining hsep ha', join_ringPieces_of_mem_legsOnly h ha',
    join_ringPieces_of_mem_legsOnly h hb', colourToStrand, reverseOffRing,
    ← reverseSites_symmetrizationAt (a := none) rfl _ (fun _ => by decide)]
  change _ = TangleSpace.join _ _ _ _ (isJoining_circlePieces hc h)
    (reverseSites _ _ _ _ (colourToStrand _))
  rw [colourToStrand_mul_mul, ← sub_eq_zero, ← map_sub, ← map_sub, ← sub_mul, ← mul_sub]
  refine join_eq_zero_of_mem_rotationDefects (isJoining_circlePieces hc h) (u := x) (if_pos rfl)
    rfl (reverseSites_mem_rotationDefects _ rfl ?_)
  have hlegs : ∀ x, embedSites k (fun _ : T => SiteKind.interval)
      (fun _ : Option T => SiteKind.interval) Beads.isPartialInv_some (fun _ => rfl) x ∈
        legsOnly k (fun _ : Option T => SiteKind.interval) {s | s ≠ none} :=
    embedSites_some_mem_legsOnly
  exact mul_mem_rotationDefects_right (A := {s | s ≠ none}) (fun h => h rfl) (hlegs _)
    (mul_mem_rotationDefects (A := {s | s ≠ none}) (fun h => h rfl) (hlegs _) hy)

/-- **The factor of a ring.** Let the terms of `Y`, the pieces of the ring turned and joined, be
the symmetrizations of `K` up to rotations round the ring, and let `K` pair at the colour with `n`
struts to the term of `W n` in degree `2 n` and to zero in every other degree. If `W n` has degree
`n` and no ends at the ring, then `Y` is the factor of the ring with these series. -/
theorem isRingFactor_of_ringPieces {i : Fin m} (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s))
    (h : IsRingPieces e p (o i.succ)) (Y : CompletedChordAlgebra k ι)
    (W : ℕ → CompletedChordAlgebra k ι) (K : ℕ → TangleSpace k (besideColour T))
    (hY : ∀ d, TangleSpace.join k _ _ (ringPieces e (o i.succ)) h.isJoining
        (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
          (fun _ => by decide) (strandClassHom k ι (component (ChordAlgebra.degreePart k ι) d Y))) -
      colourToStrand (K d) ∈ rotationDefects k (fun _ : Option T => SiteKind.interval) none)
    (hW : ∀ n, CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} (W n))
    (hWdeg : ∀ n d, d ≠ n → component (ChordAlgebra.degreePart k ι) d (W n) = 0)
    (hK : ∀ n d, strutPairing (besideColour T) none (Or.inl (besideColour_none T)) n (K d) =
      if d = 2 * n then
        besideColourHom k T (TangleSpace.restrictSites k (fun _ : T => SiteKind.interval) _
          h.partialInv.injective (fun _ => rfl)
          (strandClassHom k ι (component (ChordAlgebra.degreePart k ι) n (W n))))
      else 0) :
    IsRingFactor u comp o i Y W := by
  intro A B hA hB n d
  have hoff : {s | comp s ≠ i.succ} = {s | s ∉ o i.succ} :=
    Set.ext fun s => not_congr (mem_ring_iff hc ho s).symm
  rw [hoff] at hA hB hW
  set res := TangleSpace.restrictSites k (fun _ : T => SiteKind.interval)
    (fun _ : ι => SiteKind.interval) h.partialInv.injective (fun _ => rfl)
  set Ψ : ChordAlgebra k ι →ₗ[k] TangleSpace k (allCircles (Fin (m + 1))) :=
    circleClass k (m + 1) ∘ₗ ChordAlgebra.closures k comp o ∘ₗ
      ChordAlgebra.glue k (fun a => (a, 0)) u
  have hval : ∀ D X, edgesValue u comp o D X =
      Ψ (component (ChordAlgebra.degreePart k ι) D X) := fun D X => by
    simp only [edgesValue, Ψ, LinearMap.comp_apply, CompletedChordAlgebra.component_glue]
  have hrev : ∀ s, reversedInRing p u s = true → s ∉ {s | s ∉ o i.succ} := fun s hs hs' =>
    hs' ((h.mem_iff s).2 (by simpa [reversedInRing] using (Bool.and_eq_true _ _ |>.mp hs).2))
  set F : ℕ → ℕ → TangleSpace k (allCircles (Fin (m + 1))) := fun a b =>
    Ψ (component (ChordAlgebra.degreePart k ι) a A *
      component (ChordAlgebra.degreePart k ι) n (W n) *
      component (ChordAlgebra.degreePart k ι) b B)
  have hFix : ∀ (w : ChordAlgebra k ι), w ∈ ChordAlgebra.supportedOn k {s | s ∉ o i.succ} →
      TangleSpace.join k _ _ (ringPieces e (o i.succ)) h.isJoining
        (reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
          (fun _ => by decide) (strandClassHom k ι w)) =
        colourToStrand (besideColourHom k T (res (strandClassHom k ι w))) := fun w hw => by
    have hw' := strandClassHom_mem_legsOnly hw
    have := (reverseSites_mul_of_mem_legsOnly (k := k)
      (κ := fun _ : ι => SiteKind.interval) (fun _ => by decide) hrev hw' 1).1
    rw [mul_one] at this
    have h1 : reverseSites k (fun _ : ι => SiteKind.interval) (reversedInRing p u)
        (fun _ => by decide) 1 = 1 :=
      (reverseSites_of k _ _).trans (by
        simp [reversedLegs, TangleDiagram.empty, reverseDiagram]
        rfl)
    rw [this, h1, mul_one, join_ringPieces_of_mem_legsOnly h hw', colourToStrand_besideColourHom]
  -- the pairing of one product
  have hstep : ∀ a b c, ringStep k i.succ n (Ψ (component (ChordAlgebra.degreePart k ι) a A *
      component (ChordAlgebra.degreePart k ι) c Y *
      component (ChordAlgebra.degreePart k ι) b B)) = if c = 2 * n then F a b else 0 := by
    intro a b c
    simp only [Ψ, LinearMap.comp_apply]
    rw [circleClass_closures_glue_ring hc ho h (hA a) (hB b) (hY c), colourToStrand,
      ringStep_join k (x := i.succ) (c := circlePieces o p i.succ) (if_pos rfl)
        (isColouredJoining_circlePieces hc h), reverseOffRing,
      ← reverseSites_strutPairing _ rfl (besideColour_none T),
      strutPairing_mul_mul (Or.inl (besideColour_none T)) n (legFree_besideColourHom k T _)
        (legFree_besideColourHom k T _), hK]
    split_ifs with hcn
    · exact (circleClass_closures_glue_ring hc ho h (hA a) (hB b) (by
        rw [hFix _ (hW n n), sub_self]
        exact Submodule.zero_mem _)).symm
    · simp
  rw [hval, hval]
  simp only [component_mul, Finset.sum_mul, map_sum, hstep]
  have hrhs : ∀ a b c, Ψ (component (ChordAlgebra.degreePart k ι) a A *
      component (ChordAlgebra.degreePart k ι) c (W n) *
      component (ChordAlgebra.degreePart k ι) b B) = if c = n then F a b else 0 := by
    intro a b c
    split_ifs with hcn
    · rw [hcn]
    · rw [hWdeg n c hcn, mul_zero, zero_mul, map_zero]
  simp only [hrhs]
  rw [Finset.sum_sigma', Finset.sum_sigma', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => ⟨(q.2.1 + n, q.1.2), (q.2.1, n)⟩)
    (fun q => ⟨(q.2.1 + 2 * n, q.1.2), (q.2.1, 2 * n)⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals
    rintro ⟨⟨q, b⟩, ⟨a, c⟩⟩ hq
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal, Sigma.mk.injEq,
      heq_eq_eq, Prod.mk.injEq, and_true, true_and] at hq ⊢
    omega

end ring

end SkeinStructure.LoopExpansion

end
