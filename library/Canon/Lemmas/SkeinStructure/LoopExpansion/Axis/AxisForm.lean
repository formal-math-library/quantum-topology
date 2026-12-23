import Canon.Lemmas.SkeinStructure.LoopExpansion.Axis.JunctionForm
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.PullLift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Turn
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingBand
import Canon.Lemmas.StrandChord.GroupLikeSeries

/-!
# The product about the axis as a marked closure

Diagrams on strands are multiplied about powers of the struts to the new colour, turned at some
strands and joined into components.  The result is the marked closure, with the windings before
the halves as marks, of one series on the halves of the strands, which is grouplike with the two
factors.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.halvesSeries k r A B`: the series on the halves.
* `SkeinStructure.LoopExpansion.Beads.windingBefore r w ho`: the marks of the halves.

## Main results

* `SkeinStructure.LoopExpansion.Beads.joinColours_reverse_exp_winding`: the comparison.
-/

noncomputable section

open Jacobi StrandChord GradedCompletion Finset
open scoped Nat

namespace SkeinStructure.LoopExpansion

section embed

variable {k : Type*} [CommRing k] {S T : Type} [DecidableEq S] [Fintype T] [DecidableEq T]
  {e : S → T} {g : T → Option S} {κ : S → SiteKind} {κ' : T → SiteKind}

/-- Lifting along a partial inverse is embedding. -/
theorem liftSites_eq_embedSites (h : Function.IsPartialInv e g)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (hf : ∀ t s, g t = some s → κ' t = κ s) (he : ∀ s, κ' (e s) = κ s) (f : TangleSpace k κ) :
    liftSites k κ κ' g hκ hf f = TangleSpace.embedSites k κ κ' h he f := by
  classical
  induction f using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    choose σ hσ using D.legs_cover
    have hσ' : ∀ s, ∀ l ∈ D.legs s, σ l = s := fun s l hl =>
      by_contra fun hne => D.legs_disjoint _ _ hne (hσ l) hl
    have hg : IsSiteLift g D (e ∘ σ) := fun s l hl => by
      rw [Function.comp_apply, hσ' s l hl]
      exact (h s _).2 rfl
    rw [liftSites_of, liftSum, Finset.sum_eq_single (e ∘ σ) (fun a _ hne => dif_neg fun ha =>
      hne (funext fun l => ((h (σ l) _).1 (ha (σ l) l (hσ l))).symm))
      fun hn => absurd (Finset.mem_univ _) hn, dif_pos hg, TangleSpace.embedSites_of]
    refine TangleSpace.of_iso (TangleDiagram.Iso.of_same (V := D.V) (L := D.L) rfl (fun t => ?_) ..)
    change ((g t).elim [] D.legs).filter (fun l => decide (e (σ l) = t)) = (g t).elim [] D.legs
    rcases ht : g t with _ | s
    · rfl
    · refine List.filter_eq_self.2 fun l hl => ?_
      simp [hσ' s l hl, (h s t).1 ht]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

end embed

namespace Beads

variable {T : Type}

/-- The strand of a half of one kind. -/
def ofHalf (b : Bool) (z : T × Bool) : Option T :=
  if z.2 = b then some z.1 else none

/-- It inverts the half. -/
theorem isPartialInv_ofHalf (b : Bool) :
    Function.IsPartialInv (fun t : T => (t, b)) (ofHalf b) := by
  rintro t ⟨t', b'⟩
  simp [ofHalf, and_comm, eq_comm]

variable (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] [Fintype T] [DecidableEq T]
  (r : T → Bool)

/-- The upper copy of `A` times the lower copy of `B`, turned. -/
def halvesSeries (A B : CompletedChordAlgebra k T) : CompletedChordAlgebra k (T × Bool) :=
  CompletedChordAlgebra.glue k (fun a => (a, 0)) (turnedHalves r)
    (CompletedChordAlgebra.pull k (ofHalf false) A * CompletedChordAlgebra.pull k (ofHalf true) B)

variable {k r}

omit [CharZero k] [Algebra ℚ k] in
/-- The series on the halves is grouplike with its factors. -/
theorem isComulSquare_halvesSeries {A B : CompletedChordAlgebra k T}
    (hA : CompletedChordAlgebra.IsComulSquare k A) (hB : CompletedChordAlgebra.IsComulSquare k B) :
    CompletedChordAlgebra.IsComulSquare k (halvesSeries k r A B) :=
  ((hA.pull _).mul (hB.pull _)).glue _ _

omit [CharZero k] [Algebra ℚ k] [Fintype T] [DecidableEq T] in
/-- A diagram beside the colour, turned, is the turned diagram beside the colour. -/
theorem reverseColour_besideColour {S : Type} [Fintype S] (r : S → Bool)
    (f : TangleSpace k fun _ : S => SiteKind.interval) :
    reverseColour k r (besideColour k _ f) =
      besideColour k _ (reverseSites k (fun _ : S => SiteKind.interval) r
        (fun _ => nofun) f) := by
  induction f using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [reverseSites_of, map_smul]
    refine (congrArg (reverseColour k r) (TangleSpace.embedSites_of ..)).trans ?_
    refine (reverseSites_of ..).trans ?_
    refine congrArg₂ (fun n x => (-1 : k) ^ n • x) ?_ (Eq.trans ?_
      (TangleSpace.embedSites_of _ _ _ _ _ (reverseDiagram r D)).symm)
    · rw [reversedLegs, reversedLegs, Fintype.sum_option]
      exact Nat.zero_add _
    · refine congrArg (TangleSpace.of k _) (TangleDiagram.mk_legs_congr _ (funext fun s => ?_) ..)
      rcases s with _ | t
      · simp [TangleDiagram.embedSites, reverseDiagram]
      · simp [TangleDiagram.embedSites, reverseDiagram]
        rfl

omit [CharZero k] [Algebra ℚ k] [Fintype T] [DecidableEq T] in
/-- Diagrams beside the colour multiply as they do alone. -/
theorem besideColour_mul {S : Type} (x y : TangleSpace k fun _ : S => SiteKind.interval) :
    besideColour k _ (x * y) = besideColour k _ x * besideColour k _ y :=
  TangleSpace.embedSites_mul k _ _ _ _ x y

omit [CharZero k] [Algebra ℚ k] in
/-- A copy on the halves of a chord diagram beside the colour is the pulled diagram. -/
theorem halfColour_besideColour (b : Bool) (x : ChordAlgebra k T) :
    halfColour k b (besideColour k _ (strandClassHom k T x)) =
      besideColour k _ (strandClassHom k (T × Bool) (ChordAlgebra.pull k (ofHalf b) x)) := by
  rw [strandClassHom_pull, liftSites_eq_embedSites (κ := fun _ : T => SiteKind.interval)
    (κ' := fun _ : T × Bool => SiteKind.interval) (isPartialInv_ofHalf b) _ _ fun _ => rfl]
  induction strandClassHom k T x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a c ha hc => simp only [map_add, ha, hc]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    refine ((congrArg (halfColour k b) (TangleSpace.embedSites_of ..)).trans
      (TangleSpace.embedSites_of ..)).trans (Eq.trans ?_ ((congrArg (besideColour k _)
        (TangleSpace.embedSites_of ..)).trans (TangleSpace.embedSites_of ..)).symm)
    refine congrArg (TangleSpace.of k _) (TangleDiagram.mk_legs_congr _ (funext fun s => ?_) ..)
    rcases s with _ | ⟨t, b'⟩
    · rfl
    · change (ofHalfSite b (some (t, b'))).elim [] (fun p => (id p).elim [] D.legs) =
        (ofHalf b (t, b')).elim [] D.legs
      by_cases hb : b' = b <;> simp [ofHalfSite, ofHalf, hb]

variable {R : Type} [Fintype R] {o : R → List T} {w : T → k}

omit [Algebra ℚ k] in
/-- **The product about the axis.** With windings that sum to zero on every component and `P`
minus the windings before a half, the turned and joined product of two series about the
exponential of the weighted struts is the marked closure of their series on the halves. -/
theorem joinColours_reverse_exp_winding (ho : IsCutting o) {P : T × Bool → k}
    (hP : ∀ i u z v, componentHalves r o i = u ++ z :: v →
      P z = -(u.map (halfWinding r w)).sum)
    (hw : ∀ i, ((componentHalves r o i).map (halfWinding r w)).sum = 0)
    (A B : CompletedChordAlgebra k T) (d : ℕ) :
    joinColours k (isColouredJoining_cutColour ho) (reverseColour k r
        (∑ p ∈ antidiagonal d, ∑ q ∈ antidiagonal p.1, (p.2 ! : k)⁻¹ •
          (besideColour k _ (strandClassHom k T (component (ChordAlgebra.degreePart k T) q.1 A)) *
            colourWinding k (fun _ : T => SiteKind.interval) w ^ p.2 *
            besideColour k _
              (strandClassHom k T (component (ChordAlgebra.degreePart k T) q.2 B))))) =
      ∑ p ∈ antidiagonal d, markedClosure k (isCutting_componentHalves r ho) P p.2
        (strandClassHom k (T × Bool)
          (component (ChordAlgebra.degreePart k (T × Bool)) p.1 (halvesSeries k r A B))) := by
  have hglue : ∀ x : ChordAlgebra k (T × Bool),
      strandClassHom k (T × Bool) (ChordAlgebra.glue k (fun a => (a, 0)) (turnedHalves r) x) =
        reverseSites k (fun _ : T × Bool => SiteKind.interval) (turnedHalves r)
          (fun _ => nofun) (strandClassHom k (T × Bool) x) := strandClass_glue _
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [halvesSeries, CompletedChordAlgebra.component_glue, component_mul, map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [joinColours_reverse_mul_winding_pow_mul r w ho hP hw, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 p.2.factorial_ne_zero), one_smul,
    halfColour_besideColour, halfColour_besideColour, markedClosure, LinearMap.comp_apply,
    LinearMap.comp_apply, hglue, ← reverseColour_besideColour,
        map_mul (strandClassHom k (T × Bool)),
    besideColour_mul, CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull]

section before

variable (r w) (ho : IsCutting o)

/-- Minus the windings before a half on its component. -/
def windingBefore (z : T × Bool) : k :=
  -(((componentHalves r o ((isCutting_componentHalves r ho).cover z).choose).takeWhile
    (· ≠ z)).map (halfWinding r w)).sum

omit [CharZero k] [Algebra ℚ k] [Fintype T] [Fintype R] in
/-- Its value at a place of a component. -/
theorem windingBefore_eq {i : R} {u v : List (T × Bool)} {z : T × Bool}
    (h : componentHalves r o i = u ++ z :: v) :
    windingBefore r w ho z = -(u.map (halfWinding r w)).sum := by
  have hc := isCutting_componentHalves r ho
  have hi : (hc.cover z).choose = i := by
    by_contra hne
    exact hc.disjoint _ i hne (hc.cover z).choose_spec (by rw [h]; simp)
  have hu : ∀ a ∈ u, a ≠ z := fun a ha hz => by
    have hn := hc.nodup i
    rw [h] at hn
    exact (List.nodup_append.1 hn).2.2 a ha _ List.mem_cons_self hz
  rw [windingBefore, hi, h, List.takeWhile_append_of_pos fun a ha => by simpa using hu a ha]
  simp

omit [CharZero k] [Algebra ℚ k] [Fintype T] [Fintype R] in
/-- With integral windings it is integral. -/
theorem windingBefore_mem (hw : ∀ t, w t ∈ (Int.castRingHom k).range) (z : T × Bool) :
    windingBefore r w ho z ∈ (Int.castRingHom k).range := by
  refine neg_mem (list_sum_mem fun x hx => ?_)
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  rw [halfWinding]
  split_ifs
  exacts [neg_mem (hw _), zero_mem _, zero_mem _, hw _]

end before

end Beads

end SkeinStructure.LoopExpansion

end
