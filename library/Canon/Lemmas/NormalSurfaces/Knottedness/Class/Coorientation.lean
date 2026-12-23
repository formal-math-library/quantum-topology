/-
The classes of coorientated patterns.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# The class of a two-sided surface

A coorientation of a surface says at every point whether the dart there crosses the surface
upwards. The signed numbers of points on the darts are then a cocycle, and the class of the
surface is zero exactly when they are the changes of one height at every vertex of the complex:
when the cocycle is null. This does not ask for the cells to be balls and is additive.

## Main definitions

* `PatternedComplex.IsNull`: cocycles of zero class.
* `PatternedComplex.Pattern.IsCoorientation`, `PatternedComplex.Pattern.signedCount`.

## Main results

* `PatternedComplex.hasZeroClass_iff_isNull`: a level has zero class when its changes are null.
* `PatternedComplex.Pattern.IsCoorientation.isCocycle`: signed numbers of points are a cocycle.
* `PatternedComplex.Pattern.IsCoorientation.exists_level`: two-sided surfaces have levels.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex) {A : Type*} [AddCommGroup A]

/-- Values on the darts of zero class: the changes of one height for each vertex. -/
def IsNull (w : Fin C.size → A) : Prop :=
  ∃ g : Fin C.size → A, (∀ d e, C.vertexSetoid d e → g d = g e) ∧ ∀ d, g (C.next d) = g d + w d

variable {C}

/-- A function is one for each vertex when it is unchanged round corners and across glued
regions. -/
theorem eq_of_vertexSetoid {B : Type*} {g : Fin C.size → B} (hrot : ∀ d, g (C.rot d) = g d)
    (hglue : ∀ d, C.kind d = .glued → g (C.next (C.glue d)) = g d) {d e : Fin C.size}
    (h : C.vertexSetoid d e) : g d = g e := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨hx, rfl⟩
    · exact (hrot x).symm
    · exact (hglue x hx).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Null cocycles add. -/
theorem IsNull.add {v w : Fin C.size → A} (hv : C.IsNull v) (hw : C.IsNull w) :
    C.IsNull (v + w) := by
  obtain ⟨f, hf, hfv⟩ := hv
  obtain ⟨g, hg, hgw⟩ := hw
  exact ⟨f + g, fun d e h => by simp [hf d e h, hg d e h], fun d => by
    simp only [Pi.add_apply, hfv, hgw]
    abel⟩

/-- The negative of a null cocycle is null. -/
theorem IsNull.neg {w : Fin C.size → A} (hw : C.IsNull w) : C.IsNull (-w) := by
  obtain ⟨g, hg, hgw⟩ := hw
  exact ⟨-g, fun d e h => by simp [hg d e h], fun d => by
    simp only [Pi.neg_apply, hgw]
    abel⟩

/-- Null cocycles subtract. -/
theorem IsNull.sub {v w : Fin C.size → A} (hv : C.IsNull v) (hw : C.IsNull w) :
    C.IsNull (v - w) :=
  sub_eq_add_neg v w ▸ hv.add hw.neg

/-- No values are null. -/
theorem isNull_zero : C.IsNull (0 : Fin C.size → A) :=
  ⟨0, fun _ _ _ => rfl, fun _ => by simp⟩

/-- **A level has zero class when its changes are null.** -/
theorem hasZeroClass_iff_isNull {h : Fin C.size → A} (hh : C.IsLevel h) :
    C.HasZeroClass h ↔ C.IsNull fun d => h (C.next d) - h d := by
  constructor
  · rintro ⟨φ, hφ, e⟩
    refine ⟨h - φ, fun d e' hde => eq_of_vertexSetoid (fun x => ?_) (fun x hx => ?_) hde,
      fun d => ?_⟩
    · simp only [Pi.sub_apply, hh.apply_rot, (hφ x).1]
    · have := congrFun e x
      rw [levelJump_of_glued hx, levelJump_of_glued hx] at this
      simp only [Pi.sub_apply]
      rw [eq_add_of_sub_eq this]
      abel
    · simp only [Pi.sub_apply, hφ.apply_next]
      abel
  · rintro ⟨g, hg, hgw⟩
    refine ⟨h - g, isCellFunction_of_forall_next (fun d => ?_) fun d => ?_, ?_⟩
    · simp only [Pi.sub_apply, hh.apply_rot,
        hg (C.rot d) d (Setoid.symm' _ (Relation.EqvGen.rel d (C.rot d) (Or.inl rfl)))]
    · simp only [Pi.sub_apply, hgw]
      abel
    · rw [levelJump_sub]
      funext d
      by_cases hd : C.kind d = .glued
      · simp only [Pi.sub_apply, levelJump_of_glued hd,
          ← hg d (C.next (C.glue d)) (Relation.EqvGen.rel _ _ (Or.inr ⟨hd, rfl⟩))]
        abel
      · simp only [Pi.sub_apply, levelJump_of_ne hd, sub_zero]

/-- Reversing along an involution carries the points of a dart onto those of its image. -/
theorem sum_reversePoint {M : Type*} [AddCommMonoid M] (f : Perm (Fin C.size))
    (hf : ∀ d, f (f d) = d) {count : Fin C.size → ℕ} (hc : ∀ d, count (f d) = count d)
    (F : Point count → M) {d : Fin C.size} (hd : f d ≠ d) :
    ∑ i, F ⟨f d, i⟩ = ∑ i, F (reversePoint f hf hc ⟨d, i⟩) := by
  refine Fintype.sum_equiv ((finCongr (hc d)).trans Fin.revPerm) _ _ fun i => congrArg F ?_
  refine (Point.ext_val ?_ ?_).symm
  · exact fst_reversePoint f hf hc _
  · rw [val_reversePoint hf hc (by exact hd)]
    have := i.2
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, finCongr_apply, Fin.val_cast]
    have := hc d
    omega

namespace Pattern

variable (P : C.Pattern)

/-- A side of the surface at every point: whether the dart crosses upwards there. It is opposite on
the two darts of an edge, on glued darts, and at the two ends of an arc. -/
structure IsCoorientation (s : Point P.count → Bool) : Prop where
  /-- The edge is crossed oppositely from its other end. -/
  flip : ∀ p, s (P.flipPoint p) = !s p
  /-- A rim crosses an arc upwards and downwards. -/
  arc : ∀ p, s (P.arc p) = !s p
  /-- The edge is crossed oppositely from the glued region. -/
  glue : ∀ p, C.kind p.1 = .glued → s (P.gluePoint p) = !s p

/-- The sign of crossing upwards or downwards. -/
def sideSign (b : Bool) : ℤ :=
  if b then 1 else -1

/-- The other side has the opposite sign. -/
theorem sideSign_not (b : Bool) : sideSign (!b) = -sideSign b := by
  cases b <;> rfl

/-- The signed number of points on a dart. -/
def signedCount (s : Point P.count → Bool) (d : Fin C.size) : ℤ :=
  ∑ i, sideSign (s ⟨d, i⟩)

variable {P} {s : Point P.count → Bool}

/-- A dart without points has signed number zero. -/
theorem signedCount_eq_zero {d : Fin C.size} (h : P.count d = 0) : P.signedCount s d = 0 := by
  have : IsEmpty (Fin (P.count d)) := by rw [h]; infer_instance
  exact Fintype.sum_empty _

namespace IsCoorientation

/-- The signed numbers on the darts of an edge are opposite. -/
theorem signedCount_flip (hs : P.IsCoorientation s) (d : Fin C.size) :
    P.signedCount s (C.flip d) = -P.signedCount s d := by
  rw [signedCount, sum_reversePoint C.flip C.flip_flip P.count_flip (fun p => sideSign (s p))
    (C.flip_ne d), signedCount, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (congrArg sideSign (hs.flip ⟨d, i⟩)).trans (sideSign_not _)

/-- **The signed numbers of points of a two-sided surface are a cocycle.** -/
theorem isCocycle (hs : P.IsCoorientation s) : C.IsCocycle (P.signedCount s) where
  flip := hs.signedCount_flip
  glue d hd := by
    rw [signedCount, sum_reversePoint C.glue C.glue_glue P.count_glue (fun p => sideSign (s p))
      ((C.glue_ne_iff d).2 hd), signedCount, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (congrArg sideSign (hs.glue ⟨d, i⟩ hd)).trans (sideSign_not _)
  rim d := by
    classical
    unfold signedCount
    rw [← Finset.sum_sigma (C.regionDarts d) (fun e => (Finset.univ : Finset (Fin (P.count e))))
      (fun p => sideSign (s p))]
    refine Finset.sum_involution (fun p _ => P.arc p) (fun p _ => ?_) (fun p _ _ => P.arc_ne p)
      (fun p hp => ?_) fun p _ => P.arc_arc p
    · rw [hs.arc, sideSign_not, add_neg_cancel]
    · simp only [Finset.mem_sigma, mem_regionDarts, Finset.mem_univ, and_true] at hp ⊢
      exact hp.trans (P.sameRegion_arc p)

/-- **A two-sided surface has a level**, changing by the signed numbers of points. -/
theorem exists_level (hs : P.IsCoorientation s) (hC : C.IsSpherical) :
    ∃ h, C.IsLevel h ∧ ∀ d, h (C.next d) = h d + P.signedCount s d :=
  hs.isCocycle.exists_level hC fun d hd => signedCount_eq_zero (P.count_eq_zero_of_cap d hd)

/-- The opposite coorientation. -/
theorem not (hs : P.IsCoorientation s) : P.IsCoorientation fun p => !s p :=
  ⟨fun p => congrArg (!·) (hs.flip p), fun p => congrArg (!·) (hs.arc p),
    fun p hp => congrArg (!·) (hs.glue p hp)⟩

end IsCoorientation

/-- The opposite coorientation has the opposite numbers. -/
theorem signedCount_not (P : C.Pattern) (s : Point P.count → Bool) :
    P.signedCount (fun p => !s p) = -P.signedCount s :=
  funext fun d => by
    show ∑ i, sideSign (!s ⟨d, i⟩) = -∑ i, sideSign (s ⟨d, i⟩)
    simp only [sideSign_not, Finset.sum_neg_distrib]

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
