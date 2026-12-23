import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.DividedPower.Idempotent
import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Rotation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Homogeneity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# The idempotents of the divided powers

Dots and crossings on parallel strands of one label satisfy the nilHecke relations; for downward
strands this follows by rotation, with the sign of the crossings changed. So the representative of
the idempotent of a divided power is idempotent modulo the relations, and homogeneous of degree
zero.

## Main statements

* `Canon.CategorifiedQuantumGroup.isIdempotent_dividedIdempotentDiagram`
* `Canon.CategorifiedQuantumGroup.dividedIdempotentDiagram_mem`
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open Generator SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {lam : X}

lemma replicate_split (s : SignedIndex I) (a b : ℕ) (l : SignedSequence I) :
    List.replicate a s ++ (List.replicate b s ++ l) = List.replicate (a + b) s ++ l := by
  rw [← List.append_assoc, List.replicate_add]

lemma replicate_append_singleton (s : SignedIndex I) (a : ℕ) :
    List.replicate a s ++ [s] = s :: List.replicate a s := by
  rw [← List.replicate_succ', List.replicate_succ]

lemma slice_mem_diagrams_replicate (s : SignedIndex I) {m a b c : ℕ} (h : a + b + c = m)
    (g : Generator I) (hs : g.source = List.replicate b s) (ht : g.target = List.replicate b s) :
    (quiver R).slice k (List.replicate a s) g (List.replicate c s) ∈
      (quiver R).diagrams k (List.replicate m s) (List.replicate m s) := by
  have := generator_mem_diagrams (R := R) (k := k) (List.replicate a s) g (List.replicate c s)
  rwa [hs, ht, ← List.replicate_add, ← List.replicate_add, h] at this

lemma strandCrossing_mem (s : SignedIndex I) (m a : ℕ) :
    strandCrossing k R s m a ∈ (presentation R P).endDiagrams (List.replicate m s) := by
  unfold strandCrossing
  split
  · cases s with
    | pos i => exact slice_mem_diagrams_replicate (.pos i) (b := 2) (by omega) _ rfl rfl
    | neg i => exact neg_mem (slice_mem_diagrams_replicate (.neg i) (b := 2) (by omega) _ rfl rfl)
  · exact zero_mem _

lemma strandDot_mem (s : SignedIndex I) (m a : ℕ) :
    strandDot k R s m a ∈ (presentation R P).endDiagrams (List.replicate m s) := by
  rw [strandDot]
  split
  · exact slice_mem_diagrams_replicate s (b := 1) (by omega) _ rfl rfl
  · exact zero_mem _

/-- A local relation between endomorphisms of `b` parallel strands, placed among `m` strands. -/
lemma congr_among_replicate {s : SignedIndex I} {m a b c : ℕ} (h : a + b + c = m)
    {p q : (quiver R).DiagramAlgebra k}
    (hpq : ∀ x, (presentation R P).Congr x (List.replicate b s) (List.replicate b s) p q) :
    (presentation R P).Congr lam (List.replicate m s) (List.replicate m s)
      ((quiver R).whisker k (List.replicate a s) (List.replicate c s) p)
      ((quiver R).whisker k (List.replicate a s) (List.replicate c s) q) := by
  have := (hpq (lam + R.seqWeight (List.replicate c s))).whisker
    (List.replicate a s) (List.replicate c s)
  rwa [← List.replicate_add, ← List.replicate_add, h] at this

/-- Two distant generators on parallel strands commute. -/
lemma commute_among_replicate {s : SignedIndex I} {m a b c d e : ℕ} {g h : Generator I}
    (hm : a + b + c + d + e = m) (hgs : g.source = List.replicate b s)
    (hgt : g.target = List.replicate b s) (hhs : h.source = List.replicate d s)
    (hht : h.target = List.replicate d s) :
    (presentation R P).Congr lam (List.replicate m s) (List.replicate m s)
      ((quiver R).slice k (List.replicate a s) g (List.replicate (c + d + e) s) *
        (quiver R).slice k (List.replicate (a + b + c) s) h (List.replicate e s))
      ((quiver R).slice k (List.replicate (a + b + c) s) h (List.replicate e s) *
        (quiver R).slice k (List.replicate a s) g (List.replicate (c + d + e) s)) := by
  have h' := slide_strands (R := R) (P := P) (lam := lam) (u := List.replicate a s)
      (m := List.replicate c s)
    (v := List.replicate e s) (generator_mem_diagrams (k := k) [] g [])
    (generator_mem_diagrams (k := k) [] h [])
  simpa [whisker_slice, hgs, hgt, hhs, hht, ← List.replicate_add, replicate_split, hm,
    ← add_assoc] using h'

variable (R P) in
lemma nilHeckeRelations_pos (lam : X) (i : I) (m : ℕ) :
    NilHeckeRelations (A := (presentation R P).EndRing lam (List.replicate m (pos i))) m
      (fun a => (presentation R P).toEndRing lam _ ⟨_, strandCrossing_mem (pos i) m a⟩)
      (fun a => (presentation R P).toEndRing lam _ ⟨_, strandDot_mem (pos i) m a⟩) where
  sq a ha := by
    have hq : ∀ x, (presentation R P).Congr x [pos i, pos i] [pos i, pos i]
        ((quiver R).slice k [] (crossUp i i) [] * (quiver R).slice k [] (crossUp i i) []) 0 := fun x
            => by
      simpa [P.Q_self] using congr_of_localRelation (LocalRelation.crossSquare (R := R) (P := P) x
          i i)
    have h := congr_among_replicate (R := R) (P := P) (lam := lam) (a := a) (b := 2)
        (c := m - 2 - a)
      (m := m) (by omega) hq
    refine (map_mul _ _ _).symm.trans (((toEndRing_eq_iff _).2 ?_).trans (map_zero _))
    simpa [strandCrossing, ha, whisker_slice] using h
  braid a ha := by
    have hq : ∀ x, (presentation R P).Congr x [pos i, pos i, pos i] [pos i, pos i, pos i]
        ((quiver R).slice k [] (crossUp i i) [pos i] * (quiver R).slice k [pos i] (crossUp i i) [] *
          (quiver R).slice k [] (crossUp i i) [pos i])
        ((quiver R).slice k [pos i] (crossUp i i) [] * (quiver R).slice k [] (crossUp i i) [pos i] *
          (quiver R).slice k [pos i] (crossUp i i) []) := fun x =>
      congr_of_localRelation (LocalRelation.braid (R := R) (P := P) x i i i fun _ => rfl)
    have h := congr_among_replicate (R := R) (P := P) (lam := lam) (a := a) (b := 3)
        (c := m - 3 - a)
      (m := m) (by omega) hq
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    have e₁ : m - 2 - a = m - 3 - a + 1 := by omega
    have e₂ : m - 2 - (a + 1) = m - 3 - a := by omega
    simpa [strandCrossing, show a + 1 < m by omega, show a + 1 + 1 < m by omega, whisker_slice,
      e₁, e₂, List.replicate_succ, replicate_append_singleton] using h
  far a b hab hb := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    have h := commute_among_replicate (R := R) (P := P) (lam := lam) (k := k) (s := pos i) (m := m)
      (a := a) (b := 2) (c := b - a - 2) (d := 2) (e := m - 2 - b) (g := crossUp i i)
      (h := crossUp i i) (by omega) rfl rfl rfl rfl
    simpa [strandCrossing, show a + 1 < m by omega, hb, show b - a - 2 + 2 + (m - 2 - b) =
      m - 2 - a by omega, show a + 2 + (b - a - 2) = b by omega] using h
  dots a b ha hb := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · have h := commute_among_replicate (R := R) (P := P) (lam := lam) (k := k) (s := pos i)
        (m := m)
        (a := a) (b := 1) (c := b - a - 1) (d := 1) (e := m - 1 - b) (g := dot (pos i))
        (h := dot (pos i)) (by omega) rfl rfl rfl rfl
      simpa [strandDot, ha, hb, show b - a - 1 + 1 + (m - 1 - b) = m - 1 - a by omega,
        show a + 1 + (b - a - 1) = b by omega] using h
    · exact Congr.refl _
    · have h := commute_among_replicate (R := R) (P := P) (lam := lam) (k := k) (s := pos i)
        (m := m)
        (a := b) (b := 1) (c := a - b - 1) (d := 1) (e := m - 1 - a) (g := dot (pos i))
        (h := dot (pos i)) (by omega) rfl rfl rfl rfl
      simpa [strandDot, ha, hb, show a - b - 1 + 1 + (m - 1 - a) = m - 1 - b by omega,
        show b + 1 + (a - b - 1) = a by omega] using h.symm
  dot_far a b ha hb hne hne' := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    rcases lt_or_ge b a with hlt | hge
    · have h := commute_among_replicate (R := R) (P := P) (lam := lam) (k := k) (s := pos i)
        (m := m)
        (a := b) (b := 1) (c := a - b - 1) (d := 2) (e := m - 2 - a) (g := dot (pos i))
        (h := crossUp i i) (by omega) rfl rfl rfl rfl
      simpa [strandDot, strandCrossing, ha, hb,
        show a - b - 1 + 2 + (m - 2 - a) = m - 1 - b by omega,
        show b + 1 + (a - b - 1) = a by omega] using h.symm
    · have h := commute_among_replicate (R := R) (P := P) (lam := lam) (k := k) (s := pos i)
        (m := m)
        (a := a) (b := 2) (c := b - a - 2) (d := 1) (e := m - 1 - b) (g := crossUp i i)
        (h := dot (pos i)) (by omega) rfl rfl rfl rfl
      simpa [strandDot, strandCrossing, ha, hb,
        show b - a - 2 + 1 + (m - 1 - b) = m - 2 - a by omega,
        show a + 2 + (b - a - 2) = b by omega] using h
  dot_cross a ha := by
    have h := congr_among_replicate (R := R) (P := P) (lam := lam) (a := a) (b := 2)
        (c := m - 2 - a)
      (m := m) (by omega) fun x => congr_of_localRelation (LocalRelation.nilHeckeLeft (R := R)
          (P := P) x i)
    rw [← map_mul, ← map_mul, ← map_sub]
    refine ((toEndRing_eq_iff _).2 ?_).trans (map_one _)
    simpa [strandCrossing, strandDot, dotAt, ha, show a < m by omega, whisker_slice,
      show m - 1 - a = m - 2 - a + 1 by omega, show m - 1 - (a + 1) = m - 2 - a by omega,
      List.replicate_succ, replicate_append_singleton] using h
  cross_dot a ha := by
    have h := congr_among_replicate (R := R) (P := P) (lam := lam) (a := a) (b := 2)
        (c := m - 2 - a)
      (m := m) (by omega) fun x => congr_of_localRelation (LocalRelation.nilHeckeRight (R := R)
          (P := P) x i)
    rw [← map_mul, ← map_mul, ← map_sub]
    refine ((toEndRing_eq_iff _).2 ?_).trans (map_one _)
    simpa [strandCrossing, strandDot, dotAt, ha, show a < m by omega, whisker_slice,
      show m - 1 - a = m - 2 - a + 1 by omega, show m - 1 - (a + 1) = m - 2 - a by omega,
      List.replicate_succ, replicate_append_singleton] using h

lemma swapReverse_replicate (s : SignedIndex I) (m : ℕ) :
    swapReverse (List.replicate m s) = List.replicate m s.swap := by
  simp [swapReverse, List.map_replicate, List.reverse_replicate]

/-- Rotation, as a map between combinations of diagrams on parallel strands. -/
def rotateEnd (i : I) (m : ℕ) :
    (presentation R P).endDiagrams (List.replicate m (pos i)) →+ (presentation R P).endDiagrams
        (List.replicate m (neg i)) where
  toFun a := ⟨rotate k R (List.replicate m (pos i)) (List.replicate m (pos i)) a, by
    have h := rotate_mem (k := k) (show (a : (quiver R).DiagramAlgebra k) ∈ (quiver R).diagrams k _
        _ from a.2)
    rwa [swapReverse_replicate] at h⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma rotateEnd_congr {i : I} {m : ℕ} {a b : (presentation R P).endDiagrams
    (List.replicate m (pos i))}
    (h : (presentation R P).Congr (lam + R.seqWeight (List.replicate m (neg i)))
        (List.replicate m (pos i))
      (List.replicate m (pos i)) (a : (quiver R).DiagramAlgebra k) b) :
    (presentation R P).Congr lam (List.replicate m (neg i)) (List.replicate m (neg i))
      (rotateEnd i m a : (quiver R).DiagramAlgebra k) (rotateEnd i m b) := by
  have h' : (presentation R P).Congr (lam + R.seqWeight (swapReverse (List.replicate m (pos i))))
      (List.replicate m (pos i)) (List.replicate m (pos i)) (a : (quiver R).DiagramAlgebra k) b :=
          by
    rw [swapReverse_replicate]; exact h
  have h'' := congr_rotate h'
  rw [swapReverse_replicate] at h''
  exact h''

variable (R P) in
/-- Rotation, as a map between endomorphism rings of parallel strands. -/
def rotateReplicate (lam : X) (i : I) (m : ℕ) :
    (presentation R P).EndRing (lam + R.seqWeight (List.replicate m (neg i)))
        (List.replicate m (pos i)) →+
      (presentation R P).EndRing lam (List.replicate m (neg i)) :=
  ((presentation R P).toEndRing _ _).toAddMonoidHom.liftOfSurjective
    (toEndRing_surjective _ _ _)
    ⟨((presentation R P).toEndRing lam _).toAddMonoidHom.comp (rotateEnd i m), fun a ha =>
      (((toEndRing_eq_iff _).2 (rotateEnd_congr (b := 0) ((toEndRing_eq_iff _).1
        ((show (presentation R P).toEndRing _ _ a = 0 from ha).trans (map_zero _).symm)))).trans
          (by rw [map_zero, map_zero]))⟩

lemma rotateReplicate_mk (i : I) (m : ℕ) (a : (presentation R P).endDiagrams
    (List.replicate m (pos i))) :
    rotateReplicate R P lam i m ((presentation R P).toEndRing _ _ a) = (presentation R P).toEndRing
        lam _
        (rotateEnd i m a) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a

lemma rotate_strandCrossing (i : I) {m a : ℕ} (ha : a + 1 < m) :
    (presentation R P).Congr lam (List.replicate m (neg i)) (List.replicate m (neg i))
      (rotate k R (List.replicate m (pos i)) (List.replicate m (pos i))
        (strandCrossing k R (pos i) m a))
      ((quiver R).slice k (List.replicate (m - 2 - a) (neg i)) (crossDown i i)
        (List.replicate a (neg i))) := by
  set u := List.replicate a (pos i) with hu
  set v := List.replicate (m - 2 - a) (pos i) with hv
  have hm : u ++ ([pos i, pos i] ++ v) = List.replicate m (pos i) := by
    show _ ++ (List.replicate 2 _ ++ _) = _
    rw [hu, hv, replicate_split, ← List.replicate_add]
    congr 1
    omega
  have hg : (quiver R).slice k [] (crossUp i i) [] ∈ (quiver R).diagrams k [pos i, pos i]
      [pos i, pos i] :=
    generator_mem_diagrams [] (crossUp i i) []
  have hgv : (quiver R).whisker k [] v ((quiver R).slice k [] (crossUp i i) []) ∈
      (quiver R).diagrams k ([pos i, pos i] ++ v) ([pos i, pos i] ++ v) := by
    simpa using whisker_mem_diagrams [] v hg
  have h₁ := rotate_whisker_left (R := R) (P := P) (lam := lam) u hgv
  have h₂ := (rotate_whisker_right (R := R) (P := P) (lam := lam + R.seqWeight (swapReverse u)) v
      hg).whisker
    [] (swapReverse u)
  have h₃ := (congr_of_localRelation (LocalRelation.crossCyclicRight (R := R) (P := P)
    (lam + R.seqWeight (swapReverse u)) i i)).whisker (swapReverse v) (swapReverse u)
  have e : rotate k R [pos i, pos i] [pos i, pos i] ((quiver R).slice k [] (crossUp i i) []) =
      (quiver R).slice k [neg i, neg i] (cup (pos i)) [] * (quiver R).slice k [neg i, neg i, pos i]
          (cup (pos i))
          [neg i] * (quiver R).slice k [neg i, neg i] (crossUp i i) [neg i, neg i] *
        (quiver R).slice k [neg i] (cap (neg i)) [pos i, neg i, neg i] *
        (quiver R).slice k [] (cap (neg i)) [neg i, neg i] := by
    simp [rotate_apply, nestedCup, nestedCap, whisker_slice, mul_assoc]
  have hx : strandCrossing k R (pos i) m a =
      (quiver R).whisker k u [] ((quiver R).whisker k [] v ((quiver R).slice k [] (crossUp i i) []))
          := by
    simp [strandCrossing, ha, whisker_slice, hu, hv]
  rw [hx]
  rw [hm] at h₁
  refine Congr.trans (b := (quiver R).whisker k [] (swapReverse u)
    (rotate k R ([pos i, pos i] ++ v) ([pos i, pos i] ++ v)
      ((quiver R).whisker k [] v ((quiver R).slice k [] (crossUp i i) [])))) ?_ ?_
  · simpa [swapReverse_replicate] using h₁
  · have h₂₃ := h₂.trans (by simpa [whisker_whisker, e] using h₃)
    have hl : swapReverse ([pos i, pos i] ++ v) ++ swapReverse u = List.replicate m (neg i) := by
      rw [← swapReverse_append, hm, swapReverse_replicate, swap_pos]
    simpa [whisker_slice, ← hl, hu, hv, swapReverse_replicate, KLRParameters.t_self] using h₂₃

lemma rotate_strandDot (i : I) {m a : ℕ} (ha : a < m) :
    (presentation R P).Congr lam (List.replicate m (neg i)) (List.replicate m (neg i))
      (rotate k R (List.replicate m (pos i)) (List.replicate m (pos i)) (strandDot k R (pos i) m a))
      ((quiver R).slice k (List.replicate (m - 1 - a) (neg i)) (dot (neg i))
        (List.replicate a (neg i))) := by
  set u := List.replicate a (pos i) with hu
  set v := List.replicate (m - 1 - a) (pos i) with hv
  have hm : u ++ ([pos i] ++ v) = List.replicate m (pos i) := by
    show _ ++ (List.replicate 1 _ ++ _) = _
    rw [hu, hv, replicate_split, ← List.replicate_add]
    congr 1
    omega
  have hg : (quiver R).slice k [] (dot (pos i)) [] ∈ (quiver R).diagrams k [pos i] [pos i] :=
    generator_mem_diagrams [] (dot (pos i)) []
  have hgv : (quiver R).whisker k [] v ((quiver R).slice k [] (dot (pos i)) []) ∈
      (quiver R).diagrams k ([pos i] ++ v) ([pos i] ++ v) := by
    simpa using whisker_mem_diagrams [] v hg
  have h₁ := rotate_whisker_left (R := R) (P := P) (lam := lam) u hgv
  have h₂ := (rotate_whisker_right (R := R) (P := P) (lam := lam + R.seqWeight (swapReverse u)) v
      hg).whisker
    [] (swapReverse u)
  have h₃ := (congr_of_localRelation (LocalRelation.dotCyclicRight (R := R) (P := P)
    (lam + R.seqWeight (swapReverse u)) i)).whisker (swapReverse v) (swapReverse u)
  have e : rotate k R [pos i] [pos i] ((quiver R).slice k [] (dot (pos i)) []) =
      (quiver R).slice k [neg i] (cup (pos i)) [] * dotAt k R [neg i] (pos i) [neg i] *
          (quiver R).slice k [] (cap (neg i)) [neg i] := by
    simp [rotate_apply, nestedCup, nestedCap, whisker_slice, dotAt, mul_assoc]
  have hx : strandDot k R (pos i) m a =
      (quiver R).whisker k u [] ((quiver R).whisker k [] v ((quiver R).slice k [] (dot (pos i)) []))
          := by
    simp [strandDot, ha, whisker_slice, hu, hv]
  rw [hx]
  rw [hm] at h₁
  refine Congr.trans (b := (quiver R).whisker k [] (swapReverse u)
    (rotate k R ([pos i] ++ v) ([pos i] ++ v)
      ((quiver R).whisker k [] v ((quiver R).slice k [] (dot (pos i)) [])))) ?_ ?_
  · simpa [swapReverse_replicate] using h₁
  · have h₂₃ := h₂.trans (by simpa [whisker_whisker, e] using h₃)
    have hl : swapReverse ([pos i] ++ v) ++ swapReverse u = List.replicate m (neg i) := by
      rw [← swapReverse_append, hm, swapReverse_replicate, swap_pos]
    simpa [whisker_slice, dotAt, ← hl, hu, hv, swapReverse_replicate] using h₂₃

variable (R P) in
lemma nilHeckeRelations_neg (lam : X) (i : I) (m : ℕ) :
    NilHeckeRelations (A := (presentation R P).EndRing lam (List.replicate m (neg i))) m
      (fun a => (presentation R P).toEndRing lam _ ⟨_, strandCrossing_mem (neg i) m a⟩)
      (fun a => (presentation R P).toEndRing lam _ ⟨_, strandDot_mem (neg i) m a⟩) := by
  have h := (nilHeckeRelations_pos R P (lam + R.seqWeight (List.replicate m (neg i))) i m).reflect
    (rotateReplicate R P lam i m)
    (by
      rw [← map_one ((presentation R P).toEndRing _ _), rotateReplicate_mk, ← map_one
          ((presentation R P).toEndRing lam _)]
      refine (toEndRing_eq_iff _).2 ?_
      have h := rotate_one (R := R) (P := P) (k := k) lam (List.replicate m (pos i))
      rw [swapReverse_replicate] at h
      exact h)
    fun a b => by
      obtain ⟨a, rfl⟩ := toEndRing_surjective _ _ _ a
      obtain ⟨b, rfl⟩ := toEndRing_surjective _ _ _ b
      rw [← map_mul, rotateReplicate_mk, rotateReplicate_mk, rotateReplicate_mk, ← map_mul]
      refine (toEndRing_eq_iff _).2 ?_
      have h := (rotate_mul (R := R) (P := P) (lam := lam) a.2 b.2).symm
      rw [swapReverse_replicate] at h
      exact h
  have hc : ∀ a, a + 1 < m → -rotateReplicate R P lam i m ((presentation R P).toEndRing _ _
      ⟨_, strandCrossing_mem (pos i) m (m - 2 - a)⟩) =
        (presentation R P).toEndRing lam _ ⟨_, strandCrossing_mem (neg i) m a⟩ := fun a ha => by
    rw [rotateReplicate_mk, ← map_neg]
    refine (toEndRing_eq_iff _).2 ?_
    show (presentation R P).Congr lam _ _ (-rotate k R _ _ (strandCrossing k R (pos i) m
        (m - 2 - a)))
        _
    have h' := rotate_strandCrossing (R := R) (P := P) (lam := lam) (k := k) i
      (show m - 2 - a + 1 < m by omega)
    rw [show m - 2 - (m - 2 - a) = a by omega] at h'
    simpa [strandCrossing, ha, Congr, neg_add_eq_sub] using h'.symm
  have hd : ∀ a, a < m → rotateReplicate R P lam i m ((presentation R P).toEndRing _ _
      ⟨_, strandDot_mem (pos i) m (m - 1 - a)⟩) =
        (presentation R P).toEndRing lam _ ⟨_, strandDot_mem (neg i) m a⟩ := fun a ha => by
    rw [rotateReplicate_mk]
    refine (toEndRing_eq_iff _).2 ?_
    show (presentation R P).Congr lam _ _ (rotate k R _ _ (strandDot k R (pos i) m (m - 1 - a))) _
    have h' := rotate_strandDot (R := R) (P := P) (lam := lam) (k := k) i
      (show m - 1 - a < m by omega)
    rw [show m - 1 - (m - 1 - a) = a by omega] at h'
    simpa [strandDot, ha] using h'
  constructor
  · intro a ha; simpa only [hc a ha] using h.sq a ha
  · intro a ha
    simpa only [hc a (by omega), hc (a + 1) (by omega)] using h.braid a ha
  · intro a b hab hb; simpa only [hc a (by omega), hc b hb] using h.far a b hab hb
  · intro a b ha hb; simpa only [hd a ha, hd b hb] using h.dots a b ha hb
  · intro a b ha hb hne hne'
    simpa only [hc a ha, hd b hb] using h.dot_far a b ha hb hne hne'
  · intro a ha
    simpa only [hc a ha, hd a (by omega), hd (a + 1) ha] using h.dot_cross a ha
  · intro a ha
    simpa only [hc a ha, hd a (by omega), hd (a + 1) ha] using h.cross_dot a ha

variable (R P) in
lemma isIdempotent_dividedIdempotentDiagram (lam : X) (s : SignedIndex I)
    (m : ℕ) :
    (presentation R P).Congr lam (List.replicate m s) (List.replicate m s)
      (dividedIdempotentDiagram k R s m * dividedIdempotentDiagram k R s m)
      (dividedIdempotentDiagram k R s m) := by
  have h : NilHeckeRelations (A := (presentation R P).EndRing lam (List.replicate m s)) m
      (fun a => (presentation R P).toEndRing lam _ ⟨_, strandCrossing_mem s m a⟩)
      (fun a => (presentation R P).toEndRing lam _ ⟨_, strandDot_mem s m a⟩) := by
    cases s with
    | pos i => exact nilHeckeRelations_pos R P lam i m
    | neg i => exact nilHeckeRelations_neg R P lam i m
  let e : (presentation R P).endDiagrams (List.replicate m s) :=
    longestWord (fun a => ⟨_, strandCrossing_mem s m a⟩) m *
      staircase (fun a => ⟨_, strandDot_mem s m a⟩) m
  have he : (e : (quiver R).DiagramAlgebra k) = dividedIdempotentDiagram k R s m := by
    show (((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom) e = _
    simp only [e, map_mul, map_longestWord, map_staircase]
    rfl
  have := (toEndRing_eq_iff (S := presentation R P) (lam := lam) (a := e * e) (b := e)).1 (by
    simp only [e, map_mul, map_longestWord, map_staircase]
    exact h.isIdempotentElem.eq)
  simpa [he] using this

lemma strandCrossing_mem_homogeneousDiagrams (lam : X) (s : SignedIndex I) (m a : ℕ) :
    strandCrossing k R s m a ∈ (quiver R).homogeneousDiagrams k lam (List.replicate m s)
      (List.replicate m s) (-D.dot s.index s.index) := by
  set w := List.replicate m s with hw
  unfold strandCrossing
  split
  · cases s with
    | pos i =>
      refine slice_mem_homogeneous _ _ _ ?_ ?_ rfl <;>
      · show _ ++ List.replicate 2 _ ++ _ = _
        rw [hw, ← List.replicate_add, ← List.replicate_add]
        congr 1; omega
    | neg i =>
      refine neg_mem (slice_mem_homogeneous _ _ _ ?_ ?_ rfl) <;>
      · show _ ++ List.replicate 2 _ ++ _ = _
        rw [hw, ← List.replicate_add, ← List.replicate_add]
        congr 1; omega
  · exact zero_mem _

lemma strandDot_mem_homogeneousDiagrams (lam : X) (s : SignedIndex I) (m a : ℕ) :
    strandDot k R s m a ∈ (quiver R).homogeneousDiagrams k lam (List.replicate m s)
      (List.replicate m s) (D.dot s.index s.index) := by
  set w := List.replicate m s with hw
  rw [strandDot]
  split
  · refine slice_mem_homogeneous _ _ _ ?_ ?_ rfl <;>
    · show _ ++ List.replicate 1 _ ++ _ = _
      rw [hw, ← List.replicate_add, ← List.replicate_add]
      congr 1; omega
  · exact zero_mem _

/-- The longest word in the crossings of parallel strands of one label has the degree of
`m choose 2` crossings. -/
lemma longestWord_strandCrossing_mem (lam : X) (s : SignedIndex I) (m j : ℕ) :
    longestWord (strandCrossing k R s m) j ∈ (quiver R).homogeneousDiagrams k lam
      (List.replicate m s) (List.replicate m s) (-D.dot s.index s.index * j.choose 2) := by
  have ht := strandCrossing_mem_homogeneousDiagrams (k := k) (R := R) lam s m
  have hd : ∀ j : ℕ, descendingWord (strandCrossing k R s m) j ∈
      (quiver R).homogeneousDiagrams k lam (List.replicate m s) (List.replicate m s)
        (-D.dot s.index s.index * j) := by
    intro j
    induction j with
    | zero => simpa [descendingWord] using
        one_mem_homogeneousDiagrams (Q := quiver R) lam (List.replicate m s)
    | succ j ih => exact mul_mem_homogeneousDiagrams (ht j) ih (by push_cast; ring)
  induction j with
  | zero => simpa [longestWord] using
      one_mem_homogeneousDiagrams (Q := quiver R) lam (List.replicate m s)
  | succ j ih =>
    refine mul_mem_homogeneousDiagrams ih (hd j) ?_
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast; ring

/-- The staircase of dots on parallel strands of one label has the degree of `m choose 2` dots. -/
lemma staircase_strandDot_mem (lam : X) (s : SignedIndex I) (m j : ℕ) :
    staircase (strandDot k R s m) j ∈ (quiver R).homogeneousDiagrams k lam
      (List.replicate m s) (List.replicate m s) (D.dot s.index s.index * j.choose 2) := by
  have hx := strandDot_mem_homogeneousDiagrams (k := k) (R := R) lam s m
  have hp : ∀ j : ℕ, initialProduct (strandDot k R s m) j ∈
      (quiver R).homogeneousDiagrams k lam (List.replicate m s) (List.replicate m s)
        (D.dot s.index s.index * j) := by
    intro j
    induction j with
    | zero => simpa [initialProduct] using
        one_mem_homogeneousDiagrams (Q := quiver R) lam (List.replicate m s)
    | succ j ih => exact mul_mem_homogeneousDiagrams ih (hx j) (by push_cast; ring)
  induction j with
  | zero => simpa [staircase] using
      one_mem_homogeneousDiagrams (Q := quiver R) lam (List.replicate m s)
  | succ j ih =>
    refine mul_mem_homogeneousDiagrams (hp j) ih ?_
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast; ring

lemma dividedIdempotentDiagram_mem (R : RootDatum D X) (lam : X) (s : SignedIndex I) (m : ℕ) :
    dividedIdempotentDiagram k R s m ∈
      (quiver R).homogeneousDiagrams k lam (List.replicate m s) (List.replicate m s) 0 :=
  mul_mem_homogeneousDiagrams (longestWord_strandCrossing_mem lam s m m)
    (staircase_strandDot_mem lam s m m) (by ring)

end CategorifiedQuantumGroup

end Canon
