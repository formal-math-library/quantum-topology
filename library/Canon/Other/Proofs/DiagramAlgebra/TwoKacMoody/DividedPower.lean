import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Completion
import Canon.Other.Proofs.Lemmas.Algebra.NilHecke
import Mathlib.Data.Nat.Choose.Basic

/-!
# Divided powers in a 2-Kac–Moody algebra

Dots and crossings on parallel upward strands of one colour satisfy the nilHecke relations, so the
staircase monomial followed by the longest word is an idempotent. The adjunctions of the single
strands compose to one between powers of `E` and `F`, and the mate of the longest word followed by
the staircase cuts out the divided power of `F`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe u

variable {I : Type u} {X k Γ : Type*} [AddCommGroup X] [CommRing k] [AddCommGroup Γ]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C X}
  {deg : X → TwoKacMoody.Generator I → Γ}
  {Q : I → I → MvPolynomial (Fin 2) k}

namespace TwoKacMoody

open Generator SignedIndex TwoPresentation GradedTwoQuiver

/-- A degree function under which the adjunctions have degree zero in total and a crossing of
equal colours is opposite to a dot. -/
def IsBalanced (R : GeneralizedRootDatum C X) (deg : X → Generator I → Γ) : Prop :=
  (∀ i μ, deg (μ - R.root i) (unit i) + deg μ (counit i) = 0) ∧
    ∀ i, ∃ δ : Γ, ∀ μ, deg μ (dot i) = δ ∧ deg μ (cross i i) = -δ

lemma isBalanced_zero : IsBalanced R fun _ _ => (0 : Γ) :=
  ⟨fun _ _ => add_zero 0, fun _ => ⟨0, fun _ => ⟨rfl, neg_zero.symm⟩⟩⟩

lemma isBalanced_degree [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I}
    (R : RootDatum D X) :
    IsBalanced R.toGeneralized (Generator.degree R) := by
  refine ⟨fun i μ => ?_, fun i => ⟨D.dot i i, fun μ => ⟨rfl, rfl⟩⟩⟩
  show (D.d i : ℤ) * (1 + R.coroot i (μ - R.root i)) + D.d i * (1 - R.coroot i μ) = 0
  rw [map_sub, R.coroot_root, D.a_self]
  ring

variable (R deg) (k)

/-- The crossing of the strands in the positions `a`, `a + 1` among `m` upward strands of colour
`i`, and zero when there are no such strands. -/
def strandCrossing (i : I) (m a : ℕ) : (quiver R deg).DiagramAlgebra k :=
  if a + 1 < m then (quiver R deg).slice k (List.replicate a (pos i)) (cross i i)
    (List.replicate (m - 2 - a) (pos i)) else 0

/-- The dot on the strand in the position `a` among `m` upward strands of colour `i`, and zero
when there is no such strand. -/
def strandDot (i : I) (m a : ℕ) : (quiver R deg).DiagramAlgebra k :=
  if a < m then dotAt k R deg (List.replicate a (pos i)) i (List.replicate (m - 1 - a) (pos i))
  else 0

/-- The idempotent of `E i ^ m` of the divided power: the staircase of dots, followed by the
longest word in the crossings.


-/
def dividedIdempotentPos (i : I) (m : ℕ) : (quiver R deg).DiagramAlgebra k :=
  staircase (strandDot k R deg i m) m * longestWord (strandCrossing k R deg i m) m

/-- The unit `1 → F i ^ m E i ^ m` of nested units. -/
def nestedUnit (i : I) : ℕ → (quiver R deg).DiagramAlgebra k
  | 0 => 1
  | m + 1 => nestedUnit i m * (quiver R deg).whisker k (List.replicate m (neg i))
      (List.replicate m (pos i)) ((quiver R deg).slice k [] (unit i) [])

/-- The counit `E i ^ m F i ^ m → 1` of nested counits. -/
def nestedCounit (i : I) : ℕ → (quiver R deg).DiagramAlgebra k
  | 0 => 1
  | m + 1 => (quiver R deg).whisker k [pos i] [neg i] (nestedCounit i m) *
      (quiver R deg).slice k [] (counit i) []

variable (Q)

/-- The idempotent of the divided power on `m` strands with the signed index `s`: for downward
strands the mate of the longest word followed by the staircase.


-/
def dividedIdempotent (s : SignedIndex I) (m : ℕ) : (quiver R deg).DiagramAlgebra k :=
  match s with
  | .pos i => dividedIdempotentPos k R deg i m
  | .neg i => (presentation R deg Q).mate (List.replicate m (neg i)) (nestedUnit k R deg i m)
      (nestedCounit k R deg i m)
      (longestWord (strandCrossing k R deg i m) m * staircase (strandDot k R deg i m) m)

variable {k} {R} {deg} {Q}

lemma replicate_split (s : SignedIndex I) (a b : ℕ) (l : SignedSequence I) :
    List.replicate a s ++ (List.replicate b s ++ l) = List.replicate (a + b) s ++ l := by
  rw [← List.append_assoc, List.replicate_add]

lemma replicate_append_singleton (s : SignedIndex I) (a : ℕ) :
    List.replicate a s ++ [s] = s :: List.replicate a s := by
  rw [← List.replicate_succ', List.replicate_succ]

lemma quiver_whisker_slice (u v l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    (quiver R deg).whisker k u v ((quiver R deg).slice k l g r) =
      (quiver R deg).slice k (u ++ l) g (r ++ v) := by
  simp [GradedTwoQuiver.slice, GradedTwoQuiver.whisker, Slice.whisker]

lemma slice_mem_replicate (i : I) {m a b c : ℕ} (h : a + b + c = m) (g : Generator I)
    (hs : g.source = List.replicate b (pos i)) (ht : g.target = List.replicate b (pos i)) :
    (quiver R deg).slice k (List.replicate a (pos i)) g (List.replicate c (pos i)) ∈
      (presentation R deg Q).quiver.diagrams k (List.replicate m (pos i))
        (List.replicate m (pos i)) := by
  have := slice_mem_diagrams (k := k) (Q := quiver R deg) (List.replicate a (pos i)) g
    (List.replicate c (pos i))
  simpa [hs, ht, List.replicate_append_replicate, replicate_split, h] using this

lemma strandCrossing_mem (i : I) (m a : ℕ) : strandCrossing k R deg i m a ∈
    (presentation R deg Q).endDiagrams (List.replicate m (pos i)) := by
  unfold strandCrossing
  split
  · exact slice_mem_replicate (Q := Q) i (b := 2) (by omega) _ rfl rfl
  · exact zero_mem _

lemma strandDot_mem (i : I) (m a : ℕ) : strandDot k R deg i m a ∈
    (presentation R deg Q).endDiagrams (List.replicate m (pos i)) := by
  rw [strandDot]
  split
  · exact slice_mem_replicate (Q := Q) i (b := 1) (by omega) _ rfl rfl
  · exact zero_mem _

/-- A relation between endomorphisms of `b` parallel strands, placed among `m` strands. -/
lemma congr_among_replicate {lam : X} {i : I} {m a b c : ℕ} (h : a + b + c = m)
    {p q : (quiver R deg).DiagramAlgebra k}
    (hpq : ∀ x, (presentation R deg Q).Congr x (List.replicate b (pos i))
      (List.replicate b (pos i)) p q) :
    (presentation R deg Q).Congr lam (List.replicate m (pos i)) (List.replicate m (pos i))
      ((quiver R deg).whisker k (List.replicate a (pos i)) (List.replicate c (pos i)) p)
      ((quiver R deg).whisker k (List.replicate a (pos i)) (List.replicate c (pos i)) q) := by
  have := (hpq (lam + (quiver R deg).pathWeight (List.replicate c (pos i)))).whisker
    (List.replicate a (pos i)) (List.replicate c (pos i))
  rwa [List.replicate_append_replicate, List.replicate_append_replicate, h] at this

/-- Two distant generators on parallel strands commute. -/
lemma commute_among_replicate {lam : X} {i : I} {m a b c d e : ℕ} {g h : Generator I}
    (hm : a + b + c + d + e = m) (hgs : g.source = List.replicate b (pos i))
    (hgt : g.target = List.replicate b (pos i)) (hhs : h.source = List.replicate d (pos i))
    (hht : h.target = List.replicate d (pos i)) :
    (presentation R deg Q).Congr lam (List.replicate m (pos i)) (List.replicate m (pos i))
      ((quiver R deg).slice k (List.replicate a (pos i)) g (List.replicate (c + d + e) (pos i)) *
        (quiver R deg).slice k (List.replicate (a + b + c) (pos i)) h (List.replicate e (pos i)))
      ((quiver R deg).slice k (List.replicate (a + b + c) (pos i)) h (List.replicate e (pos i)) *
        (quiver R deg).slice k (List.replicate a (pos i)) g
          (List.replicate (c + d + e) (pos i))) := by
  have h' := slide (S := presentation R deg Q) (lam := lam) (u := List.replicate a (pos i))
    (m := List.replicate c (pos i)) (v := List.replicate e (pos i))
    (slice_mem_diagrams (k := k) (Q := quiver R deg) [] g [])
    (slice_mem_diagrams (k := k) (Q := quiver R deg) [] h [])
  simpa [quiver_whisker_slice, hgs, hgt, hhs, hht, List.replicate_append_replicate, replicate_split, hm,
    ← add_assoc] using h'

lemma nilHeckeRelations (lam : X) (i : I) (m : ℕ) (hQ : Q i i = 0) :
    NilHeckeRelations (A := (presentation R deg Q).EndRing lam (List.replicate m (pos i))) m
      (fun a => (presentation R deg Q).toEndRing lam _ ⟨_, strandCrossing_mem (Q := Q) i m a⟩)
      (fun a => (presentation R deg Q).toEndRing lam _ ⟨_, strandDot_mem (Q := Q) i m a⟩) where
  sq a ha := by
    have hq : ∀ x, (presentation R deg Q).Congr x [pos i, pos i] [pos i, pos i]
        ((quiver R deg).slice k [] (cross i i) [] * (quiver R deg).slice k [] (cross i i) []) 0 :=
      fun x => Congr.of_relation_sub (by
        simpa [hQ] using Relation.crossSquare (deg := deg) (R := R) (Q := Q) x i i)
    have h := congr_among_replicate (lam := lam) (a := a) (b := 2) (c := m - 2 - a) (m := m)
      (by omega) hq
    refine (map_mul _ _ _).symm.trans (((toEndRing_eq_iff _).2 ?_).trans (map_zero _))
    simpa [strandCrossing, ha, quiver_whisker_slice] using h
  braid a ha := by
    have hq : ∀ x, (presentation R deg Q).Congr x [pos i, pos i, pos i] [pos i, pos i, pos i]
        ((quiver R deg).slice k [] (cross i i) [pos i] *
          (quiver R deg).slice k [pos i] (cross i i) [] *
          (quiver R deg).slice k [] (cross i i) [pos i])
        ((quiver R deg).slice k [pos i] (cross i i) [] *
          (quiver R deg).slice k [] (cross i i) [pos i] *
          (quiver R deg).slice k [pos i] (cross i i) []) := fun x =>
      Congr.of_relation_sub (Relation.braid x i i i fun _ => rfl)
    have h := congr_among_replicate (lam := lam) (a := a) (b := 3) (c := m - 3 - a) (m := m)
      (by omega) hq
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    have e₁ : m - 2 - a = m - 3 - a + 1 := by omega
    have e₂ : m - 2 - (a + 1) = m - 3 - a := by omega
    simpa [strandCrossing, show a + 1 < m by omega, show a + 1 + 1 < m by omega,
      quiver_whisker_slice, e₁, e₂, List.replicate_succ, replicate_append_singleton] using h
  far a b hab hb := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    have h := commute_among_replicate (deg := deg) (R := R) (k := k) (Q := Q) (lam := lam) (i := i)
      (m := m) (a := a) (b := 2) (c := b - a - 2) (d := 2) (e := m - 2 - b) (g := cross i i)
      (h := cross i i) (by omega) rfl rfl rfl rfl
    simpa [strandCrossing, show a + 1 < m by omega, hb, show b - a - 2 + 2 + (m - 2 - b) =
      m - 2 - a by omega, show a + 2 + (b - a - 2) = b by omega] using h
  dots a b ha hb := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · have h := commute_among_replicate (deg := deg) (R := R) (k := k) (Q := Q) (lam := lam)
        (i := i) (m := m) (a := a) (b := 1) (c := b - a - 1) (d := 1) (e := m - 1 - b)
        (g := dot i) (h := dot i) (by omega) rfl rfl rfl rfl
      simpa [strandDot, dotAt, ha, hb, show b - a - 1 + 1 + (m - 1 - b) = m - 1 - a by omega,
        show a + 1 + (b - a - 1) = b by omega] using h
    · exact Congr.refl _
    · have h := commute_among_replicate (deg := deg) (R := R) (k := k) (Q := Q) (lam := lam)
        (i := i) (m := m) (a := b) (b := 1) (c := a - b - 1) (d := 1) (e := m - 1 - a)
        (g := dot i) (h := dot i) (by omega) rfl rfl rfl rfl
      simpa [strandDot, dotAt, ha, hb, show a - b - 1 + 1 + (m - 1 - a) = m - 1 - b by omega,
        show b + 1 + (a - b - 1) = a by omega] using h.symm
  dot_far a b ha hb hne hne' := by
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    refine (toEndRing_eq_iff _).2 ?_
    rcases lt_or_ge b a with hlt | hge
    · have h := commute_among_replicate (deg := deg) (R := R) (k := k) (Q := Q) (lam := lam)
        (i := i) (m := m) (a := b) (b := 1) (c := a - b - 1) (d := 2) (e := m - 2 - a)
        (g := dot i) (h := cross i i) (by omega) rfl rfl rfl rfl
      simpa [strandDot, dotAt, strandCrossing, ha, hb,
        show a - b - 1 + 2 + (m - 2 - a) = m - 1 - b by omega,
        show b + 1 + (a - b - 1) = a by omega] using h.symm
    · have h := commute_among_replicate (deg := deg) (R := R) (k := k) (Q := Q) (lam := lam)
        (i := i) (m := m) (a := a) (b := 2) (c := b - a - 2) (d := 1) (e := m - 1 - b)
        (g := cross i i) (h := dot i) (by omega) rfl rfl rfl rfl
      simpa [strandDot, dotAt, strandCrossing, ha, hb,
        show b - a - 2 + 1 + (m - 1 - b) = m - 2 - a by omega,
        show a + 2 + (b - a - 2) = b by omega] using h
  dot_cross a ha := by
    have h := congr_among_replicate (lam := lam) (a := a) (b := 2) (c := m - 2 - a) (m := m)
      (by omega) fun x =>
        Congr.of_relation_sub (Relation.nilHeckeLeft (deg := deg) (R := R) (Q := Q) (k := k) x i)
    rw [← map_mul, ← map_mul, ← map_sub]
    refine ((toEndRing_eq_iff _).2 ?_).trans (map_one _)
    simpa [strandCrossing, strandDot, dotAt, ha, show a < m by omega, quiver_whisker_slice,
      show m - 1 - a = m - 2 - a + 1 by omega, show m - 1 - (a + 1) = m - 2 - a by omega,
      List.replicate_succ, replicate_append_singleton] using h
  cross_dot a ha := by
    have h := congr_among_replicate (lam := lam) (a := a) (b := 2) (c := m - 2 - a) (m := m)
      (by omega) fun x =>
        Congr.of_relation_sub (Relation.nilHeckeRight (deg := deg) (R := R) (Q := Q) (k := k) x i)
    rw [← map_mul, ← map_mul, ← map_sub]
    refine ((toEndRing_eq_iff _).2 ?_).trans (map_one _)
    simpa [strandCrossing, strandDot, dotAt, ha, show a < m by omega, quiver_whisker_slice,
      show m - 1 - a = m - 2 - a + 1 by omega, show m - 1 - (a + 1) = m - 2 - a by omega,
      List.replicate_succ, replicate_append_singleton] using h

lemma slice_mem_homogeneous (lam : X) (l : SignedSequence I) (g : Generator I)
    (r x y : SignedSequence I) {n : Γ} (hx : l ++ g.source ++ r = x) (hy : l ++ g.target ++ r = y)
    (hn : deg (lam + R.seqWeight r) g = n) :
    (quiver R deg).slice k l g r ∈ (quiver R deg).homogeneousDiagrams k lam x y n := by
  rw [GradedTwoQuiver.homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single]
  refine Submodule.subset_span ⟨FreeMonoid.of ⟨l, g, r⟩, ⟨?_, ?_⟩, rfl⟩
  · rw [FreeMonoid.toList_of]
    exact ⟨hx.symm, hy⟩
  · simp [diagramDegree, Slice.degree, ← hn, GradedTwoQuiver.pathWeight,
      GeneralizedRootDatum.seqWeight]

lemma isDualPair_single (hdeg : IsBalanced R deg) (i : I) :
    (presentation R deg Q).IsDualPair [pos i] [neg i]
      ((quiver R deg).slice k [] (unit i) []) ((quiver R deg).slice k [] (counit i) []) where
  unit_mem := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (unit i) []
  counit_mem := slice_mem_diagrams (k := k) (Q := quiver R deg) [] (counit i) []
  weight_add := by simp
  zigzag_right lam := by
    simpa [quiver_whisker_slice] using
      Congr.of_relation_sub (Relation.zigzagNeg (deg := deg) (R := R) (Q := Q) (k := k) lam i)
  zigzag_left lam := by
    simpa [quiver_whisker_slice] using
      Congr.of_relation_sub (Relation.zigzagPos (deg := deg) (R := R) (Q := Q) (k := k) lam i)
  degree_add lam := by
    refine ⟨deg (lam - R.root i) (unit i),
      slice_mem_homogeneous _ _ _ _ _ _ rfl rfl (by simp [sub_eq_add_neg]),
      slice_mem_homogeneous _ _ _ _ _ _ rfl rfl ?_⟩
    simpa [eq_neg_iff_add_eq_zero, add_comm] using hdeg.1 i lam

lemma isDualPair_nested (hdeg : IsBalanced R deg) (i : I) (m : ℕ) :
    (presentation R deg Q).IsDualPair (List.replicate m (pos i)) (List.replicate m (neg i))
      (nestedUnit k R deg i m) (nestedCounit k R deg i m) := by
  induction m with
  | zero =>
    exact ⟨one_mem_diagrams (k := k) (Q := quiver R deg) [],
      one_mem_diagrams (k := k) (Q := quiver R deg) [], by simp,
      fun lam => Congr.of_eq (by simp [nestedUnit, nestedCounit]),
      fun lam => Congr.of_eq (by simp [nestedUnit, nestedCounit]),
      fun lam => ⟨0, one_mem_homogeneousDiagrams (k := k) (Q := quiver R deg) _ [],
        neg_zero (G := Γ).symm ▸ one_mem_homogeneousDiagrams (k := k) (Q := quiver R deg) lam []⟩⟩
  | succ m ih =>
    have h := (isDualPair_single (k := k) (Q := Q) hdeg i).comp ih
    rw [replicate_append_singleton, List.singleton_append, ← List.replicate_succ,
      ← List.replicate_succ] at h
    exact h

lemma coe_longestWord (i : I) (m : ℕ) :
    ((longestWord (fun a => (⟨_, strandCrossing_mem (Q := Q) i m a⟩ :
        (presentation R deg Q).endDiagrams (List.replicate m (pos i)))) m :
        (presentation R deg Q).endDiagrams (List.replicate m (pos i))) :
          (quiver R deg).DiagramAlgebra k) = longestWord (strandCrossing k R deg i m) m :=
  map_longestWord ((presentation R deg Q).endDiagrams
    (List.replicate m (pos i))).val.toRingHom _ m

lemma coe_staircase (i : I) (m : ℕ) :
    ((staircase (fun a => (⟨_, strandDot_mem (Q := Q) i m a⟩ :
        (presentation R deg Q).endDiagrams (List.replicate m (pos i)))) m :
        (presentation R deg Q).endDiagrams (List.replicate m (pos i))) :
          (quiver R deg).DiagramAlgebra k) = staircase (strandDot k R deg i m) m :=
  map_staircase ((presentation R deg Q).endDiagrams
    (List.replicate m (pos i))).val.toRingHom _ m

lemma isIdempotent_dividedIdempotentPos (lam : X) (i : I) (m : ℕ) (hQ : Q i i = 0) :
    (presentation R deg Q).Congr lam (List.replicate m (pos i)) (List.replicate m (pos i))
      (dividedIdempotentPos k R deg i m * dividedIdempotentPos k R deg i m)
      (dividedIdempotentPos k R deg i m) := by
  set t := fun a => (⟨_, strandCrossing_mem (Q := Q) i m a⟩ :
    (presentation R deg Q).endDiagrams (List.replicate m (pos i))) with ht
  set x := fun a => (⟨_, strandDot_mem (Q := Q) i m a⟩ :
    (presentation R deg Q).endDiagrams (List.replicate m (pos i))) with hx
  have h := nilHeckeRelations (deg := deg) (R := R) (k := k) (Q := Q) lam i m hQ
  have := (toEndRing_eq_iff _).1 (show
    (presentation R deg Q).toEndRing lam _ (staircase x m * longestWord t m *
        (staircase x m * longestWord t m)) =
      (presentation R deg Q).toEndRing lam _ (staircase x m * longestWord t m) by
    simp only [map_mul, map_longestWord, map_staircase, ht, hx]
    conv_lhs => rw [mul_assoc, ← mul_assoc (longestWord _ _) (staircase _ _),
      h.longestWord_staircase_longestWord])
  simp only [ht, hx, MulMemClass.coe_mul] at this
  rw [coe_longestWord, coe_staircase] at this
  exact this

/-- The longest word followed by the staircase is idempotent as well. -/
lemma isIdempotent_longestWord_staircase (lam : X) (i : I) (m : ℕ) (hQ : Q i i = 0) :
    (presentation R deg Q).Congr lam (List.replicate m (pos i)) (List.replicate m (pos i))
      (longestWord (strandCrossing k R deg i m) m * staircase (strandDot k R deg i m) m *
        (longestWord (strandCrossing k R deg i m) m * staircase (strandDot k R deg i m) m))
      (longestWord (strandCrossing k R deg i m) m * staircase (strandDot k R deg i m) m) := by
  set t := fun a => (⟨_, strandCrossing_mem (Q := Q) i m a⟩ :
    (presentation R deg Q).endDiagrams (List.replicate m (pos i))) with ht
  set x := fun a => (⟨_, strandDot_mem (Q := Q) i m a⟩ :
    (presentation R deg Q).endDiagrams (List.replicate m (pos i))) with hx
  have h := nilHeckeRelations (deg := deg) (R := R) (k := k) (Q := Q) lam i m hQ
  have := (toEndRing_eq_iff _).1 (show
    (presentation R deg Q).toEndRing lam _ (longestWord t m * staircase x m *
        (longestWord t m * staircase x m)) =
      (presentation R deg Q).toEndRing lam _ (longestWord t m * staircase x m) by
    simp only [map_mul, map_longestWord, map_staircase, ht, hx]
    exact h.isIdempotentElem.eq)
  simp only [ht, hx, MulMemClass.coe_mul] at this
  rw [coe_longestWord, coe_staircase] at this
  exact this

/-- The idempotent of a divided power is idempotent in the 2-Kac–Moody algebra. -/
lemma isIdempotent_dividedIdempotent (hdeg : IsBalanced R deg) (lam : X) (s : SignedIndex I)
    (m : ℕ) (hQ : ∀ i, Q i i = 0) :
    (presentation R deg Q).Congr lam (List.replicate m s) (List.replicate m s)
      (dividedIdempotent k R deg Q s m * dividedIdempotent k R deg Q s m)
      (dividedIdempotent k R deg Q s m) := by
  cases s with
  | pos i => exact isIdempotent_dividedIdempotentPos lam i m (hQ i)
  | neg i =>
    have hp := isDualPair_nested (k := k) (Q := Q) hdeg i m
    have he : longestWord (strandCrossing k R deg i m) m * staircase (strandDot k R deg i m) m ∈
        (presentation R deg Q).quiver.diagrams k
          (List.replicate m (pos i)) (List.replicate m (pos i)) := by
      rw [← coe_staircase (Q := Q), ← coe_longestWord (Q := Q)]
      exact mul_mem_diagrams (Subtype.prop _) (Subtype.prop _)
    exact (hp.mate_mul he he).trans
      (hp.mate_congr (isIdempotent_longestWord_staircase _ i m (hQ i)))

lemma dividedIdempotent_mem (hdeg : IsBalanced R deg) (lam : X) (s : SignedIndex I) (m : ℕ) :
    dividedIdempotent k R deg Q s m ∈ (presentation R deg Q).quiver.homogeneousDiagrams k lam
      (List.replicate m s) (List.replicate m s) 0 := by
  have key : ∀ (i : I) (μ : X),
      dividedIdempotentPos k R deg i m ∈ (presentation R deg Q).quiver.homogeneousDiagrams k μ
          (List.replicate m (pos i)) (List.replicate m (pos i)) 0 ∧
        longestWord (strandCrossing k R deg i m) m * staircase (strandDot k R deg i m) m ∈
          (presentation R deg Q).quiver.homogeneousDiagrams k μ
            (List.replicate m (pos i)) (List.replicate m (pos i)) 0 := by
    intro i μ
    obtain ⟨δ, hδ⟩ := hdeg.2 i
    set w := List.replicate m (pos i) with hw
    have ht : ∀ a, strandCrossing k R deg i m a ∈
        (presentation R deg Q).quiver.homogeneousDiagrams k μ w w (-δ) := by
      intro a
      unfold strandCrossing
      split
      · refine slice_mem_homogeneous _ _ _ _ _ _ ?_ ?_ (hδ _).2 <;>
        · show _ ++ List.replicate 2 _ ++ _ = _
          rw [hw, List.replicate_append_replicate, List.replicate_append_replicate]
          congr 1; omega
      · exact zero_mem _
    have hx : ∀ a, strandDot k R deg i m a ∈
        (presentation R deg Q).quiver.homogeneousDiagrams k μ w w δ := by
      intro a
      rw [strandDot]
      split
      · refine slice_mem_homogeneous _ _ _ _ _ _ ?_ ?_ (hδ _).1 <;>
        · show _ ++ List.replicate 1 _ ++ _ = _
          rw [hw, List.replicate_append_replicate, List.replicate_append_replicate]
          congr 1; omega
      · exact zero_mem _
    have hd : ∀ j : ℕ, descendingWord (strandCrossing k R deg i m) j ∈
        (presentation R deg Q).quiver.homogeneousDiagrams k μ w w (j • -δ) := by
      intro j
      induction j with
      | zero =>
        simpa [descendingWord] using
          one_mem_homogeneousDiagrams (k := k) (Q := quiver R deg) μ w
      | succ j ih =>
        exact mul_mem_homogeneousDiagrams (k := k) (Q := quiver R deg) (ht j) ih
          (succ_nsmul' _ _).symm
    have hW : ∀ j : ℕ, longestWord (strandCrossing k R deg i m) j ∈
        (presentation R deg Q).quiver.homogeneousDiagrams k μ w w (j.choose 2 • -δ) := by
      intro j
      induction j with
      | zero =>
        simpa [longestWord] using
          one_mem_homogeneousDiagrams (k := k) (Q := quiver R deg) μ w
      | succ j ih =>
        refine mul_mem_homogeneousDiagrams ih (hd j) ?_
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm j, add_nsmul]
    have hp : ∀ j : ℕ, initialProduct (strandDot k R deg i m) j ∈
        (presentation R deg Q).quiver.homogeneousDiagrams k μ w w (j • δ) := by
      intro j
      induction j with
      | zero =>
        simpa [initialProduct] using
          one_mem_homogeneousDiagrams (k := k) (Q := quiver R deg) μ w
      | succ j ih => exact mul_mem_homogeneousDiagrams ih (hx j) (succ_nsmul _ _).symm
    have hP : ∀ j : ℕ, staircase (strandDot k R deg i m) j ∈
        (presentation R deg Q).quiver.homogeneousDiagrams k μ w w (j.choose 2 • δ) := by
      intro j
      induction j with
      | zero =>
        simpa [staircase] using one_mem_homogeneousDiagrams (k := k) (Q := quiver R deg) μ w
      | succ j ih =>
        refine mul_mem_homogeneousDiagrams (hp j) ih ?_
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_nsmul]
    exact ⟨mul_mem_homogeneousDiagrams (hP m) (hW m) (by simp),
      mul_mem_homogeneousDiagrams (hW m) (hP m) (by simp)⟩
  cases s with
  | pos i => exact (key i lam).1
  | neg i => exact (isDualPair_nested hdeg i m).mate_mem_homogeneous (key i _).2

/-- The summand of the `m`-th power of a generating 1-arrow cut out by the idempotent of the
divided power, with a given shift. -/
def dividedSummand (hdeg : IsBalanced R deg) (hQ : ∀ i, Q i i = 0) (s : SignedIndex I) (m : ℕ)
    (t : Γ) {lam mu : X}
    (h : lam + (quiver R deg).pathWeight (List.replicate m s) = mu) :
    Completion (presentation (k := k) R deg Q) lam mu where
  X := (Mat_.embedding _).obj ⟨List.replicate m s, h, t⟩
  p := (Mat_.embedding _).map (ShiftedPath.homMk (dividedIdempotent k R deg Q s m)
    (by simpa using dividedIdempotent_mem hdeg lam s m))
  idem := by
    rw [← Functor.map_comp, ShiftedPath.homMk_comp]
    exact congrArg (Mat_.embedding _).map
      (ShiftedPath.homMk_eq _ _ (isIdempotent_dividedIdempotent hdeg lam s m hQ))

end TwoKacMoody

open TwoKacMoody

/-- The divided power `E_i^(m) 1_λ` (for `s = + i`) or `F_i^(m) 1_λ` (for `s = - i`) in the
idempotent completion of a 2-Kac–Moody algebra.

-/
def twoKacMoodyDividedPower (R : GeneralizedRootDatum C X) (P : TwoKacMoodyParameters C k)
    (s : SignedIndex I) (m : ℕ) {lam mu : X}
    (h : lam + R.seqWeight (List.replicate m s) = mu) :
    TwoPresentation.Completion (twoKacMoody R P) lam mu :=
  dividedSummand isBalanced_zero P.Q_self s m 0 h

/-- The divided power `E_i^(m) 1_λ` (for `s = + i`) or `F_i^(m) 1_λ` (for `s = - i`) in the
idempotent completion of a graded 2-Kac–Moody algebra.



-/
def gradedTwoKacMoodyDividedPower [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I}
    (R : RootDatum D X) (P : KLRParameters D k) (s : SignedIndex I) (m : ℕ) {lam mu : X}
    (h : lam + R.seqWeight (List.replicate m s) = mu) :
    TwoPresentation.Completion (gradedTwoKacMoody R P) lam mu :=
  dividedSummand (isBalanced_degree R) P.Q_self s m ((D.d s.index : ℤ) * m.choose 2)
    ((congrArg (lam + ·) (pathWeight_gradedTwoKacMoody R P _)).trans h)

end Canon
