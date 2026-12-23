import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.Blocks

/-!
# The relations of a cap

Where two strands are joined at the top, a chord to one of them near the top is minus the same
chord to the other, and a chord between the two counts for nothing. The corresponding combinations
of horizontal chord words form the cap submodule. Two series that are congruent modulo it are
interchangeable in front of any series, also below chords that avoid both strands. A pair of
capped strands in one block of strands can be left out. This already holds modulo the slide
relations, those that do not involve the chord between the two capped strands.

## Main definitions

* `Canon.FiniteType.StrandBlocks.slideSubmodule`: the relations that slide chords over a cap.
* `Canon.FiniteType.StrandBlocks.capSubmodule`: the relations at a cap.
* `Canon.FiniteType.StrandBlocks.cupSubmodule`: those at a cup.
* `Canon.FiniteType.StrandBlocks.CapEq`, `CupEq`: the congruences on series.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] {m : ℕ} (a b : Fin m)

/-- The strands other than two given ones. -/
def avoiding : Finset (Fin m) := Finset.univ.filter fun k => k ≠ a ∧ k ≠ b

/-- The strands that avoid a pair. -/
theorem mem_avoiding {k : Fin m} : k ∈ avoiding a b ↔ k ≠ a ∧ k ≠ b := by
  simp [avoiding]

/-- The chord combinations that a joining of the strands `a` and `b` kills. -/
def joinRelators : Set (HorizontalChordAlgebra R m) :=
  insert (chord a b) {c | ∃ k ∈ avoiding a b, c = chord k a + chord k b}

/-- The span of given combinations below chords that avoid the cap. -/
def relatorSpan (S : Set (HorizontalChordAlgebra R m)) :
    Submodule R (HorizontalChordAlgebra R m) :=
  Submodule.span R {y | ∃ p ∈ chordsInside (R := R) (avoiding a b),
    ∃ c ∈ S, ∃ z, y = p * c * z}

/-- The relations of a cap: a killed combination below chords that avoid the cap. -/
def capSubmodule : Submodule R (HorizontalChordAlgebra R m) :=
  relatorSpan a b (joinRelators a b)

/-- The relations that slide chords over a cap: a chord to one capped strand at the top is minus
the chord to the other, also below chords that avoid the cap. -/
def slideSubmodule : Submodule R (HorizontalChordAlgebra R m) :=
  relatorSpan a b {c | ∃ k ∈ avoiding a b, c = chord k a + chord k b}

/-- The relations of a cup: a killed combination above chords that avoid the cup. -/
def cupSubmodule : Submodule R (HorizontalChordAlgebra R m) :=
  Submodule.span R {y | ∃ p ∈ chordsInside (R := R) (avoiding a b),
    ∃ c ∈ joinRelators a b, ∃ z, y = z * c * p}

variable {a b}

/-- Relations at the top absorb anything below. -/
theorem mul_mem_relatorSpan {S : Set (HorizontalChordAlgebra R m)}
    {y : HorizontalChordAlgebra R m} (hy : y ∈ relatorSpan a b S)
    (z : HorizontalChordAlgebra R m) : y * z ∈ relatorSpan a b S := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, c, hc, w, rfl⟩ := hy
    exact Submodule.subset_span ⟨p, hp, c, hc, w * z, by rw [mul_assoc _ w z]⟩
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

/-- Relations at the top absorb chords above that avoid the cap. -/
theorem avoiding_mul_mem_relatorSpan {S : Set (HorizontalChordAlgebra R m)}
    {p y : HorizontalChordAlgebra R m} (hp : p ∈ chordsInside (R := R) (avoiding a b))
    (hy : y ∈ relatorSpan a b S) : p * y ∈ relatorSpan a b S := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, c, hc, w, rfl⟩ := hy
    exact Submodule.subset_span ⟨p * q, mul_mem hp hq, c, hc, w, by simp [mul_assoc]⟩
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | smul r u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu

/-- The cap relations absorb anything below. -/
theorem mul_mem_capSubmodule {y : HorizontalChordAlgebra R m} (hy : y ∈ capSubmodule a b)
    (z : HorizontalChordAlgebra R m) : y * z ∈ capSubmodule a b :=
  mul_mem_relatorSpan hy z

/-- The cap relations absorb chords above that avoid the cap. -/
theorem avoiding_mul_mem_capSubmodule {p y : HorizontalChordAlgebra R m}
    (hp : p ∈ chordsInside (R := R) (avoiding a b)) (hy : y ∈ capSubmodule a b) :
    p * y ∈ capSubmodule a b :=
  avoiding_mul_mem_relatorSpan hp hy

/-- A killed combination is a cap relation. -/
theorem mem_capSubmodule_of_relator {c : HorizontalChordAlgebra R m}
    (hc : c ∈ joinRelators a b) : c ∈ capSubmodule a b :=
  Submodule.subset_span ⟨1, one_mem _, c, hc, 1, by simp⟩

/-- Sliding a chord over a cap is a slide relation. -/
theorem chord_add_chord_mem_slideSubmodule {k : Fin m} (hk : k ∈ avoiding a b) :
    chord k a + chord k b ∈ slideSubmodule (R := R) a b :=
  Submodule.subset_span ⟨1, one_mem _, _, ⟨k, hk, rfl⟩, 1, by simp⟩

/-- The slide relations hold at a cap. -/
theorem slideSubmodule_le_capSubmodule :
    slideSubmodule (R := R) a b ≤ capSubmodule a b :=
  Submodule.span_mono fun _ ⟨p, hp, c, hc, z, e⟩ => ⟨p, hp, c, Set.mem_insert_of_mem _ hc, z, e⟩

/-- The cup relations absorb anything above. -/
theorem mul_mem_cupSubmodule {y : HorizontalChordAlgebra R m} (hy : y ∈ cupSubmodule a b)
    (z : HorizontalChordAlgebra R m) : z * y ∈ cupSubmodule a b := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, c, hc, w, rfl⟩ := hy
    exact Submodule.subset_span ⟨p, hp, c, hc, z * w, by simp [mul_assoc]⟩
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | smul r u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu

/-- The cup relations absorb chords below that avoid the cup. -/
theorem mul_avoiding_mem_cupSubmodule {p y : HorizontalChordAlgebra R m}
    (hy : y ∈ cupSubmodule a b) (hp : p ∈ chordsInside (R := R) (avoiding a b)) :
    y * p ∈ cupSubmodule a b := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, c, hc, w, rfl⟩ := hy
    exact Submodule.subset_span ⟨q * p, mul_mem hq hp, c, hc, w, by simp [mul_assoc]⟩
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul r u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

/-- Leaving the two capped strands out of their common block changes a chord image only by slide
relations. -/
theorem blockChord_sub_mem {n : ℕ} {f f' : Fin m → Option (Fin n)} (hab : a ≠ b)
    (hf : ∀ k ∈ avoiding a b, f' k = f k) (hfa : f a = f b) (ha : f' a = none)
    (hb : f' b = none) (i j : Fin n) :
    blockChord f i j - blockChord f' i j ∈ slideSubmodule (R := R) a b := by
  by_cases hij : i = j
  · simp [blockChord, hij]
  have hsplit : ∀ (l : Fin n) (g : Fin m → HorizontalChordAlgebra R m),
      ∑ x with f x = some l, g x =
        (∑ x with f' x = some l, g x) + if f a = some l then g a + g b else 0 := by
    intro l g
    simp only [Finset.sum_filter]
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ {a, b}) fun x _ hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hf x ((mem_avoiding a b).2 hx)],
      Finset.sum_pair hab, ha, hb, ← hfa]
    split_ifs <;> simp_all
  simp only [blockChord, if_neg hij, hsplit i, hsplit j, Finset.sum_add_distrib]
  have hav : ∀ {x l}, f' x = some l → x ∈ avoiding a b := fun {x l} h =>
    (mem_avoiding a b).2 ⟨fun e => by simp_all, fun e => by simp_all⟩
  have hrel : ∀ k ∈ avoiding a b, chord k a + chord k b ∈ slideSubmodule (R := R) a b :=
    fun k hk => chord_add_chord_mem_slideSubmodule hk
  by_cases h₁ : f a = some i
  · have h₂ : f a ≠ some j := fun e => hij (Option.some_injective _ (h₁.symm.trans e))
    simp only [if_pos h₁, if_neg h₂, Finset.sum_const_zero, add_zero, add_sub_cancel_left]
    rw [← Finset.sum_add_distrib]
    refine sum_mem fun x hx => ?_
    rw [chord_comm a x, chord_comm b x]
    exact hrel x (hav (Finset.mem_filter.1 hx).2)
  · simp only [if_neg h₁, add_zero, add_sub_cancel_left]
    split_ifs
    · exact sum_mem fun x hx => hrel x (hav (Finset.mem_filter.1 hx).2)
    · simp

/-- The image of a chord under an assignment that leaves out the strands `a` and `b` avoids
them. -/
theorem blockChord_mem_chordsInside {n : ℕ} {f : Fin m → Option (Fin n)} (ha : f a = none)
    (hb : f b = none) (i j : Fin n) :
    blockChord f i j ∈ chordsInside (R := R) (avoiding a b) := by
  unfold blockChord
  split_ifs with hij
  · exact zero_mem _
  · refine sum_mem fun x hx => sum_mem fun y hy => Algebra.subset_adjoin ⟨x, ?_, y, ?_, rfl⟩
    all_goals refine (mem_avoiding a b).2 ⟨fun e => ?_, fun e => ?_⟩ <;> simp_all

/-- Leaving the two capped strands out of their common block changes the image of any horizontal
diagram only by slide relations. -/
theorem strandMap_sub_mem {n : ℕ} {f f' : Fin m → Option (Fin n)} (hab : a ≠ b)
    (hf : ∀ k ∈ avoiding a b, f' k = f k) (hfa : f a = f b) (ha : f' a = none)
    (hb : f' b = none) (x : HorizontalChordAlgebra R n) :
    strandMap f x - strandMap f' x ∈ slideSubmodule (R := R) a b ∧
      strandMap f' x ∈ chordsInside (R := R) (avoiding a b) := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R (InfinitesimalBraidRel R n) x
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p =>
    rw [show RingQuot.mkAlgHom R (InfinitesimalBraidRel R n) (FreeAlgebra.ι R p) =
      chord p.1 p.2 from rfl, strandMap_chord, strandMap_chord]
    exact ⟨blockChord_sub_mem hab hf hfa ha hb _ _, blockChord_mem_chordsInside ha hb _ _⟩
  | mul u v hu hv =>
    rw [map_mul, map_mul, map_mul]
    refine ⟨?_, mul_mem hu.2 hv.2⟩
    rw [← sub_add_sub_cancel _ (strandMap f' (RingQuot.mkAlgHom R (InfinitesimalBraidRel R n) u) *
      strandMap f (RingQuot.mkAlgHom R (InfinitesimalBraidRel R n) v)), ← sub_mul, ← mul_sub]
    exact add_mem (mul_mem_relatorSpan hu.1 _) (avoiding_mul_mem_relatorSpan hu.2 hv.1)
  | add u v hu hv =>
    rw [map_add, map_add, map_add]
    refine ⟨?_, add_mem hu.2 hv.2⟩
    rw [add_sub_add_comm]
    exact add_mem hu.1 hv.1

variable (a b) in
/-- Congruence of series modulo the cap relations. -/
def CapEq (x y : gradedCompletion (degree R m)) : Prop :=
  ∀ k, component k x - component k y ∈ capSubmodule (R := R) a b

variable (a b) in
/-- Congruence of series modulo the cup relations. -/
def CupEq (x y : gradedCompletion (degree R m)) : Prop :=
  ∀ k, component k x - component k y ∈ cupSubmodule (R := R) a b

variable {x y z : gradedCompletion (degree R m)}

namespace CapEq

/-- The congruence is reflexive. -/
theorem refl (x : gradedCompletion (degree R m)) : CapEq a b x x := fun k => by simp

/-- The congruence is symmetric. -/
theorem symm (h : CapEq a b x y) : CapEq a b y x := fun k => by
  rw [← neg_sub]; exact neg_mem (h k)

/-- The congruence is transitive. -/
theorem trans (h : CapEq a b x y) (h' : CapEq a b y z) : CapEq a b x z := fun k => by
  rw [← sub_add_sub_cancel (component k x) (component k y) (component k z)]
  exact add_mem (h k) (h' k)

/-- Congruent series stay congruent with factors below. -/
theorem mul_right (h : CapEq a b x y) (w : gradedCompletion (degree R m)) :
    CapEq a b (x * w) (y * w) := fun k => by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← sub_mul]
  exact mul_mem_capSubmodule (h _) _

/-- Congruent series stay congruent with factors above. -/
theorem mul_left (h : CapEq a b x y) {w : gradedCompletion (degree R m)}
    (hw : w ∈ seriesInside (R := R) (avoiding a b)) : CapEq a b (w * x) (w * y) := fun k => by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← mul_sub]
  exact avoiding_mul_mem_capSubmodule (hw _) (h _)

/-- Capped strands in one block may be left out. -/
theorem strandMapSeries {n : ℕ} {f f' : Fin m → Option (Fin n)} (hab : a ≠ b)
    (hf : ∀ k ∈ avoiding a b, f' k = f k) (hfa : f a = f b) (ha : f' a = none)
    (hb : f' b = none) (x : gradedCompletion (degree R n)) :
    CapEq a b (HorizontalChordAlgebra.strandMapSeries f x)
      (HorizontalChordAlgebra.strandMapSeries f' x) := fun k => by
  rw [HorizontalChordAlgebra.strandMapSeries, HorizontalChordAlgebra.strandMapSeries,
    component_map, component_map]
  exact slideSubmodule_le_capSubmodule (strandMap_sub_mem hab hf hfa ha hb _).1

/-- Congruent series without constant term, the second avoiding the cap, have congruent
exponentials. -/
theorem exp [Algebra ℚ R] (h : CapEq a b x y)
    (hy : y ∈ seriesInside (R := R) (avoiding a b)) (hx₀ : component 0 x = 0)
    (hy₀ : component 0 y = 0) :
    CapEq a b (GradedCompletion.exp x hx₀) (GradedCompletion.exp y hy₀) := by
  have hpow : ∀ j, CapEq a b (x ^ j) (y ^ j) := fun j => by
    induction j with
    | zero => simpa using refl (a := a) (b := b) _
    | succ j ih =>
      rw [pow_succ' x, pow_succ' y]
      exact (h.mul_right _).trans (ih.mul_left hy)
  intro k
  rw [GradedCompletion.exp, GradedCompletion.exp, component_evalSeries,
    component_evalSeries, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  exact (congrArg (· ∈ capSubmodule a b) (smul_sub _ _ _)).mp
    (Submodule.smul_mem _ (PowerSeries.coeff j (PowerSeries.exp R)) (hpow j k))

/-- A block containing both capped strands and nothing else may be left out of an associator. -/
theorem assoc_erase (Φ : FreeSeries R (Fin 2)) {A B C A' B' C' : Finset (Fin m)} (hab : a ≠ b)
    (hA : ∀ k ∈ avoiding a b, (k ∈ A' ↔ k ∈ A) ∧ (k ∈ B' ↔ k ∈ B) ∧ (k ∈ C' ↔ k ∈ C))
    (h : blockMap A B C a = blockMap A B C b)
    (ha : a ∉ A' ∧ a ∉ B' ∧ a ∉ C') (hb : b ∉ A' ∧ b ∉ B' ∧ b ∉ C') :
    CapEq a b (assoc A B C Φ) (assoc A' B' C' Φ) :=
  strandMapSeries hab (fun k hk => by obtain ⟨h₁, h₂, h₃⟩ := hA k hk; simp [blockMap, h₁, h₂, h₃])
    h (by simp [blockMap, ha]) (by simp [blockMap, hb]) _

end CapEq

namespace CupEq

/-- Congruent series stay congruent with factors above. -/
theorem mul_left (h : CupEq a b x y) (w : gradedCompletion (degree R m)) :
    CupEq a b (w * x) (w * y) := fun k => by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← mul_sub]
  exact mul_mem_cupSubmodule (h _) _

/-- Congruent series stay congruent with factors below. -/
theorem mul_right (h : CupEq a b x y) {w : gradedCompletion (degree R m)}
    (hw : w ∈ seriesInside (R := R) (avoiding a b)) : CupEq a b (x * w) (y * w) := fun k => by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← sub_mul]
  exact mul_avoiding_mem_cupSubmodule (h _) (hw _)

end CupEq

end Canon.FiniteType.StrandBlocks

end
