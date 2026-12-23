import Canon.Other.Proofs.FiniteType.GradedCompletion
import Canon.Other.Proofs.FiniteType.HorizontalChord
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The algebra of horizontal chord diagrams

On `m` upward strands a horizontal chord diagram is a word in the chords `t i j` joining two
strands. Modulo the horizontal four-term relation, and commutation of chords on disjoint pairs
of strands, these words span the algebra `A_h(m)`, which is the enveloping algebra of the
Drinfeld–Kohno Lie algebra of infinitesimal pure braids.
-/

namespace Canon

noncomputable section

variable {R : Type*} [CommRing R] {m : ℕ}

namespace HorizontalChordAlgebra

section Lift

variable {B : Type*} [Semiring B] [Algebra R B] (T : Fin m → Fin m → B)
  (hT : IsInfinitesimalBraidFamily T)

/-- The algebra map determined by the images of the chords. -/
def lift : HorizontalChordAlgebra R m →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p => T p.1 p.2, fun x y h => by
    induction h with
    | symm i j => simpa using hT.symm i j
    | diag i => simpa using hT.diag i
    | disjoint hij hkl hik hil hjk hjl => simpa using (hT.disjoint hij hkl hik hil hjk hjl).eq
    | fourTerm hij hik hjk => simpa using (hT.fourTerm hij hik hjk).eq⟩

@[simp]
theorem lift_chord (i j : Fin m) :
    lift (R := R) T hT (chord i j) = T i j := by
  simp [lift, chord]

end Lift

theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B]
    {f g : HorizontalChordAlgebra R m →ₐ[R] B}
    (h : ∀ i j, f (chord i j) = g (chord i j)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext fun p => h p.1 p.2))

variable (R m)

/-- The grading of `A_h(m)` by the number of chords.

-/
def degree (n : ℕ) : Submodule R (HorizontalChordAlgebra R m) :=
  Submodule.span R (Set.range fun p : Fin m × Fin m => chord p.1 p.2) ^ n

instance : SetLike.GradedMonoid (degree R m) :=
  Submodule.nat_power_gradedMonoid _

variable {R m}

theorem chord_mem_degree_one (i j : Fin m) : chord i j ∈ degree R m 1 := by
  rw [degree, pow_one]
  exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- The element of the completion given by a single chord. -/
def chordSeries (i j : Fin m) : gradedCompletion (degree R m) :=
  GradedCompletion.of 1 ⟨chord i j, chord_mem_degree_one i j⟩

section StrandMap

variable {n : ℕ} (f : Fin n → Option (Fin m))

/-- The sum of the chords joining a copy of strand `i` to a copy of strand `j`. -/
def blockChord (i j : Fin m) : HorizontalChordAlgebra R n :=
  if i = j then 0
  else ∑ a with f a = some i, ∑ b with f b = some j, chord a b

theorem isInfinitesimalBraidFamily_blockChord :
    IsInfinitesimalBraidFamily (blockChord (R := R) f) where
  symm i j := by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · simp only [blockChord, if_neg h, if_neg h.symm]
      rw [Finset.sum_comm]
      simp only [chord_comm]
  diag i := if_pos rfl
  disjoint {i j k l} hij hkl hik hil hjk hjl := by
    simp only [blockChord, if_neg hij, if_neg hkl]
    refine Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb =>
      Commute.sum_right _ _ _ fun c hc => Commute.sum_right _ _ _ fun d hd => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc hd
    refine commute_chord ?_ ?_ ?_ ?_ <;> rintro rfl <;> simp_all
  fourTerm {i j k} hij hik hjk := by
    simp only [blockChord, if_neg hij, if_neg hik, if_neg hjk]
    rw [Finset.sum_comm (γ := Fin n) (s := Finset.univ.filter fun a => f a = some i)
        (t := Finset.univ.filter fun b => f b = some k),
      Finset.sum_comm (γ := Fin n) (s := Finset.univ.filter fun a => f a = some j)
        (t := Finset.univ.filter fun b => f b = some k), ← Finset.sum_add_distrib]
    refine Commute.sum_right _ _ _ fun d hd => ?_
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun c _ h h' => hij (by simp_all))]
    refine Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
    have hab : a ≠ b := by rintro rfl; simp_all
    have hsub : {a, b} ⊆ (Finset.univ.filter fun c => f c = some i) ∪
        (Finset.univ.filter fun c => f c = some j) := by
      simp [Finset.insert_subset_iff, ha, hb]
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hab]
    refine Commute.add_right (Commute.sum_right _ _ _ fun c hc => ?_)
      (commute_chord_add (by rintro rfl; simp_all) (by rintro rfl; simp_all))
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    refine commute_chord (Ne.symm hc.2.1) ?_ (Ne.symm hc.2.2) ?_ <;> rintro rfl <;> simp_all

/-- The map `A_h(m) → A_h(n)` of an assignment `f` of the `n` new strands to the old ones: each
chord goes to the sum over all its lifts. A strand with two preimages is doubled, one with none is
deleted, and a new strand sent to `none` is added bare; a bijection renumbers the strands.


-/
def strandMap : HorizontalChordAlgebra R m →ₐ[R] HorizontalChordAlgebra R n :=
  lift (blockChord f) (isInfinitesimalBraidFamily_blockChord f)

@[simp]
theorem strandMap_chord (i j : Fin m) :
    strandMap f (chord i j) = (blockChord f i j : HorizontalChordAlgebra R n) :=
  lift_chord _ _ i j

theorem strandMap_mem_degree (k : ℕ) {a : HorizontalChordAlgebra R m} (ha : a ∈ degree R m k) :
    strandMap f a ∈ degree R n k := by
  refine (?_ : (degree R m k).map (strandMap f).toLinearMap ≤ degree R n k) ⟨a, ha, rfl⟩
  rw [degree, Submodule.map_pow, degree]
  refine pow_le_pow_left' ?_ k
  rw [Submodule.map_span_le]
  rintro - ⟨⟨i, j⟩, rfl⟩
  rw [AlgHom.toLinearMap_apply, strandMap_chord, blockChord]
  split
  · exact Submodule.zero_mem _
  · exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
      Submodule.subset_span ⟨(a, b), rfl⟩

/-- The strand map on completions. -/
def strandMapSeries : gradedCompletion (degree R m) →ₐ[R] gradedCompletion (degree R n) :=
  GradedCompletion.map (strandMap f) fun k _ => strandMap_mem_degree f k

end StrandMap

end HorizontalChordAlgebra

end

end Canon
