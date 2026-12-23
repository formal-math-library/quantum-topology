import Canon.Other.Proofs.Lemmas.FiniteType.LMO.LegCount
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.TripodValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.TripodWord

/-!
# Reading chords times tripods at the leading order

A horizontal series times `2n` commutators of chords has `2n` brackets, so `ι_n` of its closure
reads one part of it, that part up to a bracket, hence through its abelian image alone. On a
product of chords this is `ι_n` of one alternating sum, which vanishes once a circle has too few
ends.

## Main definitions

* `Canon.FiniteType.LMO.tripodReading`: `ι_n` of the closure of a horizontal sum times the
  commutators, at the order that reaches degree `n`.

## Main results

* `Canon.FiniteType.LMO.tripodReading_eq_of_abelianHom_eq`.
* `Canon.FiniteType.LMO.iotaSeries_glue_mul_tripods`.
-/

noncomputable section

namespace Canon.FiniteType

open StrandBlocks HorizontalChordAlgebra GradedCompletion Gluing BracketWord

variable {S : Type*} [CommRing S] {m v : ℕ} (q r p : Fin v → Fin m)

/-- The product of the commutators of chords, last first. -/
def tripodsProd (S : Type*) [CommRing S] {m v : ℕ} (q r p : Fin v → Fin m) :
    HorizontalChordAlgebra S m :=
  (List.ofFn fun b => (chord (q b) (r b) * chord (q b) (p b) -
    chord (q b) (p b) * chord (q b) (r b) : HorizontalChordAlgebra S m)).reverse.prod

/-- The product of the series of the commutators, last first. -/
def tripodsSeries (S : Type*) [CommRing S] {m v : ℕ} (q r p : Fin v → Fin m) :
    gradedCompletion (degree S m) :=
  (List.ofFn fun b => tripodSeries S (q b) (r b) (p b)).reverse.prod

/-- The product of the series lives in the degree of the product. -/
theorem component_tripodsSeries : ∀ {v : ℕ} (q r p : Fin v → Fin m) (d : ℕ),
    component d (tripodsSeries S q r p) = if d = 2 * v then tripodsProd S q r p else 0
  | 0, q, r, p, d => by
    simp [tripodsSeries, tripodsProd, component_one]
  | v + 1, q, r, p, d => by
    have ih := component_tripodsSeries (fun b => q b.succ) (fun b => r b.succ) fun b => p b.succ
    unfold tripodsSeries tripodsProd at ih ⊢
    rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.reverse_cons, List.prod_append,
      List.prod_append, List.prod_singleton, List.prod_singleton, component_mul]
    beta_reduce at ih
    simp only [ih]
    simp only [tripodSeries, component_chordSeries_commutator, ite_mul, zero_mul, mul_ite,
      mul_zero]
    split_ifs with hd
    · rw [Finset.sum_eq_single (2 * v, 2)]
      · simp
      · intro b hb hne
        rw [Finset.mem_antidiagonal] at hb
        rw [if_neg fun h => hne (Prod.ext (by omega) h)]
      · simp; omega
    · refine Finset.sum_eq_zero fun b hb => ?_
      rw [Finset.mem_antidiagonal] at hb
      split_ifs <;> first | rfl | omega

/-- The product of the series has one bracket for each commutator. -/
theorem toChordSeries_tripodsSeries_mem : ∀ {v : ℕ} (q r p : Fin v → Fin m),
    toChordSeries (tripodsSeries S q r p) ∈ bracketSeries S m v
  | 0, _, _, _ => mem_bracketSeries_zero _
  | v + 1, q, r, p => by
    have h := mul_mem_bracketSeries
      (toChordSeries_tripodsSeries_mem (fun b => q b.succ) (fun b => r b.succ) fun b => p b.succ)
      (toChordSeries_mem_bracketSeries_one (abelianSeries_tripodSeries (R := S) (q 0) (r 0) (p 0)))
    rw [← map_mul] at h
    convert h using 2
    unfold tripodsSeries
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]

/-- The product of the commutators has as many brackets. -/
theorem toChordAlgebra_tripodsProd_mem :
    toChordAlgebra (tripodsProd S q r p) ∈ bracketPart S m v := by
  have h := mem_bracketSeries.1 (toChordSeries_tripodsSeries_mem (S := S) q r p) (2 * v)
  rwa [toChordSeries, component_map, component_tripodsSeries, if_pos rfl] at h

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {n k : ℕ} {x : Fin k → Fin m}
  (hp : IsGluing (CupTree.closureGluing 1 x))

/-- `ι_n` of the closure of a horizontal sum times the commutators, read at the order `n + nk`. -/
def tripodReading (n : ℕ) :
    HorizontalChordAlgebra R m →ₗ[R] TruncatedTrivalentAlgebra R n :=
  (Ideal.Quotient.mkₐ R (degreeGTIdeal R n)).toLinearMap ∘ₗ iotaChord R n k (n + n * k) ∘ₗ
    FramedChordSpace.glue hp ∘ₗ FramedChordSpace.extendStrands (Fin.natAddEmb m) ∘ₗ
      DirectSum.component R ℕ _ (n + n * k) ∘ₗ toChordAlgebra.toLinearMap ∘ₗ
        LinearMap.mulRight R (tripodsProd R q r p)

/-- The reading, step by step. -/
theorem tripodReading_apply (a : HorizontalChordAlgebra R m) :
    tripodReading q r p hp n a = Ideal.Quotient.mk (degreeGTIdeal R n)
      (iotaChord R n k (n + n * k) (FramedChordSpace.glue hp
        (FramedChordSpace.extendStrands (Fin.natAddEmb m)
          (toChordAlgebra (a * tripodsProd R q r p) (n + n * k))))) :=
  rfl

/-- With `2n` commutators the reading sees only the abelian image. -/
theorem tripodReading_eq_of_abelianHom_eq (hv : 2 * n ≤ v) {a b : HorizontalChordAlgebra R m}
    (h : abelianHom a = abelianHom b) :
    tripodReading q r p hp n a = tripodReading q r p hp n b := by
  rw [← sub_eq_zero, ← map_sub, tripodReading_apply, Ideal.Quotient.eq_zero_iff_mem]
  have hab : abelianHom (a - b) = 0 := by rw [map_sub, h, sub_self]
  refine iotaChord_mem_degreeGTIdeal_of_mem_bracketSpan (v := 1 + v) (by omega)
    (glue_mem_bracketSpan hp (extendStrands_mem_bracketSpan _ (mem_bracketPart.1 ?_ _)))
  rw [map_mul]
  exact mul_mem_bracketPart (toChordAlgebra_mem_bracketPart_one hab)
    (toChordAlgebra_tripodsProd_mem q r p)

variable (hqr : ∀ b, q b ≠ r b) (hqp : ∀ b, q b ≠ p b) (hrp : ∀ b, r b ≠ p b)
include hqr hqp hrp

/-- The reading of a product of chords is that of one alternating sum. -/
theorem tripodReading_chordWordProd {α : Type*} [DecidableEq α] [Fintype α]
    (u : List (α × (Fin m × Fin m))) (hu : (u.map Prod.fst).Nodup)
    (hcover : ∀ a, a ∈ u.map Prod.fst) (hd : ∀ y ∈ u, y.2.1 ≠ y.2.2)
    (hD : Fintype.card (α ⊕ Fin v × Fin 2) = n + n * k) :
    tripodReading q r p hp n (chordWordProd R (u.map Prod.snd)) =
      Ideal.Quotient.mk (degreeGTIdeal R n) (iotaChord R n k (n + n * k)
        (bracketSum R (n + n * k)
          (Sum.elim (fun c => tripodWord q r p u (.inr (x c))) fun c => c.elim0))) := by
  rw [tripodReading_apply, tripodsProd,
    toChordAlgebra_chordWordProd_mul_tripods q r p hqr hqp hrp u hu hcover hd hD,
    DirectSum.lof_eq_of, DirectSum.of_eq_same, glue_extendStrands_bracketSum]

/-- The reading of a product of chords vanishes if a circle has too few ends. -/
theorem tripodReading_chordWordProd_eq_zero {α : Type*} [DecidableEq α] [Fintype α]
    (u : List (α × (Fin m × Fin m))) (hu : (u.map Prod.fst).Nodup)
    (hcover : ∀ a, a ∈ u.map Prod.fst) (hd : ∀ y ∈ u, y.2.1 ≠ y.2.2)
    (hD : Fintype.card (α ⊕ Fin v × Fin 2) = n + n * k) (hnames : ∀ b,
      ∑ c, (names (tripodWord q r p u (.inr (x c)))).count b = 1) {c : Fin k}
    (hlt : (expand (fun _ => false) (tripodWord q r p u (.inr (x c)))).length <
      2 * n + (names (tripodWord q r p u (.inr (x c)))).length) :
    tripodReading q r p hp n (chordWordProd R (u.map Prod.snd)) = 0 := by
  rw [tripodReading_chordWordProd q r p hp hqr hqp hrp u hu hcover hd hD]
  let e := Fintype.equivFinOfCardEq hD
  rw [← bracketSum_mapWord e (Equiv.refl (Fin v)), iotaChord_bracketSum_eq_zero_of_lt (c := c),
    map_zero]
  · intro b
    rw [Fintype.sum_sum_type]
    simpa [names_mapWord] using hnames b
  · simpa [names_mapWord, expand_mapWord] using hlt

omit hqr hqp hrp

/-- `ι_n` of the closure of a series times `2n` commutators is the reading of its one part. -/
theorem iotaSeries_glue_mul_tripods {q r p : Fin (2 * n) → Fin m}
    (X : gradedCompletion (degree R m)) {A : ℕ} (hA : A + 2 * (2 * n) = n + n * k) :
    iotaSeries n (fun d => FramedChordSpace.glue hp (ChordSeries.component R (m + m) d
      (ChordSeries.extendStrands (Fin.natAddEmb m)
        (toChordSeries X * toChordSeries (tripodsSeries R q r p))))) =
      tripodReading q r p hp n (component A X) := by
  rw [iotaSeries_eq_mk_of_mem_bracketSpan _ fun d => glue_mem_bracketSpan hp
      (component_mem_bracketSpan (extendStrands_mem_bracketSeries _
        (mul_mem_bracketSeries_left _ (toChordSeries_tripodsSeries_mem q r p))) d),
    tripodReading_apply, ChordSeries.component_extendStrands]
  refine congrArg _ (congrArg _ (congrArg _ (congrArg _ ?_)))
  rw [← map_mul]
  have h : component (n + n * k) (X * tripodsSeries R q r p) =
      component A X * tripodsProd R q r p := by
    rw [component_mul, Finset.sum_eq_single (A, 2 * (2 * n))]
    · rw [component_tripodsSeries, if_pos rfl]
    · intro b hb hne
      rw [Finset.mem_antidiagonal] at hb
      rw [component_tripodsSeries, if_neg fun h => hne (Prod.ext (by omega) h), mul_zero]
    · simp [hA]
  have e := ChordSeries.lof_component (toChordSeries (X * tripodsSeries R q r p)) (n + n * k)
  conv_rhs at e => rw [toChordSeries, component_map, h]
  rw [← e, DirectSum.lof_eq_of, DirectSum.of_eq_same]

end LMO

end Canon.FiniteType

end
