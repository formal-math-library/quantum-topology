import Canon.Other.Proofs.Lemmas.FiniteType.Associator.CommutingLetters
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.CapIdeal
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal
import Mathlib.Tactic.NoncommRing

/-!
# Congruences of series modulo slides over caps

Series of horizontal chord diagrams are compared modulo the slide relations of caps alone, so the
congruences also hold for framed diagrams. A capped pair in one block drops out of an associator,
and an associator of two strands and a pair is congruent to one if the two strands are capped
with the two strands of the pair.

## Main definitions

* `Canon.FiniteType.StrandBlocks.CongrMod`: congruence of series modulo a submodule.

## Main results

* `Canon.FiniteType.StrandBlocks.congrMod_assoc_erase`: capped strands drop out.
* `Canon.FiniteType.StrandBlocks.congrMod_strandMapSeries_one`: nested caps.
-/

noncomputable section

namespace Canon.FiniteType.StrandBlocks

open HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] {m : ℕ} {a a' b b' : Fin m}
  {N N' : Submodule R (HorizontalChordAlgebra R m)} {x y z w : gradedCompletion (degree R m)}

/-- Congruence of series, degree by degree, modulo a submodule of the algebra. -/
def CongrMod (N : Submodule R (HorizontalChordAlgebra R m))
    (x y : gradedCompletion (degree R m)) : Prop :=
  ∀ k, component k x - component k y ∈ N

namespace CongrMod

/-- The congruence is reflexive. -/
theorem refl (N : Submodule R (HorizontalChordAlgebra R m)) (x : gradedCompletion (degree R m)) :
    CongrMod N x x :=
  fun k => by simp

/-- The congruence is symmetric. -/
theorem symm (h : CongrMod N x y) : CongrMod N y x := fun k => by
  rw [← neg_sub]; exact neg_mem (h k)

/-- The congruence is transitive. -/
theorem trans (h : CongrMod N x y) (h' : CongrMod N y z) : CongrMod N x z := fun k => by
  rw [← sub_add_sub_cancel (component k x) (component k y) (component k z)]
  exact add_mem (h k) (h' k)

/-- A larger submodule gives a coarser congruence. -/
theorem mono (h : CongrMod N x y) (hle : N ≤ N') : CongrMod N' x y := fun k => hle (h k)

/-- Modulo a right ideal congruent series stay congruent with factors below. -/
theorem mul_right (h : CongrMod N x y) (hN : ∀ q ∈ N, ∀ p, q * p ∈ N)
    (w : gradedCompletion (degree R m)) : CongrMod N (x * w) (y * w) := fun k => by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← sub_mul]
  exact hN _ (h _) _

/-- Congruent series stay congruent with factors above that keep the submodule. -/
theorem mul_left (h : CongrMod N x y) (hw : ∀ k, ∀ q ∈ N, component k w * q ∈ N) :
    CongrMod N (w * x) (w * y) := fun k => by
  rw [component_mul, component_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun p _ => ?_
  rw [← mul_sub]
  exact hw _ _ (h _)

end CongrMod

/-- The slide relations of a cap do not depend on the order of its strands. -/
theorem slideSubmodule_comm (a b : Fin m) :
    slideSubmodule (R := R) a b = slideSubmodule b a := by
  have e : avoiding a b = avoiding b a := by
    ext k
    simp [mem_avoiding, and_comm]
  simp only [slideSubmodule, relatorSpan, e, add_comm (chord _ a) (chord _ b)]

/-- Sums of slide relations absorb anything below. -/
theorem sup_slideSubmodule_mul_mem {q : HorizontalChordAlgebra R m}
    (hq : q ∈ slideSubmodule a a' ⊔ slideSubmodule b b') (p : HorizontalChordAlgebra R m) :
    q * p ∈ slideSubmodule a a' ⊔ slideSubmodule b b' := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hq
  rw [add_mul]
  exact Submodule.add_mem_sup (mul_mem_relatorSpan hu p) (mul_mem_relatorSpan hv p)

/-- The chord at a cap keeps the slide relations of the cap. -/
theorem chord_mul_mem_slideSubmodule {q : HorizontalChordAlgebra R m}
    (hq : q ∈ slideSubmodule a b) : chord a b * q ∈ slideSubmodule a b := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨p, hp, c, ⟨k, hk, rfl⟩, z, rfl⟩ := hq
    have hk' := (mem_avoiding a b).1 hk
    have hc : Commute (chord a b : HorizontalChordAlgebra R m) p := by
      induction hp using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨i, hi, j, hj, rfl⟩ := hu
        rw [mem_avoiding] at hi hj
        exact commute_chord hi.1.symm hj.1.symm hi.2.symm hj.2.symm
      | algebraMap r => exact Algebra.commute_algebraMap_right r _
      | add u v _ _ hu hv => exact hu.add_right hv
      | mul u v _ _ hu hv => exact hu.mul_right hv
    have hr : Commute (chord a b : HorizontalChordAlgebra R m) (chord k a + chord k b) := by
      rw [chord_comm k a, chord_comm k b]
      exact commute_chord_add hk'.1.symm hk'.2.symm
    refine Submodule.subset_span ⟨p, hp, _, ⟨k, hk, rfl⟩, chord a b * z, ?_⟩
    rw [← mul_assoc _ (p * _) z, ← mul_assoc _ p, hc.eq, mul_assoc p, hr.eq]
    simp only [mul_assoc]
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
  | smul r u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu

/-- Capped strands in one block may be left out. -/
theorem congrMod_strandMapSeries_erase {n : ℕ} {f f' : Fin m → Option (Fin n)} (hab : a ≠ b)
    (hf : ∀ k ∈ avoiding a b, f' k = f k) (hfa : f a = f b) (ha : f' a = none)
    (hb : f' b = none) (x : gradedCompletion (degree R n)) :
    CongrMod (slideSubmodule a b) (strandMapSeries f x) (strandMapSeries f' x) := fun k => by
  rw [strandMapSeries, strandMapSeries, component_map, component_map]
  exact (strandMap_sub_mem hab hf hfa ha hb _).1

/-- A block containing both capped strands may lose them in an associator. -/
theorem congrMod_assoc_erase (Φ : FreeSeries R (Fin 2)) {A B C A' B' C' : Finset (Fin m)}
    (hab : a ≠ b)
    (hA : ∀ k ∈ avoiding a b, (k ∈ A' ↔ k ∈ A) ∧ (k ∈ B' ↔ k ∈ B) ∧ (k ∈ C' ↔ k ∈ C))
    (h : blockMap A B C a = blockMap A B C b)
    (ha : a ∉ A' ∧ a ∉ B' ∧ a ∉ C') (hb : b ∉ A' ∧ b ∉ B' ∧ b ∉ C') :
    CongrMod (slideSubmodule a b) (assoc A B C Φ) (assoc A' B' C' Φ) :=
  congrMod_strandMapSeries_erase hab
    (fun k hk => by obtain ⟨h₁, h₂, h₃⟩ := hA k hk; simp [blockMap, h₁, h₂, h₃])
    h (by simp [blockMap, ha]) (by simp [blockMap, hb]) _

/-- On three strands all commutators of two chords agree up to sign. -/
theorem chord_commutator_three {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (chord 0 1 * chord 1 2 - chord 1 2 * chord 0 1 : HorizontalChordAlgebra R 3) =
        chord i j * chord j l - chord j l * chord i j ∨
      (chord 0 1 * chord 1 2 - chord 1 2 * chord 0 1 : HorizontalChordAlgebra R 3) =
        chord j l * chord i j - chord i j * chord j l := by
  have e₁ : (chord 0 1 * (chord 0 2 + chord 1 2) : HorizontalChordAlgebra R 3) =
      (chord 0 2 + chord 1 2) * chord 0 1 := (commute_chord_add (by decide) (by decide)).eq
  have e₂ : (chord 1 2 * (chord 0 1 + chord 0 2) : HorizontalChordAlgebra R 3) =
      (chord 0 1 + chord 0 2) * chord 1 2 := by
    rw [chord_comm 0 1, chord_comm 0 2]
    exact (commute_chord_add (by decide) (by decide)).eq
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl hil
      | exact absurd rfl hjl
      | (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, chord_comm 1 0,
            chord_comm 2 0, chord_comm 2 1, true_or, or_true] <;>
         first
          | (left; linear_combination (norm := (noncomm_ring; done)) e₁)
          | (left; linear_combination (norm := (noncomm_ring; done)) -e₁)
          | (left; linear_combination (norm := (noncomm_ring; done)) e₂)
          | (left; linear_combination (norm := (noncomm_ring; done)) -e₂)
          | (right; linear_combination (norm := (noncomm_ring; done)) e₁)
          | (right; linear_combination (norm := (noncomm_ring; done)) -e₁)
          | (right; linear_combination (norm := (noncomm_ring; done)) e₂)
          | (right; linear_combination (norm := (noncomm_ring; done)) -e₂))

/-- Nested caps: an associator of two strands and a pair, capped with the two strands, is
congruent to one in front of anything. -/
theorem congrMod_strandMapSeries_one [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)}
    (hΦ : IsDrinfeldSeries Φ) (hab : a ≠ b) (haa : a ≠ a') (hbb : b ≠ b') (hab' : a ≠ b')
    (hba : b ≠ a') (ha'b' : a' ≠ b') {f : Fin m → Option (Fin 3)} {i j l : Fin 3} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (ha : f a = some i) (hb : f b = some j) (ha' : f a' = some l)
    (hb' : f b' = some l) (hf : ∀ k, k ≠ a → k ≠ b → k ≠ a' → k ≠ b' → f k = none) :
    CongrMod (slideSubmodule a a' ⊔ slideSubmodule b b')
      (strandMapSeries f (onThreeStrands Φ)) 1 := by
  set K := slideSubmodule (R := R) a a' ⊔ slideSubmodule b b'
  have hpre : (Finset.univ.filter fun k => f k = some i) = {a} ∧
      (Finset.univ.filter fun k => f k = some j) = {b} ∧
      (Finset.univ.filter fun k => f k = some l) = {a', b'} := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases h1 : k = a
      · subst h1; simp_all
      by_cases h2 : k = b
      · subst h2; simp_all [eq_comm]
      by_cases h3 : k = a'
      · subst h3; simp_all [eq_comm]
      by_cases h4 : k = b'
      · subst h4; simp_all [eq_comm]
      simp_all [hf k]
  obtain ⟨pi, pj, pl⟩ := hpre
  let T : HorizontalChordAlgebra R m := chord a b
  let U : HorizontalChordAlgebra R m := chord b a' + chord b b'
  let V : HorizontalChordAlgebra R m := chord a a' + chord a b'
  let S : HorizontalChordAlgebra R m := chord a' b'
  have eT : strandMap f (chord i j) = T := by simp [T, blockChord, hij, pi, pj]
  have eU : strandMap f (chord j l) = U := by
    simp [U, blockChord, hjl, pj, pl, Finset.sum_pair ha'b']
  have eV : strandMap f (chord i l) = V := by
    simp [V, blockChord, hil, pi, pl, Finset.sum_pair ha'b']
  have hS : ∀ x, Commute S (strandMap f x) := commute_chord_strandMap f (ha'.trans hb'.symm)
  have ka : b ∈ avoiding a a' := (mem_avoiding _ _).2 ⟨hab.symm, hba⟩
  have kb : a ∈ avoiding b b' := (mem_avoiding _ _).2 ⟨hab, hab'⟩
  have kb' : a' ∈ avoiding b b' := (mem_avoiding _ _).2 ⟨hba.symm, ha'b'⟩
  have rT : T - S ∈ K := by
    rw [show T - S = (chord b a + chord b a') - (chord a' b + chord a' b') by
      simp only [T, S, chord_comm b a, chord_comm b a']; abel]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (chord_add_chord_mem_slideSubmodule ka))
      (Submodule.mem_sup_right (chord_add_chord_mem_slideSubmodule kb'))
  have rU : U + T - chord b b' ∈ K := by
    rw [show U + T - chord b b' = chord b a + chord b a' by
      simp only [U, T, chord_comm b a]; abel]
    exact Submodule.mem_sup_left (chord_add_chord_mem_slideSubmodule ka)
  have rV : V + T - chord a a' ∈ K := by
    rw [show V + T - chord a a' = chord a b + chord a b' by simp only [V, T]; abel]
    exact Submodule.mem_sup_right (chord_add_chord_mem_slideSubmodule kb)
  have hbK : ∀ q ∈ K, chord b b' * q ∈ K := fun q hq => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hq
    rw [mul_add]
    exact Submodule.add_mem_sup (avoiding_mul_mem_relatorSpan (chord_mem_chordsInside ka
      ((mem_avoiding _ _).2 ⟨hab'.symm, ha'b'.symm⟩)) hu) (chord_mul_mem_slideSubmodule hv)
  have haK : ∀ q ∈ K, chord a a' * q ∈ K := fun q hq => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hq
    rw [mul_add]
    exact Submodule.add_mem_sup (chord_mul_mem_slideSubmodule hu)
      (avoiding_mul_mem_relatorSpan (chord_mem_chordsInside kb kb') hv)
  have hTq : ∀ q ∈ K, Commute S q → T * q ∈ K := fun q hq hSq => by
    rw [show T * q = (T - S) * q + q * S by rw [sub_mul, hSq.eq]; abel]
    exact Submodule.add_mem _ (sup_slideSubmodule_mul_mem rT q) (sup_slideSubmodule_mul_mem hq S)
  have hUq : ∀ q ∈ K, Commute S q → U * q ∈ K := fun q hq hSq => by
    rw [show U * q = (U + T - chord b b') * q + chord b b' * q - T * q by
      rw [← add_mul, sub_add_cancel, ← sub_mul, add_sub_cancel_right]]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (sup_slideSubmodule_mul_mem rU q) (hbK q hq)) (hTq q hq hSq)
  have hVq : ∀ q ∈ K, Commute S q → V * q ∈ K := fun q hq hSq => by
    rw [show V * q = (V + T - chord a a') * q + chord a a' * q - T * q by
      rw [← add_mul, sub_add_cancel, ← sub_mul, add_sub_cancel_right]]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (sup_slideSubmodule_mul_mem rV q) (haK q hq)) (hTq q hq hSq)
  have hchord : ∀ p r : Fin 3, ∀ q ∈ K, Commute S q → strandMap f (chord p r) * q ∈ K := by
    intro p r q hq hSq
    have h3 : ∀ s, s = i ∨ s = j ∨ s = l := by
      intro s; revert hij hil hjl; clear * - ; revert i j l s; decide
    rcases h3 p with rfl | rfl | rfl <;> rcases h3 r with rfl | rfl | rfl <;>
      first
        | (simp only [chord_self, map_zero, zero_mul]; exact zero_mem _)
        | (rw [eT]; exact hTq q hq hSq)
        | (rw [eU]; exact hUq q hq hSq)
        | (rw [eV]; exact hVq q hq hSq)
        | (rw [chord_comm, eT]; exact hTq q hq hSq)
        | (rw [chord_comm, eU]; exact hUq q hq hSq)
        | (rw [chord_comm, eV]; exact hVq q hq hSq)
  let M : Submodule R (HorizontalChordAlgebra R m) :=
    K ⊓ Subalgebra.toSubmodule (Subalgebra.centralizer R {S})
  have mem_M : ∀ q, q ∈ M ↔ q ∈ K ∧ Commute S q := fun q => by
    simp [M, Subalgebra.mem_centralizer_iff, commute_iff_eq]
  have hTU : T * U - U * T ∈ K := by
    have hSU : Commute S U := eU ▸ hS _
    have hST : Commute S (T - S) := (eT ▸ hS (chord i j)).sub_right (Commute.refl S)
    rw [show T * U - U * T = (T - S) * U - U * (T - S) by
      simp only [sub_mul, mul_sub, hSU.eq]; abel]
    exact Submodule.sub_mem _ (sup_slideSubmodule_mul_mem rT U) (hUq _ rT hST)
  have hbase : strandMap f (chord 0 1 * chord 1 2 - chord 1 2 * chord 0 1) ∈ K := by
    rcases chord_commutator_three (R := R) hij hil hjl with h | h <;> rw [h, map_sub, map_mul,
      map_mul, eT, eU]
    · exact hTU
    · rw [← neg_sub]; exact Submodule.neg_mem _ hTU
  let φ : FreeAlgebra R (Fin 2) →ₐ[R] HorizontalChordAlgebra R m :=
    (strandMap f).comp (FreeAlgebra.lift R ![chord 0 1, chord 1 2])
  intro k
  rw [component_one, strandMapSeries, component_map, component_onThreeStrands]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hΦ.isGroupLike.1]
  rw [if_neg hk, sub_zero]
  refine ((mem_M _).1 (FreeSeries.map_component_mem_of_commutators hΦ.isGroupLike
    (fun s => ?_) φ M (fun s q hq => ?_) (fun q hq x => ?_) (fun s t => ?_) k hk)).1
  · obtain ⟨h0, h1⟩ := hΦ.linear_eq_zero
    fin_cases s <;> assumption
  · obtain ⟨hqK, hqS⟩ := (mem_M q).1 hq
    refine (mem_M _).2 ⟨?_, (hS _).mul_right hqS⟩
    fin_cases s <;> simpa [φ] using hchord _ _ q hqK hqS
  · obtain ⟨hqK, hqS⟩ := (mem_M q).1 hq
    exact (mem_M _).2 ⟨sup_slideSubmodule_mul_mem hqK _, hqS.mul_right (hS _)⟩
  · refine (mem_M _).2 ⟨?_, ((hS _).mul_right (hS _)).sub_right ((hS _).mul_right (hS _))⟩
    have h01 : φ (FreeAlgebra.ι R 0) * φ (FreeAlgebra.ι R 1) -
        φ (FreeAlgebra.ι R 1) * φ (FreeAlgebra.ι R 0) ∈ K := by
      simpa [φ] using hbase
    fin_cases s <;> fin_cases t
    · simp
    · exact h01
    · rw [← neg_sub]; exact Submodule.neg_mem _ h01
    · simp

end Canon.FiniteType.StrandBlocks

end
