import Canon.Other.Proofs.FiniteType.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.Associator.InverseHexagon
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Counting
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Family
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.Series
import Canon.Other.Proofs.Lemmas.FiniteType.Completion.LowDegree
import Canon.Other.Proofs.Lemmas.FiniteType.Series.Subst
import Mathlib.Data.List.FinRange

/-!
# From horizontal chord diagrams to chord diagrams

Horizontal chord series map to series of chord diagrams compatibly with the operations on
strands. A Drinfeld series in two variables therefore gives an associator in chord diagrams on
three strands.
-/

noncomputable section

namespace Canon.FiniteType

open Canon.HorizontalChordAlgebra GradedCompletion

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- The element of the algebra of chord diagrams given by one horizontal chord. -/
def horizontalChord (i j : Fin m) : ChordSum R m :=
  GradedCompletion.component 1 (ChordSeries.chordFamily R i j)

theorem component_chordFamily_mul (i j k l : Fin m) :
    GradedCompletion.component 2 (ChordSeries.chordFamily R i j * ChordSeries.chordFamily R k l) =
      horizontalChord i j * horizontalChord k l := by
  have hz : ∀ p q : Fin m, GradedCompletion.component 0 (ChordSeries.chordFamily R p q) = 0 :=
    fun p q => by
      unfold ChordSeries.chordFamily
      split_ifs
      · exact map_zero _
      · exact ChordSeries.component_zero_singleChord p q
  simp [component_mul, Finset.Nat.sum_antidiagonal_succ, hz, horizontalChord]

theorem isInfinitesimalBraidFamily_horizontalChord :
    IsInfinitesimalBraidFamily (horizontalChord (R := R) : Fin m → Fin m → ChordSum R m) where
  symm i j := congrArg _ (ChordSeries.isInfinitesimalBraidFamily_chordFamily.symm i j)
  diag i := by simp [horizontalChord, ChordSeries.chordFamily]
  disjoint {i j k l} hij hkl hik hil hjk hjl := by
    have h := congrArg (GradedCompletion.component 2)
      (ChordSeries.isInfinitesimalBraidFamily_chordFamily (R := R).disjoint hij hkl hik hil hjk
        hjl).eq
    rwa [component_chordFamily_mul, component_chordFamily_mul] at h
  fourTerm {i j k} hij hik hjk := by
    have h := congrArg (GradedCompletion.component 2)
      (ChordSeries.isInfinitesimalBraidFamily_chordFamily (R := R).fourTerm hij hik hjk).eq
    rw [mul_add, add_mul, map_add, map_add] at h
    simp only [component_chordFamily_mul] at h
    simpa [Commute, SemiconjBy, mul_add, add_mul] using h

/-- The homomorphism `A_h(m) → A(m)` from horizontal to all chord diagrams. -/
def toChordAlgebra : HorizontalChordAlgebra R m →ₐ[R] ChordSum R m :=
  HorizontalChordAlgebra.lift horizontalChord isInfinitesimalBraidFamily_horizontalChord

theorem toChordAlgebra_mem (k : ℕ) (a : HorizontalChordAlgebra R m) (ha : a ∈ degree R m k) :
    toChordAlgebra a ∈ chordGrading R m k := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (SetLike.one_mem_graded (chordGrading R m))
  | add x y i hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul a ha i x hx ih =>
    rw [map_mul, Nat.succ_eq_one_add]
    refine SetLike.mul_mem_graded ?_ ih
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨p, rfl⟩ := hb
      rw [toChordAlgebra, lift_chord]
      exact GradedCompletion.component_mem 1 _
    | zero => simp
    | add b c _ _ hb hc => rw [map_add]; exact Submodule.add_mem _ hb hc
    | smul r b _ hb => rw [map_smul]; exact Submodule.smul_mem _ r hb

/-- The homomorphism from series of horizontal chord diagrams to series of chord diagrams. -/
def toChordSeries : gradedCompletion (degree R m) →ₐ[R] ChordSeries R m :=
  GradedCompletion.map toChordAlgebra toChordAlgebra_mem

/-- An operation on chord series induced by a map of algebras commutes with the inclusion of
horizontal series as soon as it does so on one chord. -/
theorem map_toChordSeries (g : ChordSeries R m →ₐ[R] ChordSeries R n)
    (hg : ∃ ψ : ChordSum R m →ₐ[R] ChordSum R n, ∀ x k,
      GradedCompletion.component k (g x) = ψ (GradedCompletion.component k x))
    (f : Fin n → Option (Fin m))
    (hc : ∀ i j, i ≠ j → GradedCompletion.component 1 (g (ChordSeries.singleChord i j)) =
      ∑ a with f a = some i, ∑ b with f b = some j,
        GradedCompletion.component 1 (ChordSeries.singleChord (R := R) a b))
    (x : gradedCompletion (degree R m)) :
    g (toChordSeries x) = toChordSeries (strandMapSeries f x) := by
  obtain ⟨ψ, hψ⟩ := hg
  have key : ψ.comp toChordAlgebra = toChordAlgebra.comp (strandMap f) := by
    refine HorizontalChordAlgebra.algHom_ext fun i j => ?_
    rcases eq_or_ne i j with rfl | h
    · simp
    simp only [AlgHom.comp_apply, strandMap_chord, blockChord, if_neg h, map_sum]
    rw [toChordAlgebra, lift_chord, horizontalChord, ← hψ,
      ChordSeries.chordFamily, if_neg h, hc i j h]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := by rintro rfl; simp_all
    rw [toChordAlgebra, lift_chord, horizontalChord, ChordSeries.chordFamily, if_neg hab]
  refine GradedCompletion.ext fun k => ?_
  rw [hψ]
  simp only [toChordSeries, strandMapSeries, component_map]
  exact AlgHom.congr_fun key _

namespace ChordSeries

theorem extendStrands_eq_map {m' : ℕ} (ι : Fin m ↪ Fin m') :
    ∃ ψ : ChordSum R m →ₐ[R] ChordSum R m', ∀ x k,
      GradedCompletion.component k (extendStrands ι x) = ψ (GradedCompletion.component k x) :=
  ⟨_, fun x k => by rw [extendStrands, mapHom, component_map]⟩

theorem pullStrands_eq_map {m' : ℕ} (f : Fin m' → Fin m) :
    ∃ ψ : ChordSum R m →ₐ[R] ChordSum R m', ∀ x k,
      GradedCompletion.component k (pullStrands f x) = ψ (GradedCompletion.component k x) :=
  ⟨_, fun x k => by rw [pullStrands, mapHom, component_map]⟩

theorem extendStrands_singleChord (ι : Fin m ↪ Fin n) (i j : Fin m) :
    GradedCompletion.component 1 (extendStrands ι (singleChord (R := R) i j)) =
      GradedCompletion.component 1 (singleChord (ι i) (ι j)) := by
  rw [← lof_component, ← lof_component, component_extendStrands, component_singleChord,
    component_singleChord, FramedChordSpace.extendStrands_ofDiagram,
    ChordDiagram.extendStrands_mk]
  refine congrArg _ (congrArg _ (congrArg _ (ChordWord.ext (funext fun c => ?_))))
  rcases c with c | c
  · exact c.elim0
  by_cases hc : ∃ s, ι s = c
  · obtain ⟨s, rfl⟩ := hc
    simp [ChordWord.extendStrands, ChordWord.extendWord, ChordWord.singleChord,
      ι.injective.extend_apply]
  · have h1 : c ≠ ι i := fun h => hc ⟨i, h.symm⟩
    have h2 : c ≠ ι j := fun h => hc ⟨j, h.symm⟩
    simp [ChordWord.extendStrands, ChordWord.extendWord, ChordWord.singleChord,
      Function.extend_apply' _ _ _ hc, h1, h2]

theorem ends_singleChord (i j : Fin m) :
    (ChordWord.ends (ChordWord.singleChord i j).word).Perm [(i, 0), (j, 0)] := by
  refine List.perm_iff_count.2 fun ⟨s, a⟩ => ?_
  obtain rfl := Subsingleton.elim a 0
  rw [ChordWord.ends, List.count_flatMap, Function.comp_def]
  have hc : ∀ t : Fin m, (((ChordWord.singleChord i j).word (.inr t)).map fun a => (t, a)).count
      (s, 0) = if t = s then (if t = i then 1 else 0) + (if t = j then 1 else 0) else 0 := by
    intro t
    simp only [ChordWord.singleChord, Sum.elim_inr, List.map_append, List.count_append]
    split_ifs <;> simp_all
  simp only [hc, ← Fin.sum_univ_def, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, and_true]
  split_ifs <;> omega

theorem sum_liftEnds_pair (f : Fin n → Fin m) {s t : Fin m} (h : s ≠ t) :
    ((liftEnds f [(s, (0 : Fin 1)), (t, 0)]).map fun v =>
      ChordWord.classOf R 1 (Sum.elim (fun c => c.elim0) v :
        (Skeleton.strands n).Component → List (Fin 1))).sum =
      ∑ a with f a = s, ∑ b with f b = t,
        FramedChordSpace.ofDiagram R (.mk (ChordWord.singleChord a b)) := by
  simp only [liftEnds, Multiset.singleton_bind, Multiset.bind_map, Multiset.map_bind,
    Multiset.sum_bind, Multiset.map_map, Function.comp_def, Finset.sum_map_val]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have hab : a ≠ b := fun e => h (by rw [← ha, ← hb, e])
  rw [← ChordWord.classOf_word_fin]
  refine congrArg _ (funext fun c => ?_)
  rcases c with c | c
  · exact c.elim0
  by_cases h1 : c = a
  · subst h1
    simp [ChordWord.singleChord, hab]
  · by_cases h2 : c = b
    · subst h2
      simp [ChordWord.singleChord, h1]
    · simp [ChordWord.singleChord, h1, h2]

theorem pullStrands_singleChord (f : Fin n → Fin m) {i j : Fin m} (h : i ≠ j) :
    GradedCompletion.component 1 (pullStrands f (singleChord (R := R) i j)) =
      ∑ a with f a = i, ∑ b with f b = j,
        GradedCompletion.component 1 (singleChord a b) := by
  simp only [← lof_component, component_pullStrands, component_singleChord,
    FramedChordSpace.pullStrands_ofDiagram, ← map_sum]
  refine congrArg _ ?_
  rw [ChordDiagram.pullSum_mk, ChordWord.lifts, Multiset.map_map, Function.comp_def]
  have hp := ends_singleChord i j
  rcases hl : ChordWord.ends (ChordWord.singleChord i j).word with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  all_goals rw [hl] at hp
  all_goals have hlen := hp.length_eq
  all_goals simp at hlen
  have hx : x ∈ [(i, (0 : Fin 1)), (j, 0)] := hp.subset List.mem_cons_self
  have hnd := hp.nodup_iff.2 (by simp [h])
  have hy : y ∈ [(i, (0 : Fin 1)), (j, 0)] := hp.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
    List.nodup_nil, and_true] at hnd
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hnd
  · exact sum_liftEnds_pair f h
  · rw [sum_liftEnds_pair f h.symm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      FramedChordSpace.singleChord_comm b a
  · exact absurd rfl hnd

end ChordSeries

/-- Moving strands along an embedding agrees on horizontal series with the strand map of its
partial inverse. -/
theorem extendStrands_toChordSeries (ι : Fin m ↪ Fin n) (f : Fin n → Option (Fin m))
    (hf : ∀ a i, f a = some i ↔ ι i = a) (x : gradedCompletion (degree R m)) :
    ChordSeries.extendStrands ι (toChordSeries x) = toChordSeries (strandMapSeries f x) := by
  refine map_toChordSeries _ (ChordSeries.extendStrands_eq_map ι) f (fun i j _ => ?_) x
  have hs : ∀ i, Finset.univ.filter (fun a => f a = some i) = {ι i} := fun i => by
    ext a; simp [hf, eq_comm]
  rw [ChordSeries.extendStrands_singleChord, hs, hs, Finset.sum_singleton, Finset.sum_singleton]

/-- Pulling back along a map of strands agrees on horizontal series with the strand map. -/
theorem pullStrands_toChordSeries (f : Fin n → Fin m) (g : Fin n → Option (Fin m))
    (hg : ∀ a, g a = some (f a)) (x : gradedCompletion (degree R m)) :
    ChordSeries.pullStrands f (toChordSeries x) = toChordSeries (strandMapSeries g x) := by
  refine map_toChordSeries _ (ChordSeries.pullStrands_eq_map f) g (fun i j h => ?_) x
  rw [ChordSeries.pullStrands_singleChord f h]
  simp only [hg, Option.some.injEq]

theorem component_onThreeStrands (Φ : FreeSeries R (Fin 2)) (k : ℕ) :
    GradedCompletion.component k (onThreeStrands Φ) =
      FreeAlgebra.lift R ![chord 0 1, chord 1 2] (GradedCompletion.component k Φ) := by
  refine FreeSeries.component_subst_homogeneous _ _ _ (fun i k => ?_) Φ k
  fin_cases i <;> simp [chordSeries]

theorem toChordSeries_chordSeries (i j : Fin m) (h : i ≠ j) :
    toChordSeries (chordSeries (R := R) i j) = ChordSeries.singleChord i j := by
  refine GradedCompletion.ext fun k => ?_
  rw [toChordSeries, component_map, chordSeries, component_of]
  split_ifs with hk
  · subst hk
    rw [toChordAlgebra, lift_chord, horizontalChord, ChordSeries.chordFamily, if_neg h]
  · rw [map_zero, ← ChordSeries.lof_component, ChordSeries.component_singleChord_of_ne _ _ hk,
      map_zero]

theorem toChordSeries_onThreeStrands (Φ : FreeSeries R (Fin 2)) :
    toChordSeries (onThreeStrands Φ) =
      FreeSeries.subst ![ChordSeries.singleChord 0 1, ChordSeries.singleChord 1 2]
        (fun i => by fin_cases i <;> simp [ChordSeries.component_zero_singleChord]) Φ := by
  refine GradedCompletion.ext fun k => ?_
  rw [FreeSeries.component_subst_homogeneous _ _
    ![horizontalChord 0 1, horizontalChord 1 2] (fun i k => ?_) Φ k, toChordSeries, component_map,
    component_onThreeStrands, ← AlgHom.comp_apply]
  · refine AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun i => ?_)) _
    fin_cases i <;> simp [toChordAlgebra]
  · fin_cases i <;>
    · simp only [horizontalChord, ChordSeries.chordFamily]
      split_ifs with hk <;> simp_all [← ChordSeries.lof_component,
        ChordSeries.component_singleChord_of_ne]

/-- A homogeneous part of a series at values vanishing off the letter `i` is a multiple of the
power of the value at `i`, by the coefficient of the power of `i`. -/
theorem lift_component_singleLetter {X : Type*} [Fintype X] [DecidableEq X] {B : Type*} [Semiring B]
    [Algebra R B] (i : X) (c : B) (Φ : FreeSeries R X) (k : ℕ) :
    FreeAlgebra.lift R (fun j => if j = i then c else 0) (GradedCompletion.component k Φ) =
      FreeSeries.coeff (List.replicate k i) Φ • c ^ k := by
  rw [FreeSeries.component_eq_sum, map_sum, Finset.sum_eq_single (fun _ => i)]
  · simp [FreeSeries.wordProd, List.map_replicate]
  · intro f _ hf
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hf
    rw [map_smul, FreeSeries.wordProd, map_list_prod, List.prod_eq_zero, smul_zero]
    simp only [List.map_map, List.mem_map, List.mem_ofFn]
    exact ⟨f a, ⟨a, rfl⟩, by simp [ha]⟩
  · simp

variable [Algebra ℚ R]

/-- In a group-like series without linear terms no power of a single letter occurs. -/
theorem coeff_replicate_eq_zero {X : Type*} [Fintype X] [DecidableEq X] {Φ : FreeSeries R X}
    (h : FreeSeries.IsGroupLike Φ) (i : X) (h1 : FreeSeries.coeff [i] Φ = 0) :
    ∀ k, k ≠ 0 → FreeSeries.coeff (List.replicate k i) Φ = 0 := by
  set c : ℕ → R := fun k => FreeSeries.coeff (List.replicate k i) Φ with hc
  have h0 : c 0 = 1 := by
    have := lift_component_singleLetter (R := R) i (1 : R) Φ 0
    rw [h.1, map_one] at this
    simpa [hc] using this.symm
  have rel : ∀ k, c k * 2 ^ k = ∑ p ∈ Finset.antidiagonal k, c p.1 * c p.2 := by
    intro k
    let ρ : FreeAlgebra R X →ₐ[R] R := FreeAlgebra.lift R fun j => if j = i then 1 else 0
    have e := congrArg (Algebra.TensorProduct.lift ρ ρ fun _ _ => Commute.all _ _) (h.2 k)
    have hΔ : (Algebra.TensorProduct.lift ρ ρ fun _ _ => Commute.all _ _).comp
        FreeSeries.freeCoproduct = FreeAlgebra.lift R fun j => if j = i then (2 : R) else 0 := by
      refine FreeAlgebra.hom_ext (funext fun j => ?_)
      simp [FreeSeries.freeCoproduct, ρ]
      split_ifs <;> norm_num
    rw [← AlgHom.comp_apply, hΔ, lift_component_singleLetter, map_sum] at e
    simpa [ρ, lift_component_singleLetter, hc] using e
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k, hk with
    | 1, _ => exact h1
    | k + 2, _ =>
      have e := rel (k + 2)
      rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', h0,
        Finset.sum_eq_zero fun p hp => ?_] at e
      swap
      · rw [Finset.mem_antidiagonal] at hp
        rw [show c (p.1 + 1) = 0 from ih _ (by omega) (by omega), zero_mul]
      have hu : IsUnit ((2 : R) ^ (k + 2) - 2) := by
        have hq : (2 : ℚ) ^ (k + 2) - 2 ≠ 0 := by
          have : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          rw [pow_add]; linarith
        simpa [map_sub, map_pow, map_ofNat] using
          (isUnit_iff_ne_zero.2 hq).map (algebraMap ℚ R)
      refine (hu.mul_left_eq_zero).1 ?_
      linear_combination e

/-- Every associator has no linear term. -/
theorem IsDrinfeldSeries.linear_eq_zero {Φ : FreeSeries R (Fin 2)} (h : IsDrinfeldSeries Φ) :
    FreeSeries.coeff [0] Φ = 0 ∧ FreeSeries.coeff [1] Φ = 0 := by
  have hm : ∀ (k : ℕ) (f : Fin k → Option (Fin 3)),
      GradedCompletion.component 0 (strandMapSeries f (onThreeStrands Φ)) = 1 := fun k f => by
    rw [strandMapSeries, component_map, component_onThreeStrands, h.isGroupLike.1, map_one,
      map_one]
  have h1 : GradedCompletion.component 1 Φ = FreeSeries.coeff [0] Φ • FreeAlgebra.ι R 0 +
      FreeSeries.coeff [1] Φ • FreeAlgebra.ι R 1 := by
    rw [FreeSeries.component_eq_sum, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two]
    simp [FreeSeries.wordProd, Equiv.funUnique, uniqueElim]
  have H := congrArg (GradedCompletion.component 1) h.pentagon
  rw [pentagonLeft, pentagonRight] at H
  rw [component_one_mul_eq_add (component_zero_mul_eq_one (hm _ _) (hm _ _)) (hm _ _),
    component_one_mul_eq_add (hm _ _) (hm _ _), component_one_mul_eq_add (hm _ _) (hm _ _)] at H
  simp only [strandMapSeries, component_map, component_onThreeStrands, h1, map_add, map_smul,
    FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one, strandMap_chord,
    blockChord] at H
  have hA := congrArg (lift (countPair (K := R) (0 : Fin 4) 1) (isFamily_countPair _ _)) H
  have hB := congrArg (lift (countPair (K := R) (2 : Fin 4) 3) (isFamily_countPair _ _)) H
  simp [Finset.sum_filter, Fin.sum_univ_four, countPair] at hA hB
  exact ⟨hA, hB⟩

theorem deleteStrand_onThreeStrands {Φ : FreeSeries R (Fin 2)} (h : IsDrinfeldSeries Φ)
    (i : Fin 3) :
    strandMapSeries (fun a => some (i.succAbove a)) (onThreeStrands Φ) =
      (1 : gradedCompletion (degree R 2)) := by
  obtain ⟨hA, hB⟩ := IsDrinfeldSeries.linear_eq_zero h
  refine GradedCompletion.ext fun k => ?_
  rw [strandMapSeries, component_map, component_onThreeStrands, component_one]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [h.isGroupLike.1, map_one, map_one, if_pos rfl]
  rw [if_neg hk, ← AlgHom.comp_apply]
  have key : ∀ (l : Fin 2) (c : HorizontalChordAlgebra R 2),
      (strandMap fun a => some (i.succAbove a)).comp
          (FreeAlgebra.lift R ![chord 0 1, chord 1 2]) =
        FreeAlgebra.lift R (fun j => if j = l then c else 0) →
      ((strandMap fun a => some (i.succAbove a)).comp
          (FreeAlgebra.lift R ![chord 0 1, chord 1 2]))
        (GradedCompletion.component k Φ) = 0 := fun l c e => by
    rw [e, lift_component_singleLetter, coeff_replicate_eq_zero h.isGroupLike l
      (by fin_cases l <;> assumption) k hk, zero_smul]
  fin_cases i
  · refine key 1 (chord 0 1) (FreeAlgebra.hom_ext (funext fun j => ?_))
    fin_cases j <;> simp +decide [blockChord, Finset.sum_filter, Fin.sum_univ_two]
  · refine key 0 0 (FreeAlgebra.hom_ext (funext fun j => ?_))
    fin_cases j <;> simp +decide [blockChord, Finset.sum_filter, Fin.sum_univ_two]
  · refine key 0 (chord 0 1) (FreeAlgebra.hom_ext (funext fun j => ?_))
    fin_cases j <;> simp +decide [blockChord, Finset.sum_filter, Fin.sum_univ_two]

theorem toChordSeries_expHalf {k : ℕ} (t : gradedCompletion (degree R k))
    (ht : GradedCompletion.component 0 t = 0) :
    toChordSeries (expHalf t ht) =
      GradedCompletion.exp (algebraMap ℚ R (1 / 2) • toChordSeries t)
        (by rw [map_smul, toChordSeries, component_map, ht, map_zero]; exact smul_zero _) := by
  refine (map_evalSeries toChordAlgebra toChordAlgebra_mem _ _ _).trans ?_
  exact evalSeries_congr ((toChordSeries (R := R) (m := k)).toLinearMap.map_smul _ _) _ _

theorem toChordSeries_expHalf_chord (i j : Fin m) (h : i ≠ j)
    (ht : GradedCompletion.component 0 (chordSeries (R := R) i j) = 0) :
    toChordSeries (expHalf (chordSeries i j) ht) = ChordSeries.expHalfChord i j := by
  rw [toChordSeries_expHalf]
  exact exp_congr (by rw [toChordSeries_chordSeries i j h]) _

/-- A Drinfeld series, evaluated at the chords between neighbouring strands, is an associator in
the algebra of chord diagrams. -/
theorem IsDrinfeldSeries.isAssociator {Φ : FreeSeries R (Fin 2)} (h : IsDrinfeldSeries Φ) :
    IsAssociator (toChordSeries (onThreeStrands Φ)) := by
  have hσ : ∀ (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Option (Fin 3)),
      (∀ a i, f a = some i ↔ σ i = a) → ∀ x : gradedCompletion (degree R 3),
      ChordSeries.permuteStrands σ (toChordSeries x) = toChordSeries (strandMapSeries f x) :=
    fun σ f hf x => extendStrands_toChordSeries σ.toEmbedding f hf x
  refine .of_hexagon (fun i => ?_) ⟨?_, ?_⟩ ?_ ?_
  · rw [ChordSeries.deleteStrand, pullStrands_toChordSeries _ _ (fun _ => rfl),
      deleteStrand_onThreeStrands h i, map_one]
  · rw [hσ _ ![some 2, some 1, some 0] (by decide), ← map_mul, h.skew, map_one]
  · rw [hσ _ ![some 2, some 1, some 0] (by decide), ← map_mul, h.2.2.1, map_one]
  · simp only [ChordSeries.SatisfiesPentagon, ChordSeries.pentagonLeft, ChordSeries.pentagonRight,
      ChordSeries.idTensor, ChordSeries.tensorId, ChordSeries.doubleStrand]
    rw [extendStrands_toChordSeries _ ![none, some 0, some 1, some 2] (by decide),
      extendStrands_toChordSeries _ ![some 0, some 1, some 2, none] (by decide),
      pullStrands_toChordSeries _ ![some 0, some 1, some 1, some 2] (by decide),
      pullStrands_toChordSeries _ ![some 0, some 1, some 2, some 2] (by decide),
      pullStrands_toChordSeries _ ![some 0, some 0, some 1, some 2] (by decide),
      ← map_mul, ← map_mul, ← map_mul]
    exact congrArg toChordSeries h.pentagon
  · have hR : ChordSeries.doubleStrand 1 (ChordSeries.expHalfChord (R := R) (0 : Fin 2) 1) =
        toChordSeries (expHalf (chordSeries (0 : Fin 3) 1 + chordSeries 0 2)
          (by simp [chordSeries])) := by
      rw [← toChordSeries_expHalf_chord 0 1 (by decide) (by simp [chordSeries]),
        ChordSeries.doubleStrand,
        pullStrands_toChordSeries _ ![some 0, some 1, some 1] (by decide)]
      refine congrArg toChordSeries ?_
      rw [expHalf, GradedCompletion.exp, strandMapSeries, map_evalSeries, expHalf,
        GradedCompletion.exp]
      refine evalSeries_congr ?_ _ _
      rw [map_smul]
      refine congrArg _ (GradedCompletion.ext fun k => ?_)
      simp only [chordSeries, component_map, component_of, map_add]
      split_ifs <;> simp [blockChord, Finset.sum_filter, Fin.sum_univ_three]
    rw [ChordSeries.SatisfiesHexagon, ChordSeries.hexagonLeft, ChordSeries.hexagonRight, hR,
      ← toChordSeries_expHalf_chord 0 2 (by decide) (by simp [chordSeries]),
      ← toChordSeries_expHalf_chord 0 1 (by decide) (by simp [chordSeries]),
      hσ _ ![some 2, some 0, some 1] (by decide), hσ _ ![some 1, some 0, some 2] (by decide),
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg toChordSeries h.hexagon

/-- The associator of Knizhnik and Zamolodchikov is the image of its horizontal series. -/
theorem kzAssociator_eq : kzAssociator = toChordSeries (onThreeStrands kzSeries) :=
  (toChordSeries_onThreeStrands kzSeries).symm

end Canon.FiniteType

end
