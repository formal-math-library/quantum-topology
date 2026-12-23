/-
The closing of the model of the hierarchical middle.
-/
import Canon.Lemmas.StrandChord.ClosedPlat.InsertTangle
import Canon.Lemmas.StrandChord.ClosuresBeads
import Canon.Lemmas.StrandChord.CoilIdentity
import Canon.Lemmas.StrandChord.MarkovValue
import Canon.Lemmas.StrandChord.TwistAssociator

/-!
# An element between the regularised nesting and its inverse

The regularised image of the nesting, times an element on the ascending strands, carries an
element on these strands to an element that closes, with every strand its own circle, like the
element itself times the inverse zigzag cabled on all strands times one zigzag on each strand.

* `StrandChord.ClosedPlat.exp_mul_pull_firstPlaces_mul`: regularising factors on the first
  places.
* `StrandChord.ClosedPlat.closures_relabel`: renaming the strands.
* `StrandChord.ClosedPlat.closures_conj_beads`: conjugation is not seen beside the beads.
* `StrandChord.ClosedPlat.nestCloseC_regularised_nest`: the regularised nesting.
-/

namespace StrandChord

open ChordDiagram

namespace ClosedPlat

open Plat CompletedChordAlgebra GradedCompletion SlicedPlat SemidirectProduct Finset

variable {R : Type*} [CommRing R] {N n : ℕ}

/-- The sum of the chords below a place among the first places. -/
theorem pull_firstPlaces_chordSum (hN : n ≤ N) (k : Fin n) :
    ChordAlgebra.pull R (firstPlaces N n) (ChordAlgebra.chordSum R k) =
      ChordAlgebra.chordSum R (Fin.castLE hN k) := by
  have hfil : ∀ a : Fin n,
      univ.filter (fun x => firstPlaces N n x = some a) = {Fin.castLE hN a} := by
    intro a
    ext x
    rw [mem_singleton, mem_filter, Fin.ext_iff, Fin.val_castLE, firstPlaces]
    have := a.isLt
    split_ifs with hx <;> simp [Fin.ext_iff]
    omega
  have hset : univ.filter (· < Fin.castLE hN k) =
      (univ.filter (· < k)).map (Fin.castLEEmb hN) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hx
      exact ⟨⟨x, lt_trans (Fin.lt_def.1 hx) k.isLt⟩, Fin.lt_def.1 hx, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact Fin.lt_def.2 ha
  unfold ChordAlgebra.chordSum
  rw [map_sum, hset, sum_map]
  refine sum_congr rfl fun i hi => ?_
  rw [ChordAlgebra.pull_of_chord R _ (mem_filter.1 hi).2.ne, hfil, hfil, sum_singleton,
    sum_singleton]
  rfl

variable [Algebra ℚ R]

/-- **Regularising factors on the first places.**  The factors of the other places commute with
an element on the first places. -/
theorem exp_mul_pull_firstPlaces_mul (hN : n ≤ N) (a : Fin N → R)
    (W : CompletedChordAlgebra R (Fin n)) :
    exp (∑ j, a j • CompletedChordAlgebra.chordSum R j) *
        CompletedChordAlgebra.pull R (firstPlaces N n) W *
          exp (∑ j, (-a j) • CompletedChordAlgebra.chordSum R j) =
      CompletedChordAlgebra.pull R (firstPlaces N n)
        (exp (∑ k, a (Fin.castLE hN k) • CompletedChordAlgebra.chordSum R k) * W *
          exp (∑ k, (-a (Fin.castLE hN k)) • CompletedChordAlgebra.chordSum R k)) := by
  set lo : Fin N → R := fun j => if (j : ℕ) < n then a j else 0 with hlo
  set hi : Fin N → R := fun j => if (j : ℕ) < n then 0 else a j with hhi
  have hadd : a = fun j => lo j + hi j := funext fun j => by
    simp only [hlo, hhi]
    split_ifs <;> simp
  have hsmall : ∀ b : Fin N → R,
      exp (∑ j : Fin N, (if (j : ℕ) < n then b j else 0) • CompletedChordAlgebra.chordSum R j) =
        CompletedChordAlgebra.pull R (firstPlaces N n)
          (exp (∑ k, b (Fin.castLE hN k) • CompletedChordAlgebra.chordSum R k)) := by
    intro b
    rw [pull_exp]
    refine congrArg exp (GradedCompletion.ext fun d => ?_)
    rw [component_pull, component_sum_smul_chordSum, component_sum_smul_chordSum]
    split_ifs
    · rw [map_sum]
      refine (Fintype.sum_of_injective (Fin.castLE hN) (Fin.castLE_injective hN) _ _
        (fun j hj => ?_) fun k => ?_).symm
      · rw [if_neg fun hlt => hj ⟨⟨j, hlt⟩, Fin.ext rfl⟩, zero_smul]
      · rw [map_smul, pull_firstPlaces_chordSum hN, if_pos (show (Fin.castLE hN k : ℕ) < n
          from k.isLt)]
    · rw [map_zero]
  have hcomm : ∀ X, Commute (exp (∑ j, hi j • CompletedChordAlgebra.chordSum R j))
      (CompletedChordAlgebra.pull R (firstPlaces N n) X) := by
    intro X
    refine commute_exp_left (by rw [component_sum_smul_chordSum, if_neg zero_ne_one]) ?_
    refine commute_of_forall_component fun p q => ?_
    rw [component_sum_smul_chordSum, component_pull]
    split_ifs
    · refine Commute.sum_left _ _ _ fun j _ => ?_
      by_cases hj : (j : ℕ) < n
      · rw [hhi]
        simp only [if_pos hj, zero_smul]
        exact Commute.zero_left _
      · refine (ChordAlgebra.commute_chordSum_pull R j _ (fun x hx => ?_) _).smul_left _
        unfold firstPlaces at hx
        split_ifs at hx with hxn
        · exact Fin.lt_def.2 (lt_of_lt_of_le hxn (not_lt.1 hj))
        · exact absurd rfl hx
    · exact Commute.zero_left _
  have e1 : exp (∑ j, a j • CompletedChordAlgebra.chordSum R j) =
      CompletedChordAlgebra.pull R (firstPlaces N n)
          (exp (∑ k, a (Fin.castLE hN k) • CompletedChordAlgebra.chordSum R k)) *
        exp (∑ j, hi j • CompletedChordAlgebra.chordSum R j) := by
    conv_lhs => rw [hadd]
    rw [exp_sum_add_smul_chordSum, hlo, hsmall]
  have e2 : exp (∑ j, (-a j) • CompletedChordAlgebra.chordSum R j) =
      exp (∑ j, (-hi j) • CompletedChordAlgebra.chordSum R j) *
        CompletedChordAlgebra.pull R (firstPlaces N n)
          (exp (∑ k, (-a (Fin.castLE hN k)) • CompletedChordAlgebra.chordSum R k)) := by
    have : (fun j => -a j) = fun j => -hi j + if (j : ℕ) < n then -a j else 0 := funext fun j => by
      simp only [hhi]
      split_ifs <;> simp
    simp only [funext_iff] at this
    rw [show (∑ j, (-a j) • CompletedChordAlgebra.chordSum R j) =
        ∑ j, (-hi j + if (j : ℕ) < n then -a j else 0) • CompletedChordAlgebra.chordSum R j from
      sum_congr rfl fun j _ => by rw [← this j], exp_sum_add_smul_chordSum, hsmall]
  have hcancel : exp (∑ j, hi j • CompletedChordAlgebra.chordSum R j) *
      exp (∑ j, (-hi j) • CompletedChordAlgebra.chordSum R j) = 1 := by
    rw [← exp_sum_add_smul_chordSum]
    simp [exp_zero]
  rw [e1, e2, map_mul, map_mul, mul_assoc (CompletedChordAlgebra.pull R (firstPlaces N n) _)
    (exp (∑ j, hi j • _)), (hcomm W).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (exp (∑ j, hi j • _)), hcancel, one_mul]

omit [Algebra ℚ R] in
/-- **Renaming the strands** that close to their own circles. -/
theorem closures_relabel (ν : Equiv.Perm (Fin n)) (X : CompletedChordAlgebra R (Fin n)) (d : ℕ) :
    ChordAlgebra.closures R ν (fun i => [ν.symm i])
        (component (ChordAlgebra.degreePart R (Fin n)) d
          (CompletedChordAlgebra.pull R (fun k => some (ν k)) X)) =
      ChordAlgebra.closures R (id : Fin n → Fin n) (fun i => [i])
        (component (ChordAlgebra.degreePart R (Fin n)) d X) := by
  have hp : Function.Injective fun i : Fin n => (ν.symm i, 0) := fun a b hab =>
    ν.symm.injective (Prod.mk.inj hab).1
  rw [← glue_eq_pull (e := fun i => ν.symm i) (fun k i => by
      rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]) 0 X, component_glue,
    ChordAlgebra.closures_glue_flatMap R (fun s i => by simp [Equiv.eq_symm_apply])
      (fun i => List.nodup_singleton _) hp _ (fun c => [ν c])
      (fun a c => by simp [Equiv.symm_apply_eq])
      (fun c => List.pairwise_singleton _ _)]
  simp only [Equiv.apply_symm_apply, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [ChordAlgebra.glue_self R (fun _ => 0)]
  rfl

omit [Algebra ℚ R] in
/-- **Conjugation is not seen beside the beads.** -/
theorem closures_conj_beads (x x' y : CompletedChordAlgebra R (Fin n)) (hx : x' * x = 1)
    (c b : CompletedChordAlgebra R (Fin 1)) (ν : Equiv.Perm (Fin n)) (d : ℕ) :
    ChordAlgebra.closures R ν (fun i => [ν.symm i])
        (component (ChordAlgebra.degreePart R (Fin n)) d
          (x * CompletedChordAlgebra.pull R (fun k => some (ν k)) y * x' *
            (CompletedChordAlgebra.pull R (fun _ => some 0) c *
              (List.ofFn fun s : Fin n =>
                CompletedChordAlgebra.pull R (beadOn s) b).prod))) =
      ChordAlgebra.closures R (id : Fin n → Fin n) (fun i => [i])
        (component (ChordAlgebra.degreePart R (Fin n)) d
          (y * (CompletedChordAlgebra.pull R (fun _ => some 0) c *
              (List.ofFn fun s : Fin n =>
                CompletedChordAlgebra.pull R (beadOn s) b).prod))) := by
  set C := CompletedChordAlgebra.pull R (fun _ : Fin n => some (0 : Fin 1)) c with hC
  have hlν : ∀ s i : Fin n, s ∈ [ν.symm i] ↔ ν s = i := fun s i => by
    simp [Equiv.eq_symm_apply]
  have hl : ∀ s i : Fin n, s ∈ [i] ↔ id s = i := fun s i => by simp
  obtain ⟨G, hG⟩ := ChordAlgebra.exists_series_closures R (id : Fin n → Fin n) (fun i => [i])
    (y * C)
  have hcyc : ∀ (u v : CompletedChordAlgebra R (Fin n)) (e : ℕ),
      ChordAlgebra.closures R (id : Fin n → Fin n) (fun i => [i])
          (component (ChordAlgebra.degreePart R (Fin n)) e (u * v)) =
        ChordAlgebra.closures R (id : Fin n → Fin n) (fun i => [i])
          (component (ChordAlgebra.degreePart R (Fin n)) e (v * u)) := by
    intro u v e
    rw [GradedCompletion.component_mul, GradedCompletion.component_mul, map_sum, map_sum,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact sum_congr rfl fun q _ => ChordAlgebra.closures_mul_comm _ _
  set P := CompletedChordAlgebra.pull R (fun k : Fin n => some (ν.symm k)) with hP
  have hPP : ∀ z, CompletedChordAlgebra.pull R (fun k : Fin n => some (ν k)) (P z) = z := by
    intro z
    rw [hP, CompletedChordAlgebra.pull_pull]
    simpa using pull_some R z
  have hG' : ∀ e, (G e : Space R n) = ChordAlgebra.closures R ν (fun i => [ν.symm i])
      (component (ChordAlgebra.degreePart R (Fin n)) e
        (x * CompletedChordAlgebra.pull R (fun k => some (ν k)) y * x' * C)) := by
    intro e
    have hPy : P (CompletedChordAlgebra.pull R (fun k => some (ν k)) y) = y := by
      rw [hP, CompletedChordAlgebra.pull_pull]
      simpa using pull_some R y
    have hPC : P C = C := by
      rw [hP, hC, CompletedChordAlgebra.pull_pull]
      rfl
    rw [hG, ← hPP (x * _ * x' * C), closures_relabel, map_mul P, map_mul P, map_mul P, hPy, hPC,
      mul_assoc (P x * y), (CompletedChordAlgebra.commute_pull_const R 0 c (P x')).symm.eq,
      ← mul_assoc, mul_assoc (P x) y C]
    refine Eq.trans ?_ (hcyc _ _ _).symm
    rw [← mul_assoc (P x'), ← map_mul, hx, map_one, one_mul]
  rw [← mul_assoc _ C, ← mul_assoc y C, show (List.ofFn fun s : Fin n => CompletedChordAlgebra.pull R (beadOn s) b) =
      (List.finRange n).map fun s => CompletedChordAlgebra.pull R (beadOn s) b from
      List.ofFn_eq_map, closures_component_mul_prod_beadOn R hlν (fun i => List.nodup_singleton _)
      b _ _ G hG' d, closures_component_mul_prod_beadOn R hl (fun i => List.nodup_singleton _)
      b _ _ G hG d, Space.Completed.foldr_connectedSum_eq_pow,
    Space.Completed.foldr_connectedSum_eq_pow]
  refine congrArg (fun f => ((List.finRange n).foldr f G d : Space R n)) (funext fun i =>
    funext fun Y => ?_)
  congr 2
  have hone : ∀ (f : Equiv.Perm (Fin n)),
      (List.finRange n).countP (fun s => decide (f s = i)) = 1 := by
    intro f
    rw [List.countP_congr (q := fun s => s == f.symm i) (fun s _ => by
      simp [Equiv.eq_symm_apply]), ← List.count_eq_countP]
    exact List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange _)
  rw [hone ν]
  exact congrArg (circleClosure R b ^ ·) (hone (Equiv.refl _)).symm

open SemidirectProduct in
/-- **An element between the regularised nesting and its inverse.**  Times the series `E` on
the ascending strands, the regularised image of the nesting carries `y` on these strands to an
element that closes like `y` times the inverse zigzag on all strands and a zigzag on each. -/
theorem nestCloseC_regularised_nest {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) (ν : Equiv.Perm (Fin n)) (lam : Fin (2 * n) → R)
    {E : CompletedChordAlgebra R (Fin n)}
    (hE : component (ChordAlgebra.degreePart R (Fin n)) 0 E = 1)
    {y : CompletedChordAlgebra R (Fin n)}
    (hy : component (ChordAlgebra.degreePart R (Fin n)) 0 y = 1)
    {V : CompletedChordAlgebra R (Fin (2 * n))}
    (hV : V = exp (∑ j, lam j • CompletedChordAlgebra.chordSum R j) *
      (braidRep h (2 * n) (nestBraid (2 * n) n)).left.val *
      permute R (braidRep h (2 * n) (nestBraid (2 * n) n)).right
        (exp (∑ j, (-lam j) • CompletedChordAlgebra.chordSum R j)) *
      CompletedChordAlgebra.pull R (evenPlaces n) E) (d : ℕ) :
    (nestCloseC R n ν (V * CompletedChordAlgebra.pull R (evenPlaces n)
        (CompletedChordAlgebra.pull R (fun k => some (ν k)) y) * Ring.inverse V) d :
          ReducedSpace R n) =
      Space.toReduced R n (ChordAlgebra.closures R (id : Fin n → Fin n) (fun i => [i])
        (component (ChordAlgebra.degreePart R (Fin n)) d
          (y * (CompletedChordAlgebra.pull R (fun _ => some 0) (Ring.inverse (zigzag R Φ)) *
            (List.ofFn fun s : Fin n =>
              CompletedChordAlgebra.pull R (beadOn s) (zigzag R Φ)).prod)))) := by
  set Q := braidRep h (2 * n) (nestBraid (2 * n) n) with hQ
  set τ := Q.right with hτ
  set D := exp (∑ j, lam j • CompletedChordAlgebra.chordSum R j) with hD
  set D' := exp (∑ j, (-lam j) • CompletedChordAlgebra.chordSum R j) with hD'
  have hDD : D * D' = 1 ∧ D' * D = 1 := by
    constructor <;> · rw [hD, hD', ← exp_sum_add_smul_chordSum]; simp [exp_zero]
  set a : Fin n → R := fun k => -lam (Fin.castLE (by omega) k)
  set A := exp (∑ k, a k • CompletedChordAlgebra.chordSum R k) with hA
  set A' := exp (∑ k, (-a k) • CompletedChordAlgebra.chordSum R k) with hA'
  have hAA : A' * A = 1 := by
    rw [hA, hA', ← exp_sum_add_smul_chordSum]; simp [exp_zero]
  have hEu := isUnit_of_component_zero_eq_one E hE
  set G := CompletedChordAlgebra.pull R (fun k : Fin n => some (ν k)) y with hG
  have hG0 : component (ChordAlgebra.degreePart R (Fin n)) 0 G = 1 := by
    rw [hG, component_pull, hy, map_one]
  -- the inverse of the regularised nesting
  have hVinv : Ring.inverse V = CompletedChordAlgebra.pull R (evenPlaces n) (Ring.inverse E) *
      (permute R τ D * Q.left⁻¹.val * D') := by
    set W := CompletedChordAlgebra.pull R (evenPlaces n) (Ring.inverse E) *
      (permute R τ D * Q.left⁻¹.val * D') with hW
    have hmul : V * W = 1 := by
      rw [hV, hW]
      simp only [mul_assoc]
      rw [← mul_assoc (CompletedChordAlgebra.pull R (evenPlaces n) E), ← map_mul,
        Ring.mul_inverse_cancel _ hEu, map_one, one_mul, ← mul_assoc (permute R τ D'), ← map_mul,
        hDD.2, map_one, one_mul, ← mul_assoc Q.left.val, Units.mul_inv, one_mul, hDD.1]
    have hVu : IsUnit V := by
      refine isUnit_of_component_zero_eq_one V ?_
      rw [hV]
      simp only [component_mul, Finset.Nat.antidiagonal_zero, sum_singleton]
      rw [hD, hD', component_zero_exp,
        StrandChord.BraidRep.component_zero_val_left_braidRep h]
      unfold permute
      rw [component_pull, component_pull, component_zero_exp, hE]
      simp
    rw [← mul_one (Ring.inverse V), ← hmul, ← mul_assoc, Ring.inverse_mul_cancel _ hVu, one_mul]
  -- the middle as an element on the first places
  have hfirst : ∀ c, evenPlaces n c = firstPlaces (2 * n) n (τ.symm c) := by
    intro c
    have hτe : τ = nestPerm (2 * n) n := by
      rw [hτ, hQ, ← right_nestImage h n]
      rw [nestImage_eq h le_rfl, mul_right, right_inl, right_inr, one_mul]
    set e := τ.symm c with he
    have hv : c.val = (nestPerm (2 * n) n e).val := by rw [← hτe, he, Equiv.apply_symm_apply]
    rw [nestPerm_val le_rfl] at hv
    unfold firstPlaces evenPlaces
    split_ifs at hv ⊢ <;> first
      | rfl
      | omega
      | exact congrArg some (Fin.ext (by simp only [Plat.val_slot]; omega))
  set z := A * (E * G * Ring.inverse E) * A' with hz
  have hzu : component (ChordAlgebra.degreePart R (Fin n)) 0 z = 1 := by
    rw [hz]
    simp only [component_mul, Finset.Nat.antidiagonal_zero, sum_singleton]
    have hEi : component (ChordAlgebra.degreePart R (Fin n)) 0 (Ring.inverse E) = 1 := by
      have h1 := congrArg (component (ChordAlgebra.degreePart R (Fin n)) 0)
        (Ring.mul_inverse_cancel E hEu)
      rw [component_mul, Finset.Nat.antidiagonal_zero, sum_singleton, hE, one_mul,
        component_one, if_pos rfl] at h1
      exact h1
    rw [hA, hA', component_zero_exp, component_zero_exp, hE, hG0, hEi]
    simp
  obtain ⟨zu, hzu'⟩ := isUnit_of_component_zero_eq_one z hzu
  have hmid : (Q * inl (pullU R (firstPlaces (2 * n) n) zu) * Q⁻¹).left.val =
      Q.left.val * permute R τ (CompletedChordAlgebra.pull R (firstPlaces (2 * n) n) z) *
        Q.left⁻¹.val := by
    have hsplit : Q * inl (pullU R (firstPlaces (2 * n) n) zu) * Q⁻¹ =
        inl (Q.left * permAut R (Fin (2 * n)) τ (pullU R (firstPlaces (2 * n) n) zu) *
          Q.left⁻¹) := by
      rw [map_mul, map_mul, map_inv, inl_aut, hτ]
      conv_lhs => rw [← inl_left_mul_inr_right Q]
      rw [mul_inv_rev, map_inv]
      simp only [mul_assoc]
    rw [hsplit, left_inl, Units.val_mul, Units.val_mul, permAut_apply, val_pullU, val_pullU,
      hzu']
    rfl
  have key : V * CompletedChordAlgebra.pull R (evenPlaces n) G * Ring.inverse V =
      D * (Q * inl (pullU R (firstPlaces (2 * n) n) zu) * Q⁻¹).left.val * D' := by
    have hperm : ∀ Y, CompletedChordAlgebra.pull R (evenPlaces n) Y =
        permute R τ (CompletedChordAlgebra.pull R (firstPlaces (2 * n) n) Y) := by
      intro Y
      unfold permute
      rw [CompletedChordAlgebra.pull_pull]
      exact congrArg (fun f => CompletedChordAlgebra.pull R f Y) (funext hfirst)
    have hconj := exp_mul_pull_firstPlaces_mul (n := n) (show n ≤ 2 * n by omega)
      (fun j => -lam j) (E * G * Ring.inverse E)
    simp only [neg_neg] at hconj
    rw [hmid, hz, hA, hA']
    simp only [a, neg_neg]
    rw [← hconj, hVinv, hV, map_mul, map_mul, ← hperm]
    simp only [map_mul, mul_assoc]
    rfl
  rw [key, hD, hD', nestCloseC_regularise, nestCloseC_nest ν h zu d, hzu', hz,
    show A * (E * G * Ring.inverse E) * A' = A * E * G * (Ring.inverse E * A') by
      simp only [mul_assoc]]
  refine congrArg (Space.toReduced R n) (closures_conj_beads (A * E) (Ring.inverse E * A') y ?_
    (Ring.inverse (zigzag R Φ)) (zigzag R Φ) ν d)
  rw [mul_assoc, ← mul_assoc A', hAA, one_mul, Ring.inverse_mul_cancel _ hEu]

end ClosedPlat

end StrandChord
