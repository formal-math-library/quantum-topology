/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.CrossingWords
import Canon.Lemmas.QuantumTrace.SLn.Classical.TightRouteValue

/-!
# The self-crossings of tight loops

A tight loop is not contractible.  With all coordinates `1` the monodromy has non-negative integer
entries and diagonal entries at least `1`, so its trace does not vanish; hence two homotopic tight
loops have the same sign of self-crossings.

## Main results

* `Surface.IdealTriangulation.IsSmooth.not_nullhomotopic_of_isTightLoop`.
* `Surface.IdealTriangulation.trace_monodromy_one_pos`.
* `Surface.IdealTriangulation.IsSmooth.neg_one_pow_doublePoints_eq`.
-/

open scoped Manifold ContDiff
open Set Function Skein.SnakePaths

noncomputable section

namespace Surface.IdealTriangulation

section Positivity

variable {n : ℕ}

/-- Non-negative entries and diagonal entries at least `1`. -/
private def IsDominant (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, 1 ≤ M i i

/-- A product of dominant integer matrices is dominant. -/
private theorem isDominant_list_prod :
    ∀ {L : List (Matrix (Fin n) (Fin n) ℤ)}, (∀ M ∈ L, IsDominant M) → IsDominant L.prod
  | [], _ => ⟨fun i j => by
      rw [List.prod_nil, Matrix.one_apply]
      split <;> norm_num, fun i => by simp⟩
  | M :: L, h => by
      obtain ⟨hM, hM'⟩ := h M List.mem_cons_self
      obtain ⟨hP, hP'⟩ := isDominant_list_prod fun N hN => h N (List.mem_cons_of_mem _ hN)
      rw [List.prod_cons]
      refine ⟨fun i j => ?_, fun i => ?_⟩
      · rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (hM i k) (hP k j)
      rw [Matrix.mul_apply]
      exact (show (1 : ℤ) ≤ M i i * L.prod i i by nlinarith [hM' i, hP' i]).trans
        (Finset.single_le_sum (f := fun k => M i k * L.prod k i)
          (fun k _ => mul_nonneg (hM i k) (hP k i)) (Finset.mem_univ i))

/-- The product of two dominant matrices is dominant. -/
private theorem isDominant_mul {M N : Matrix (Fin n) (Fin n) ℤ} (hM : IsDominant M)
    (hN : IsDominant N) : IsDominant (M * N) := by
  simpa using isDominant_list_prod (L := [M, N]) (by simp [hM, hN])

/-- The snake matrices at trivial coordinates are dominant. -/
private theorem isDominant_snakes (j : ℕ) :
    IsDominant (edgeSnake (n := n) j (1 : ℤˣ)) ∧ IsDominant (leftSnake (n := n) j (1 : ℤˣ)) ∧
      IsDominant (rightSnake (n := n) j (1 : ℤˣ)) := by
  refine ⟨⟨fun r c => ?_, fun r => ?_⟩, ⟨fun r c => ?_, fun r => ?_⟩,
    ⟨fun r c => ?_, fun r => ?_⟩⟩ <;>
  simp only [edgeSnake, leftSnake, rightSnake, one_pow, inv_one, Units.val_one, one_smul,
    ite_self, Matrix.diagonal_one, Matrix.one_apply, Matrix.of_apply] <;>
  split_ifs <;> norm_num

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (lam : IdealTriangulation S F E)

/-- All coordinates are one at the trivial point. -/
private theorem coordinateAt_one (f : F) (c : Fin 3 → ℕ) :
    lam.coordinateAt (fun _ : lam.smallVertices n => (1 : ℤˣ)) f c = 1 := by
  rw [coordinateAt]
  split_ifs <;> rfl

/-- With all coordinates `1` the trace of the monodromy is positive. -/
theorem trace_monodromy_one_pos (hn : 0 < n) (l : List (F × Fin 3 × Bool)) :
    0 <
      (lam.monodromy n (fun _ => (1 : ℤˣ)) (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace := by
  have hdom : IsDominant
      (lam.monodromy n (fun _ => (1 : ℤˣ)) (l.map fun s => (s.1, s.2.1, some s.2.2, 0))) := by
    rw [monodromy_turns]
    refine isDominant_list_prod fun M hM => ?_
    obtain ⟨⟨f, a, left⟩, -, rfl⟩ := List.mem_map.1 hM
    refine isDominant_mul (isDominant_list_prod fun M hM => ?_)
      (isDominant_list_prod fun M hM => ?_)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      rw [coordinateAt_one]
      exact (isDominant_snakes _).1
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hM
      refine isDominant_list_prod fun M hM => ?_
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      rw [coordinateAt_one]
      cases left
      exacts [(isDominant_snakes j).2.2, (isDominant_snakes j).2.1]
  exact Finset.sum_pos (fun i _ => lt_of_lt_of_le zero_lt_one (hdom.2 i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

end Positivity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation (𝓡∂ 2) S}

omit [Fintype F] in
/-- A route has no step back across the side it came from. -/
private theorem ne_of_map_steps {L : List (PlacedStep F)} {l : List (F × Fin 3 × Bool)}
    (hL : L.map Prod.fst = l.map (fun s => (s.1, s.2.1, exitSide s.2.1 s.2.2))) :
    ∀ s ∈ L, s.1.2.1 ≠ s.1.2.2 := by
  intro s hs
  obtain ⟨⟨g, a, left⟩, -, hga⟩ := List.mem_map.1 (hL ▸ List.mem_map_of_mem (f := Prod.fst) hs)
  rw [← hga]
  exact (by decide : ∀ (a : Fin 3) (left : Bool), a ≠ exitSide a left) a left

/-- **A tight loop is not contractible.** -/
theorem IsSmooth.not_nullhomotopic_of_isTightLoop (h : lam.IsSmooth (𝓡∂ 2) o)
    {β : C(AddCircle (1 : ℝ), S)} (hβ : IsGenericLoop (𝓡∂ 2) β) {l : List (F × Fin 3 × Bool)}
    (hl : lam.IsTightLoop β l) : ¬ β.Nullhomotopic := by
  classical
  have hM : IsPairing lam.IsMate := ⟨IsMate.symm, fun hh => hh.1, IsMate.unique⟩
  obtain ⟨lab, hlab, hwords⟩ := lam.exists_isSideLabel_crossingWord
  rintro ⟨c, hc⟩
  obtain ⟨L, t, f, a, b, y, hlift, -, hsteps, hchain, -, hentry, -, -⟩ :=
    h.exists_tightRoute hβ hl (n := 1) (fun _ => (1 : ℤˣ)) (fun _ _ => 1) fun v => by simp
  have h1 := (hwords hlift).2.1 c (AddCircle.loopHomotopic_of_homotopic hc)
  rw [← hentry] at h1
  rw [FreeGroup.one_eq_mk] at h1
  have h2 := FreeGroup.reduce.sound h1
  rw [FreeGroup.IsReduced.nil.reduce_eq, (isCyclicallyReduced_entryWord hM hlab L hchain
    (ne_of_map_steps hsteps)).isReduced.reduce_eq] at h2
  obtain rfl : L = [] := List.map_eq_nil_iff.1 h2
  exact hl.1 (List.map_eq_nil_iff.1 hsteps.symm)

/-- **Homotopic tight loops have the same sign of self-crossings.** -/
theorem IsSmooth.neg_one_pow_doublePoints_eq (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ} (hn : 0 < n)
    {β β' : C(AddCircle (1 : ℝ), S)} (hβ : IsGenericLoop (𝓡∂ 2) β)
    (hβ' : IsGenericLoop (𝓡∂ 2) β') {l l' : List (F × Fin 3 × Bool)} (hl : lam.IsTightLoop β l)
    (hl' : lam.IsTightLoop β' l') (hh : β.Homotopic β') :
    (-1 : ℤˣ) ^ ((n - 1) * {p | ∃ a b, a ≠ b ∧ β a = p ∧ β b = p}.ncard) =
      (-1 : ℤˣ) ^ ((n - 1) * {p | ∃ a b, a ≠ b ∧ β' a = p ∧ β' b = p}.ncard) := by
  classical
  have hM : IsPairing lam.IsMate := ⟨IsMate.symm, fun hh => hh.1, IsMate.unique⟩
  obtain ⟨lab, hlab, hwords⟩ := lam.exists_isSideLabel_crossingWord
  obtain ⟨L, t, f, a, b, y, hlift, -, hsteps, hchain, hnd, hentry, -, hval⟩ :=
    h.exists_tightRoute hβ hl (n := n) (fun _ => (1 : ℤˣ)) (fun _ _ => 1) fun v => by simp
  obtain ⟨L', t', f', a', b', y', hlift', -, hsteps', hchain', hnd', hentry', -, hval'⟩ :=
    h.exists_tightRoute hβ' hl' (n := n) (fun _ => (1 : ℤˣ)) (fun _ _ => 1) fun v => by simp
  have hne : L ≠ [] := fun e => hl.1 (List.map_eq_nil_iff.1 (e ▸ hsteps).symm)
  have hne' : L' ≠ [] := fun e => hl'.1 (List.map_eq_nil_iff.1 (e ▸ hsteps').symm)
  have hconj := (hwords hlift).1 hlift' (AddCircle.loopHomotopic_of_homotopic hh)
  rw [← hentry, ← hentry'] at hconj
  have key := hval.symm.trans ((routeValue_eq_of_isConj _ hM hlab hne hchain hnd hne' hchain' hnd'
    (ne_of_map_steps hsteps') hconj).trans hval')
  have hpos := trace_monodromy_one_pos lam hn l
  have hpos' := trace_monodromy_one_pos lam hn l'
  refine Units.ext ?_
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rcases neg_one_pow_eq_or ℤ ((n - 1) * {p | ∃ a b, a ≠ b ∧ β a = p ∧ β b = p}.ncard) with
    hA | hA <;>
  rcases neg_one_pow_eq_or ℤ ((n - 1) * {p | ∃ a b, a ≠ b ∧ β' a = p ∧ β' b = p}.ncard) with
    hB | hB <;>
  rw [hA, hB] at key ⊢ <;> linarith

end Surface.IdealTriangulation
