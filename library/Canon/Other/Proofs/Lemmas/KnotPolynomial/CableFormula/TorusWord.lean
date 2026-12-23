import Canon.Other.Proofs.Lemmas.Braid.Closure.Writhe
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Pattern
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.ClosureTrace

/-!
# The torus pattern of a cable

The pattern of a cable is a power of the word that moves one strand across all others. Its closure
is a knot when the power is prime to the number of strands. Its action on a power of an irreducible
module has the weight traces of the power of the ascending product of the crossings, since these
traces are invariant under rotating a product.

## Main results

* `Canon.CableFormula.isKnotDiagram_torusWord`
* `Canon.CableFormula.weightTrace_windowAction_torusLetters`
* `Canon.CableFormula.writhe_satelliteWord_torusLetters`
-/

noncomputable section

open Matrix Finset

namespace Canon.CableFormula

open QHolonomicity QHolonomicity.WeightModule BraidWord TorusKnotJones

/-- The letters of the `p`th power of the word that moves one of `q` strands across all others. -/
def torusLetters (q p : ℕ) : List (ℕ × Bool) :=
  (List.replicate p ((rowLetters (q - 1)).map (·, true))).flatten

theorem torusLetters_succ (q p : ℕ) :
    torusLetters q (p + 1) = (rowLetters (q - 1)).map (·, true) ++ torusLetters q p := by
  simp [torusLetters, List.replicate_succ]

theorem mem_torusLetters {q p : ℕ} {a : ℕ × Bool} (h : a ∈ torusLetters q p) :
    a.1 + 2 ≤ q ∧ a.2 = true := by
  simp only [torusLetters, List.mem_flatten, List.mem_replicate, rowLetters] at h
  obtain ⟨l, ⟨-, rfl⟩, h⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  have := List.mem_range.1 hi
  exact ⟨by omega, rfl⟩

theorem length_torusLetters (q p : ℕ) : (torusLetters q p).length = p * (q - 1) := by
  simp [torusLetters, rowLetters]

/-- The permutation of the torus pattern is a rotation by `p`. -/
theorem natPerm_torusLetters {q : ℕ} (hq : 0 < q) : ∀ (p i : ℕ), i < q →
    natPerm ((torusLetters q p).map Prod.fst) i = (i + p) % q
  | 0, i, hi => by simp [torusLetters, natPerm, Nat.mod_eq_of_lt hi]
  | p + 1, i, hi => by
    have h : ((rowLetters (q - 1)).map (·, true)).map Prod.fst = rowLetters (q - 1) := by
      simp [Function.comp_def]
    rw [torusLetters_succ, List.map_append, natPerm_append, Equiv.Perm.mul_apply,
      natPerm_torusLetters hq p i hi, h, natPerm_rowLetters]
    have hlt := Nat.mod_lt (i + p) hq
    rw [← add_assoc, Nat.add_mod (i + p) 1 q]
    rcases eq_or_ne q 1 with rfl | hq1
    · simp [Nat.mod_one]
    rw [Nat.mod_eq_of_lt (show 1 < q by omega)]
    split_ifs with h1 h2
    · rw [Nat.mod_eq_of_lt (show (i + p) % q + 1 < q by omega)]
    · rw [show (i + p) % q + 1 = q by omega, Nat.mod_self]
    · omega

/-- The permutation of a torus pattern with `p` prime to `q` has a single cycle. -/
theorem exists_natPerm_pow_torusLetters {q p : ℕ} (hq : 2 ≤ q) (hp : Nat.Coprime p q) {i : ℕ}
    (hi : i < q) : ∃ k, (natPerm ((torusLetters q p).map Prod.fst) ^ k) 0 = i := by
  have hpow : ∀ k, (natPerm ((torusLetters q p).map Prod.fst) ^ k) 0 = p * k % q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih,
        natPerm_torusLetters (by omega) p _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod,
        Nat.mul_succ]
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hp (by omega)
  refine ⟨u * i, ?_⟩
  rw [hpow, ← mul_assoc, Nat.mul_mod, hu, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hi]

theorem isAscendingNat_torusLetters (q p : ℕ) :
    IsAscendingNat ((torusLetters q p).map Prod.fst) := by
  induction p with
  | zero => intro a x b h; simp [torusLetters] at h
  | succ p ih =>
    intro a x b h
    rw [torusLetters_succ, List.map_append, List.map_map, List.append_eq_append_iff] at h
    rcases h with ⟨c, rfl, h2⟩ | ⟨c, h1, h2⟩
    · rcases ih c x b h2 with h0 | ⟨y, hy, hxy⟩
      · exact Or.inl h0
      · exact Or.inr ⟨y, List.mem_append_right _ hy, hxy⟩
    · rcases c with _ | ⟨c0, c⟩
      · simp only [List.nil_append] at h2
        rcases ih [] x b h2.symm with h0 | ⟨y, hy, -⟩
        · exact Or.inl h0
        · simp at hy
      · simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        rcases Nat.eq_zero_or_pos x with h0 | h0
        · exact Or.inl h0
        refine Or.inr ⟨x - 1, ?_, by omega⟩
        simp only [rowLetters, Function.comp_def, List.map_id'] at h1
        have hx : x = a.length := by
          have h3 : (List.range (q - 1))[a.length]? = some x := by simp [h1]
          have h4 := (List.getElem?_eq_some_iff.1 h3).2
          rw [List.getElem_range] at h4
          exact h4.symm
        have ha : a = (List.range (q - 1)).take a.length := by simp [h1]
        rw [ha, List.take_range, List.mem_range]
        have hlen := congrArg List.length h1
        simp at hlen
        omega

theorem natLetters_toWord_torusLetters (q p : ℕ) :
    natLetters (toWord q (torusLetters q p)) = torusLetters q p :=
  natLetters_toWord fun _ ha => (mem_torusLetters ha).1

theorem isKnotDiagram_torusWord {q p : ℕ} (hq : 2 ≤ q) (hp : Nat.Coprime p q) :
    (toWord q (torusLetters q p)).closureDiagram.IsKnotDiagram :=
  isKnotDiagram_of_natPerm (by omega) fun j hj => by
    rw [natLetters_toWord_torusLetters]
    exact exists_natPerm_pow_torusLetters hq hp hj

theorem isAscending_torusWord (q p : ℕ) : (toWord q (torusLetters q p)).IsAscending :=
  isAscending_of_natLetters (by
    rw [natLetters_toWord_torusLetters]
    exact isAscendingNat_torusLetters q p)

/-- The sign of a letter. -/
def letterSign (a : ℕ × Bool) : ℤ := if a.2 then 1 else -1

/-- The writhe of a closed braid is the sum of the signs of its letters. -/
theorem writhe_eq_sum_letterSign {n : ℕ} (w : BraidWord n) :
    w.closureDiagram.writhe = ((natLetters w).map letterSign).sum := by
  rw [writhe_closureDiagram]
  induction w with
  | nil => simp [natLetters]
  | cons l v ih =>
    rcases l with ⟨i, b⟩
    cases b <;> simp [natLetters, letterSign] at ih ⊢ <;> rw [ih]

theorem sum_letterSign_torusLetters (q p : ℕ) :
    ((torusLetters q p).map letterSign).sum = ((p * (q - 1) : ℕ) : ℤ) := by
  rw [← length_torusLetters q p, List.map_congr_left (g := fun _ => (1 : ℤ)) fun a ha => by
    simp [letterSign, (mem_torusLetters ha).2]]
  simp

theorem sum_letterSign_cableLetters (q : ℕ) : ∀ v : List (ℕ × Bool),
    ((cableLetters q v).map letterSign).sum = (q : ℤ) * q * (v.map letterSign).sum
  | [] => by simp [cableLetters]
  | a :: v => by
    have h := sum_letterSign_cableLetters q v
    simp only [cableLetters, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at h ⊢
    rw [h, List.map_map, List.map_map, List.map_congr_left (g := fun _ => letterSign a)
      (fun i _ => by simp [letterSign])]
    simp [length_gridLetters]
    ring

/-- The writhe of a satellite word by a torus pattern. -/
theorem writhe_satelliteWord_torusLetters {m q p : ℕ} (w : BraidWord (m + 1)) :
    (toWord ((m + 1) * q)
        (satelliteLetters q (torusLetters q p) (natLetters w))).closureDiagram.writhe =
      ((p * (q - 1) : ℕ) : ℤ) + (q : ℤ) * q * w.closureDiagram.writhe := by
  rw [writhe_eq_sum_letterSign, writhe_eq_sum_letterSign w, natLetters_toWord, satelliteLetters,
    List.map_append, List.sum_append, sum_letterSign_torusLetters, sum_letterSign_cableLetters]
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact (mem_torusLetters h).1.trans (Nat.le_mul_of_pos_left q (Nat.succ_pos m))
  · exact add_two_le_of_mem_cableLetters (fun b hb => add_two_le_of_mem_natLetters hb) h

section Trace

variable {K : Type*} [Field K] {A : Kˣ}

theorem letterAction_crossingOp (N n i : ℕ) :
    letterAction A (irreducible A N) (n + 1) (i, true) = crossingOp A N n i := by
  by_cases h : i < n
  · rw [crossingOp, dif_pos h, letterAction, dif_pos (by omega : i + 2 ≤ n + 1)]
    exact windowMatrix_twoSite A _ true (⟨i, h⟩ : Fin n)
  · rw [crossingOp, dif_neg h, letterAction, dif_neg (by omega : ¬ i + 2 ≤ n + 1)]

theorem windowAction_torusLetters (N n : ℕ) : ∀ p : ℕ,
    windowAction A (irreducible A N) (n + 1) (torusLetters (n + 1) p) =
      descProd (crossingOp A N n) 0 n ^ p
  | 0 => by simp [torusLetters, windowAction]
  | p + 1 => by
    rw [torusLetters_succ, windowAction_append, windowAction_torusLetters N n p, pow_succ]
    simp [windowAction, descProd, rowLetters, Function.comp_def, letterAction_crossingOp,
      List.map_reverse]

/-- The weight traces of the torus pattern are those of the power of the torus matrix. -/
theorem weightTrace_windowAction_torusLetters (N n p : ℕ) (μ : ℤ) :
    ((irreducible A N).power A (n + 1)).weightTrace
        (windowAction A (irreducible A N) (n + 1) (torusLetters (n + 1) p)) μ =
      ((irreducible A N).power A (n + 1)).weightTrace (torusMatrix A N n ^ p) μ := by
  rw [windowAction_torusLetters]
  set M := (irreducible A N).power A (n + 1)
  set P : Matrix (Fin (n + 1) → Fin N) (Fin (n + 1) → Fin N) K :=
    diagonal fun i => if M.wt i = μ then 1 else 0
  have hT : ∀ X, M.weightTrace X μ = (P * X).trace := fun X => by
    simp [weightTrace, P, Matrix.trace, diagonal_mul, sum_filter]
  rw [hT, hT]
  refine trace_mul_descProd_pow (crossingOp A N n) Matrix.trace P trace_mul_comm (fun i _ => ?_)
    (fun i j h _ => crossingOp_commute_of_le i j h) p
  refine Matrix.ext fun a b => ?_
  rw [diagonal_mul, mul_diagonal]
  by_cases h : crossingOp A N n i a b = 0
  · simp [h]
  · rw [preservesWeight_crossingOp (A := A) i h, mul_comm]

end Trace

end Canon.CableFormula

end
