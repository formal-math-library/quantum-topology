import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Satellite
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Splitting
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.TensorPower

/-!
# The coloured bracket of a closed braid satellite of a knot

A pattern braid whose closure is a knot commutes with the quantum group on the power of an
irreducible module, and that power is a sum of irreducible modules. So the coloured bracket of the
satellite is a combination of coloured brackets of the companion, with coefficients read off the
weight traces of the pattern.

## Main results

* `Canon.CableFormula.coloredBracket_satellite_braid`
-/

noncomputable section

open Matrix Finset

namespace Canon.CableFormula

open QHolonomicity QHolonomicity.WeightModule BraidWord

variable {K : Type*} [Field K] (A : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Letters preserve the weight. -/
theorem preservesWeight_windowAction (M : WeightModule K ι) (m : ℕ) :
    ∀ v : List (ℕ × Bool), PreservesWeight (M.power A (m + 1)).wt (windowAction A M (m + 1) v)
  | [] => by simpa [windowAction] using PreservesWeight.one _
  | a :: v => by
    rw [← List.singleton_append, windowAction_append]
    refine (preservesWeight_windowAction M m v).mul ?_
    simp only [windowAction, List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Matrix.mul_one, letterAction]
    split_ifs with h
    · rw [windowMatrix_twoSite A M a.2 (⟨a.1, by omega⟩ : Fin m)]
      exact preservesWeight_localMatrix (preservesWeight_crossingMatrix A a.2 M) _
    · exact PreservesWeight.one _

variable {A}

/-- Letters on a power of an irreducible module commute with lowering. -/
theorem commute_windowAction_lower (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (N m : ℕ) :
    ∀ v : List (ℕ × Bool), Commute (windowAction A (irreducible A N) (m + 1) v)
      ((irreducible A N).power A (m + 1)).lower
  | [] => by simp [windowAction]
  | a :: v => by
    rw [← List.singleton_append, windowAction_append]
    refine (commute_windowAction_lower hA N m v).mul_left ?_
    simp only [windowAction, List.reverse_singleton, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, Matrix.mul_one, letterAction]
    split_ifs with h
    · rw [windowMatrix_twoSite A _ a.2 (⟨a.1, by omega⟩ : Fin m)]
      exact commute_localMatrix_crossingMatrix hA a.2 N _
    · exact Commute.one_left _

omit [Fintype ι] in
theorem wt_power_irreducible_le (N q : ℕ) (x : Fin q → Fin N) :
    ((irreducible A N).power A q).wt x ≤ ((q * (N - 1) : ℕ) : ℤ) := by
  rw [wt_power]
  refine (sum_le_card_nsmul univ _ ((N - 1 : ℕ) : ℤ) fun i _ => ?_).trans (le_of_eq ?_)
  · have := (x i).isLt
    simp only [irreducible]
    omega
  · simp

/-- The last letter occurs in a word whose closure is a knot. -/
theorem sub_two_mem_map_fst {q : ℕ} (hq : 2 ≤ q) {u : List ℕ} (hu : ∀ a ∈ u, a + 2 ≤ q)
    (hcu : ∀ i < q, ∃ k, (natPerm u ^ k) 0 = i) : q - 2 ∈ u := by
  by_contra h
  obtain ⟨k, hk⟩ := hcu (q - 1) (by omega)
  have hfix : ∀ k, (natPerm u ^ k) (q - 1) = q - 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      refine natPerm_eq_self_of_le (q := q - 1) u (fun i hi => ?_) le_rfl
      have := hu i hi
      rcases eq_or_ne (i + 2) q with h' | h'
      · exact absurd hi (fun hi => h (by rwa [show q - 2 = i by omega]))
      · omega
  have h0 : (natPerm u ^ k) 0 = (natPerm u ^ k) (q - 1) := hk.trans (hfix k).symm
  have := (natPerm u ^ k).injective h0
  omega

open QHolonomicity (bracketUnit) in
/-- The coloured bracket of the satellite of an ascending closed braid by an ascending pattern
braid, both closing to knots, in terms of the coloured brackets of the companion. -/
theorem coloredBracket_satellite_braid {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    {w : BraidWord (m + 1)} (hK : w.closureDiagram.IsKnotDiagram) (hasc : w.IsAscending)
    {u : BraidWord q} (huK : u.closureDiagram.IsKnotDiagram) (huasc : u.IsAscending) (N : ℕ) :
    intLaurentToRatFunc ((toWord ((m + 1) * q)
        (satelliteLetters q (natLetters u) (natLetters w))).closureDiagram.coloredBracket
          fun _ => (N : ℤ) - 1) =
      ∑ k ∈ range (q * (N - 1) + 1),
        (weightTrace ((irreducible bracketUnit N).power bracketUnit q)
            (windowAction bracketUnit (irreducible bracketUnit N) q (natLetters u)) k -
          weightTrace ((irreducible bracketUnit N).power bracketUnit q)
            (windowAction bracketUnit (irreducible bracketUnit N) q (natLetters u)) (k + 2)) *
        intLaurentToRatFunc (w.closureDiagram.coloredBracket fun _ => (k : ℤ)) := by
  have hA := forall_pow_ne_one bracketUnit_zpow_inj
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  obtain ⟨S, _, _, d, hM, hd⟩ := exists_isomorphic_sum_irreducible hA
    ((irreducible bracketUnit N).power bracketUnit (p + 1))
    (hasCommutatorRelation_power (hasCommutatorRelation_irreducible bracketUnit N) (p + 1))
    (wt_power_irreducible_le N (p + 1))
  have hu : ∀ a ∈ natLetters u, a.1 + 2 ≤ p + 1 := fun a ha => add_two_le_of_mem_natLetters ha
  have hcu := fun i (hi : i < p + 1) => exists_natPerm_pow_of_isKnotDiagram huK hi
  refine coloredBracket_satellite hm hK hasc hq hu (isAscendingNat_natLetters huasc)
    (sub_two_mem_map_fst hq (fun a ha => ?_) hcu) hcu N hM hd
    (preservesWeight_windowAction _ _ p _) (commute_windowAction_lower hA N p _)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact hu b hb

end Canon.CableFormula

end
