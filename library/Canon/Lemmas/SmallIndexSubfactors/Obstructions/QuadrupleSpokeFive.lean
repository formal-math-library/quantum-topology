import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpoke
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.QuadrupleSpokeArm

/-!
# The weeds Q and Q prime: finite depth, and the even weights at branch depth five

The pair of a quadruple spoke is stable from the branch depth on and of finite depth. For branch
depth five the squared modulus is a root of `X ^ 2 - 5 X + 1` and the squares of the even weights
add up to `26 d ^ 2 - 2`, the input of the d-number test.

## Main results

* `SmallIndexSubfactors.stable_of_quadruple_spoke`: stability and finite depth.
* `SmallIndexSubfactors.evenWeightSum_of_quadruple_spoke`: the sum at branch depth five.
-/

open GapArithmetic LambdaLattice Subfactor.Gap

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {n : ℕ} {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}
  {P B C : L.PrincipalVertex} {P' B' C' : L.dual.PrincipalVertex}

/-- A quadruple spoke is stable from its branch depth on and has finite depth. -/
theorem stable_of_quadruple_spoke (hst : L.IsStandard) (hd : 2 < L.modulus)
    (h : IsQuadrupleSpoke L n c₁ c₂ P B C P' B' C') :
    (∀ l, n ≤ l → IsStableDepth L.wgraph l) ∧ L.HasFiniteDepth := by
  have hnot : ¬ L.wgraph.IsChain (n + 1) := fun ⟨e, he⟩ => h.ne.1
    (((he.1 n (by omega)).2 P ((h.level P).2 (.inl rfl))).trans
      ((he.1 n (by omega)).2 B ((h.level B).2 (.inr (.inl rfl)))).symm)
  obtain ⟨p, -, -, -, hall, hfin, -⟩ :=
    popa_stability hst hd h.two_le le_rfl ⟨c₁, h.chain⟩ hnot h.stable h.dual_stable
  exact ⟨fun l hl => (hall l hl).1, hfin⟩

/-- **The even weights at branch depth five**: their squares add up to `26 d ^ 2 - 2`. -/
theorem evenWeightSum_of_quadruple_spoke (hst : L.IsStandard) (hd : 2 < L.modulus)
    (h : IsQuadrupleSpoke L 5 c₁ c₂ P B C P' B' C') [Fintype L.PrincipalVertex] :
    (L.modulus ^ 2) ^ 2 - 5 * L.modulus ^ 2 + 1 = 0 ∧
      ∑ v ∈ Finset.univ.filter fun v : L.PrincipalVertex => Even v.1, L.traceWeight v ^ 2 =
        26 * L.modulus ^ 2 - 2 := by
  classical
  have g := L.isGraded_wgraph hst
  obtain ⟨hP, -⟩ := weights_of_quadruple_spoke hst h
  have hrel := relation_of_quadruple_spoke hst h
  obtain ⟨hall, -⟩ := stable_of_quadruple_spoke hst hd h
  have hPadj := h.adj P ((h.level P).2 (.inl rfl))
  have hB := fun y hy => (h.univalent y hy).1
  have hC := fun y hy => (h.univalent y hy).2
  obtain ⟨x, hxd, hxw, -, hxall⟩ := exists_spoke_vertex g hd.le h.two_le h.chain hall h.level
    hPadj hB hC hP 1 (by norm_num)
  obtain ⟨y, hyd, hyw, -, hyall⟩ := exists_spoke_vertex g hd.le h.two_le h.chain hall h.level
    hPadj hB hC hP 3 (by norm_num)
  have hlt := depth_lt_of_spoke g hd.le h.two_le h.chain hall h.level hPadj hB hC hP
  have hw : ∀ k, k < 5 → L.wgraph.wt (c₁ k) = cheb L.modulus k := g.wt_chain_eq_cheb h.chain
  have hX2 : L.modulus ^ 2 - 2 ≠ 0 := by nlinarith
  simp only [Nat.reduceSub, cheb_add_two, cheb_one, cheb_zero, zero_add] at hrel hxw hyw
  have heq : (L.modulus ^ 2) ^ 2 - 5 * L.modulus ^ 2 + 1 = 0 :=
    mul_left_cancel₀ hX2 (by linear_combination hrel)
  refine ⟨heq, ?_⟩
  have d0 := (h.chain.1 0 (by norm_num)).1
  have d2 := (h.chain.1 2 (by norm_num)).1
  have d4 := (h.chain.1 4 (by norm_num)).1
  have hset : Finset.univ.filter (fun v : L.PrincipalVertex => Even v.1) =
      {c₁ 0, c₁ 2, c₁ 4, x, y} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hv
      have hv9 : v.1 < 9 := hlt v
      obtain ⟨r, hr⟩ := hv
      rcases (show v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 4 ∨ v.1 = 6 ∨ v.1 = 8 by omega) with
        e | e | e | e | e
      · exact .inl ((h.chain.1 0 (by norm_num)).2 v e)
      · exact .inr (.inl ((h.chain.1 2 (by norm_num)).2 v e))
      · exact .inr (.inr (.inl ((h.chain.1 4 (by norm_num)).2 v e)))
      · exact .inr (.inr (.inr (.inl ((hxall v e).resolve_right (by simp)))))
      · exact .inr (.inr (.inr (.inr ((hyall v e).resolve_right (by simp)))))
    · rintro (rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, d0⟩, ⟨1, d2⟩, ⟨2, d4⟩, ⟨3, hxd⟩, ⟨4, hyd⟩]
  have hne : ∀ {v w : L.PrincipalVertex}, L.wgraph.depth v ≠ L.wgraph.depth w → v ≠ w :=
    fun h e => h (e ▸ rfl)
  rw [hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · change L.wgraph.wt (c₁ 0) ^ 2 + (L.wgraph.wt (c₁ 2) ^ 2 + (L.wgraph.wt (c₁ 4) ^ 2 +
      (L.wgraph.wt x ^ 2 + L.wgraph.wt y ^ 2))) = _
    rw [hw 0 (by norm_num), hw 2 (by norm_num), hw 4 (by norm_num), hxw, hyw]
    simp only [cheb_add_two, cheb_one, cheb_zero, zero_add]
    linear_combination ((L.modulus ^ 2) ^ 2 - L.modulus ^ 2 + 7) * heq
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' constructor
    all_goals exact hne (by omega)

end SmallIndexSubfactors
