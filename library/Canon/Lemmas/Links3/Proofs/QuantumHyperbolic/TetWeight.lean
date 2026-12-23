import Canon.Lemmas.SpineCalculus.Dilogarithm.TetAction

/-!
# The weight of a charged tetrahedron

`SpineCalculus.Dilogarithm.tetWeight` reads the symmetrised quantum dilogarithm of a tetrahedron as
a function of the states of its four faces, for any sign, three roots and three charges. For the
sign, roots and charges of a charged tetrahedron it is the official symmetrised quantum dilogarithm
`QuantumHyperbolic.symDilog`, and every choice of roots and charges with the laws of a charged
tetrahedron comes from one.
-/

noncomputable section

open QuantumHyperbolic SpineCalculus.Dilogarithm TuraevViro

namespace Published3.Links.TetWeight

variable {N : ℕ} [NeZero N]

/-- **Agreement.** The official symmetrised quantum dilogarithm of a charged tetrahedron is the
weight of its sign, its roots and its three charges; the state at the place `i` is that of the face
opposite to the vertex `vᵢ`. -/
theorem tetWeight_eq_symDilog (D : ChargedTetrahedron) (q : D.Roots N) (x : Fin 4 → ZMod N) :
    tetWeight N (decide (D.index = 1)) q.root D.edgeCharge x =
      symDilog N D q (x 3) (x 1) (x 2) (x 0) := by
  have h : q.turn 1 = q.root := by
    funext i
    first
      | rfl
      | (simp [ChargedTetrahedron.Roots.turn]; done)
      | (fin_cases i <;> simp [ChargedTetrahedron.Roots.turn])
  simp only [symDilog_eq, h, tetWeight, decide_eq_true_eq]

/-- The pair of opposite edges that contains a given edge. -/
def edgePair (s : TetEdge) : Fin 3 :=
  if s.1 = {0, 1} ∨ s.1 = {2, 3} then 0 else if s.1 = {1, 2} ∨ s.1 = {0, 3} then 1 else 2

/-- Opposite edges are in one pair. -/
theorem edgePair_eq : ∀ s s' : TetEdge, Disjoint s.1 s'.1 → edgePair s = edgePair s' := by
  decide

/-- Every weight whose roots are not zero and have `N`-th powers with sum zero, equal roots for
equal powers, and whose charges have sum one, is the official symmetrised quantum dilogarithm of a
charged tetrahedron. -/
theorem exists_symDilog_eq_tetWeight (pos : Bool) {q : Fin 3 → ℂ} {c : Fin 3 → ℤ}
    (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h : ∀ i, q i ≠ 0) (hc : c 0 + c 1 + c 2 = 1)
    (hr : ∀ i j, q i ^ N = q j ^ N → q i = q j) :
    ∃ (D : ChargedTetrahedron) (r : D.Roots N), r.root = q ∧ D.edgeCharge = c ∧
      ∀ x, symDilog N D r (x 3) (x 1) (x 2) (x 0) = tetWeight N pos q c x := by
  have hp (j : Fin 3) : q j ^ N ≠ 0 := pow_ne_zero N (h j)
  have hsum (j : Fin 3) : q j ^ N + q (j + 1) ^ N + q (j + 2) ^ N = 0 := by
    fin_cases j
    · exact hq
    · change q 1 ^ N + q 2 ^ N + q 0 ^ N = 0
      linear_combination hq
    · change q 2 ^ N + q 0 ^ N + q 1 ^ N = 0
      linear_combination hq
  have hex : ∀ z : ℂ, ∃ w : ℂ, w ^ N = z ∧ ∀ j, q j ^ N = z → w = q j := by
    intro z
    by_cases hz : ∃ j, q j ^ N = z
    · obtain ⟨j, rfl⟩ := hz
      exact ⟨q j, rfl, fun k hk => hr j k hk.symm⟩
    · exact ⟨_, Complex.cpow_nat_inv_pow z (NeZero.ne N), fun j hj => (hz ⟨j, hj⟩).elim⟩
  choose f hf hfq using hex
  let D : ChargedTetrahedron :=
    { orientation := if pos then 1 else -1
      rank := 1
      modulus := fun j => -(q (j + 1) ^ N) / q (j + 2) ^ N
      modulus_ne_zero := fun j => div_ne_zero (neg_ne_zero.2 (hp _)) (hp _)
      modulus_succ := fun j => by
        have e1 : j + 1 + 1 = j + 2 := by rw [add_assoc]; rfl
        have e2 : j + 1 + 2 = j := by rw [add_assoc]; exact add_zero j
        have h0 := hp j
        have h2 := hp (j + 2)
        have hs : q (j + 2) ^ N + q (j + 1) ^ N = -q j ^ N := by linear_combination hsum j
        rw [e1, e2, neg_div, neg_div, sub_neg_eq_add, one_add_div h2, hs, one_div_div, div_neg]
      charge := fun s => c (edgePair s)
      charge_opposite := fun s s' hs => congrArg c (edgePair_eq s s' hs)
      charge_sum := hc }
  let r : D.Roots N := ⟨fun j => q j ^ N, hq, fun _ => rfl, f, by
    first
      | exact fun _ => hf _
      | exact fun _ _ => hf _⟩
  have hroot : r.root = q := funext fun j => hfq (q j ^ N) j rfl
  have hD : D.edgeCharge = c := by
    funext i
    fin_cases i <;> rfl
  refine ⟨D, r, hroot, hD, fun x => ?_⟩
  have hi : decide (D.index = 1) = pos := by
    cases pos <;> simp [D, ChargedTetrahedron.index]
  rw [← tetWeight_eq_symDilog, hi, hroot, hD]

end Published3.Links.TetWeight
