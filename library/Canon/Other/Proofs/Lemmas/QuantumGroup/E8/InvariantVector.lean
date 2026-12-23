import Canon.Other.Proofs.Lemmas.QuantumGroup.AdjointWeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.E8.Datum
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightReflection
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.LinearCombination

/-!
# The invariant vector of the adjoint Weyl module of `E₈` at level thirty

The operators `E_j` send the zero weight space of the adjoint Weyl module to the simple root lines
by the matrix `[2] + (adjacency matrix)` of the Dynkin diagram. For `E₈` its determinant vanishes
when `ζ²` has order thirty, and its kernel is a line: the Weyl module has a line of invariant
vectors.

## Main statements

* `Canon.LusztigSpecialisation.exists_invariantLine_adjoint_e8`
-/

noncomputable section

open Finsupp Module

namespace Canon

/-- The characteristic polynomial of the adjacency matrix of `E₈` vanishes at `z + z⁻¹` when `z²`
has order thirty, and neither this number nor its square less one is zero. -/
lemma e8_charPoly_eq_zero {k : Type*} [Field k] {z : kˣ} (hz : orderOf (z ^ 2) = 30) :
    let c : k := (z : k) + ((z⁻¹ : kˣ) : k)
    c ^ 8 - 7 * c ^ 6 + 14 * c ^ 4 - 8 * c ^ 2 + 1 = 0 ∧ c ≠ 0 ∧ c ^ 2 - 1 ≠ 0 := by
  intro c
  set y : k := (z : k) ^ 2 with hy
  have hy0 : y ≠ 0 := pow_ne_zero 2 z.ne_zero
  have hord : ∀ m, 0 < m → m < 30 → y ^ m ≠ 1 := fun m h0 hm e => by
    have h1 : (z ^ 2) ^ m = 1 := Units.ext (by simpa [hy] using e)
    have := Nat.le_of_dvd h0 (orderOf_dvd_of_pow_eq_one h1)
    omega
  have h30 : y ^ 30 = 1 := by
    rw [hy, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← hz, pow_orderOf_eq_one,
      Units.val_one]
  have h15 : y ^ 15 = -1 :=
    ((mul_self_eq_one_iff).1 (by rw [← pow_add]; exact h30)).resolve_left
      (hord 15 (by norm_num) (by norm_num))
  have h5 : y ^ 5 + 1 ≠ 0 := fun e => hord 10 (by norm_num) (by norm_num) (by
    linear_combination (y ^ 5 - 1) * e)
  have h6 : y ^ 2 - y + 1 ≠ 0 := fun e => hord 6 (by norm_num) (by norm_num) (by
    linear_combination (y + 1) * (y ^ 3 - 1) * e)
  have hP : y ^ 8 + y ^ 7 - y ^ 5 - y ^ 4 - y ^ 3 + y + 1 = 0 := by
    have h10 : y ^ 10 - y ^ 5 + 1 = 0 := by
      have e : (y ^ 5 + 1) * (y ^ 10 - y ^ 5 + 1) = 0 := by linear_combination h15
      exact (mul_eq_zero.1 e).resolve_left h5
    have e : (y ^ 2 - y + 1) * (y ^ 8 + y ^ 7 - y ^ 5 - y ^ 4 - y ^ 3 + y + 1) = 0 := by
      linear_combination h10
    exact (mul_eq_zero.1 e).resolve_left h6
  have hcz : c * (z : k) = y + 1 := by
    rw [add_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_mul, hy, sq,
      Units.val_one]
  refine ⟨?_, fun e => hord 2 (by norm_num) (by norm_num) ?_,
    fun e => hord 3 (by norm_num) (by norm_num) ?_⟩
  · refine (mul_eq_zero.1 (?_ : (c ^ 8 - 7 * c ^ 6 + 14 * c ^ 4 - 8 * c ^ 2 + 1) * y ^ 4 = 0))
      |>.resolve_right (pow_ne_zero 4 hy0)
    have hsq : c ^ 2 * y = (y + 1) ^ 2 := by rw [hy, ← mul_pow, hcz]
    calc (c ^ 8 - 7 * c ^ 6 + 14 * c ^ 4 - 8 * c ^ 2 + 1) * y ^ 4
        = (c ^ 2 * y) ^ 4 - 7 * y * (c ^ 2 * y) ^ 3 + 14 * y ^ 2 * (c ^ 2 * y) ^ 2 -
          8 * y ^ 3 * (c ^ 2 * y) + y ^ 4 := by ring
      _ = 0 := by rw [hsq]; linear_combination hP
  · rw [e, zero_mul] at hcz
    linear_combination (1 - y) * hcz
  · have hsq : c ^ 2 * y = (y + 1) ^ 2 := by rw [hy, ← mul_pow, hcz]
    linear_combination (1 - y) * hsq - (1 - y) * y * e

/-- The equations of an invariant vector of the zero weight space: a line of solutions when the
characteristic polynomial of the adjacency matrix vanishes at `-c`. -/
lemma e8_kernel_line {k : Type*} [Field k] {c : k}
    (hpoly : c ^ 8 - 7 * c ^ 6 + 14 * c ^ 4 - 8 * c ^ 2 + 1 = 0) (hc : c ≠ 0)
    (hc1 : c ^ 2 - 1 ≠ 0) :
    ∃ x₀ : Fin 8 → k, x₀ 7 = 1 ∧ ∀ x : Fin 8 → k,
      (c * x 0 + x 2 = 0 ∧ c * x 1 + x 3 = 0 ∧ x 0 + c * x 2 + x 3 = 0 ∧
        x 1 + x 2 + c * x 3 + x 4 = 0 ∧ x 3 + c * x 4 + x 5 = 0 ∧ x 4 + c * x 5 + x 6 = 0 ∧
        x 5 + c * x 6 + x 7 = 0 ∧ x 6 + c * x 7 = 0) ↔ x = x 7 • x₀ := by
  set p : k := c ^ 4 - 3 * c ^ 2 + 1 with hp
  refine ⟨![p / (c ^ 2 - 1), -p / c, -(c * p) / (c ^ 2 - 1), p, -(c ^ 3 - 2 * c),
    c ^ 2 - 1, -c, 1], rfl, fun x => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨m0, m1, m2, -, m4, m5, m6, m7⟩
    have e6 : x 6 = -(c * x 7) := by linear_combination m7
    have e5 : x 5 = (c ^ 2 - 1) * x 7 := by linear_combination m6 - c * e6
    have e4 : x 4 = -(c ^ 3 - 2 * c) * x 7 := by linear_combination m5 - c * e5 - e6
    have e3 : x 3 = p * x 7 := by rw [hp]; linear_combination m4 - c * e4 - e5
    have e1 : x 1 = -p / c * x 7 := by field_simp; linear_combination m1 - e3
    have e0 : x 0 = p / (c ^ 2 - 1) * x 7 := by
      field_simp
      linear_combination c * m0 - m2 + e3
    have e2 : x 2 = -(c * p) / (c ^ 2 - 1) * x 7 := by
      rw [show x 2 = -(c * x 0) by linear_combination m0, e0]
      field_simp
    funext a
    fin_cases a <;> simp [e0, e1, e2, e3, e4, e5, e6] <;> ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_4 =>
      rw [h]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
      field_simp
      rw [hp]
      linear_combination x 7 * hpoly
    all_goals
      rw [h]
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
      field_simp
      try rw [hp]
      ring

/-- The edges of the diagram `E₈`, with both orientations. -/
lemma e8_adjacent (a b : Fin 8) (h : CartanMatrix.E₈ a b = -1) :
    (a = 7 ∧ b = 6) ∨ (a = 6 ∧ b = 7) ∨ (a = 6 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 5 ∧ b = 4) ∨
    (a = 4 ∧ b = 5) ∨ (a = 4 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨
    (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) := by
  revert h
  fin_cases a <;> fin_cases b <;> simp [CartanMatrix.E₈]

/-- The product of a row vector with `c + (adjacency matrix)` of `E₈`, written out. -/
lemma e8_matrix_sum {k : Type*} [CommRing k] (c : k) (x : Fin 8 → k) :
    let M := fun b => ∑ a, x a * if a = b then c else if CartanMatrix.E₈ a b = -1 then 1 else 0
    M 0 = c * x 0 + x 2 ∧ M 1 = c * x 1 + x 3 ∧ M 2 = x 0 + c * x 2 + x 3 ∧
      M 3 = x 1 + x 2 + c * x 3 + x 4 ∧ M 4 = x 3 + c * x 4 + x 5 ∧
      M 5 = x 4 + c * x 5 + x 6 ∧ M 6 = x 5 + c * x 6 + x 7 ∧ M 7 = x 6 + c * x 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_eight, CartanMatrix.E₈] <;> ring

namespace LusztigSpecialisation

open lusztigForm

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}
  {e : I ≃ Fin 8} {n : I → ℕ}

/-- Non-zero vectors in the simple root lines of the adjoint Weyl module of `E₈` whose images
under the `F` have the matrix `c + (adjacency matrix)` under the `E`, with `c = ζ + ζ⁻¹`. -/
lemma exists_adjointRootVectors_e8 (hD : D.IsNormalisedSimple) (he : D.IsE8Labelling e)
    (hn : D.weightLattice.rootHom (CartanDatum.e8BranchRoot e 0) = fun i => (n i : ℤ)) :
    ∃ vs : Fin 8 → WeylModule D ζ n,
      (∀ a, vs a ∈ weightSpace D ζ (WeylModule D ζ n) (D.weightLattice.root (e.symm a)) ∧
        vs a ≠ 0) ∧
      ∀ a b, ofForm D ζ (dividedE D (e.symm b) 1) •
          ofForm D ζ (dividedF D (e.symm a) 1) • vs a =
        (if a = b then (ζ : k) + ((ζ⁻¹ : kˣ) : k) else
          if CartanMatrix.E₈ a b = -1 then 1 else 0) • vs b := by
  classical
  have hfin := hD.1.1
  have hd := he.d_eq_one hD
  have hθ := he.isHighestRoot hD
  have hmin := fun η => he.eq_zero_or_eq_of_dominant_le (η := η)
  have := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := n) hfin
  set W := WeylModule D ζ n
  set R := D.weightLattice.rootHom
  set N : Fin 8 → I := fun a => e.symm a
  have hN : Function.Injective N := e.symm.injective
  have hroot : ∀ a, R (single (N a) 1) = D.weightLattice.root (N a) := fun a => by
    simp [R]
  have hbot := fun x h1 h2 =>
    weightSpace_adjoint_eq_bot (k := k) (ζ := ζ) hfin hd hθ hmin hn (x := x) h1 h2
  have hsingle : ∀ a b : Fin 8, D.form (single (N a) 1) (single (N b) 1) =
      CartanMatrix.E₈ a b := fun a b => by
    rw [CartanDatum.form_single, CartanDatum.dot, he, hd, e.apply_symm_apply, e.apply_symm_apply]
    norm_num
  have hval : ∀ a b, (D.weightLattice.root (N a)) (N b) = CartanMatrix.E₈ b a := fun a b => by
    show D.a (N b) (N a) = _
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  have hsymm : ∀ a b : Fin 8, CartanMatrix.E₈ a b = CartanMatrix.E₈ b a := fun a b => by
    rw [← hsingle, ← hsingle, D.form_comm]
  have hnonpos : ∀ a b : Fin 8, a ≠ b → CartanMatrix.E₈ a b ≤ 0 := fun a b hab => by
    have := D.a_nonpos (i := N a) (j := N b) (fun h => hab (hN h))
    rwa [he, e.apply_symm_apply, e.apply_symm_apply] at this
  have hE : ∀ (j : I) {μ : I → ℤ} {v : W}, v ∈ weightSpace D ζ W μ →
      ofForm D ζ (dividedE D j 1) • v ∈ weightSpace D ζ W (μ + D.weightLattice.root j) := by
    intro j μ v hv
    convert dividedE_smul_mem_weightSpace_add j hv 1 using 2
    funext l
    simp [weightLattice_root_apply]
  have hF : ∀ (j : I) {μ : I → ℤ} {v : W}, v ∈ weightSpace D ζ W μ →
      ofForm D ζ (dividedF D j 1) • v ∈ weightSpace D ζ W (μ - D.weightLattice.root j) := by
    intro j μ v hv
    convert dividedF_smul_mem_weightSpace_sub j hv 1 using 2
    funext l
    simp [weightLattice_root_apply]
  set c : k := (ζ : k) + ((ζ⁻¹ : kˣ) : k)
  -- the action of `E_b` on `F_a v` for a vector of weight `α_a`
  have hsq : ∀ a b : Fin 8, ∀ v ∈ weightSpace D ζ W (D.weightLattice.root (N a)),
      ofForm D ζ (dividedE D (N b) 1) • ofForm D ζ (dividedF D (N a) 1) • v =
        ofForm D ζ (dividedF D (N a) 1) • ofForm D ζ (dividedE D (N b) 1) • v +
          if a = b then c • v else 0 := by
    intro a b v hv
    by_cases hab : a = b
    · subst hab
      rw [dividedE_dividedF_smul_of_mem hv, show min 1 1 + 1 = 2 from rfl, Finset.sum_range_succ,
        Finset.sum_range_one, if_pos rfl]
      congr 1
      · simp
      · rw [show dividedF D (N a) 0 = 1 from Subtype.ext (by simp), hval a a, hd,
          show dividedE D (N a) 0 = 1 from Subtype.ext (by simp), pow_one]
        simp [CartanMatrix.E₈_diag, qChoose, qBinom, c]
    · rw [if_neg hab, add_zero, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul]
      congr 2
      exact Subtype.ext (QuantumGroup.dividedE_mul_dividedF_of_ne (fun h => hab (hN h).symm) 1 1)
  have hfar : ∀ a b : Fin 8, CartanMatrix.E₈ a b ≠ -1 →
      ∀ v ∈ weightSpace D ζ W (D.weightLattice.root (N a)),
        ofForm D ζ (dividedE D (N b) 1) • v = 0 := by
    intro a b hab v hv
    have hm := hE (N b) hv
    have hne : single (N a) (1 : ℤ) + single (N b) 1 ≠ 0 := fun h => by
      have := DFunLike.congr_fun h (N a)
      rw [Finsupp.add_apply, single_eq_same] at this
      rcases eq_or_ne (N b) (N a) with e' | e'
      · rw [e', single_eq_same] at this; simp at this
      · rw [single_eq_of_ne' e'] at this; simp at this
    have hlen : D.form (single (N a) (1 : ℤ) + single (N b) 1)
        (single (N a) (1 : ℤ) + single (N b) 1) ≠ 2 := by
      simp only [map_add, LinearMap.add_apply, hsingle, hsymm b a]
      rcases eq_or_ne a b with rfl | h
      · rw [CartanMatrix.E₈_diag]; norm_num
      · rw [CartanMatrix.E₈_diag, CartanMatrix.E₈_diag]; omega
    rwa [← hroot, ← hroot, ← map_add, hbot _ hne hlen, Submodule.mem_bot] at hm
  have hdiff : ∀ a b : Fin 8, a ≠ b → ∀ v ∈ weightSpace D ζ W (D.weightLattice.root (N a)),
      ofForm D ζ (dividedF D (N b) 1) • v = 0 := by
    intro a b hab v hv
    have hm := hF (N b) hv
    have hne : single (N a) (1 : ℤ) - single (N b) 1 ≠ 0 := fun h =>
      hab (hN (single_left_injective one_ne_zero (sub_eq_zero.1 h)))
    have hlen : D.form (single (N a) (1 : ℤ) - single (N b) 1)
        (single (N a) (1 : ℤ) - single (N b) 1) ≠ 2 := by
      simp only [map_sub, LinearMap.sub_apply, hsingle, hsymm b a, CartanMatrix.E₈_diag]
      have := hnonpos a b hab
      omega
    rwa [← hroot, ← hroot, ← map_sub, hbot _ hne hlen, Submodule.mem_bot] at hm
  -- vectors in the simple root lines, matched along the edges
  let X := fun (a b : Fin 8) (v v' : W) =>
    ofForm D ζ (dividedF D (N a) 1) • ofForm D ζ (dividedE D (N b) 1) • v = v' ∧
      ofForm D ζ (dividedF D (N b) 1) • ofForm D ζ (dividedE D (N a) 1) • v' = v
  have hstep : ∀ a b : Fin 8, CartanMatrix.E₈ a b = -1 → ∀ v : W,
      v ∈ weightSpace D ζ W (D.weightLattice.root (N a)) → v ≠ 0 →
        ∃ v', (v' ∈ weightSpace D ζ W (D.weightLattice.root (N b)) ∧ v' ≠ 0) ∧ X a b v v' := by
    intro a b hab v hv hv0
    have hsym : CartanMatrix.E₈ b a = -1 := (hsymm b a).trans hab
    have hne : a ≠ b := by rintro rfl; rw [CartanMatrix.E₈_diag] at hab; omega
    have hw := hE (N b) hv
    set w := ofForm D ζ (dividedE D (N b) 1) • v
    -- `F_b E_b v = v`
    have h1 : ofForm D ζ (dividedF D (N b) 1) • w = v := by
      rw [dividedF_dividedE_smul_of_mem hv, show min 1 1 + 1 = 2 from rfl, Finset.sum_range_succ,
        Finset.sum_range_one,
        hdiff a b hne v hv, smul_zero, smul_zero, zero_add,
        show dividedF D (N b) 0 = 1 from Subtype.ext (by simp),
        show dividedE D (N b) 0 = 1 from Subtype.ext (by simp)]
      simp [hval a b, hsym, hd, qChoose]
    refine ⟨ofForm D ζ (dividedF D (N a) 1) • w, ⟨?_, ?_⟩, rfl, ?_⟩
    · have := hF (N a) hw
      rwa [add_sub_cancel_left] at this
    all_goals
      have h2 : ofForm D ζ (dividedE D (N a) 1) • ofForm D ζ (dividedF D (N a) 1) • w = w := by
        have hz : ofForm D ζ (dividedE D (N a) 1) • w = 0 := by
          have hm := hE (N a) hw
          have hne' : single (N a) (1 : ℤ) + single (N b) 1 + single (N a) 1 ≠ 0 := fun h => by
            have := DFunLike.congr_fun h (N b)
            rw [Finsupp.add_apply, Finsupp.add_apply, single_eq_same,
              single_eq_of_ne' (fun h => hne (hN h))] at this
            simp at this
          have hlen : D.form (single (N a) (1 : ℤ) + single (N b) 1 + single (N a) 1)
              (single (N a) (1 : ℤ) + single (N b) 1 + single (N a) 1) ≠ 2 := by
            simp only [map_add, LinearMap.add_apply, hsingle]
            rw [hab, hsym, CartanMatrix.E₈_diag, CartanMatrix.E₈_diag]
            norm_num
          rwa [← hroot, ← hroot, ← map_add, ← map_add, hbot _ hne' hlen, Submodule.mem_bot] at hm
        rw [dividedE_dividedF_smul_of_mem hw, show min 1 1 + 1 = 2 from rfl, Finset.sum_range_succ,
          Finset.sum_range_one,
          show dividedE D (N a) 0 = 1 from Subtype.ext (by simp),
          show dividedF D (N a) 0 = 1 from Subtype.ext (by simp), hz, smul_zero, smul_zero,
          zero_add]
        simp [hval a a, hval b a, hab, CartanMatrix.E₈_diag, hd, qChoose]
    · exact fun h0 => hv0 (by rw [← h1, ← h2, h0, smul_zero, smul_zero])
    · rw [h2, h1]
  have hline : ∀ a : Fin 8,
      finrank k (weightSpace D ζ W (D.weightLattice.root (N a))) = 1 := fun a =>
    finrank_weightSpace_adjoint_simple hfin hd hθ hmin hn _
  obtain ⟨v7, hv7, hv70⟩ := (Submodule.ne_bot_iff _).1 (fun hb => by
    rw [← Submodule.finrank_eq_zero, hline 7] at hb
    exact one_ne_zero hb : weightSpace D ζ W (D.weightLattice.root (N 7)) ≠ ⊥)
  obtain ⟨v6, ⟨hv6, hv60⟩, p76⟩ := hstep 7 6 (by decide +kernel) v7 hv7 hv70
  obtain ⟨v5, ⟨hv5, hv50⟩, p65⟩ := hstep 6 5 (by decide +kernel) v6 hv6 hv60
  obtain ⟨v4, ⟨hv4, hv40⟩, p54⟩ := hstep 5 4 (by decide +kernel) v5 hv5 hv50
  obtain ⟨v3, ⟨hv3, hv30⟩, p43⟩ := hstep 4 3 (by decide +kernel) v4 hv4 hv40
  obtain ⟨v1, ⟨hv1, hv10⟩, p31⟩ := hstep 3 1 (by decide +kernel) v3 hv3 hv30
  obtain ⟨v2, ⟨hv2, hv20⟩, p32⟩ := hstep 3 2 (by decide +kernel) v3 hv3 hv30
  obtain ⟨v0, ⟨hv0, hv00⟩, p20⟩ := hstep 2 0 (by decide +kernel) v2 hv2 hv20
  let vs : Fin 8 → W := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hvs : ∀ a, vs a ∈ weightSpace D ζ W (D.weightLattice.root (N a)) ∧ vs a ≠ 0 := by
    intro a
    fin_cases a
    exacts [⟨hv0, hv00⟩, ⟨hv1, hv10⟩, ⟨hv2, hv20⟩, ⟨hv3, hv30⟩, ⟨hv4, hv40⟩, ⟨hv5, hv50⟩,
      ⟨hv6, hv60⟩, ⟨hv7, hv70⟩]
  refine ⟨vs, hvs, fun a b => ?_⟩
  show ofForm D ζ (dividedE D (N b) 1) • ofForm D ζ (dividedF D (N a) 1) • vs a = _
  rw [hsq a b _ (hvs a).1]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, hfar a a (by rw [CartanMatrix.E₈_diag]; norm_num) _ (hvs a).1,
      smul_zero, zero_add]
  rw [if_neg hab, if_neg hab, add_zero]
  split_ifs with hadj
  · rw [one_smul]
    rcases e8_adjacent a b hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [p76.1, p76.2, p65.1, p65.2, p54.1, p54.2, p43.1, p43.2, p31.1, p31.2, p32.1, p32.2,
      p20.1, p20.2]
  · rw [hfar a b hadj _ (hvs a).1, smul_zero, zero_smul]

/-- The Weyl module of the highest root of `E₈` has exactly a line of invariant vectors when `ζ²`
has order thirty. -/
theorem exists_invariantLine_adjoint_e8 (hD : D.IsNormalisedSimple) (he : D.IsE8Labelling e)
    (hζ : orderOf (ζ ^ 2) = 30)
    (hn : D.weightLattice.rootHom (CartanDatum.e8BranchRoot e 0) = fun i => (n i : ℤ)) :
    ∃ h : WeylModule D ζ n, h ≠ 0 ∧ h ∈ weightSpace D ζ (WeylModule D ζ n) 0 ∧
      (∀ i r, r ≠ 0 → ofForm D ζ (dividedE D i r) • h = 0) ∧
      ∀ x ∈ weightSpace D ζ (WeylModule D ζ n) 0,
        (∀ i, ofForm D ζ (dividedE D i 1) • x = 0) → ∃ c : k, x = c • h := by
  classical
  have hfin := hD.1.1
  have hd := he.d_eq_one hD
  have hθ := he.isHighestRoot hD
  have hmin := fun η => he.eq_zero_or_eq_of_dominant_le (η := η)
  have := finiteDimensional_weylModule (k := k) (ζ := ζ) (n := n) hfin
  set W := WeylModule D ζ n
  set R := D.weightLattice.rootHom
  set N : Fin 8 → I := fun a => e.symm a
  have hbot := fun x h1 h2 =>
    weightSpace_adjoint_eq_bot (k := k) (ζ := ζ) hfin hd hθ hmin hn (x := x) h1 h2
  have hline : ∀ a : Fin 8,
      finrank k (weightSpace D ζ W (D.weightLattice.root (N a))) = 1 := fun a =>
    finrank_weightSpace_adjoint_simple hfin hd hθ hmin hn _
  obtain ⟨vs, hvs, hact⟩ := exists_adjointRootVectors_e8 (k := k) (ζ := ζ) hD he hn
  set c : k := (ζ : k) + ((ζ⁻¹ : kˣ) : k)
  let hs : Fin 8 → W := fun a => ofForm D ζ (dividedF D (N a) 1) • vs a
  have hmem0 : ∀ a, hs a ∈ weightSpace D ζ W 0 := fun a => by
    convert dividedF_smul_mem_weightSpace_sub (N a) (hvs a).1 1 using 2
    funext l
    simp [weightLattice_root_apply, N]
  -- the images span the zero weight space, hence form a basis of it
  have hspan : weightSpace D ζ W 0 ≤ Submodule.span k (Set.range hs) := by
    intro x hx
    refine Submodule.span_le.2 ?_ (exists_eq_sum_dividedF_smul_of_mem_zero hfin hd hθ hmin hn
      (fun h0 => ?_) hx)
    · rintro _ ⟨i, v, hv, rfl⟩
      obtain ⟨a, rfl⟩ : ∃ a, N a = i := ⟨e i, e.symm_apply_apply i⟩
      obtain ⟨s, hs'⟩ := (finrank_eq_one_iff_of_nonzero' (⟨vs a, (hvs a).1⟩ :
        weightSpace D ζ W (D.weightLattice.root (N a))) (fun h => (hvs a).2
          (congrArg Subtype.val h))).1 (hline a) ⟨v, hv⟩
      rw [SetLike.mem_coe, ← show s • vs a = v from congrArg Subtype.val hs', smul_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    · refine CartanDatum.ne_zero_of_mem_positiveRoots hθ.1
        (hfin.eq_zero_of_rootHom_eq_zero (hn.trans ?_))
      rw [h0]
      rfl
  have hli : LinearIndependent k hs := by
    refine linearIndependent_iff_card_eq_finrank_span.2 ?_
    rw [Set.finrank, le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 hmem0)) hspan,
      finrank_weightSpace_adjoint_zero hfin hd hθ hmin hn, Fintype.card_congr e]
  -- the equations
  let M : (Fin 8 → k) → Fin 8 → k := fun x b =>
    ∑ a, x a * if a = b then c else if CartanMatrix.E₈ a b = -1 then 1 else 0
  have hcomb : ∀ (x : Fin 8 → k) b,
      ofForm D ζ (dividedE D (N b) 1) • ∑ a, x a • hs a = M x b • vs b := by
    intro x b
    simp only [M, Finset.smul_sum, Finset.sum_smul, smul_comm (ofForm D ζ (dividedE D (N b) 1))]
    exact Finset.sum_congr rfl fun a _ => by
      rw [mul_smul]
      exact congrArg (x a • ·) (hact a b)
  have hM : ∀ x : Fin 8 → k,
      M x 0 = c * x 0 + x 2 ∧ M x 1 = c * x 1 + x 3 ∧ M x 2 = x 0 + c * x 2 + x 3 ∧
      M x 3 = x 1 + x 2 + c * x 3 + x 4 ∧ M x 4 = x 3 + c * x 4 + x 5 ∧
      M x 5 = x 4 + c * x 5 + x 6 ∧ M x 6 = x 5 + c * x 6 + x 7 ∧ M x 7 = x 6 + c * x 7 := by
    intro x
    convert e8_matrix_sum c x
  obtain ⟨hpoly, hc, hc1⟩ := e8_charPoly_eq_zero hζ
  obtain ⟨x₀, hx7, hline'⟩ := e8_kernel_line hpoly hc hc1
  have hker : ∀ b, M x₀ b = 0 := by
    obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := (hline' x₀).2 (by rw [hx7, one_smul])
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := hM x₀
    intro b
    fin_cases b
    exacts [q0.trans m0, q1.trans m1, q2.trans m2, q3.trans m3, q4.trans m4, q5.trans m5,
      q6.trans m6, q7.trans m7]
  refine ⟨∑ a, x₀ a • hs a, fun h0 => ?_,
    sum_mem fun a _ => Submodule.smul_mem _ _ (hmem0 a), fun i r hr => ?_, fun x hx hx' => ?_⟩
  · exact one_ne_zero (hx7.symm.trans (Fintype.linearIndependent_iff.1 hli x₀ h0 7))
  · obtain ⟨b, rfl⟩ : ∃ b, N b = i := ⟨e i, e.symm_apply_apply i⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rcases r with _ | r
    · rw [hcomb, hker, zero_smul]
    · have hm := dividedE_smul_mem_weightSpace_add (N b)
        (sum_mem fun a _ => Submodule.smul_mem _ (x₀ a) (hmem0 a) :
          ∑ a, x₀ a • hs a ∈ weightSpace D ζ W 0) (r + 2)
      have eμ : (fun j => (0 : I → ℤ) j + ((r + 2 : ℕ) : ℤ) * D.a j (N b)) =
          R (single (N b) ((r + 2 : ℕ) : ℤ)) := by
        funext j
        simp [R, weightLattice_root_apply, add_mul]
      rw [eμ, hbot _ (single_ne_zero.2 (by omega)) (by
        rw [CartanDatum.form_single, CartanDatum.dot_self, hd]
        push_cast
        nlinarith)] at hm
      exact (Submodule.mem_bot k).1 hm
  · obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hspan hx)
    have hy0 : ∀ b, M y b = 0 := fun b => by
      have := hx' (N b)
      rw [← hy, hcomb] at this
      exact (smul_eq_zero.1 this).resolve_right (hvs b).2
    obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7⟩ := hM y
    rw [hy0] at m0 m1 m2 m3 m4 m5 m6 m7
    have hy7 := (hline' y).1
      ⟨m0.symm, m1.symm, m2.symm, m3.symm, m4.symm, m5.symm, m6.symm, m7.symm⟩
    refine ⟨y 7, ?_⟩
    rw [← hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]
    congr 1
    exact congrFun hy7 a

end LusztigSpecialisation

end Canon
