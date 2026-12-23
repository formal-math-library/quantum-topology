import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Descent

/-!
# The kernels of the skew derivations under Jantzen's symmetries

`T_i` carries the elements of `U⁺` killed by the left skew derivation by `θ_i` onto those killed by
the right one, and the degree `ν` to the degree `s_i ν`.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

lemma leftDeriv_rev (i : I) (x : Pos D q) :
    Pos.leftDeriv D q i (Pos.rev D q x) = Pos.rev D q (Pos.rightDeriv D q i x) := by
  simp [Pos.rightDeriv]

lemma iterComm_eq_zero_of_lt {i j : I} (hji : j ≠ i) {r n : ℕ} (hr : D.a i j = -(r : ℤ))
    (hn : r < n) : iterComm D q i j n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [iterComm, show r + m + 1 = m + (r + 1) by ring, pow_add, Module.End.mul_apply, ← iterComm,
    iterComm_eq_zero hji hr, map_zero]

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

/-- The monomials in the iterated q-commutators, reversed, are carried into the commutator
subalgebra. -/
lemma exists_braidEquiv_posHom_rev_eq {i : I} {x : Pos D q}
    (hx : x ∈ Submonoid.closure
      {x | ∃ (j : I) (n : ℕ), j ≠ i ∧ (Pos.qComm D q i ^ n) (theta D q j) = x}) :
    ∃ μ, x ∈ Pos.degreePart D q μ ∧ ∃ y ∈ Pos.degreePart D q (D.rootLattice.reflection i μ),
      Pos.rightDeriv D q i y = 0 ∧
        braidEquiv D hq i (posHom D q (Pos.rev D q x)) = posHom D q y := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨j, n, hji, rfl⟩ := hx
    obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
      ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm hji); omega⟩
    refine ⟨_, iterComm_mem hji n, ?_⟩
    rcases lt_or_ge r n with h | h
    · refine ⟨0, zero_mem _, map_zero _, ?_⟩
      rw [← iterComm, iterComm_eq_zero_of_lt hji hr h, map_zero, map_zero, map_zero]
    · refine ⟨_, Submodule.smul_mem _ _ ?_, ?_, (braidHom_posHom_rev_iterComm hq hji hr h).trans
        (map_smul (posHom D q) _ _).symm⟩
      · rw [map_add, reflection_single_of_a hr, show single i (n : ℤ) = (n : ℤ) • single i 1 by
          simp, map_smul, reflection_single_self]
        convert iterComm_mem hji (r - n) using 2
        rw [Nat.cast_sub h, single_sub, smul_neg, smul_single, smul_eq_mul, mul_one]
        abel
      · rw [map_smul, rightDeriv_iterComm hji, smul_zero]
  | one => exact ⟨0, Pos.one_mem_degreePart, 1, by simpa using Pos.one_mem_degreePart,
      Pos.rightDeriv_one i, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨μ, ha, ya, hya, hya0, ea⟩ := ha
    obtain ⟨ν, hb, yb, hyb, hyb0, eb⟩ := hb
    refine ⟨μ + ν, Pos.mul_mem_degreePart ha hb, yb * ya, ?_, ?_, ?_⟩
    · rw [map_add, add_comm]
      exact Pos.mul_mem_degreePart hyb hya
    · simp [Pos.rightDeriv_mul, hya0, hyb0]
    · rw [Pos.rev_mul, map_mul, map_mul, ea, eb, map_mul]

/-- `T_i` carries an element killed by the left skew derivation by `θ_i` to one killed by the
right one. -/
theorem exists_braidEquiv_posHom_eq {i : I} {ν : I →₀ ℤ} {x : Pos D q}
    (hx : x ∈ Pos.degreePart D q ν) (h : Pos.leftDeriv D q i x = 0) :
    ∃ y ∈ Pos.degreePart D q (D.rootLattice.reflection i ν), Pos.rightDeriv D q i y = 0 ∧
      braidEquiv D hq i (posHom D q x) = posHom D q y := by
  have hr : Pos.rightDeriv D q i (Pos.rev D q x) = 0 := by simp [Pos.rightDeriv, h]
  have hS := Pos.mem_commutatorSubalgebra hq hr
  rw [← Subalgebra.mem_toSubmodule, Pos.commutatorSubalgebra, Algebra.adjoin_eq_span] at hS
  suffices key : ∀ z ∈ Submodule.span k (Submonoid.closure
      {x | ∃ (j : I) (n : ℕ), j ≠ i ∧ (Pos.qComm D q i ^ n) (theta D q j) = x} : Set (Pos D q)),
      ∃ y ∈ Pos.degreePart D q (D.rootLattice.reflection i ν), Pos.rightDeriv D q i y = 0 ∧
        braidEquiv D hq i (posHom D q (Pos.rev D q (Pos.degreeProj D q ν z))) = posHom D q y by
    simpa [Pos.degreeProj_of_mem (Pos.rev_mem hx)] using key _ hS
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨μ, hzμ, y, hy, hy0, e⟩ := exists_braidEquiv_posHom_rev_eq hq hz
    rcases eq_or_ne μ ν with rfl | hne
    · exact ⟨y, hy, hy0, by rw [Pos.degreeProj_of_mem hzμ, e]⟩
    · exact ⟨0, zero_mem _, map_zero _, by simp [Pos.degreeProj_of_mem_ne hzμ hne]⟩
  | zero => exact ⟨0, zero_mem _, map_zero _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ya, hya, hya0, ea⟩ := ha
    obtain ⟨yb, hyb, hyb0, eb⟩ := hb
    exact ⟨ya + yb, add_mem hya hyb, by simp [hya0, hyb0], by simp [ea, eb]⟩
  | smul c a _ ha =>
    obtain ⟨ya, hya, hya0, ea⟩ := ha
    exact ⟨c • ya, Submodule.smul_mem _ c hya, by simp [hya0], by simp [ea]⟩

/-- Every element killed by the right skew derivation by `θ_i` is the image of one killed by the
left one. -/
theorem exists_posHom_eq_braidEquiv {i : I} {ν : I →₀ ℤ} {y : Pos D q}
    (hy : y ∈ Pos.degreePart D q ν) (h : Pos.rightDeriv D q i y = 0) :
    ∃ x ∈ Pos.degreePart D q (D.rootLattice.reflection i ν), Pos.leftDeriv D q i x = 0 ∧
      braidEquiv D hq i (posHom D q x) = posHom D q y := by
  obtain ⟨w, hw, hw0, e⟩ := exists_braidEquiv_posHom_eq hq (Pos.rev_mem hy)
    (show Pos.leftDeriv D q i (Pos.rev D q y) = 0 by rw [leftDeriv_rev, h, map_zero])
  refine ⟨Pos.rev D q w, Pos.rev_mem hw, by rw [leftDeriv_rev, hw0, map_zero], ?_⟩
  rw [← revMap_posHom, ← e, ← revMap_posHom, ← braidEquiv_symm_apply, AlgEquiv.apply_symm_apply]

/-- On a degree, `T_i` commutes up to a non-zero scalar with the exchange of the halves. -/
theorem exists_braidEquiv_negHom (i : I) (ν : I →₀ ℤ) : ∃ c : k, c ≠ 0 ∧
    ∀ x ∈ Pos.degreePart D q ν, braidEquiv D hq i (negHom D q x) =
      c • flipHom D.rootLattice q (braidEquiv D hq i (posHom D q x)) :=
  ⟨flipChar D q i ν, flipChar_ne_zero i ν, fun _ hx => braidHom_negHom hq i hx⟩

lemma braidEquiv_symm_F_of_ne {i j : I} (hji : j ≠ i) {r : ℕ} (hr : D.a i j = -(r : ℤ)) :
    (braidEquiv D hq i).symm (F j) = ((-qp D q i 1) ^ r * (qFactorial (q ^ D.d i) r)⁻¹) •
      negHom D q (Pos.rev D q (iterComm D q i j r)) := by
  rw [braidEquiv_symm_apply, revMap_F, braidEquiv_F, braidF_of_ne hq hji hr, map_smul,
    revMap_negHom]

end Canon.QuantumGroup

end
