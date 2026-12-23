/-
The torus of the small quantum group sees the degrees of the relations.
-/
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.QuantumGroup.FrobeniusRoot
import Canon.QuantumGroup.LusztigRepBraiding

/-!
# The degrees of the relations in the small quantum group

## Main result

* `StatementNotions.Thickening.exists_coweight`: let `q ^ B` be trivial on the multiples of the order
  of `q`.  Then the coweights distinguish the degrees `α_i - α_j` and `(1 - a_ij) α_i + α_j` from
  zero modulo the order of `q`.
-/

open Module QuantumGroup

namespace StatementNotions.Thickening

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- A weight on which all coweights vanish modulo the order of `q` is a multiple of the order. -/
private theorem exists_eq_smul {γ : Λ} (h : ∀ μ : Λ →+ ℤ, q ^ μ γ = 1) :
    ∃ x : Λ, orderOf q • x = γ := by
  let b := finBasis ℤ Λ
  choose c hc using fun j => orderOf_dvd_iff_zpow_eq_one.2 (h (b.coord j).toAddMonoidHom)
  refine ⟨∑ j, c j • b j, ?_⟩
  rw [← b.sum_repr γ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← natCast_zsmul, smul_smul, ← hc]
  rfl

/-- The square of a multiple `a α_i + b α_j` of the order of `q` is divisible by it twice. -/
private theorem dvd_of_smul_eq (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {i j : I}
    {x : Λ} {a b : ℤ} (h : orderOf q • x = a • G.root i + b • G.root j) :
    (orderOf q : ℤ) ∣ a * (G.cartan.d i * G.coroot i x) + b * (G.cartan.d j * G.coroot j x) := by
  refine orderOf_dvd_iff_zpow_eq_one.2 ?_
  rw [← D.qRoot_zpow, ← zpow_mul, ← hD x x, RibbonDatum.bicharacter, D.form_symm, h, map_add,
    map_zsmul, map_zsmul, D.form_root, D.form_root]
  simp only [ReductiveDatum.rootPairing, AddMonoidHom.smul_apply, smul_eq_mul]
  congr 1
  ring

/-- The Cartan integers of two simple roots that may fail to be seen. -/
private theorem eq_of_dvd {ℓ : ℕ} (h1 : 1 < ℓ) (hodd : Odd ℓ) {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0)
    (hab : a * b < 4) (h0 : a = 0 ↔ b = 0) (hℓ : (ℓ : ℤ) ∣ 2 - a)
    (h : (ℓ : ℤ) ∣ b - 2 ∨ (ℓ : ℤ) ∣ (1 - a) * b + 2) : ℓ = 3 ∧ a = -1 ∧ b = -1 := by
  have ha3 : -3 ≤ a := by
    by_contra hc
    have : b ≤ -1 := by omega
    nlinarith
  have hb3 : -3 ≤ b := by
    by_contra hc
    have : a ≤ -1 := by omega
    nlinarith
  have h5 := Int.le_of_dvd (by omega) hℓ
  have h6 : ℓ ≤ 5 := by omega
  obtain ⟨n, rfl⟩ := hodd
  have h7 : n ≤ 2 := by omega
  interval_cases n <;> interval_cases a <;> interval_cases b <;> omega

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The small quantum group sees the degrees of the relations between different generators.** -/
theorem exists_coweight (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {i j : I}
    (hij : i ≠ j) : (∃ μ : Λ →+ ℤ, q ^ μ (G.root i - G.root j) ≠ 1) ∧
      ∃ μ : Λ →+ ℤ, q ^ μ ((1 - G.coroot i (G.root j)) • G.root i + G.root j) ≠ 1 := by
  have hcases (h) := eq_of_dvd hq.1.one_lt hq.1.odd (G.cartan.cartan_nonpos i j hij)
    (G.cartan.cartan_nonpos j i hij.symm) (G.isFiniteType.cartan_mul_cartan_lt_four hij)
    (G.cartan.cartan_eq_zero_iff i j) h
  have hd := G.cartan.symm i j
  have hℓ : ¬ orderOf q ∣ G.cartan.d i := fun h =>
    hq.1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (hq.1.coprime i) h)
  refine ⟨?_, ?_⟩ <;> by_contra! h <;> obtain ⟨x, hx⟩ := exists_eq_smul h
  · have hi := congrArg (G.coroot i) hx
    have hj := congrArg (G.coroot j) hx
    simp only [map_nsmul, map_sub, G.coroot_root, nsmul_eq_mul, G.cartan.cartan_diag] at hi hj
    have h1 := dvd_of_smul_eq hD (x := x) (i := i) (j := j) (a := 1) (b := -1) (by
      rw [hx, one_smul, neg_one_smul, sub_eq_add_neg])
    obtain ⟨h3, ha, hb⟩ := hcases ⟨_, hi.symm⟩ (.inl ⟨_, hj.symm⟩)
    rw [h3] at hi hj h1 hℓ
    rw [ha] at hi hd
    rw [hb] at hj hd
    rw [show G.coroot i x = 1 by omega, show G.coroot j x = -1 by omega] at h1
    omega
  · have hi := congrArg (G.coroot i) hx
    have hj := congrArg (G.coroot j) hx
    simp only [map_nsmul, map_add, map_zsmul, G.coroot_root, nsmul_eq_mul, smul_eq_mul,
      G.cartan.cartan_diag] at hi hj
    have h1 := dvd_of_smul_eq hD (x := x) (i := i) (j := j) (a := 1 - G.coroot i (G.root j))
      (b := 1) (by rw [hx, one_smul])
    obtain ⟨h3, ha, hb⟩ := hcases ⟨G.coroot i x, by rw [hi]; ring⟩ (.inr ⟨_, hj.symm⟩)
    rw [G.coroot_root, h3, ha] at h1
    rw [h3] at hi hj hℓ
    rw [ha] at hi hj
    rw [hb] at hj
    rw [show G.coroot i x = 1 by omega, show G.coroot j x = 0 by omega] at h1
    omega

end StatementNotions.Thickening
