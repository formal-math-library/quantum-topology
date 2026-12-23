import Canon.Other.Proofs.Lemmas.QuantumGroup.HighestRoot
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominatorProduct
import Canon.Other.Proofs.QuantumGroup.SimpleDatum
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The Cartan datum of type `E₈`

For a datum with the Cartan matrix `E₈` in Mathlib's labelling: its normalised symmetrisers, the
highest root, the roots `α̃ - α₇`, `α̃ - α₇ - α₆`, … by which consecutive fundamental weights of
the long branch differ, and the dominant elements of the root lattice below the highest root.

## Main statements

* `Canon.CartanDatum.IsE8Labelling.isHighestRoot`
* `Canon.CartanDatum.IsE8Labelling.eq_zero_or_eq_of_dominant_le`
* `Canon.CartanDatum.IsE8Labelling.mem_positiveRoots_branchRoot`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} (D : CartanDatum I)

/-- `e` labels the nodes of `D` so that its Cartan matrix is Mathlib's `E₈`. -/
def IsE8Labelling (e : I ≃ Fin 8) : Prop := ∀ i j, D.a i j = CartanMatrix.E₈ (e i) (e j)

/-- The coefficients of the highest root of `E₈`, and those of the roots obtained from it by the
simple reflections at the nodes `7`, `6`, `5`, `4` in turn. -/
def e8BranchCoefficient : Fin 5 → Fin 8 → ℤ :=
  ![![2, 3, 4, 6, 5, 4, 3, 2], ![2, 3, 4, 6, 5, 4, 3, 1], ![2, 3, 4, 6, 5, 4, 2, 1],
    ![2, 3, 4, 6, 5, 3, 2, 1], ![2, 3, 4, 6, 4, 3, 2, 1]]

variable {D} {e : I ≃ Fin 8}

/-- The highest root (at `0`) and the four roots below it along the long branch. -/
def e8BranchRoot (e : I ≃ Fin 8) (r : Fin 5) : I →₀ ℤ :=
  letI := Fintype.ofEquiv (Fin 8) e.symm
  equivFunOnFinite.symm fun i => e8BranchCoefficient r (e i)

@[simp] lemma e8BranchRoot_apply (r : Fin 5) (k : Fin 8) :
    e8BranchRoot e r (e.symm k) = e8BranchCoefficient r k := by
  simp [e8BranchRoot]

/-- Each root of the branch is the image of the one before it under a simple reflection. -/
lemma e8BranchCoefficient_succ : ∀ (r : Fin 4) (k : Fin 8),
    e8BranchCoefficient r.succ k = e8BranchCoefficient r.castSucc k -
      if k = ![7, 6, 5, 4] r then
        ∑ j, CartanMatrix.E₈ (![7, 6, 5, 4] r) j * e8BranchCoefficient r.castSucc j else 0 := by
  decide +kernel

namespace IsE8Labelling

variable (he : D.IsE8Labelling e)
include he

/-- The coroots of an element of the root lattice in coordinates. -/
lemma coroot_apply (k : Fin 8) (x : I →₀ ℤ) :
    D.rootLattice.coroot (e.symm k) x = ∑ j, CartanMatrix.E₈ k j * x (e.symm j) := by
  have := Fintype.ofEquiv (Fin 8) e.symm
  rw [show D.rootLattice.coroot (e.symm k) = linearCombination ℤ (D.a (e.symm k)) from rfl,
    linearCombination_apply, sum_fintype _ _ (by simp), ← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by simp [he _ _, mul_comm]

/-- The eight coroots written out. -/
lemma coroot_eqs (x : I →₀ ℤ) :
    D.rootLattice.coroot (e.symm 0) x = 2 * x (e.symm 0) - x (e.symm 2) ∧
      D.rootLattice.coroot (e.symm 1) x = 2 * x (e.symm 1) - x (e.symm 3) ∧
      D.rootLattice.coroot (e.symm 2) x = 2 * x (e.symm 2) - x (e.symm 0) - x (e.symm 3) ∧
      D.rootLattice.coroot (e.symm 3) x = 2 * x (e.symm 3) - x (e.symm 1) - x (e.symm 2) - x
        (e.symm 4) ∧
      D.rootLattice.coroot (e.symm 4) x = 2 * x (e.symm 4) - x (e.symm 3) - x (e.symm 5) ∧
      D.rootLattice.coroot (e.symm 5) x = 2 * x (e.symm 5) - x (e.symm 4) - x (e.symm 6) ∧
      D.rootLattice.coroot (e.symm 6) x = 2 * x (e.symm 6) - x (e.symm 5) - x (e.symm 7) ∧
      D.rootLattice.coroot (e.symm 7) x = 2 * x (e.symm 7) - x (e.symm 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [he.coroot_apply] <;>
    simp [Fin.sum_univ_eight, CartanMatrix.E₈] <;> ring

/-- In a normalised datum of type `E₈` every symmetriser is one. -/
lemma d_eq_one (hD : D.IsNormalisedSimple) (i : I) : D.d i = 1 := by
  have hsucc : ∀ j k : Fin 8, CartanMatrix.E₈ j k = -1 → CartanMatrix.E₈ k j = -1 →
      D.d (e.symm j) = D.d (e.symm k) := fun j k h1 h2 => by
    have := D.symmetrizable (e.symm j) (e.symm k)
    rw [he, he, e.apply_symm_apply, e.apply_symm_apply, h1, h2] at this
    omega
  have hall : ∀ k, D.d (e.symm k) = D.d (e.symm 3) := by
    have h1 := hsucc 1 3 (by decide) (by decide)
    have h2 := hsucc 2 3 (by decide) (by decide)
    have h0 := hsucc 0 2 (by decide) (by decide)
    have h4 := hsucc 4 3 (by decide) (by decide)
    have h5 := hsucc 5 4 (by decide) (by decide)
    have h6 := hsucc 6 5 (by decide) (by decide)
    have h7 := hsucc 7 6 (by decide) (by decide)
    intro k
    fin_cases k <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> omega
  obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
  obtain ⟨⟨g, hg, j, rfl⟩, -⟩ := hφ.mem_positiveRoots
  have h2 := hD.2 _ hφ.1
  rw [D.form_of_mem_weylGroup hg, form_single, dot_self] at h2
  have hj : D.d j = 1 := by omega
  have hi' := hall (e i)
  have hj' := hall (e j)
  rw [e.symm_apply_apply] at hi' hj'
  omega

omit he in
/-- Two elements of the root lattice with the same coordinates are equal. -/
lemma ext_coordinates {x y : I →₀ ℤ} (h : ∀ k, x (e.symm k) = y (e.symm k)) : x = y :=
  Finsupp.ext fun i => by simpa using h (e i)

/-- The pairing of a weight with an element of the root lattice in coordinates. -/
lemma weightPairing_eq (hD : D.IsNormalisedSimple) (μ : I → ℤ) (x : I →₀ ℤ) :
    D.weightPairing μ x = ∑ k, x (e.symm k) * μ (e.symm k) := by
  have := Fintype.ofEquiv (Fin 8) e.symm
  rw [weightPairing, linearCombination_apply, sum_fintype _ _ (by simp),
    e.symm.sum_comp (fun i => x i * μ i)]
  exact Finset.sum_congr rfl fun i _ => by simp [he.d_eq_one hD i]

/-- The highest root of `E₈`. -/
theorem isHighestRoot (hD : D.IsNormalisedSimple) : D.IsHighestRoot (e8BranchRoot e 0) := by
  have := Fintype.ofEquiv (Fin 8) e.symm
  obtain ⟨θ, hθ⟩ := hD.1.exists_isHighestRoot
  suffices θ = e8BranchRoot e 0 by rwa [← this]
  have hy : ∀ k, 0 ≤ D.rootLattice.coroot (e.symm k) θ := fun k =>
    hθ.coroot_nonneg hD.1.1 _
  have hv : ∀ k, 0 ≤ θ (e.symm k) := fun k => hθ.1.2 _
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := he.coroot_eqs θ
  have hlen : ∑ k, θ (e.symm k) * D.rootLattice.coroot (e.symm k) θ = 2 := by
    obtain ⟨⟨g, hg, j, hgj⟩, -⟩ := hθ.1
    have h2 : D.form θ θ = 2 := by
      rw [← hgj, D.form_of_mem_weylGroup hg, form_single, dot_self, he.d_eq_one hD]
      norm_num
    rw [← h2, e.symm.sum_comp (fun i => θ i * D.rootLattice.coroot i θ), form_eq_sum_coroot,
      sum_fintype _ _ (by simp)]
    exact Finset.sum_congr rfl fun i _ => by simp [he.d_eq_one hD i]
  have hterm : ∀ k, θ (e.symm k) * D.rootLattice.coroot (e.symm k) θ ≤ 2 := fun k =>
    hlen ▸ Finset.single_le_sum (f := fun k => θ (e.symm k) * D.rootLattice.coroot (e.symm k) θ)
      (fun k _ => mul_nonneg (hv k) (hy k)) (Finset.mem_univ k)
  rw [Fin.sum_univ_eight] at hlen
  -- at a node where the coroot is non-zero the coefficient is at most two
  have hsmall : ∀ k, D.rootLattice.coroot (e.symm k) θ = 0 ∨ θ (e.symm k) ≤ 2 := fun k => by
    rcases eq_or_lt_of_le (hy k) with h | h
    · exact Or.inl h.symm
    · exact Or.inr ((le_mul_of_one_le_right (hv k) h).trans (hterm k))
  have y0 := hy 0; have y1 := hy 1; have y2 := hy 2; have y3 := hy 3
  have y4 := hy 4; have y5 := hy 5; have y6 := hy 6; have y7 := hy 7
  have z0 : D.rootLattice.coroot (e.symm 0) θ = 0 := by have := hsmall 0; omega
  have z1 : D.rootLattice.coroot (e.symm 1) θ = 0 := by have := hsmall 1; omega
  have z2 : D.rootLattice.coroot (e.symm 2) θ = 0 := by have := hsmall 2; omega
  have z3 : D.rootLattice.coroot (e.symm 3) θ = 0 := by have := hsmall 3; omega
  have z4 : D.rootLattice.coroot (e.symm 4) θ = 0 := by have := hsmall 4; omega
  have z5 : D.rootLattice.coroot (e.symm 5) θ = 0 := by have := hsmall 5; omega
  have z6 : D.rootLattice.coroot (e.symm 6) θ = 0 := by have := hsmall 6; omega
  have h7 : θ (e.symm 7) = 2 := by
    have e7 : θ (e.symm 7) = 2 * D.rootLattice.coroot (e.symm 7) θ := by omega
    rw [z0, z1, z2, z3, z4, z5, z6, e7] at hlen
    nlinarith
  refine ext_coordinates (e := e) fun k => ?_
  rw [e8BranchRoot_apply]
  fin_cases k <;> simp [e8BranchCoefficient] <;> omega

omit he in
/-- The highest root is above the other four roots of the branch. -/
lemma e8BranchRoot_nonneg (r : Fin 5) : 0 ≤ e8BranchRoot e r := fun i => by
  obtain ⟨k, rfl⟩ := e.symm.surjective i
  simp only [Finsupp.coe_zero, Pi.zero_apply, e8BranchRoot_apply]
  fin_cases r <;> fin_cases k <;> simp [e8BranchCoefficient]

/-- The roots of the branch. -/
theorem mem_positiveRoots_branchRoot (hD : D.IsNormalisedSimple) :
    ∀ r, e8BranchRoot e r ∈ D.positiveRoots := by
  intro r
  induction r using Fin.induction with
  | zero => exact (he.isHighestRoot hD).1
  | succ r hr =>
    obtain ⟨⟨g, hg, j, hgj⟩, -⟩ := hr
    refine ⟨⟨D.simpleReflection (e.symm (![7, 6, 5, 4] r)) * g,
      mul_mem (D.simpleReflection_mem_weylGroup _) hg, j, ext_coordinates (e := e) fun k => ?_⟩,
      e8BranchRoot_nonneg r.succ⟩
    rw [LinearEquiv.mul_apply, hgj, simpleReflection_eq_sub_single, Finsupp.sub_apply,
      e8BranchRoot_apply, e8BranchRoot_apply, he.coroot_apply, e8BranchCoefficient_succ r k]
    simp only [e8BranchRoot_apply]
    congr 1
    by_cases hk : k = ![7, 6, 5, 4] r
    · rw [if_pos hk, hk, single_eq_same]
    · rw [if_neg hk, single_eq_of_ne (fun h => hk (e.symm.injective h))]

/-- The dominant elements of the root lattice below the highest root are zero and itself. -/
theorem eq_zero_or_eq_of_dominant_le {η : I →₀ ℤ} (hle : η ≤ e8BranchRoot e 0)
    (hd : ∀ i, 0 ≤ D.rootLattice.coroot i η) : η = 0 ∨ η = e8BranchRoot e 0 := by
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := he.coroot_eqs η
  have hv : ∀ k, η (e.symm k) ≤ e8BranchCoefficient 0 k := fun k =>
    (hle _).trans_eq (e8BranchRoot_apply 0 k)
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3
  have v4 := hv 4; have v5 := hv 5; have v6 := hv 6; have v7 := hv 7
  simp [e8BranchCoefficient] at v0 v1 v2 v3 v4 v5 v6 v7
  have y0 := hd (e.symm 0); have y1 := hd (e.symm 1); have y2 := hd (e.symm 2)
  have y3 := hd (e.symm 3); have y4 := hd (e.symm 4); have y5 := hd (e.symm 5)
  have y6 := hd (e.symm 6); have y7 := hd (e.symm 7)
  -- two rows of the inverse Cartan matrix
  have x7 : η (e.symm 7) = 2 * D.rootLattice.coroot (e.symm 0) η +
      3 * D.rootLattice.coroot (e.symm 1) η + 4 * D.rootLattice.coroot (e.symm 2) η +
      6 * D.rootLattice.coroot (e.symm 3) η + 5 * D.rootLattice.coroot (e.symm 4) η +
      4 * D.rootLattice.coroot (e.symm 5) η + 3 * D.rootLattice.coroot (e.symm 6) η +
      2 * D.rootLattice.coroot (e.symm 7) η := by omega
  have x0 : η (e.symm 0) = 4 * D.rootLattice.coroot (e.symm 0) η +
      5 * D.rootLattice.coroot (e.symm 1) η + 7 * D.rootLattice.coroot (e.symm 2) η +
      10 * D.rootLattice.coroot (e.symm 3) η + 8 * D.rootLattice.coroot (e.symm 4) η +
      6 * D.rootLattice.coroot (e.symm 5) η + 4 * D.rootLattice.coroot (e.symm 6) η +
      2 * D.rootLattice.coroot (e.symm 7) η := by omega
  have hy : ∀ k, D.rootLattice.coroot (e.symm k) η = 0 ∨ (k = 7 ∧ η (e.symm 7) = 2 ∧
      D.rootLattice.coroot (e.symm k) η = 1) := by
    clear q0 q1 q2 q3 q4 q5 q6 q7
    intro k
    fin_cases k <;> simp <;> omega
  have z0 := hy 0; have z1 := hy 1; have z2 := hy 2; have z3 := hy 3
  have z4 := hy 4; have z5 := hy 5; have z6 := hy 6; have z7 := hy 7
  simp at z0 z1 z2 z3 z4 z5 z6 z7
  rcases z7 with z7 | ⟨h7, z7⟩
  · refine Or.inl (ext_coordinates (e := e) fun k => ?_)
    fin_cases k <;> simp <;> omega
  · refine Or.inr (ext_coordinates (e := e) fun k => ?_)
    rw [e8BranchRoot_apply]
    fin_cases k <;> simp [e8BranchCoefficient] <;> omega

end IsE8Labelling

end Canon.CartanDatum
