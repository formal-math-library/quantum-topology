import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Geometry
import Canon.Other.Proofs.Lemmas.QuantumGroup.E8.Datum
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylAntisymmetric

/-!
# Fundamental weights of `E₈` at level `30`

At level `30`, the Coxeter number, the fundamental alcove of `E₈` contains no weight but zero. Of
the fundamental weights shifted by `ρ`, three lie on walls; along the long branch the other five
are exchanged, in pairs with singular or regular shifted weights, by the reflections in the roots
of the branch, so that their Weyl products differ by a sign from known ones. Between two weights
that differ by a root of the branch there is no other dominant weight.

## Main definitions

* `Canon.CartanDatum.e8Weight`: the fundamental weight of a node.

## Main statements

* `Canon.CartanDatum.IsE8Labelling.rootHom_branchRoot_zero`, `rootHom_branchRoot_succ`
* `Canon.CartanDatum.IsE8Labelling.weylProduct_e8Weight_eq_zero`
* `Canon.CartanDatum.IsE8Labelling.weylProduct_e8Weight_seven`
* `Canon.CartanDatum.IsE8Labelling.eq_or_eq_of_between`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}

/-- Translations by multiples of root lattice elements keep the Weyl product when the order of
`ζ²` divides them. -/
lemma IsFiniteType.weylProduct_add_smul_rootHom (h : D.IsFiniteType) {c : ℤ}
    (hc : (orderOf (ζ ^ 2) : ℤ) ∣ c) (β : I →₀ ℤ) (x : I → ℤ) :
    D.weylProduct ζ (x + c • D.weightLattice.rootHom β) = D.weylProduct ζ x := by
  induction β using Finsupp.induction_linear generalizing x with
  | zero => simp
  | add a b ha hb => rw [map_add, smul_add, ← add_assoc, hb, ha]
  | single i n =>
    rw [RootDatum.rootHom_single, smul_smul,
      h.weylProduct_add_root i (orderOf_dvd_iff_zpow_eq_one.1 ((hc.mul_right n).mul_right _))]

/-- A point and its translate by a positive root `β` of squared length two have opposite Weyl
products when the first pairs with `β` to one more than a multiple of the order of `ζ²`. -/
lemma IsFiniteType.weylProduct_sub_rootHom (h : D.IsFiniteType) {β : I →₀ ℤ}
    (hβ : β ∈ D.positiveRoots) (hd : ∀ i, D.d i = 1) {x : I → ℤ}
    (hx : (orderOf (ζ ^ 2) : ℤ) ∣ D.weightPairing x β - 1) :
    D.weylProduct ζ (x - D.weightLattice.rootHom β) = -D.weylProduct ζ x := by
  have := h.1
  obtain ⟨⟨γ, hγ, j, hγj⟩, -⟩ := hβ
  obtain ⟨w, hw, hroot, hpair⟩ := exists_weight_companion hγ
  set g := w * D.weightLattice.reflection j * w⁻¹ with hg
  have hgW : g ∈ D.weightLattice.weylGroup :=
    mul_mem (mul_mem hw (Subgroup.subset_closure ⟨j, rfl⟩)) (inv_mem hw)
  have hdet : (LinearEquiv.det g : ℤ) = -1 := by
    rw [hg, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left,
      det_weightLattice_reflection]
  have happ : g x = x - D.weightPairing x β • D.weightLattice.rootHom β := by
    have hp : D.weightPairing x β = (w⁻¹ x) j := by
      have e := hpair (w⁻¹ x) (single j 1)
      rw [hγj, ← LinearEquiv.mul_apply, mul_inv_cancel, weightPairing_single, hd j,
        Nat.cast_one, one_mul, one_mul] at e
      exact e
    rw [hg, LinearEquiv.mul_apply, LinearEquiv.mul_apply, RootDatum.reflection_apply, map_sub,
      map_zsmul, ← LinearEquiv.mul_apply, mul_inv_cancel, hp, ← hγj, ← hroot,
      RootDatum.rootHom_single, one_smul]
    rfl
  have e := h.weylProduct_weylGroup (ζ := ζ) hgW x
  rw [hdet, Int.cast_neg, Int.cast_one, neg_one_mul, happ,
    ← h.weylProduct_add_smul_rootHom hx β] at e
  rw [← e]
  congr 1
  module

/-- The fundamental weight of a node. -/
def e8Weight (e : I ≃ Fin 8) (j : Fin 8) : I → ℤ := fun i => if e i = j then 1 else 0

@[simp] lemma e8Weight_apply (e : I ≃ Fin 8) (j i : Fin 8) :
    e8Weight e j (e.symm i) = if i = j then 1 else 0 := by
  simp [e8Weight]

namespace IsE8Labelling

variable {e : I ≃ Fin 8} (he : D.IsE8Labelling e)
include he

/-- The image of the root lattice in coordinates. -/
lemma rootHom_apply (x : I →₀ ℤ) (j : Fin 8) :
    D.weightLattice.rootHom x (e.symm j) = ∑ l, CartanMatrix.E₈ j l * x (e.symm l) := by
  rw [← he.coroot_apply]
  exact D.weightLattice.coroot_rootHom _ x

/-- The highest root is the last fundamental weight. -/
theorem rootHom_branchRoot_zero :
    D.weightLattice.rootHom (e8BranchRoot e 0) = e8Weight e 7 := by
  have key : ∀ j : Fin 8, ∑ l, CartanMatrix.E₈ j l * e8BranchCoefficient 0 l =
      if j = 7 then 1 else 0 := by decide +kernel
  funext i
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  simpa [he.rootHom_apply] using key j

/-- The other roots of the branch are differences of consecutive fundamental weights. -/
theorem rootHom_branchRoot_succ (r : Fin 4) :
    D.weightLattice.rootHom (e8BranchRoot e r.succ) =
      e8Weight e ((![6, 5, 4, 3] : Fin 4 → Fin 8) r) -
        e8Weight e ((![7, 6, 5, 4] : Fin 4 → Fin 8) r) := by
  have key : ∀ (r : Fin 4) (j : Fin 8),
      ∑ l, CartanMatrix.E₈ j l * e8BranchCoefficient r.succ l =
        (if j = (![6, 5, 4, 3] : Fin 4 → Fin 8) r then 1 else 0) -
          if j = (![7, 6, 5, 4] : Fin 4 → Fin 8) r then 1 else 0 := by decide +kernel
  funext i
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  simpa [he.rootHom_apply] using key r j

variable (hD : D.IsNormalisedSimple)
include hD

/-- The pairing of a root of the branch with `ρ` plus fundamental weights. -/
lemma weightPairing_branchRoot (r : Fin 5) (μ : I → ℤ) :
    D.weightPairing (μ + D.weylVector) (e8BranchRoot e r) =
      ∑ l, e8BranchCoefficient r l * (μ (e.symm l) + 1) := by
  rw [he.weightPairing_eq hD]
  simp [weylVector]

variable (hord : orderOf (ζ ^ 2) = 30)
include hord

/-- The Weyl product at `ρ` is not zero. -/
theorem weylProduct_weylVector_ne_zero : D.weylProduct ζ D.weylVector ≠ 0 := by
  rw [Ne, hD.1.1.weylProduct_eq_zero_iff, hord]
  rintro ⟨β, hβ, hdvd⟩
  have hle := weightPairing_mono (D := D) (x := D.weylVector) (fun i => by simp [weylVector])
    ((he.isHighestRoot hD).2 β hβ)
  have hθ : D.weightPairing D.weylVector (e8BranchRoot e 0) = 29 := by
    rw [he.weightPairing_eq hD]
    simp [weylVector, Fin.sum_univ_eight, e8BranchCoefficient]
  have hpos : 0 < D.weightPairing D.weylVector β := by
    rw [he.weightPairing_eq hD]
    refine Finset.sum_pos' (fun l _ => by simpa [weylVector] using hβ.2 (e.symm l)) ?_
    by_contra! hall
    refine ne_zero_of_mem_positiveRoots hβ (ext_coordinates (e := e) fun l => ?_)
    exact le_antisymm (by simpa [weylVector] using hall l (Finset.mem_univ l)) (hβ.2 (e.symm l))
  have := Int.le_of_dvd hpos hdvd
  omega

/-- Three fundamental weights shifted by `ρ` lie on walls. -/
theorem weylProduct_e8Weight_eq_zero {j : Fin 8} (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    D.weylProduct ζ (e8Weight e j + D.weylVector) = 0 := by
  rw [hD.1.1.weylProduct_eq_zero_iff, hord]
  rcases hj with rfl | rfl | rfl <;>
    [refine ⟨_, he.mem_positiveRoots_branchRoot hD 1, ?_⟩;
      refine ⟨_, he.mem_positiveRoots_branchRoot hD 2, ?_⟩;
      refine ⟨_, he.mem_positiveRoots_branchRoot hD 3, ?_⟩] <;>
    rw [he.weightPairing_branchRoot hD] <;>
    simp [Fin.sum_univ_eight, e8BranchCoefficient]

/-- A fundamental weight of the branch plus the highest root is on a wall. -/
theorem weylProduct_branch_add_eq_zero (r : Fin 4) :
    D.weylProduct ζ
      (e8Weight e ((![7, 6, 5, 4] : Fin 4 → Fin 8) r) + e8Weight e 7 + D.weylVector) = 0 := by
  rw [hD.1.1.weylProduct_eq_zero_iff, hord]
  refine ⟨_, he.mem_positiveRoots_branchRoot hD r.succ, ?_⟩
  rw [he.weightPairing_branchRoot hD]
  fin_cases r <;> simp [Fin.sum_univ_eight, e8BranchCoefficient]

/-- The Weyl product at the highest root is opposite to that at zero. -/
theorem weylProduct_e8Weight_seven :
    D.weylProduct ζ (e8Weight e 7 + D.weylVector) = -D.weylProduct ζ D.weylVector := by
  have e1 := hD.1.1.weylProduct_sub_rootHom (ζ := ζ) (x := e8Weight e 7 + D.weylVector)
    (he.mem_positiveRoots_branchRoot hD 0) (he.d_eq_one hD) (by
      rw [hord, he.weightPairing_branchRoot hD]
      simp [Fin.sum_univ_eight, e8BranchCoefficient])
  rw [he.rootHom_branchRoot_zero, add_sub_cancel_left] at e1
  rw [e1, neg_neg]

/-- Consecutive fundamental weights of the branch have opposite Weyl products. -/
theorem weylProduct_e8Weight_branch (r : Fin 4) :
    D.weylProduct ζ (e8Weight e ((![6, 5, 4, 3] : Fin 4 → Fin 8) r) + D.weylVector) =
      -D.weylProduct ζ (e8Weight e ((![7, 6, 5, 4] : Fin 4 → Fin 8) r) + D.weylVector) := by
  have e1 := hD.1.1.weylProduct_sub_rootHom (ζ := ζ)
    (x := e8Weight e ((![6, 5, 4, 3] : Fin 4 → Fin 8) r) + D.weylVector)
    (he.mem_positiveRoots_branchRoot hD r.succ) (he.d_eq_one hD) (by
      rw [hord, he.weightPairing_branchRoot hD]
      fin_cases r <;> simp [Fin.sum_univ_eight, e8BranchCoefficient])
  rw [he.rootHom_branchRoot_succ, show ∀ a b c : I → ℤ, a + c - (a - b) = b + c from
    fun a b c => by abel] at e1
  rw [e1, neg_neg]

/-- The five fundamental weights of the long branch are off all walls. -/
theorem weylProduct_e8Weight_ne_zero {j : Fin 8} (hj : 3 ≤ j) :
    D.weylProduct ζ (e8Weight e j + D.weylVector) ≠ 0 := by
  have h7 : D.weylProduct ζ (e8Weight e 7 + D.weylVector) ≠ 0 := by
    rw [he.weylProduct_e8Weight_seven hD hord, neg_ne_zero]
    exact he.weylProduct_weylVector_ne_zero hD hord
  have h6 : D.weylProduct ζ (e8Weight e 6 + D.weylVector) ≠ 0 := by
    rw [show (6 : Fin 8) = (![6, 5, 4, 3] : Fin 4 → Fin 8) 0 from rfl,
      he.weylProduct_e8Weight_branch hD hord, neg_ne_zero]
    exact h7
  have h5 : D.weylProduct ζ (e8Weight e 5 + D.weylVector) ≠ 0 := by
    rw [show (5 : Fin 8) = (![6, 5, 4, 3] : Fin 4 → Fin 8) 1 from rfl,
      he.weylProduct_e8Weight_branch hD hord, neg_ne_zero]
    exact h6
  have h4 : D.weylProduct ζ (e8Weight e 4 + D.weylVector) ≠ 0 := by
    rw [show (4 : Fin 8) = (![6, 5, 4, 3] : Fin 4 → Fin 8) 2 from rfl,
      he.weylProduct_e8Weight_branch hD hord, neg_ne_zero]
    exact h5
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · change D.weylProduct ζ (e8Weight e ((![6, 5, 4, 3] : Fin 4 → Fin 8) 3) + D.weylVector) ≠ 0
    rw [he.weylProduct_e8Weight_branch hD hord, neg_ne_zero]
    exact h4
  exacts [h4, h5, h6, h7]

omit hord in
/-- No other dominant weight lies between a fundamental weight of the branch and the weight one
step lower on the branch plus the highest root. -/
theorem eq_or_eq_of_between (r : Fin 4) {κ : I → ℤ} (hκ : ∀ i, 0 ≤ κ i) {x y : I →₀ ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxe : κ + D.weightLattice.rootHom x =
      e8Weight e ((![7, 6, 5, 4] : Fin 4 → Fin 8) r) + e8Weight e 7)
    (hye : κ = e8Weight e ((![6, 5, 4, 3] : Fin 4 → Fin 8) r) + D.weightLattice.rootHom y) :
    κ = e8Weight e ((![6, 5, 4, 3] : Fin 4 → Fin 8) r) ∨
      κ = e8Weight e ((![7, 6, 5, 4] : Fin 4 → Fin 8) r) + e8Weight e 7 := by
  have hxy : x + y = e8BranchRoot e 0 - e8BranchRoot e r.succ :=
    hD.1.1.rootHom_injective <| by
      rw [map_add, map_sub, he.rootHom_branchRoot_zero, he.rootHom_branchRoot_succ]
      linear_combination (norm := abel) hxe - hye
  suffices x = 0 ∨ y = 0 by
    rcases this with rfl | rfl
    · exact Or.inr (by simpa using hxe)
    · exact Or.inl (by simpa using hye)
  have hb : ∀ l, x (e.symm l) + y (e.symm l) =
      e8BranchCoefficient 0 l - e8BranchCoefficient r.succ l := fun l => by
    have := DFunLike.congr_fun hxy (e.symm l)
    simpa using this
  have hdom : ∀ l, D.weightLattice.rootHom x (e.symm l) ≤
      e8Weight e ((![7, 6, 5, 4] : Fin 4 → Fin 8) r) (e.symm l) + e8Weight e 7 (e.symm l) :=
    fun l => by
      have := congrFun hxe (e.symm l)
      simp only [Pi.add_apply] at this
      have := hκ (e.symm l)
      omega
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := he.coroot_eqs x
  have d0 := hdom 0; have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
  have d4 := hdom 4; have d5 := hdom 5; have d6 := hdom 6; have d7 := hdom 7
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have b4 := hb 4; have b5 := hb 5; have b6 := hb 6; have b7 := hb 7
  have x0 := hx (e.symm 0); have x1 := hx (e.symm 1); have x2 := hx (e.symm 2)
  have x3 := hx (e.symm 3); have x4 := hx (e.symm 4); have x5 := hx (e.symm 5)
  have x6 := hx (e.symm 6); have x7 := hx (e.symm 7)
  have y0 := hy (e.symm 0); have y1 := hy (e.symm 1); have y2 := hy (e.symm 2)
  have y3 := hy (e.symm 3); have y4 := hy (e.symm 4); have y5 := hy (e.symm 5)
  have y6 := hy (e.symm 6); have y7 := hy (e.symm 7)
  simp only [he.rootHom_apply, ← he.coroot_apply] at d0 d1 d2 d3 d4 d5 d6 d7
  simp only [Finsupp.coe_zero, Pi.zero_apply] at x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7
  have ext0 : ∀ z : I →₀ ℤ, (z (e.symm 0) = 0 ∧ z (e.symm 1) = 0 ∧ z (e.symm 2) = 0 ∧
      z (e.symm 3) = 0 ∧ z (e.symm 4) = 0 ∧ z (e.symm 5) = 0 ∧ z (e.symm 6) = 0 ∧
      z (e.symm 7) = 0) → z = 0 := fun z ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ =>
    ext_coordinates (e := e) fun l => by fin_cases l <;> simpa
  refine Or.imp (ext0 x) (ext0 y) ?_
  fin_cases r <;>
    simp [e8BranchCoefficient] at b0 b1 b2 b3 b4 b5 b6 b7 d0 d1 d2 d3 d4 d5 d6 d7 <;> omega

end IsE8Labelling

end Canon.CartanDatum

end
