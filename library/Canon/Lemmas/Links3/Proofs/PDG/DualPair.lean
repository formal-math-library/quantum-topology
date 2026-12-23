import Canon.Lemmas.PDG.Morita.DualPair
import Canon.Published3.PDG.DualPair

/-!
# Dual p-complexes

The proofs on p-DG algebras describe a duality `PDG.Mod.DualPair P Q` between two p-complexes by a
pairing with a finite homogeneous family that inverts it.  Over a field, a pairing has such a family
exactly when it is a duality `Published3.PDG.DualPair P Q`, a perfect pairing.  The family is then
determined by the pairing as an element of `P ⊗ Q`.

## Main results

* `Published3.Links.PDG.DualPair.exists_pairing_eq_iff`: the pairings agree.
* `Published3.Links.PDG.DualPair.sum_tmul_eq`: the pairing determines the family.
-/

open Module

open scoped TensorProduct

namespace Published3.Links.PDG.DualPair

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {δ : ℤ}
  {P Q : _root_.PDG.Mod (Published3.PDG.ground k p δ)}

/-- A pairing that is inverted by a finite family is perfect. -/
theorem isPerfPair_pairing (D : _root_.PDG.Mod.DualPair P Q) : D.pairing.IsPerfPair := by
  have key {P Q : _root_.PDG.Mod (Published3.PDG.ground k p δ)} (D : _root_.PDG.Mod.DualPair P Q) :
      Function.Bijective D.pairing := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun φ => ⟨∑ i, φ (D.right i) • D.left i,
      LinearMap.ext fun y => ?_⟩⟩
    · rw [← D.sum_left x]
      simp [hx]
    · conv_rhs => rw [← D.sum_right y]
      simp [mul_comm]
  exact ⟨key D, key D.symm⟩

/-- For a perfect pairing of degree zero, the vectors dual to a homogeneous basis are homogeneous of
the opposite degrees. -/
theorem dual_mem_grading (E : Published3.PDG.DualPair P Q) {ι : Type*} (b : Basis ι k P.carrier)
    {deg : ι → ℤ} (hb : ∀ i, b i ∈ P.grading (deg i)) {i : ι} {y : Q.carrier}
    (hy : ∀ x, E.pairing x y = b.coord i x) : y ∈ Q.grading (-deg i) := by
  classical
  let : DirectSum.Decomposition Q.grading := Q.isInternal.chooseDecomposition
  have := E.isPerfPair
  suffices h : y = DirectSum.decompose Q.grading y (-deg i) by
    rw [h]
    exact SetLike.coe_mem _
  refine (LinearMap.IsPerfPair.bijective_right E.pairing).1 (b.ext fun l => ?_)
  change E.pairing (b l) y = E.pairing (b l) _
  have h0 : ∀ j, deg l + j ≠ 0 →
      E.pairing (b l) (DirectSum.decompose Q.grading y j : Q.carrier) = 0 := fun j hj =>
    E.pairing_degree _ _ hj _ (hb l) _ (SetLike.coe_mem _)
  by_cases h : deg l = deg i
  · conv_lhs => rw [← DirectSum.sum_support_decompose Q.grading y, map_sum]
    refine Finset.sum_eq_single (-deg i) (fun j _ hj => h0 j (by omega)) fun hi => ?_
    rw [DFinsupp.notMem_support_iff.1 hi, ZeroMemClass.coe_zero, map_zero]
  · rw [h0 _ (by omega), hy, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne]
    rintro rfl
    exact h rfl

/-- **Dualities of p-complexes.** A pairing is part of a duality in the sense of the proofs exactly
when it is one in the official sense. -/
theorem exists_pairing_eq_iff (f : P.carrier →ₗ[k] Q.carrier →ₗ[k] k) :
    (∃ D : _root_.PDG.Mod.DualPair P Q, D.pairing = f) ↔
      ∃ E : Published3.PDG.DualPair P Q, E.pairing = f := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨{ pairing := D.pairing
             isPerfPair := isPerfPair_pairing D
             pairing_degree := D.pairing_degree
             pairing_d := fun x y => eq_neg_of_add_eq_zero_left (D.pairing_d x y) }, rfl⟩
  · rintro ⟨E, rfl⟩
    classical
    have := E.isPerfPair
    have : IsReflexive k P.carrier := .of_isPerfPair E.pairing
    let : DirectSum.Decomposition P.grading := P.isInternal.chooseDecomposition
    obtain ⟨b, deg, hb⟩ := PComplex.exists_homogeneous_basis P.grading
    choose c hc using fun i => (LinearMap.IsPerfPair.bijective_right E.pairing).2 (b.coord i)
    have hc' : ∀ i x, E.pairing x (c i) = b.coord i x := fun i x => LinearMap.congr_fun (hc i) x
    exact ⟨{ ι := Fin (finrank k P.carrier)
             left := b
             right := c
             deg := deg
             pairing := E.pairing
             left_mem := hb
             right_mem := fun i => dual_mem_grading E b hb (hc' i)
             sum_left := fun x => by simp only [hc', b.coord_apply, b.sum_repr]
             sum_right := fun y => by
               refine (LinearMap.IsPerfPair.bijective_right E.pairing).1 (b.ext fun l => ?_)
               change E.pairing (b l) _ = E.pairing (b l) y
               simp [hc', Finsupp.single_apply]
             pairing_d := fun x y => by rw [E.pairing_d, neg_add_cancel]
             pairing_degree := E.pairing_degree }, rfl⟩

/-- **The pairing determines the family that inverts it**, up to another way of writing the same
element `∑ xᵢ ⊗ yᵢ` of `P ⊗ Q`. -/
theorem sum_tmul_eq {D D' : _root_.PDG.Mod.DualPair P Q} (h : D.pairing = D'.pairing) :
    ∑ i, D.left i ⊗ₜ[k] D.right i = ∑ i, D'.left i ⊗ₜ[k] D'.right i := by
  calc _ = ∑ i, ∑ j, D'.pairing (D'.left j) (D.right i) • (D.left i ⊗ₜ[k] D'.right j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← D'.sum_right (D.right i), TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun j _ => TensorProduct.tmul_smul _ _ _
    _ = ∑ j, (∑ i, D.pairing (D'.left j) (D.right i) • D.left i) ⊗ₜ[k] D'.right j := by
        rw [Finset.sum_comm, h]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [TensorProduct.sum_tmul]
        exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul' _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [D.sum_left]

end Published3.Links.PDG.DualPair
