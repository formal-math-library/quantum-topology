/-
The universal R-matrix on doublets of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Hexagon
import Canon.Lemmas.QuantumGroup.KMatrix.NaturalModule

/-!
# The universal R-matrix on doublets

Two objects `M`, `N` of `O_int` of quantum `sl₂`, `q = s ^ 2`, with vectors `v`, `v'` of weight
`1` and `w`, `w'` of weight `-1`, such that `E v = 0`, `F v = a w` and `F v' = b w'`.

## Main results

* `QuantumGroup.OIntRep.IsBasicRMatrix.apply_doublets`: the values of `R` on `v ⊗ v'`, `v ⊗ w'`
  and `a w ⊗ v'`.
* `QuantumGroup.OIntRep.exists_eigen_naturalModule`: a natural operator that commutes with the
  torus is diagonal on the natural module.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {k : Type u} [Field k] {s : kˣ}
  [Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType]
  [Fact (∀ n : ℕ, n ≠ 0 → (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1)]

/-- The values of the universal R-matrix on a pair of doublets of quantum `sl₂`. -/
theorem IsBasicRMatrix.apply_doublets
    {R : completionTwo (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)}
    (hR : IsBasicRMatrix R)
    {M N : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)}
    {v w : M.V} {v' w' : N.V} {a b : k}
    (hv : v ∈ M.weightPiece fun _ => 1)
    (hEv : M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = 0)
    (hv' : v' ∈ N.weightPiece fun _ => 1) (hw' : w' ∈ N.weightPiece fun _ => -1)
    (hFv : M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = a • w)
    (hFv' : N.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v' =
      b • w') :
    R.1 M N (v ⊗ₜ[k] v') = ((s ^ (-1 : ℤ) : kˣ) : k) • (v ⊗ₜ[k] v') ∧
      R.1 M N (v ⊗ₜ[k] w') = (s : k) • (v ⊗ₜ[k] w') ∧
      a • R.1 M N (w ⊗ₜ[k] v') = (a * s) • (w ⊗ₜ[k] v') +
        (b * (((s ^ (-1 : ℤ) : kˣ) : k) - ((s ^ (3 : ℤ) : kˣ) : k))) • (v ⊗ₜ[k] w') := by
  have hval : ∀ (y : Unit → ℤ) (z : N.V), z ∈ N.weightPiece y →
      R.1 M N (v ⊗ₜ[k] z) = ((s ^ (-y ()) : kˣ) : k) • (v ⊗ₜ[k] z) := by
    intro y z hz
    rw [hR.apply_tmul_of_highest hv (fun _ => hEv) hz, Sl2Braiding.scaledWeightForm_datum,
      one_mul]
  have hvv := hval _ v' hv'
  have hvw : R.1 M N (v ⊗ₜ[k] w') = (s : k) • (v ⊗ₜ[k] w') := by simpa using hval _ w' hw'
  refine ⟨hvv, hvw, ?_⟩
  have hK : ∀ (P : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)) (x : P.V), (x ∈ P.weightPiece fun _ => 1) →
      P.ρ (Uq.K k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos))
        (-Finsupp.single () 1)) x = ((s ^ (-2 : ℤ) : kˣ) : k) • x := fun P x hx => by
    rw [mem_weightPiece.1 hx, Sl2Braiding.zpow_index]
    congr 3
    simp [Sl2Braiding.weight_datum]
  have hcop : tensorRho M.ρ N.ρ
      (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) (v ⊗ₜ[k] v') =
      (((s ^ (-2 : ℤ) : kˣ) : k) * a) • (w ⊗ₜ[k] v') + b • (v ⊗ₜ[k] w') := by
    rw [tensorRho_apply, Uq.comulOp_F]
    simp [Module.endTensorEndAlgHom_apply, hFv, hFv', hK N v' hv', TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_smul, mul_comm]
  have hop : Hopf.tensorRep M.ρ N.ρ
      (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) (v ⊗ₜ[k] v') =
      a • (w ⊗ₜ[k] v') + (((s ^ (-2 : ℤ) : kˣ) : k) * b) • (v ⊗ₜ[k] w') := by
    change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map M.ρ N.ρ (Uq.comul k _ _ (Uq.F k _ _ ()))) _ = _
    rw [Uq.comul_F]
    simp [Module.endTensorEndAlgHom_apply, hFv, hFv', hK M v hv, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_smul, mul_comm]
  have h := LinearMap.congr_fun (hR.2 M N
    (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ())) (v ⊗ₜ[k] v')
  rw [Module.End.mul_apply, Module.End.mul_apply, hcop, hvv, map_smul, hop, map_add, map_smul,
    map_smul, hvw] at h
  simp only [zpow_neg, zpow_ofNat, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val] at h ⊢
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) ((s : k) ^ 2) • h

/-- A natural operator that commutes with the torus is diagonal on a module with a basis of
vectors of weights `1` and `-1`. -/
theorem exists_eigen_naturalModule
    {M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)}
    {v w : M.V} (hv : v ∈ M.weightPiece fun _ => 1) (hw : w ∈ M.weightPiece fun _ => -1)
    (hspan : ∀ z : M.V, ∃ a b : k, z = a • v + b • w) (A : Module.End k M.V)
    (hA : ∀ μ, A * M.ρ (Uq.K k _ _ μ) = M.ρ (Uq.K k _ _ μ) * A) :
    (∃ a : k, A v = a • v) ∧ ∃ b : k, A w = b • w := by
  have hne : ((((s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ (1 : ℤ) : kˣ) : k)) ≠
      ((((s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ (-1 : ℤ) : kˣ) : k)) := fun h => by
    refine (Fact.out : ∀ n : ℕ, n ≠ 0 →
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1) 2 two_ne_zero ?_
    have h1 := Units.ext h
    rw [zpow_one, zpow_neg_one] at h1
    rw [pow_two]
    nth_rewrite 2 [h1]
    exact mul_inv_cancel _
  have hKv := mem_weightPiece.1 hv (Finsupp.single () 1)
  have hKw := mem_weightPiece.1 hw (Finsupp.single () 1)
  simp only [Sl2Braiding.weight_datum, Finsupp.single_eq_same, mul_one] at hKv hKw
  have key : ∀ (z : M.V) (p : k), M.ρ (Uq.K k _ _ (Finsupp.single () 1)) z = p • z →
      ∀ a b : k, A z = a • v + b • w →
      M.ρ (Uq.K k _ _ (Finsupp.single () 1)) (A z) = p • (a • v + b • w) :=
    fun z p hz a b hab => by
      rw [← Module.End.mul_apply, ← hA, Module.End.mul_apply, hz, map_smul, hab]
  constructor
  · obtain ⟨a, b, h⟩ := hspan (A v)
    have h1 := key v _ hKv a b h
    rw [h, map_add, map_smul, map_smul, hKv, hKw, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul, mul_comm a, add_right_inj, ← sub_eq_zero, ← sub_smul, mul_comm b, ← sub_mul,
      mul_smul, smul_eq_zero] at h1
    exact ⟨a, by rw [h, h1.resolve_left (sub_ne_zero.2 hne.symm), add_zero]⟩
  · obtain ⟨a, b, h⟩ := hspan (A w)
    have h1 := key w _ hKw a b h
    rw [h, map_add, map_smul, map_smul, hKv, hKw, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul, mul_comm b, add_left_inj, ← sub_eq_zero, ← sub_smul, mul_comm a, ← sub_mul,
      mul_smul, smul_eq_zero] at h1
    exact ⟨b, by rw [h, h1.resolve_left (sub_ne_zero.2 hne), zero_add]⟩

end QuantumGroup.OIntRep
