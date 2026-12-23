/-
The congruence subgroup theorem for a modular category, from two families of traces.
-/
import Canon.Lemmas.ModularData.Congruence
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.ModularRepresentation
import Canon.Lemmas.TensorCat.ModularUnitary

/-!
# The kernel of the projective modular representation and traces of rotation operators

For a modular category over an algebraically closed field of characteristic zero, with `N` the
order of the diagonal matrix of the twists, this file reduces the inclusion
`Γ(N) ≤ ker (modularRep k θ)` to the existence of two families of matrices of traces, by the
matrix form `ModularData.Gamma_le_ker_of_trace_families_of_isPrimitiveRoot` of the argument of
Ng and Schauenburg.  The numerical hypotheses of that statement (Verlinde's formula, the values
of the S-matrix on the unit class, Vafa's theorem) are supplied here.

* `TensorCat.IsModular.isOfFinOrder_diagonal_twistScalar`: the T-matrix has finite order.
* `TensorCat.IsModular.Gamma_le_ker_modularRep_of_trace_families`: the reduction.
* `TensorCat.IsModular.not_Gamma_le_ker_modularRep_of_lt` and
  `TensorCat.IsModular.isCongruenceSubgroup_ker_modularRep_of_Gamma_le`: minimality of the
  level and the congruence property, from the inclusion.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- In a modular category over an algebraically closed field of characteristic zero the
diagonal matrix of the twists has finite order: each twist is a root of unity, by Vafa's
theorem. -/
theorem IsModular.isOfFinOrder_diagonal_twistScalar {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    IsOfFinOrder (twistMatrix k θ) := by
  choose n hn hθ using h.exists_twistScalar_pow_eq_one k
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨∏ a, n a, Finset.prod_pos fun a _ => hn a, ?_⟩
  rw [twistMatrix_pow_eq_one_iff]
  intro a
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ a)
  rw [hq, pow_mul, hθ a, one_pow]

omit [IsAlgClosed k] [CharZero k] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- Every twist has order dividing the order of the diagonal matrix of the twists. -/
theorem twistScalar_pow_orderOf_diagonal (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) :
    twistScalar k θ a.out ^ orderOf (twistMatrix k θ) = 1 :=
  (twistMatrix_pow_eq_one_iff k θ _).mp (pow_orderOf_eq_one (twistMatrix k θ)) a

/-- **The congruence subgroup theorem for a modular category, from two families of traces.**
Let `N` be the order of the diagonal matrix of the twists of a modular category over an
algebraically closed field of characteristic zero.  Suppose that for every class `a` of simple
objects there are matrices `ΘL a m l` and `ΘR a l m`, indexed by the classes, whose entries are
the traces of the `l`-th and `m`-th powers of endomorphisms of finite-dimensional spaces, the
`m`-th and `l`-th powers of these endomorphisms being the ratios of twists, that the S-matrix
intertwines them, `S * ΘL a m l = ΘR a l m * S`, and that `ΘL a 1 0` is the fusion matrix of
`a`.  Then `Γ(N)` lies in the kernel of the projective modular representation. -/
theorem IsModular.Gamma_le_ker_modularRep_of_trace_families {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ)
    (ΘL ΘR : SimpleClass C → ℕ → ℕ → Matrix (SimpleClass C) (SimpleClass C) k)
    (hL : ∀ a m x b, 1 ≤ m → ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ m = (twistScalar k θ x.out / twistScalar k θ b.out) • (1 : Module.End k V) ∧
        ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l))
    (hR : ∀ a l i x, 1 ≤ l → ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ l = (twistScalar k θ x.out / twistScalar k θ i.out) • (1 : Module.End k V) ∧
        ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m))
    (hF : ∀ a m l, 1 ≤ m → 1 ≤ l → sMatrix k θ * ΘL a m l = ΘR a l m * sMatrix k θ)
    (h0 : ∀ a x b, ΘL a 1 0 x b = (fusionCoeff k a.out b.out x.out : k)) :
    CongruenceSubgroup.Gamma (orderOf (twistMatrix k θ)) ≤ (modularRep k θ).ker := by
  have := h.1.1
  have hr := h.1.2
  obtain ⟨A, B, hA, hB, hS, hT⟩ := h.exists_modularRep k
  have hNpos := (h.isOfFinOrder_diagonal_twistScalar k).orderOf_pos
  set N := orderOf (twistMatrix k θ) with hNdef
  have : NeZero N := ⟨hNpos.ne'⟩
  have : NeZero (N : k) := ⟨Nat.cast_ne_zero.mpr hNpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) f).imp fun _ h => h.symm
  have hd : ∀ x : SimpleClass C, ribbonScalarDim k θ x.out ≠ 0 :=
    fun x => ribbonScalarDim_ne_zero k θ x.out
  -- the matrix of `S` is inverse to the S-matrix, up to the global dimension
  have hsA := ModularData.S_mul_dualS (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.out)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) hd (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
  have hc := ModularData.sum_dim_sq_ne_zero (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k)
    (one := SimpleClass.unit k C) (S := sMatrix k θ)
    (d := fun x => ribbonScalarDim k θ x.out)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) hd (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
  have hEq : (Matrix.of fun a b : SimpleClass C => sMatrix k θ (SimpleClass.dual k a) b) =
      (A : Matrix (SimpleClass C) (SimpleClass C) k) := by
    ext a b
    rw [Matrix.of_apply, hA]
    exact (endScalar_sPairing_rightDual_out k θ a b).symm
  rw [hEq] at hsA
  have hAs : (A : Matrix (SimpleClass C) (SimpleClass C) k) * sMatrix k θ =
      (∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2) •
        (1 : Matrix (SimpleClass C) (SimpleClass C) k) := by
    have h1 : ((∑ x : SimpleClass C, ribbonScalarDim k θ x.out ^ 2)⁻¹ • sMatrix k θ) *
        (A : Matrix (SimpleClass C) (SimpleClass C) k) = 1 := by
      rw [Matrix.smul_mul, hsA, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have h2 := mul_eq_one_comm.mp h1
    rw [Matrix.mul_smul] at h2
    rw [← one_smul k ((A : Matrix (SimpleClass C) (SimpleClass C) k) * sMatrix k θ),
      ← mul_inv_cancel₀ hc, ← smul_smul, h2]
  have hone : ∀ x : SimpleClass C,
      sMatrix k θ x (SimpleClass.unit k C) = ribbonScalarDim k θ x.out :=
    sMatrix_unit_right k θ
  refine ModularData.Gamma_le_ker_of_trace_families_of_isPrimitiveRoot (modularRep k θ) hS hT
    (s := sMatrix k θ) (θ := fun a => twistScalar k θ a.out) (zero := SimpleClass.unit k C)
    hNpos hζ hAs hc hB (fun a => twistScalar_pow_orderOf_diagonal k θ a) ?_ ?_ ?_
    ΘL ΘR hL hR hF ?_ ?_
  · rw [hone, ribbonScalarDim_unit_out k θ hr.1]
  · intro a
    rw [sMatrix_symm]
  · intro a
    rw [hone]
    exact hd a
  · intro a
    have h1 := ModularData.S_mul_fusionMatrix (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (S := sMatrix k θ)
      (d := fun x => ribbonScalarDim k θ x.out) (sMatrix_mul_sMatrix k θ hr.1) hd a
    have h2 : ΘL a 1 0 = Matrix.of fun w z : SimpleClass C =>
        (fusionCoeff k a.out z.out w.out : k) := by
      ext x b
      rw [h0, Matrix.of_apply]
    rw [h2, h1]
    congr 2
    funext i
    rw [hone]
  · intro a
    rw [h0, SimpleClass.fusionCoeff_unit_right k hsplit, if_pos rfl, Nat.cast_one]
    exact one_ne_zero

omit [CharZero k] in
/-- In a modular category over an algebraically closed field, if `Γ(N)` lies in the kernel of
the projective modular representation, `N` being the order of the diagonal matrix of the
twists, then no smaller positive level has this property. -/
theorem IsModular.not_Gamma_le_ker_modularRep_of_lt {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    {n : ℕ} (hn : 0 < n)
    (hlt : n < orderOf (twistMatrix k θ)) :
    ¬ CongruenceSubgroup.Gamma n ≤ (modularRep k θ).ker := by
  intro hle
  exact absurd (Nat.le_of_dvd hn (h.orderOf_dvd_of_Gamma_le_ker k n hle)) (not_le.mpr hlt)

/-- In a modular category over an algebraically closed field of characteristic zero, if `Γ(N)`
lies in the kernel of the projective modular representation, `N` being the order of the
diagonal matrix of the twists, then the kernel is a congruence subgroup. -/
theorem IsModular.isCongruenceSubgroup_ker_modularRep_of_Gamma_le {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ)
    (hle : CongruenceSubgroup.Gamma (orderOf (twistMatrix k θ)) ≤ (modularRep k θ).ker) :
    CongruenceSubgroup.IsCongruenceSubgroup (modularRep k θ).ker :=
  ⟨_, (h.isOfFinOrder_diagonal_twistScalar k).orderOf_pos.ne', hle⟩

end TensorCat
