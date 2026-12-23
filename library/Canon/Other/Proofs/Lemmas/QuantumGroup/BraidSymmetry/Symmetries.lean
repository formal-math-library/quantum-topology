import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Nondegenerate
import Canon.Other.Proofs.Lemmas.QuantumGroup.Triangular.Model
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation

/-!
# Symmetries of a quantum group and separation of its upper triangular part

The automorphism exchanging `E i` and `F i`, the anti-automorphism fixing them, both inverting the
`K γ`; the map from the quantum group of the root lattice to that of any root datum; the elements
`K γ * x` with `x` in the image of the half are separated by `γ` and `x`.
-/

noncomputable section

open Finsupp MulOpposite

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  {k : Type*} [Field k] {q : kˣ}

variable (R q) in
/-- The automorphism `E i ↦ F i`, `F i ↦ E i`, `K γ ↦ K (-γ)`. -/
def flipHom : QuantumGroup R q →ₐ[k] QuantumGroup R q :=
  lift F E (fun γ => K (-γ)) fun a b h => by
    cases h with
    | K_zero => simp
    | K_add γ δ => rw [K_mul_K, neg_add]
    | K_mul_E γ i => simp [K_mul_F]
    | K_mul_F γ i => simp [K_mul_E]
    | E_mul_F_self i =>
      rw [neg_neg, ← neg_sub (E i * F i) (F i * E i), E_mul_F_self, ← smul_neg, neg_sub]
      rfl
    | E_mul_F_ne i j h => exact (E_mul_F_of_ne (Ne.symm h)).symm
    | serre_E i j h => exact quantumSerre_F h
    | serre_F i j h => exact quantumSerre_E h

@[simp] lemma flipHom_E (i : I) : flipHom R q (E i) = F i := by simp [flipHom]

@[simp] lemma flipHom_F (i : I) : flipHom R q (F i) = E i := by simp [flipHom]

@[simp] lemma flipHom_K (γ : X) : flipHom R q (K γ) = K (-γ) := by simp [flipHom]

lemma flipHom_flipHom (x : QuantumGroup R q) : flipHom R q (flipHom R q x) = x :=
  AlgHom.congr_fun (φ₁ := (flipHom R q).comp (flipHom R q)) (φ₂ := AlgHom.id k _)
    (algHom_ext (by simp) (by simp) (by simp)) x

variable (R q) in
/-- The anti-automorphism fixing `E i` and `F i` with `K γ ↦ K (-γ)`, as a homomorphism to the
opposite algebra. -/
def revHom : QuantumGroup R q →ₐ[k] (QuantumGroup R q)ᵐᵒᵖ :=
  lift (fun i => op (E i)) (fun i => op (F i)) (fun γ => op (K (-γ))) fun a b h => by
    cases h with
    | K_zero => simp
    | K_add γ δ => rw [← op_mul, K_mul_K, neg_add_rev]
    | K_mul_E γ i =>
      rw [← op_mul, ← op_mul, ← op_smul, K_mul_E, smul_smul, map_neg, mul_neg, ← Units.val_mul,
        ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    | K_mul_F γ i =>
      rw [← op_mul, ← op_mul, ← op_smul, K_mul_F, smul_smul, map_neg, mul_neg, neg_neg,
        ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    | E_mul_F_self i =>
      rw [← op_mul, ← op_mul, ← op_sub, ← op_sub, ← op_smul, neg_neg,
        ← neg_sub (E i * F i) (F i * E i), E_mul_F_self, ← smul_neg, neg_sub]
      rfl
    | E_mul_F_ne i j h => rw [← op_mul, ← op_mul, E_mul_F_of_ne h]
    | serre_E i j h => rw [D.quantumSerre_op, quantumSerre_E h, smul_zero, op_zero]
    | serre_F i j h => rw [D.quantumSerre_op, quantumSerre_F h, smul_zero, op_zero]

variable (R q) in
/-- The anti-automorphism fixing `E i` and `F i` with `K γ ↦ K (-γ)`. -/
def revMap : QuantumGroup R q →ₗ[k] QuantumGroup R q :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (revHom R q).toLinearMap

lemma revMap_apply (x : QuantumGroup R q) : revMap R q x = unop (revHom R q x) := rfl

@[simp] lemma revMap_E (i : I) : revMap R q (E i) = E i := by simp [revMap_apply, revHom]

@[simp] lemma revMap_F (i : I) : revMap R q (F i) = F i := by simp [revMap_apply, revHom]

@[simp] lemma revMap_K (γ : X) : revMap R q (K γ) = K (-γ) := by simp [revMap_apply, revHom]

@[simp] lemma revMap_one : revMap R q 1 = 1 := by simp [revMap_apply]

@[simp] lemma revMap_mul (x y : QuantumGroup R q) :
    revMap R q (x * y) = revMap R q y * revMap R q x := by simp [revMap_apply]

/-- The anti-automorphism respects powers. -/
lemma revMap_pow (x : QuantumGroup R q) (n : ℕ) : revMap R q (x ^ n) = revMap R q x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', revMap_mul, ih, ← pow_succ]

lemma revMap_revMap (x : QuantumGroup R q) : revMap R q (revMap R q x) = x := by
  induction (adjoin_generators (R := R) (q := q)).ge (Algebra.mem_top (x := x))
    using Algebra.adjoin_induction with
  | mem x hx => rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩ <;> simp
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b _ _ ha hb => simp [ha, hb]
  | mul a b _ _ ha hb => simp [ha, hb]

variable (R q) in
/-- The map from the quantum group of the root lattice. -/
def fromRootLattice : QuantumGroup D.rootLattice q →ₐ[k] QuantumGroup R q :=
  lift E F (fun γ => K (R.rootHom γ)) fun a b h => by
    have hco : ∀ i γ, R.coroot i (R.rootHom γ) = D.rootLattice.coroot i γ := R.coroot_rootHom
    cases h with
    | K_zero => simp
    | K_add γ δ => rw [K_mul_K, map_add]
    | K_mul_E γ i => rw [K_mul_E, hco]
    | K_mul_F γ i => rw [K_mul_F, hco]
    | E_mul_F_self i =>
      rw [E_mul_F_self, Ki_eq, show D.rootLattice.root i = single i 1 from rfl, map_neg,
        RootDatum.rootHom_single, one_smul]
    | E_mul_F_ne i j h => exact E_mul_F_of_ne h
    | serre_E i j h => exact quantumSerre_E h
    | serre_F i j h => exact quantumSerre_F h

@[simp] lemma fromRootLattice_E (i : I) : fromRootLattice R q (E i) = E i := by
  simp [fromRootLattice]

@[simp] lemma fromRootLattice_F (i : I) : fromRootLattice R q (F i) = F i := by
  simp [fromRootLattice]

@[simp] lemma fromRootLattice_K (γ : I →₀ ℤ) :
    fromRootLattice R q (K γ) = K (R.rootHom γ) := by
  simp [fromRootLattice]

lemma flipHom_posHom (x : Pos D q) : flipHom D.rootLattice q (posHom D q x) = negHom D q x :=
  AlgHom.congr_fun (φ₁ := (flipHom D.rootLattice q).comp (posHom D q))
    (Pos.hom_ext fun i => by simp) x

lemma revMap_posHom (x : Pos D q) :
    revMap D.rootLattice q (posHom D q x) = posHom D q (Pos.rev D q x) := by
  induction x using Pos.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

lemma revMap_negHom (x : Pos D q) :
    revMap D.rootLattice q (negHom D q x) = negHom D q (Pos.rev D q x) := by
  induction x using Pos.induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-! ### Separation -/

variable (D q) in
/-- The coefficient of the vectors with empty word and weight `γ`, on the quotient model. -/
def coeffAt (γ : I →₀ ℤ) :
    Carrier D.rootLattice q ⧸ serreSpan D.rootLattice q →ₗ[k] Pos D q :=
  (serreSpan D.rootLattice q).liftQ (Finsupp.lapply ([], γ)) <| Submodule.span_le.2 <| by
    classical
    rintro _ ⟨w, i, j, z, hij, rfl⟩
    have h0 : ∀ (l : I) (u : Carrier D.rootLattice q),
        opF D.rootLattice q l u ([], γ) = 0 := by
      intro l u
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single t y => obtain ⟨w, δ⟩ := t; simp
    show opFWord D.rootLattice q w (D.quantumSerre q (opF D.rootLattice q) i j z) ([], γ) = 0
    cases w with
    | cons l w => rw [opFWord_cons]; exact h0 l _
    | nil =>
      rw [opFWord_nil]
      obtain ⟨n, -, hr⟩ := D.exists_a_eq_neg hij
      simp only [CartanDatum.quantumSerre, hr, LinearMap.sum_apply, Finsupp.finsetSum_apply,
        LinearMap.smul_apply, Finsupp.smul_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      rcases Nat.eq_zero_or_pos (n + 1 - s) with h | h
      · rw [h, pow_zero, one_mul, Module.End.mul_apply, h0, smul_zero]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
        rw [hm, pow_succ', mul_assoc, mul_assoc, Module.End.mul_apply, h0, smul_zero]

lemma repr_posHom (Z : Pos D q) : ∀ y : Pos D q,
    repr D.rootLattice q (posHom D q Z) (Submodule.Quotient.mk (single ([], 0) y)) =
      Submodule.Quotient.mk (single ([], 0) (Z * y)) := by
  induction Z using Pos.induction with
  | algebraMap r =>
    intro y
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, ← Algebra.smul_def,
      ← Submodule.Quotient.mk_smul, smul_single]
  | theta i => intro y; simp
  | mul a b ha hb => intro y; rw [map_mul, map_mul, Module.End.mul_apply, hb, ha, mul_assoc]
  | add a b ha hb =>
    intro y
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, ← Submodule.Quotient.mk_add, ← single_add,
      add_mul]

lemma coeffAt_repr_K_mul_posHom (γ δ : I →₀ ℤ) (Z : Pos D q) :
    coeffAt D q δ (repr D.rootLattice q (K γ * posHom D q Z)
      (Submodule.Quotient.mk (single ([], 0) 1))) = (single γ Z : (I →₀ ℤ) →₀ Pos D q) δ := by
  classical
  rw [map_mul, Module.End.mul_apply, repr_posHom, mul_one, repr_K_mk, opK_single]
  simp only [wordExp, List.map_nil, List.sum_nil, neg_zero, zpow_zero, Units.val_one, one_smul,
    add_zero]
  show single ([], γ) Z ([], δ) = _
  simp [Finsupp.single_apply]

/-- The elements `K γ * x` with `x` in the half are separated. -/
lemma eq_zero_of_K_mul_posHom_add {γ δ : I →₀ ℤ} (hne : γ ≠ δ) {A B : Pos D q}
    (h : K γ * posHom D q A + K δ * posHom D q B = 0) : A = 0 ∧ B = 0 := by
  have key : ∀ ε, (single γ A : (I →₀ ℤ) →₀ Pos D q) ε + single δ B ε = 0 := fun ε => by
    rw [← coeffAt_repr_K_mul_posHom, ← coeffAt_repr_K_mul_posHom, ← map_add,
      ← LinearMap.add_apply, ← map_add, h, map_zero, LinearMap.zero_apply, map_zero]
  exact ⟨by simpa [Finsupp.single_eq_of_ne hne] using key γ,
    by simpa [Finsupp.single_eq_of_ne hne.symm] using key δ⟩

lemma posHom_injective : Function.Injective (posHom D q) :=
  (injective_iff_map_eq_zero _).2 fun A h => by
    have e := coeffAt_repr_K_mul_posHom (q := q) (D := D) 0 0 A
    rw [K_zero, one_mul, h, map_zero, LinearMap.zero_apply, map_zero, single_eq_same] at e
    exact e.symm

end Canon.QuantumGroup

end
