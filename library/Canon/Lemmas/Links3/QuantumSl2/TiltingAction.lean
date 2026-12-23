/-
The restricted quantum group acts on the tilting modules of quantum `sl₂` given by matrices.
-/
import Canon.Lemmas.Links3.QuantumSl2.LusztigAction
import Canon.Lemmas.Links3.QuantumSl2.TiltingRetract
import Canon.Lemmas.Links3.QuantumSl2.WeightRep
import Canon.Lemmas.Links3.RestrictedSl2.NaturalTilting
import Canon.Lemmas.QuantumSl2.TiltingGenuine
import Canon.Lemmas.Tilting.RankOneMonoidal

/-!
# The action of the restricted quantum group on tilting modules

In `QuantumSl2.IsTilting` a tilting module of quantum `sl₂` is a retract of a direct sum of tensor
powers of the fundamental module, given by matrices.  The restricted quantum group acts on such a
module, and the representation is a tilting module in the sense of Weyl filtrations,
`Tilting.isTilting`.

## Main results

* `Published3.QuantumSl2.IsLusztigAction.tensor`: the action on a tensor product.
* `Published3.QuantumSl2.exists_isLusztigAction`: the action on a tilting module.
-/

noncomputable section

namespace Published3.QuantumSl2

open QuantumGroup _root_.QuantumSl2 CategoryTheory MonoidalCategory IsLusztigAction

open scoped Kronecker TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- Genuine divided powers of order one are `E` and `F`. -/
theorem div_one_of_isGenuine {X : LusztigModule q} (h : X.IsGenuine) :
    X.divE 1 = X.obj.E ∧ X.divF 1 = X.obj.F := by
  have h1 : qFactorial q 1 = 1 := by simp [qFactorial_succ]
  have hE := h.1 1
  have hF := h.2.1 1
  rw [h1, one_smul, pow_one] at hE hF
  exact ⟨hE, hF⟩

/-- The powers of `K` on either side of a genuine divided power of `E`. -/
theorem K_pow_mul_divE {X : LusztigModule q} (h : X.IsGenuine) (a b : ℕ) :
    X.obj.K ^ a * X.divE b = (q : k) ^ (2 * (a * b)) • (X.divE b * X.obj.K ^ a) := by
  ext i j
  rw [WeightModuleB.K, Matrix.diagonal_pow, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.mul_diagonal, smul_eq_mul]
  by_cases h0 : X.divE b i j = 0
  · simp [h0]
  · simp only [Pi.pow_apply]
    rw [h.2.2.1 b i j h0, mul_comm (X.divE b i j), ← mul_assoc]
    congr 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring

/-- The quantum group acts on a retract of a finite direct sum of modules on which it acts. -/
theorem exists_isLusztigAction_of_retract {X : LusztigModule q} {J : Type} [Fintype J]
    {B : J → LusztigModule q} (gX : X.IsGenuine)
    {π : ∀ j, Restricted q →ₐ[k] Module.End k ((B j).obj.ι → k)}
    (hB : ∀ j, IsLusztigAction (B j) (π j)) (i : ∀ j, X ⟶ B j) (p : ∀ j, B j ⟶ X)
    (h : ∑ j, i j ≫ p j = 𝟙 X) : ∃ ρ, IsLusztigAction X ρ := by
  let I j := (i j).1.1.toLin'
  let P j := (p j).1.1.toLin'
  have h1 : ∑ j, P j ∘ₗ I j = LinearMap.id := by
    simp only [I, P, ← Matrix.toLin'_mul, ← map_sum,
      LusztigModule.sum_mul_eq_one_of_retract B i p h, Matrix.toLin'_one]
  have hc (j l : J) (u : Restricted q) : I j ∘ₗ P l ∘ₗ π l u = π j u ∘ₗ I j ∘ₗ P l := by
    have e : (p l ≫ i j).1.1.toLin' = I j ∘ₗ P l := Matrix.toLin'_mul _ _
    have := (hB l).isRepHom (hB j) (p l ≫ i j) u
    rwa [e] at this
  let ρ : Restricted q →ₐ[k] Module.End k (X.obj.ι → k) :=
    { toFun u := ∑ j, P j ∘ₗ π j u ∘ₗ I j
      map_one' := by simpa only [map_one, Module.End.one_eq_id, LinearMap.id_comp] using h1
      map_mul' u v := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        have e : P j ∘ₗ π j (u * v) ∘ₗ I j = ∑ l, P j ∘ₗ π j (u * v) ∘ₗ I j ∘ₗ P l ∘ₗ I l :=
          LinearMap.ext fun x => by
            conv_lhs => rw [← LinearMap.id_apply (R := k) x, ← h1]
            simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
        rw [e]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul]
        exact congrArg (fun f => P j ∘ₗ π j u ∘ₗ f ∘ₗ I l) (hc j l v).symm
      map_zero' := by simp
      map_add' u v := by
        simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, Finset.sum_add_distrib]
      commutes' c := by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_comp,
          LinearMap.comp_smul, ← Finset.smul_sum, Module.End.one_eq_id, LinearMap.id_comp, h1] }
  obtain ⟨hE1, hF1⟩ := div_one_of_isGenuine gX
  refine ⟨ρ, hE1, hF1, fun r => ?_, fun r => ?_, fun a => ?_⟩
  · change ∑ j, P j ∘ₗ π j _ ∘ₗ I j = _
    rw [LusztigModule.divE_eq_sum_of_retract B i p h, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hB j).E, Matrix.mul_assoc, Matrix.toLin'_mul, Matrix.toLin'_mul]
  · change ∑ j, P j ∘ₗ π j _ ∘ₗ I j = _
    rw [LusztigModule.divF_eq_sum_of_retract B i p h, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hB j).F, Matrix.mul_assoc, Matrix.toLin'_mul, Matrix.toLin'_mul]
  · have hI (j : J) : I j (Pi.single a 1) ∈ RestrictedUq.weightSpace (π j) fun _ => X.obj.wt a :=
      (hB j).mem_weightSpace_iff.2 fun b hb => WeightModuleB.hom_wt (i j).1 (by simpa [I] using hb)
    have ha : ∑ j, P j (I j (Pi.single a 1)) = Pi.single a 1 := by
      simpa using LinearMap.congr_fun h1 (Pi.single a 1)
    have key (u : Restricted q) (c : k) (hu : ∀ j, π j u (I j (Pi.single a 1)) =
        c • I j (Pi.single a 1)) : ρ u (Pi.single a 1) = c • Pi.single a 1 := by
      change (∑ j, P j ∘ₗ π j u ∘ₗ I j) (Pi.single a 1) = _
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, hu, map_smul, ← Finset.smul_sum, ha]
    exact fun l => ⟨key _ _ fun j => (hI j l).1, fun t => key _ _ fun j => (hI j l).2 t⟩

variable [Algebra ℚ k]

/-- A tilting module read in coordinates is a tilting module. -/
theorem isTilting_column {X : LusztigModule q} {M : Hopf.FDRep k (Restricted q)}
    (hM : Tilting.isTilting (CartanDatum.typeA 1) q M) (e : M.V ≃ₗ[k] (X.obj.ι → k)) :
    Tilting.isTilting (CartanDatum.typeA 1) q
      (column X ((e.conjAlgEquiv k).toAlgHom.comp M.ρ)) :=
  Tilting.isTilting_of_iso _ q
    (Hopf.FDRep.isoOfLinearEquiv (N := column X _) e (isRepHom_conj e)) hM

omit [Algebra ℚ k] in
/-- The quantum group acts on the fundamental module by the natural action on column vectors. -/
theorem isLusztigAction_std :
    IsLusztigAction (LusztigModule.std q) (RestrictedSl2.naturalAction k q) where
  divE_one := rfl
  divF_one := rfl
  E r := by
    refine congrArg Matrix.toLin' ((RestrictedSl2.naturalMatrix_E k q 0 r).trans ?_)
    rcases r with _ | _ | r
    · rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rfl
  F r := by
    refine congrArg Matrix.toLin' ((RestrictedSl2.naturalMatrix_F k q 0 r).trans ?_)
    rcases r with _ | _ | r
    · rfl
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · rfl
  single_mem i := by
    have h := RestrictedUq.map_weightSpace_le
      (RestrictedSl2.isRepHom_naturalCoord k q (fun _ => 1) rfl)
    fin_cases i
    · exact h _ ⟨_, Tilting.WeylModule.highestWeightVector_mem_weightSpace _ k q _,
        Tilting.WeylModule.naturalCoord_highestWeightVector _ k q _ rfl⟩
    · exact h _ ⟨_, Tilting.WeylModule.lowVector_mem_weightSpace _ k q _ rfl rfl,
        Tilting.WeylModule.naturalCoord_lowVector _ k q _ rfl⟩

/-- The quantum group acts on the unit by its counit. -/
theorem isLusztigAction_unit : IsLusztigAction (𝟙_ (LusztigModule q))
    (((LinearEquiv.funUnique Unit k k).symm.conjAlgEquiv k).toAlgHom.comp
      (Hopf.trivialRep k (Restricted q))) := by
  obtain ⟨hE, hF⟩ := div_one_of_isGenuine (LusztigModule.isGenuine_unit (q := q))
  have h0 (r : ℕ) (c : k) : (LinearEquiv.funUnique Unit k k).symm ((if r = 0 then 1 else 0) * c) =
      (if r = 0 then (1 : Matrix Unit Unit k) else 0).mulVec
        ((LinearEquiv.funUnique Unit k k).symm c) := by
    split_ifs <;> simp
  refine of_equiv (X := 𝟙_ (LusztigModule q)) (LinearEquiv.funUnique Unit k k).symm hE hF
    (fun r v => ?_) (fun r v => ?_) fun i => ?_
  · rw [Hopf.trivialRep_apply, RestrictedUq.counit_E]
    exact h0 r v
  · rw [Hopf.trivialRep_apply, RestrictedUq.counit_F]
    exact h0 r v
  · exact (Tilting.weightSpace_trivialRep_zero _ k q).ge Submodule.mem_top

/-- **Tensor products.** The action on a tensor product is that of the tensor product of the
representations, in coordinates. -/
theorem IsLusztigAction.tensor {X Y : LusztigModule q}
    {ρ : Restricted q →ₐ[k] Module.End k (X.obj.ι → k)}
    {σ : Restricted q →ₐ[k] Module.End k (Y.obj.ι → k)} (hX : IsLusztigAction X ρ)
    (hY : IsLusztigAction Y σ) (gY : Y.IsGenuine) (gXY : (X ⊗ Y).IsGenuine) :
    IsLusztigAction (X ⊗ Y) (((tensorEquivFun X.obj Y.obj).conjAlgEquiv k).toAlgHom.comp
      (Hopf.tensorRep ρ σ)) := by
  obtain ⟨hE, hF⟩ := div_one_of_isGenuine gXY
  have hd : q ^ (CartanDatum.typeA 1).d 0 = q := pow_one q
  have hk (A : Matrix X.obj.ι X.obj.ι k) (B : Matrix Y.obj.ι Y.obj.ι k) (v : X.obj.ι → k)
      (w : Y.obj.ι → k) : (A ⊗ₖ B).mulVec (tensorEquivFun X.obj Y.obj (v ⊗ₜ[k] w)) =
        tensorEquivFun X.obj Y.obj (A.toLin' v ⊗ₜ[k] B.toLin' w) :=
    (LinearMap.congr_fun (tensorEquivFun_comp_map X.obj X.obj Y.obj Y.obj A B) (v ⊗ₜ[k] w)).symm
  refine of_equiv (X := X ⊗ Y) (tensorEquivFun X.obj Y.obj) hE hF (fun r t => ?_) (fun r t => ?_)
    fun p => ?_
  · induction t with
    | zero => simp
    | add t t' h h' => rw [map_add, map_add, map_add, Matrix.mulVec_add, h, h']
    | tmul v w =>
      rw [RestrictedUq.tensorRep_E_tmul, LusztigModule.tensor_divE, LusztigModule.tensorDivE,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Matrix.sum_mulVec, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hc : (((q⁻¹ : kˣ) : k) ^ (s * (r - s))) * (q : k) ^ (2 * (s * (r - s))) =
          (q : k) ^ (s * (r - s)) := by
        rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
      have hK : (Y.obj.K ^ s).toLin' ((Y.divE (r - s)).toLin' w) =
          (q : k) ^ (2 * (s * (r - s))) • (Y.divE (r - s) * Y.obj.K ^ s).toLin' w := by
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, K_pow_mul_divE gY, map_smul]
        rfl
      rw [hd, map_pow, hX.E, hY.E, hY.K, map_smul, Matrix.smul_mulVec, ← Matrix.toLin'_pow, hk, hK,
        TensorProduct.tmul_smul, map_smul, smul_smul, hc]
  · induction t with
    | zero => simp
    | add t t' h h' => rw [map_add, map_add, map_add, Matrix.mulVec_add, h, h']
    | tmul v w =>
      rw [RestrictedUq.tensorRep_F_tmul, LusztigModule.tensor_divF, LusztigModule.tensorDivF,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Matrix.sum_mulVec, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hd, map_pow, hX.F, hY.F, hX.K_neg, map_smul, Matrix.smul_mulVec, ← Matrix.toLin'_pow, hk,
        Matrix.toLin'_mul]
      rfl
  · have h : (tensorEquivFun X.obj Y.obj).symm (Pi.single p 1) =
        Pi.single p.1 1 ⊗ₜ[k] Pi.single p.2 1 := by
      rw [LinearEquiv.symm_apply_eq]
      ext p'
      rw [tensorEquivFun_tmul, Pi.single_apply, Pi.single_apply, Pi.single_apply,
        ite_zero_mul_ite_zero, mul_one]
      exact if_congr Prod.ext_iff rfl rfl
    exact h ▸ RestrictedUq.tmul_mem_weightSpace (hX.single_mem p.1) (hY.single_mem p.2)

/-- The quantum group acts on the tensor powers of the fundamental module, which are tilting
modules. -/
theorem exists_isLusztigAction_tensorPow (n : ℕ) :
    ∃ ρ, IsLusztigAction (BraidRep.tensorPow (LusztigModule.std q) n) ρ ∧
      Tilting.isTilting (CartanDatum.typeA 1) q (column _ ρ) := by
  induction n with
  | zero => exact ⟨_, isLusztigAction_unit,
      isTilting_column (Tilting.isTilting_unit_of_unique _ q) _⟩
  | succ n ih =>
    obtain ⟨ρ, h, hT⟩ := ih
    exact ⟨_, isLusztigAction_std.tensor h (LusztigModule.isGenuine_tensorPow_std q n)
      (LusztigModule.isGenuine_tensorPow_std q (n + 1)), isTilting_column
        (Tilting.isTilting_tensorObj _ q (RestrictedSl2.isTilting_naturalAction q) hT) _⟩

/-- **The action on a tilting module.** The restricted quantum group acts on every tilting module
by the matrices of its divided powers, and the representation is a tilting module. -/
theorem exists_isLusztigAction {X : LusztigModule q} (hX : IsTilting q X) :
    ∃ ρ, IsLusztigAction X ρ ∧ Tilting.isTilting (CartanDatum.typeA 1) q (column X ρ) := by
  have gX := hX.isGenuine
  obtain ⟨J, _, a, i, p, h⟩ := hX
  have hB j := (exists_isLusztigAction_tensorPow (q := q) (a j)).choose_spec
  obtain ⟨ρ, hρ⟩ := exists_isLusztigAction_of_retract gX (fun j => (hB j).1) i p h
  refine ⟨ρ, hρ, RestrictedTilting.isTilting_of_sum _ (fun j => (hB j).2)
    (fun j => ⟨(i j).1.1.toLin', hρ.isRepHom (hB j).1 (i j)⟩)
    (fun j => ⟨(p j).1.1.toLin', (hB j).1.isRepHom hρ (p j)⟩) (Hopf.FDRep.hom_ext
      ((map_sum (Hopf.FDRep.intertwiners (column X ρ) (column X ρ)).subtype _ _).trans ?_))⟩
  exact (Finset.sum_congr rfl fun j _ => (Matrix.toLin'_mul _ _).symm).trans
    ((map_sum Matrix.toLin' _ _).symm.trans ((congrArg Matrix.toLin'
      (LusztigModule.sum_mul_eq_one_of_retract _ i p h)).trans Matrix.toLin'_one))

end Published3.QuantumSl2
