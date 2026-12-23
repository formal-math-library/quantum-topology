/-
The R-matrices and the functor give maps into shifted and rotated modules.
-/
import Canon.Lemmas.StatementNotions.MeromorphicTensor.Braiding
import Canon.Lemmas.StatementNotions.MeromorphicTensor.GammaShift
import Canon.Lemmas.StatementNotions.MeromorphicTensor.LoopBraiding
import Canon.Lemmas.StatementNotions.MeromorphicTensor.SimultaneousRotation
import Canon.Lemmas.StatementNotions.MeromorphicTensor.SimultaneousShift
import Canon.Lemmas.StatementNotions.MeromorphicTensor.TwistedMaps

/-!
# Maps into shifted and rotated modules

## Main results

* `StatementNotions.MeromorphicTensor.exists_iso_rotatedModule`: `Φ(V(a)) = Φ(V)(exp (2πia))`.
* `StatementNotions.MeromorphicTensor.eventually_exists_hom_shiftedModule`: the flip composed with an
  R-matrix of the Yangian is a map `V ⊗_s W → (W ⊗_{-s} V)(s)`.
* `StatementNotions.MeromorphicTensor.eventually_exists_hom_rotatedModule`: likewise for the loop
  algebra.
-/

noncomputable section

open CategoryTheory Filter
open scoped Matrix.Norms.Operator TensorProduct ModuleCat

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

/-- `exp (2πinu) = exp (2πiu) ^ n`. -/
theorem cycExp_intCast_mul (n : ℤ) (u : ℂ) : cycExp ((n : ℂ) * u) = cycExp u ^ n := by
  rw [cycExp, cycExp, ← Complex.exp_int_mul]
  ring_nf

variable {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}

/-- A linear map that carries the generators of the Yangian to their shifts is a map into the
shifted module. -/
theorem exists_hom_shiftedModule {a : ℂ} {U U' : ModuleCat.{0} (Yangian C ħ)} {f : U →ₗ[ℂ] U'}
    (hxi : ∀ i r u, f (xi C ħ i r • u) = shiftedOp (xiOp C ħ U' i) a r (f u))
    (hx : ∀ ε i r u, f (Yangian.x C ħ ε i r • u) = shiftedOp (xOp C ħ U' ε i) a r (f u)) :
    ∃ g : U ⟶ (shiftedModule C ħ a).obj U', ∀ u, g u = f u := by
  have h : ∀ (c : ℕ → Yangian C ħ) r u, shiftedOp c a r • u =
      shiftedOp (fun k => (Algebra.lsmul ℂ ℂ U' (c k) : Module.End ℂ U')) a r u := fun c r u =>
    LinearMap.congr_fun (apply_shiftedOp (Algebra.lsmul ℂ ℂ U').toLinearMap c a r) u
  let g : U →ₗ[Yangian C ħ] (shiftedModule C ħ a).obj U' :=
    { toFun := fun u => shiftEquiv a U' (f u)
      map_add' := fun u v => by rw [map_add, map_add]
      map_smul' := fun y u => congrArg (shiftEquiv a U') (map_smul_of_generators (shiftHom C ħ a)
        (fun i r u => by rw [hxi, shiftHom_xi, h]; rfl)
        (fun ε i r u => by rw [hx, shiftHom_x, h]; rfl) y u) }
  exact ⟨(ModuleCat.ofHom g :), fun _ => rfl⟩

variable (hq : ∀ i, (QuantumAffine.qPow C q i : ℂ) - ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) ≠ 0)

include hq in
/-- A linear map that carries the currents of the loop algebra to their rotations is a map into the
rotated module. -/
theorem exists_hom_rotatedModule {α : ℂˣ} {T T' : ModuleCat.{0} (QuantumAffine C q)}
    {f : T →ₗ[ℂ] T'} (hT : ∀ t : T, QuantumAffine.cHalf C q 1 • t = t)
    (hT' : ∀ t : T', QuantumAffine.cHalf C q 1 • t = t)
    (hphi : ∀ (s : ℤˣ) i (n : ℕ) t, f (QuantumAffine.phi C q s i ((s : ℤ) * n) • t) =
      (α : ℂ) ^ ((s : ℤ) * n) • QuantumAffine.phi C q s i ((s : ℤ) * n) • f t)
    (hx : ∀ s i (k : ℤ) t, f (QuantumAffine.x C q s i k • t) =
      (α : ℂ) ^ k • QuantumAffine.x C q s i k • f t) :
    ∃ g : T ⟶ (rotatedModule C q α).obj T', ∀ t, g t = f t := by
  let g : T →ₗ[QuantumAffine C q] (rotatedModule C q α).obj T' :=
    { toFun := fun t => rotateEquiv α T' (f t)
      map_add' := fun u v => by rw [map_add, map_add]
      map_smul' := fun y t => congrArg (rotateEquiv α T') (map_smul_of_currents hq
        (affineRotation C q α).1.toAlgHom
        (fun t => by rw [hT, AlgEquiv.coe_toAlgHom, affineRotation_cHalf, hT'])
        (fun s i n t => by
          rw [hphi, AlgEquiv.coe_toAlgHom, affineRotation_phi, smul_assoc,
            Units.val_zpow_eq_zpow_val])
        (fun s i k t => by
          rw [hx, AlgEquiv.coe_toAlgHom, affineRotation_x, smul_assoc, Units.val_zpow_eq_zpow_val])
        y t) }
  exact ⟨(ModuleCat.ofHom g :), fun _ => rfl⟩

variable [Fintype I] {c : Bool → I → ℂ}

include hq in
/-- **The functor carries shifts to rotations**: `Φ(V(a)) = Φ(V)(exp (2πia))`. -/
theorem exists_iso_rotatedModule {a : ℂ} {V : ModuleCat.{0} (Yangian C ħ)}
    {G G' : ModuleCat.{0} (QuantumAffine C q)} {g : V ≃ₗ[ℂ] G}
    {g' : (shiftedModule C ħ a).obj V ≃ₗ[ℂ] G'} (hg : IsGTLAction (q := q) C ħ c g)
    (hg' : IsGTLAction (q := q) C ħ c g') :
    ∃ k : G' ≅ (rotatedModule C q (Units.mk0 (cycExp a) (cycExp_ne_zero a))).obj G,
      ∀ v : V, k.hom (g' v) = g v := by
  have key := fun s i v => isGTLAction_shift_smul (a := a) (shiftEquiv a V)
    (fun i r v => (LinearMap.congr_fun (xiOp_shiftedModule a V i r) v).trans (by
      rw [← shiftedOp_eq]; rfl))
    (fun ε i r v => (LinearMap.congr_fun (xOp_shiftedModule a V ε i r) v).trans (by
      rw [← shiftedOp_eq]; rfl)) hg hg' s i v
  set f : G' ≃ₗ[ℂ] G := g'.symm.trans ((shiftEquiv a V).symm.trans g)
  obtain ⟨k, hk⟩ := exists_hom_rotatedModule hq (α := Units.mk0 (cycExp a) (cycExp_ne_zero a))
    (f := f.toLinearMap) hg'.cHalf_smul hg.cHalf_smul
    (fun s i n w => by
      obtain ⟨v, rfl⟩ := ((shiftEquiv a V).trans g').surjective w
      simp only [f, LinearEquiv.coe_coe, LinearEquiv.trans_apply, (key s i v).2 n]
      simp [← cycExp_intCast_mul])
    (fun s i n w => by
      obtain ⟨v, rfl⟩ := ((shiftEquiv a V).trans g').surjective w
      simp only [f, LinearEquiv.coe_coe, LinearEquiv.trans_apply, (key s i v).1 n]
      simp [← cycExp_intCast_mul])
  have : IsIso k := (ConcreteCategory.isIso_iff_bijective k).2 (by
    rw [show (k : G' → _) = f from funext hk]
    exact f.bijective)
  exact ⟨asIso k, fun v => (hk _).trans (congrArg (fun w => g ((shiftEquiv a V).symm w))
    (g'.symm_apply_apply (shiftEquiv a V v)))⟩

omit hq in
/-- **The flip composed with a commutative R-matrix is a map `V ⊗_s W → (W ⊗_{-s} V)(s)`.** -/
theorem eventually_exists_hom_shiftedModule [DecidableEq I] {l : ℕ}
    {cT : I → I → LaurentPolynomial ℤ} {σ : Bool} (hcT : C.IsTCartanInverse l cT)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t) (V W : ModuleCat.{0} (Yangian C ħ))
    {RY : ℂ → Module.End ℂ (V ⊗[ℂ] W)} (hY : IsCommutativeRMatrix C ħ l cT σ RY) :
    ∀ᶠ s in codiscrete ℂ, ∀ (U U' : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U)
      (e' : W ⊗[ℂ] V ≃ₗ[ℂ] U'), IsDrinfeldTensor C ħ s e → IsDrinfeldTensor C ħ (-s) e' →
      ∃ f : U ⟶ (shiftedModule C ħ s).obj U',
        ∀ x, f (e x) = e' (TensorProduct.comm ℂ V W (RY s x)) := by
  have : FiniteDimensional ℂ V := hY.finiteDimensional.1
  have : FiniteDimensional ℂ W := hY.finiteDimensional.2
  filter_upwards [eventually_comm_rMatrixOp_isDrinfeldTensor (V := V) (W := W)
      hY.parameter_ne_zero hcT hω,
    eventually_eq_of_isCommutativeRMatrix hY
      (isCommutativeRMatrix_rMatrixOp (C := C) (V := V) (W := W) (c := cT) hcT hω)]
    with s hs heq U U' e e' he he'
  obtain ⟨f, hf⟩ := exists_hom_shiftedModule (a := s) (f := ((TensorProduct.comm ℂ V W).trans
      e').toLinearMap ∘ₗ RY s ∘ₗ e.symm.toLinearMap)
    (fun i r u => by simpa [heq] using (hs U U' e e' he he' i r (e.symm u)).1)
    (fun ε i r u => by simpa [heq] using (hs U U' e e' he he' i r (e.symm u)).2 ε)
  exact ⟨f, fun x => (hf _).trans (congrArg (fun y => e' (TensorProduct.comm ℂ V W (RY s y)))
    (e.symm_apply_apply x))⟩

/-- **The flip composed with the R-matrix of the loop algebra is a map `V ⊗_ζ W → (W ⊗_{ζ⁻¹} V)(ζ)`
for generic `ζ`.** -/
theorem eventually_exists_hom_rotatedModule [DecidableEq I] {l : ℕ}
    {cT : I → I → LaurentPolynomial ℤ} {V W : ModuleCat.{0} (QuantumAffine C q)}
    {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)} (hR : QuantumAffine.IsCommutativeRMatrix C q ħ l cT R) :
    ∀ᶠ s in codiscrete ℂ, ∀ (T T' : ModuleCat.{0} (QuantumAffine C q)) (t : V ⊗[ℂ] W ≃ₗ[ℂ] T)
      (t' : W ⊗[ℂ] V ≃ₗ[ℂ] T'),
      QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s)) t →
      QuantumAffine.IsDrinfeldTensor C q (Units.mk0 (cycExp s) (cycExp_ne_zero s))⁻¹ t' →
      ∃ f : T ⟶ (rotatedModule C q (Units.mk0 (cycExp s) (cycExp_ne_zero s))).obj T',
        ∀ x, f (t x) = t' (TensorProduct.comm ℂ V W (R (cycExp s) x)) := by
  filter_upwards [eventually_comm_commutativeRMatrix hR] with s hs T T' t t' ht ht'
  obtain ⟨f, hf⟩ := exists_hom_rotatedModule
    (fun i => (QuantumAffine.qPow_add_inv_ne_zero_and_sub_inv_ne_zero
      (QuantumAffine.qPow_pow_four_ne_one hR.norm_ne_one i)).2)
    (α := Units.mk0 (cycExp s) (cycExp_ne_zero s))
    (f := ((TensorProduct.comm ℂ V W).trans t').toLinearMap ∘ₗ R (cycExp s) ∘ₗ t.symm.toLinearMap)
    ht.cHalf_smul ht'.cHalf_smul
    (fun b i n w => by simpa using (hs T T' t t' ht ht' b i (t.symm w)).2 n)
    (fun b i n w => by simpa using (hs T T' t t' ht ht' b i (t.symm w)).1 n)
  exact ⟨f, fun x => (hf _).trans (congrArg
    (fun y => t' (TensorProduct.comm ℂ V W (R (cycExp s) y))) (t.symm_apply_apply x))⟩

end StatementNotions.MeromorphicTensor

end
