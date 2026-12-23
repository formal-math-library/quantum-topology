import Canon.Models.QuantumSl2.Hopf
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Group

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

def antipodeLin (q : kˣ) : U q →ₗ[k] U q :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (antipodeAlgHom q).toLinearMap

theorem antipodeLin_mul (x y : U q) :
    antipodeLin q (x * y) = antipodeLin q y * antipodeLin q x := by
  simp [antipodeLin]

theorem antipodeLin_gen (g : Gen) : antipodeLin q (gen g) = (antipodeGen q g).unop := by
  simp [antipodeLin, antipodeAlgHom]

theorem antipodeLin_one : antipodeLin q (1 : U q) = 1 := by
  simp [antipodeLin]

theorem mul_antipode_rTensor_comul :
    LinearMap.mul' k (U q) ∘ₗ (antipodeLin q).rTensor (U q) ∘ₗ Coalgebra.comul =
      Algebra.linearMap k (U q) ∘ₗ Coalgebra.counit := by
  set S := antipodeLin q
  let m (z : U q) := LinearMap.mul' k _ ∘ₗ map (LinearMap.mulRight k z ∘ₗ S) .id
  have hm (z a b : U q) : m z (a ⊗ₜ b) = S a * z * b := by simp [m]
  have key (u v : U q ⊗[k] U q) : m 1 (u * v) = m (m 1 u) v := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => induction u using TensorProduct.induction_on with
      | zero => simp [hm]
      | tmul c d =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hm, S, antipodeLin_mul, mul_one,
          mul_assoc]
      | add u u' hu hu' => simp only [add_mul, map_add, hu, hu', hm, mul_add]
    | add v v' hv hv' => simp only [mul_add, map_add, hv, hv']
  have hsc (c : k) (w : U q ⊗[k] U q) : m (algebraMap k _ c) w = c • m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [hm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
    | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]
  have P (x : U q) : m 1 (comulAlgHom q x) = algebraMap k _ (counitAlgHom x) := by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    induction y using FreeAlgebra.induction with
    | grade0 r => simp [hm, S, antipodeLin, Algebra.TensorProduct.algebraMap_apply]
    | grade1 g =>
      cases g <;>
        simp [hm, S, comulAlgHom, counitAlgHom, comulGen, counitGen, antipodeLin_gen,
          antipodeGen, Kinv_mul_K, K_mul_Kinv, mul_assoc, neg_mul_U, antipodeLin_one]
    | mul a b ha hb => simp only [map_mul]; rw [key, ha, hsc, hb, Algebra.smul_def]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hF (w : U q ⊗[k] U q) : LinearMap.mul' k _ (S.rTensor _ w) = m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hm]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  exact LinearMap.ext fun x => (hF _).trans (P x)

theorem mul_antipode_lTensor_comul :
    LinearMap.mul' k (U q) ∘ₗ (antipodeLin q).lTensor (U q) ∘ₗ Coalgebra.comul =
      Algebra.linearMap k (U q) ∘ₗ Coalgebra.counit := by
  set S := antipodeLin q
  let m (z : U q) := LinearMap.mul' k _ ∘ₗ map (LinearMap.mulRight k z) S
  have hm (z a b : U q) : m z (a ⊗ₜ b) = a * z * S b := by simp [m]
  have key (u v : U q ⊗[k] U q) : m 1 (u * v) = m (m 1 v) u := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => induction v using TensorProduct.induction_on with
      | zero => simp [hm]
      | tmul a b =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, hm, S, antipodeLin_mul, mul_one,
          mul_assoc]
      | add v v' hv hv' => simp only [mul_add, map_add, hv, hv', hm, add_mul]
    | add u u' hu hu' => simp only [add_mul, map_add, hu, hu']
  have hsc (c : k) (w : U q ⊗[k] U q) : m (algebraMap k _ c) w = c • m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [hm, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc]
    | add w w' hw hw' => simp only [map_add, hw, hw', smul_add]
  have P (x : U q) : m 1 (comulAlgHom q x) = algebraMap k _ (counitAlgHom x) := by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    induction y using FreeAlgebra.induction with
    | grade0 r => simp [hm, S, antipodeLin, Algebra.TensorProduct.algebraMap_apply]
    | grade1 g =>
      cases g <;>
        simp [hm, S, comulAlgHom, counitAlgHom, comulGen, counitGen, antipodeLin_gen,
          antipodeGen, Kinv_mul_K, K_mul_Kinv, ← mul_assoc, mul_neg_U, antipodeLin_one]
    | mul a b ha hb =>
      simp only [map_mul]; rw [key, hb, hsc, ha, Algebra.smul_def]; exact Algebra.commutes _ _
    | add a b ha hb => simp only [map_add, ha, hb]
  have hF (w : U q ⊗[k] U q) : LinearMap.mul' k _ (S.lTensor _ w) = m 1 w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hm]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  exact LinearMap.ext fun x => (hF _).trans (P x)

instance hopfAlgebra : HopfAlgebra k (U q) where
  antipode := antipodeLin q
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul

theorem antipode_antipode (x : U q) :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k x) = gen .K * x * gen .Kinv := by
  show antipodeLin q (antipodeLin q x) = _
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel q) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, mul_smul_comm, smul_mul_assoc]
    simp [antipodeLin, K_mul_Kinv]
  | grade1 g =>
    cases g <;>
      simp only [antipodeLin_gen, antipodeGen, MulOpposite.unop_op, map_neg, antipodeLin_mul,
        neg_mul_U, mul_neg_U, neg_neg, mul_assoc, K_mul_Kinv, mul_one, one_mul]
  | mul a b ha hb =>
    rw [map_mul, antipodeLin_mul, antipodeLin_mul, ha, hb]
    simp only [mul_assoc, Kinv_mul_K_assoc]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, mul_add, add_mul]

theorem opK_opKinv : opK q * opKinv q = 1 := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  ext ⟨a, b, c⟩ : 2
  simp [opK, opKinv, mul_inv_cancel₀, zpow_ne_zero, h0]

theorem opKinv_opK : opKinv q * opK q = 1 := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  ext ⟨a, b, c⟩ : 2
  simp [opK, opKinv, inv_mul_cancel₀, zpow_ne_zero, h0]

theorem opK_opF : opK q * opF = ((q ^ (-2 : ℤ) : kˣ) : k) • (opF * opK q) := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  ext ⟨a, b, c⟩ : 2
  simp only [opK, opF, Module.End.mul_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.smul_apply, Finsupp.lsingle_apply, LinearMap.coe_comp, Function.comp_apply,
    map_smul, smul_smul]
  congr 1
  rw [Units.val_zpow_eq_zpow_val, one_mul, one_mul, ← zpow_add₀ h0]
  congr 1; push_cast; ring

theorem eCoeff_zero : eCoeff q 0 = 0 := by simp [eCoeff]

theorem opK_opE : opK q * opE q = ((q ^ 2 : kˣ) : k) • (opE q * opK q) := by
  ext ⟨a, b, c⟩ : 2
  simp only [opK, opE, Module.End.mul_apply, Finsupp.linearCombination_single,
    LinearMap.smul_apply, Finsupp.lsingle_apply, LinearMap.coe_comp, Function.comp_apply,
    map_smul, map_add, map_sub, smul_smul, smul_add, smul_sub]
  rcases a with _ | a
  · simp only [eCoeff_zero]
    match_scalars <;> simp only [mul_zero, zero_mul, neg_zero, ← Units.val_zpow_eq_zpow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_one, one_mul]
    congr 1; group
  · simp only [Nat.add_sub_cancel, sub_add_cancel, add_sub_cancel_right]
    match_scalars <;> simp only [← Units.val_zpow_eq_zpow_val, ← Units.val_pow_eq_pow_val,
      mul_one, one_mul, mul_assoc, mul_left_comm _ (eCoeff q _), ← Units.val_mul] <;>
      (congr 1; group)

theorem opE_opF (hq : (q : k) ^ 2 ≠ 1) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (opE q * opF - opF * opE q) = opK q - opKinv q := by
  have h0 : (q : k) ≠ 0 := q.ne_zero
  have h2 : (q : k) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hq
  have h3 : -1 + (q : k) ^ 2 ≠ 0 := by rwa [neg_add_eq_sub]
  ext ⟨a, b, c⟩ : 2
  simp only [opK, opE, opF, opKinv, Module.End.mul_apply, Finsupp.linearCombination_single,
    one_smul, LinearMap.smul_apply, LinearMap.sub_apply, Finsupp.lsingle_apply,
    LinearMap.coe_comp, Function.comp_apply, map_smul, map_add, map_sub, smul_smul, smul_add,
    smul_sub, Units.val_inv_eq_inv_val]
  rcases a with _ | a
  · simp only [eCoeff_zero]
    match_scalars <;> simp [eCoeff] <;> field_simp
  · simp only [Nat.add_sub_cancel]
    match_scalars <;>
      simp only [eCoeff, Nat.cast_add, Nat.cast_one, mul_add, neg_add, add_sub_cancel_right,
        zpow_add₀ h0, zpow_sub₀ h0, zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat,
        mul_one, one_mul, neg_mul] <;>
      field_simp <;> ring

theorem opGen_rel (hq : (q : k) ^ 2 ≠ 1) ⦃x y : FreeAlgebra k Gen⦄ (h : Rel q x y) :
    FreeAlgebra.lift k (opGen q) x = FreeAlgebra.lift k (opGen q) y := by
  cases h <;> simp only [map_mul, map_one, map_smul, map_sub, FreeAlgebra.lift_ι_apply, opGen]
  · exact opK_opKinv
  · exact opKinv_opK
  · exact opK_opE
  · exact opK_opF
  · exact opE_opF hq

def pbwRep (hq : (q : k) ^ 2 ≠ 1) : U q →ₐ[k] Module.End k (PBWModule k) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (opGen q), opGen_rel hq⟩

theorem pbwRep_gen (hq : (q : k) ^ 2 ≠ 1) (g : Gen) : pbwRep hq (gen g) = opGen q g := by
  simp [pbwRep]

theorem pbwRep_E_pow (hq : (q : k) ^ 2 ≠ 1) (c : ℕ) :
    pbwRep hq (gen .E ^ c) (δ 0 0 0) = δ 0 0 c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, pbwRep_gen]
    simp [opGen, opE, eCoeff]

theorem pbwRep_K_zpow (hq : (q : k) ^ 2 ≠ 1) (b : ℤ) (b' : ℤ) (c : ℕ) :
    pbwRep hq ((Kunit ^ b : (U q)ˣ) : U q) (δ 0 b' c) = δ 0 (b' + b) c := by
  induction b generalizing b' with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, map_mul, Module.End.mul_apply]
    have h1 : pbwRep hq ((Kunit : (U q)ˣ) : U q) (δ 0 b' c) = δ 0 (b' + 1) c := by
      simp [Kunit, pbwRep_gen, opGen, opK]
    rw [h1, ih]; exact congrArg (fun t => δ 0 t c) (by ring)
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, map_mul, Module.End.mul_apply]
    have h1 : pbwRep hq ((Kunit⁻¹ : (U q)ˣ) : U q) (δ 0 b' c) = δ 0 (b' - 1) c := by
      simp [Kunit, pbwRep_gen, opGen, opKinv]
    rw [h1, ih]; exact congrArg (fun t => δ 0 t c) (by ring)

theorem pbwRep_F_pow (hq : (q : k) ^ 2 ≠ 1) (a a' : ℕ) (b : ℤ) (c : ℕ) :
    pbwRep hq (gen .F ^ a) (δ a' b c) = δ (a' + a) b c := by
  induction a generalizing a' with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, pbwRep_gen]
    simp only [opGen, opF, Finsupp.linearCombination_single, one_smul]
    rw [ih]; exact congrArg (fun t => δ t b c) (by ring)

theorem pbwRep_pbw (hq : (q : k) ^ 2 ≠ 1) (σ : ℕ × ℤ × ℕ) :
    pbwRep hq (pbw σ) (Finsupp.single (0, 0, 0) 1) = Finsupp.single σ 1 := by
  obtain ⟨a, b, c⟩ := σ
  simp only [pbw, map_mul, Module.End.mul_apply]
  rw [pbwRep_E_pow, pbwRep_K_zpow, pbwRep_F_pow]
  simp

theorem pbw_mem (σ : ℕ × ℤ × ℕ) : (pbw σ : U q) ∈ LinearMap.range (pbwMap q) :=
  ⟨Finsupp.single σ 1, by simp [pbwMap]⟩

theorem exists_K_mul_F_pow (a : ℕ) :
    ∃ s : k, (gen .K * gen .F ^ a : U q) = s • (gen .F ^ a * gen .K) := by
  induction a with
  | zero => exact ⟨1, by simp⟩
  | succ a ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨((q ^ (-2 : ℤ) : kˣ) : k) * s, ?_⟩
    rw [pow_succ', ← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, hs, mul_smul_comm,
      smul_smul, ← mul_assoc]

theorem Kinv_mul_F : (gen .Kinv * gen .F : U q) = ((q ^ 2 : kˣ) : k) • (gen .F * gen .Kinv) := by
  calc (gen .Kinv * gen .F : U q) = gen .Kinv * (gen .F * gen .K) * gen .Kinv := by
        rw [mul_assoc, mul_assoc, K_mul_Kinv, mul_one]
    _ = gen .Kinv * (((q ^ 2 : kˣ) : k) • (gen .K * gen .F)) * gen .Kinv := by
        rw [K_mul_F, smul_smul, q2_mul_qm2, one_smul]
    _ = ((q ^ 2 : kˣ) : k) • (gen .F * gen .Kinv) := by
        rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, Kinv_mul_K, one_mul]

theorem exists_Kinv_mul_F_pow (a : ℕ) :
    ∃ s : k, (gen .Kinv * gen .F ^ a : U q) = s • (gen .F ^ a * gen .Kinv) := by
  induction a with
  | zero => exact ⟨1, by simp⟩
  | succ a ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨((q ^ 2 : kˣ) : k) * s, ?_⟩
    rw [pow_succ', ← mul_assoc, Kinv_mul_F, smul_mul_assoc, mul_assoc, hs, mul_smul_comm,
      smul_smul, ← mul_assoc]

theorem E_mul_K : (gen .E * gen .K : U q) = ((q ^ (-2 : ℤ) : kˣ) : k) • (gen .K * gen .E) := by
  rw [K_mul_E, smul_smul, qm2_mul_q2, one_smul]

theorem exists_E_mul_Kpow (b : ℤ) :
    ∃ s : k, (gen .E * ((Kunit ^ b : (U q)ˣ) : U q)) =
      s • (((Kunit ^ b : (U q)ˣ) : U q) * gen .E) := by
  induction b with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * ((q ^ (-2 : ℤ) : kˣ) : k), ?_⟩
    rw [zpow_add_one, Units.val_mul, ← mul_assoc, hs, smul_mul_assoc, mul_assoc]
    simp only [Kunit]
    rw [E_mul_K, mul_smul_comm, smul_smul, ← mul_assoc]
  | pred n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * ((q ^ 2 : kˣ) : k), ?_⟩
    rw [zpow_sub_one, Units.val_mul, ← mul_assoc, hs, smul_mul_assoc, mul_assoc]
    simp only [Kunit, Units.inv_mk]
    rw [E_mul_Kinv, mul_smul_comm, smul_smul, ← mul_assoc]

theorem F_mul_mem (σ : ℕ × ℤ × ℕ) : (gen .F * pbw σ : U q) ∈ LinearMap.range (pbwMap q) := by
  convert pbw_mem (q := q) (σ.1 + 1, σ.2.1, σ.2.2) using 1
  simp only [pbw, pow_succ', mul_assoc]

theorem K_mul_mem (σ : ℕ × ℤ × ℕ) : (gen .K * pbw σ : U q) ∈ LinearMap.range (pbwMap q) := by
  obtain ⟨s, hs⟩ := exists_K_mul_F_pow (q := q) σ.1
  have : (gen .K * pbw σ : U q) = s • pbw (σ.1, 1 + σ.2.1, σ.2.2) := by
    simp only [pbw, zpow_add, zpow_one, Units.val_mul, ← mul_assoc, hs, smul_mul_assoc]
    simp only [Kunit, mul_assoc]
  rw [this]; exact Submodule.smul_mem _ _ (pbw_mem _)

theorem Kinv_mul_mem (σ : ℕ × ℤ × ℕ) : (gen .Kinv * pbw σ : U q) ∈ LinearMap.range (pbwMap q) := by
  obtain ⟨s, hs⟩ := exists_Kinv_mul_F_pow (q := q) σ.1
  have : (gen .Kinv * pbw σ : U q) = s • pbw (σ.1, -1 + σ.2.1, σ.2.2) := by
    simp only [pbw, zpow_add, zpow_neg, zpow_one, Units.val_mul, ← mul_assoc, hs, smul_mul_assoc]
    simp only [Kunit, Units.inv_mk, mul_assoc]
  rw [this]; exact Submodule.smul_mem _ _ (pbw_mem _)

theorem left_mul_mem {y : U q} (h : ∀ σ, y * pbw σ ∈ LinearMap.range (pbwMap q)) {x : U q}
    (hx : x ∈ LinearMap.range (pbwMap q)) : y * x ∈ LinearMap.range (pbwMap q) := by
  obtain ⟨v, rfl⟩ := hx
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, mul_add]; exact add_mem hf hg
  | single σ r =>
    simp only [pbwMap, Finsupp.linearCombination_single, mul_smul_comm]
    exact Submodule.smul_mem _ _ (h σ)

theorem E_mul_F_eq (hq : (q : k) ^ 2 ≠ 1) :
    (gen .E * gen .F : U q) =
      gen .F * gen .E + ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (gen .K - gen .Kinv) := by
  have hc : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    intro h; apply hq
    rw [Units.val_inv_eq_inv_val, sub_eq_zero] at h
    have h0 : (q : k) ≠ 0 := q.ne_zero
    rw [sq]; nth_rewrite 2 [h]; exact mul_inv_cancel₀ h0
  rw [← E_F_comm, smul_smul, inv_mul_cancel₀ hc, one_smul]
  abel

theorem E_mul_mem (hq : (q : k) ^ 2 ≠ 1) (σ : ℕ × ℤ × ℕ) :
    (gen .E * pbw σ : U q) ∈ LinearMap.range (pbwMap q) := by
  obtain ⟨a, b, c⟩ := σ
  induction a generalizing b c with
  | zero =>
    obtain ⟨s, hs⟩ := exists_E_mul_Kpow (q := q) b
    have : (gen .E * pbw (0, b, c) : U q) = s • pbw (0, b, c + 1) := by
      simp only [pbw, pow_zero, one_mul, ← mul_assoc, hs, smul_mul_assoc, pow_succ']
    rw [this]; exact Submodule.smul_mem _ _ (pbw_mem _)
  | succ a ih =>
    have hp : (pbw (a + 1, b, c) : U q) = gen .F * pbw (a, b, c) := by
      simp only [pbw, pow_succ', mul_assoc]
    rw [hp, ← mul_assoc, E_mul_F_eq hq, add_mul, mul_assoc, smul_mul_assoc, sub_mul]
    refine add_mem (left_mul_mem F_mul_mem (ih b c)) (Submodule.smul_mem _ _ (sub_mem ?_ ?_))
    · exact K_mul_mem _
    · exact Kinv_mul_mem _

theorem pbwMap_surjective (hq : (q : k) ^ 2 ≠ 1) : Function.Surjective (pbwMap q) := by
  have key : ∀ x z : U q, z ∈ LinearMap.range (pbwMap q) →
      x * z ∈ LinearMap.range (pbwMap q) := by
    intro x
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel q) x
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      intro z hz
      rw [AlgHom.commutes, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ hz
    | grade1 g =>
      intro z hz
      cases g
      · exact left_mul_mem (E_mul_mem hq) hz
      · exact left_mul_mem F_mul_mem hz
      · exact left_mul_mem K_mul_mem hz
      · exact left_mul_mem Kinv_mul_mem hz
    | mul a b ha hb => intro z hz; rw [map_mul, mul_assoc]; exact ha _ (hb z hz)
    | add a b ha hb => intro z hz; rw [map_add, add_mul]; exact add_mem (ha z hz) (hb z hz)
  intro x
  have h1 : (1 : U q) ∈ LinearMap.range (pbwMap q) := by
    convert pbw_mem (q := q) (0, 0, 0) using 1; simp [pbw]
  simpa using key x 1 h1

def pbwEval (hq : (q : k) ^ 2 ≠ 1) : U q →ₗ[k] PBWModule k :=
  LinearMap.applyₗ (Finsupp.single (0, 0, 0) 1) ∘ₗ (pbwRep hq).toLinearMap

theorem pbwEval_pbwMap (hq : (q : k) ^ 2 ≠ 1) (v : PBWModule k) :
    pbwEval hq (pbwMap q v) = v := by
  have h : pbwEval hq ∘ₗ pbwMap q = LinearMap.id := by
    ext σ : 2
    simp [pbwEval, pbwMap, pbwRep_pbw hq]
  exact congrArg (fun f : PBWModule k →ₗ[k] PBWModule k => f v) h

theorem pbwMap_injective (hq : (q : k) ^ 2 ≠ 1) : Function.Injective (pbwMap q) :=
  Function.LeftInverse.injective (pbwEval_pbwMap hq)

def pbwBasis (hq : (q : k) ^ 2 ≠ 1) : Module.Basis (ℕ × ℤ × ℕ) k (U q) :=
  .ofRepr (LinearEquiv.ofBijective (pbwMap q) ⟨pbwMap_injective hq, pbwMap_surjective hq⟩).symm

theorem pbwBasis_apply (hq : (q : k) ^ 2 ≠ 1) (σ : ℕ × ℤ × ℕ) : pbwBasis hq σ = pbw σ := by
  simp [pbwBasis, pbwMap]

theorem not_commutative : ¬ ∀ x y : U q, x * y = y * x :=
  fun h => E_mul_F_ne (h _ _)

theorem not_cocommutative (hq : (q : k) ^ 2 ≠ 1) :
    ¬ ∀ x : U q, TensorProduct.comm k (U q) (U q) (Coalgebra.comul x) = Coalgebra.comul x :=
  fun h => comm_comul_E_ne hq (h _)

theorem comul_gen (g : Gen) : Coalgebra.comul (R := k) (gen g : U q) = comulGen q g := by
  simp [Coalgebra.comul, comulAlgHom]

theorem counit_gen (g : Gen) : Coalgebra.counit (R := k) (gen g : U q) = counitGen g := by
  simp [Coalgebra.counit, counitAlgHom]

theorem antipode_gen (g : Gen) :
    HopfAlgebra.antipode k (gen g : U q) = (antipodeGen q g).unop :=
  antipodeLin_gen g

theorem comulAlgHom_unique (Δ' : U q →ₐ[k] U q ⊗[k] U q) (h : ∀ g, Δ' (gen g) = comulGen q g) :
    Δ' = comulAlgHom q :=
  algHom_ext fun g => by simp [h, comulAlgHom]

theorem counitAlgHom_unique (ε' : U q →ₐ[k] k) (h : ∀ g, ε' (gen g) = counitGen g) :
    ε' = counitAlgHom :=
  algHom_ext fun g => by simp [h, counitAlgHom]

end UqSl2
