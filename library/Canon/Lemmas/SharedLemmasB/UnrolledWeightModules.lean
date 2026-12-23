/-
The two categories of weight modules of the unrolled quantum group of `sl(2)` are equivalent, with
their tensor products, braidings and twists.
-/
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledTwist
import Canon.RepresentationTheory.QuantumGroup.Unrolled.BraidingTwist
import Canon.Lemmas.QuantumSl2.Unrolled.WeightVector
import Canon.Lemmas.QuantumSl2Unrolled.RestrictedHopf

/-!
# Weight modules of the unrolled quantum group

`QuantumGroup.UnrolledSl2.WeightModuleB r` consists of representations of the unrolled quantum group
on which `E ^ r` and `F ^ r` vanish, `QuantumSl2.WeightModule r` of modules over its quotient by
`E ^ r = F ^ r = 0`. Restriction along the quotient map is an equivalence of the two categories. It
keeps the underlying spaces and takes tensor product, braiding and twist of the second category to
those of the first.

## Main results

* `isEquivalence_restriction`: restriction along the quotient map is an equivalence.
* `comul_comp_quotientMap`, `counit_quotientMap`, `antipode_quotientMap`: the quotient map is a
  homomorphism of Hopf algebras.
* `exists_tensor_iso`: restriction takes tensor products to tensor products.
* `braiding_restriction`, `twist_restriction`: it takes the braiding and the twist to the braiding
  and the twist.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace SharedLemmasB.UnrolledWeightModules

open QuantumGroup QuantumSl2

/-- The quotient map from the unrolled quantum group to the restricted one. -/
def quotientMap (r : ℕ) :
    UnrolledSl2 ℂ (UnrolledSl2.rootQ r) →ₐ[ℂ] Restricted ℂ (qRootUnit r) r :=
  UnrolledSl2.lift (Restricted.gen .E) (Restricted.gen .F) (Restricted.gen .K)
    (Restricted.gen .Kinv) (Restricted.gen .H) Restricted.HK Restricted.HKinv Restricted.HE_sub
    (Restricted.HF_sub.trans
      (neg_smul (2 : ℂ) (Restricted.gen .F : Restricted ℂ (qRootUnit r) r)).symm)
    Restricted.KKinv Restricted.KinvK Restricted.KEKinv
    (Restricted.KFKinv.trans (congrArg
      (fun c : ℂ => (c ^ 2) • (Restricted.gen .F : Restricted ℂ (qRootUnit r) r))
      (Units.val_inv_eq_inv_val _)))
    (Restricted.EF_sub.trans (congrArg
      (fun c : ℂ => ((qRootUnit r : ℂ) - c)⁻¹ •
        (Restricted.gen .K - Restricted.gen .Kinv : Restricted ℂ (qRootUnit r) r))
      (Units.val_inv_eq_inv_val _)))

section

variable (r : ℕ)

/-- The quotient map takes `E` to `E`. -/
@[simp] theorem quotientMap_E : quotientMap r UnrolledSl2.E = Restricted.gen .E :=
  UnrolledSl2.lift_E ..

/-- The quotient map takes `F` to `F`. -/
@[simp] theorem quotientMap_F : quotientMap r UnrolledSl2.F = Restricted.gen .F :=
  UnrolledSl2.lift_F ..

/-- The quotient map takes `K` to `K`. -/
@[simp] theorem quotientMap_K : quotientMap r UnrolledSl2.K = Restricted.gen .K :=
  UnrolledSl2.lift_K ..

/-- The quotient map takes `K⁻¹` to `K⁻¹`. -/
@[simp] theorem quotientMap_Kinv : quotientMap r UnrolledSl2.Kinv = Restricted.gen .Kinv :=
  UnrolledSl2.lift_Kinv ..

/-- The quotient map takes `H` to `H`. -/
@[simp] theorem quotientMap_H : quotientMap r UnrolledSl2.H = Restricted.gen .H :=
  UnrolledSl2.lift_H ..

end

/-- The quotient map is surjective. -/
theorem quotientMap_surjective (r : ℕ) : Function.Surjective (quotientMap r) := by
  intro a
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (RestrictedRel ℂ (qRootUnit r) r) a
  change _ ∈ (quotientMap r).range
  induction x using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | grade1 g =>
    cases g
    exacts [⟨_, quotientMap_E r⟩, ⟨_, quotientMap_F r⟩, ⟨_, quotientMap_K r⟩,
      ⟨_, quotientMap_Kinv r⟩, ⟨_, quotientMap_H r⟩]
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- A homomorphism out of the unrolled quantum group that kills `E ^ r` and `F ^ r` factors through
the restricted one. -/
theorem exists_comp_quotientMap_eq {r : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]
    (φ : UnrolledSl2 ℂ (UnrolledSl2.rootQ r) →ₐ[ℂ] B) (hE : φ UnrolledSl2.E ^ r = 0)
    (hF : φ UnrolledSl2.F ^ r = 0) :
    ∃ ψ : Restricted ℂ (qRootUnit r) r →ₐ[ℂ] B, ψ.comp (quotientMap r) = φ := by
  let f : GeneratorH → B
    | .E => φ UnrolledSl2.E
    | .F => φ UnrolledSl2.F
    | .K => φ UnrolledSl2.K
    | .Kinv => φ UnrolledSl2.Kinv
    | .H => φ UnrolledSl2.H
  refine ⟨Restricted.lift f fun a b h => ?_, ?_⟩
  · cases h <;> simp only [map_mul, map_sub, map_smul, map_neg, map_pow, map_one, map_zero,
      FreeAlgebra.lift_ι_apply, f]
    · rw [← map_mul, UnrolledSl2.H_mul_K, map_mul]
    · rw [← map_mul, UnrolledSl2.H_mul_Kinv, map_mul]
    · rw [← map_mul, ← map_mul, ← map_sub, UnrolledSl2.H_mul_E_sub, map_smul]
    · rw [← map_mul, ← map_mul, ← map_sub, UnrolledSl2.H_mul_F_sub, map_smul, neg_smul]
    · rw [← map_mul, UnrolledSl2.K_mul_Kinv, map_one]
    · rw [← map_mul, UnrolledSl2.Kinv_mul_K, map_one]
    · rw [← map_mul, ← map_mul, UnrolledSl2.K_mul_E_mul_Kinv, map_smul]
      rfl
    · rw [← map_mul, ← map_mul, UnrolledSl2.K_mul_F_mul_Kinv, map_smul, Units.val_inv_eq_inv_val]
      rfl
    · rw [← map_mul, ← map_mul, ← map_sub, UnrolledSl2.E_mul_F_sub, map_smul, map_sub,
        Units.val_inv_eq_inv_val]
      rfl
    · exact hE
    · exact hF
  · refine UnrolledSl2.hom_ext ?_ ?_ ?_ ?_ ?_ <;>
      simp [f]

/-- The representation of the unrolled quantum group on a module over the restricted one. -/
def restrictionObj {r : ℕ} (M : WeightModule.{0} r) : UnrolledSl2.WeightModuleB r where
  obj := { V := M.carrier, ρ := M.ρ.comp (quotientMap r) }
  property := by
    refine ⟨?_, fun μ v hv => ?_, ?_, ?_⟩
    · simpa using M.iSup_eigenspace
    · rw [AlgHom.comp_apply, quotientMap_K]
      exact M.k_eq_qPow μ v (Module.End.mem_eigenspace_iff.mpr (by simpa using hv))
    · rw [AlgHom.comp_apply, quotientMap_E, ← map_pow, Restricted.E_pow, map_zero]
    · rw [AlgHom.comp_apply, quotientMap_F, ← map_pow, Restricted.F_pow, map_zero]

/-- Restriction of modules along the quotient map. -/
def restriction (r : ℕ) : WeightModule.{0} r ⥤ UnrolledSl2.WeightModuleB r where
  obj := restrictionObj
  map f := ObjectProperty.homMk ⟨f.toLinearMap, fun a => f.comm (quotientMap r a)⟩

instance (r : ℕ) : (restriction r).Faithful where
  map_injective h := WeightModule.Hom.ext (congrArg (fun k => k.hom.1) h)

instance (r : ℕ) : (restriction r).Full where
  map_surjective {M N} f := ⟨⟨f.hom.1, fun a => by
    obtain ⟨x, rfl⟩ := quotientMap_surjective r a
    exact f.hom.2 x⟩, rfl⟩

instance (r : ℕ) : (restriction r).EssSurj where
  mem_essImage V := by
    obtain ⟨ψ, hψ⟩ := exists_comp_quotientMap_eq V.obj.ρ V.E_pow V.F_pow
    have hH : ψ (Restricted.gen .H) = V.obj.ρ UnrolledSl2.H := by
      rw [← hψ, AlgHom.comp_apply, quotientMap_H]
    have hK : ψ (Restricted.gen .K) = V.obj.ρ UnrolledSl2.K := by
      rw [← hψ, AlgHom.comp_apply, quotientMap_K]
    let M : WeightModule.{0} r :=
      { carrier := V.obj.V
        ρ := ψ
        iSup_eigenspace := by rw [hH]; exact V.iSup_eigenspace
        k_eq_qPow := fun μ v hv => by
          rw [hK]
          exact V.K_apply (by rw [← hH]; exact Module.End.mem_eigenspace_iff.mp hv) }
    refine ⟨M, ⟨(UnrolledSl2.isWeightModule r).isoMk
      (Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl ℂ V.obj.V) fun a => ?_)⟩⟩
    rw [← hψ]
    rfl

/-- Restriction along the quotient map is an equivalence between the weight modules over the
restricted quantum group and the weight modules over the unrolled one on which `E ^ r` and `F ^ r`
vanish. -/
theorem isEquivalence_restriction (r : ℕ) : (restriction r).IsEquivalence where

instance (r : ℕ) : (restriction r).Additive where

instance (r : ℕ) : (restriction r).Linear ℂ where

/-- Restriction along the quotient map keeps the degree in `ℂ / 2ℤ`. -/
theorem hasDegree_restriction_iff {r : ℕ} (M : WeightModule.{0} r)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    UnrolledSl2.WeightModuleB.hasDegree r g ((restriction r).obj M) ↔ M.IsHomogeneous g := by
  change (∀ μ : ℂ, Module.End.HasEigenvalue (M.ρ (quotientMap r _)) μ → _) ↔ _
  rw [quotientMap_H]
  rfl

/-! ### Tensor products -/

/-- The quotient map takes the coproduct to the coproduct. -/
theorem comul_comp_quotientMap {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r) :
    Δ.comul.comp (quotientMap r) = (Algebra.TensorProduct.map (quotientMap r) (quotientMap r)).comp
      (Bialgebra.comulAlgHom ℂ (UnrolledSl2 ℂ (UnrolledSl2.rootQ r))) := by
  refine UnrolledSl2.hom_ext
    (B := Restricted ℂ (qRootUnit r) r ⊗[ℂ] Restricted ℂ (qRootUnit r) r) ?_ ?_ ?_ ?_ ?_ <;>
    simp [Δ.comul_E, Δ.comul_F, Δ.comul_K, Δ.comul_Kinv, Δ.comul_H]

/-- The action on a tensor product of restricted modules is the restriction of the action on their
tensor product. -/
theorem tensorObj_ρ_quotientMap {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{0} r) (a : UnrolledSl2 ℂ (UnrolledSl2.rootQ r)) :
    (WeightModule.tensorObj Δ M N).ρ (quotientMap r a) =
      Hopf.tensorRep (M.ρ.comp (quotientMap r)) (N.ρ.comp (quotientMap r)) a := by
  have h : Algebra.TensorProduct.map M.ρ N.ρ (Δ.comul (quotientMap r a)) =
      Algebra.TensorProduct.map (M.ρ.comp (quotientMap r)) (N.ρ.comp (quotientMap r))
        (Bialgebra.comulAlgHom ℂ (UnrolledSl2 ℂ (UnrolledSl2.rootQ r)) a) := by
    rw [Algebra.TensorProduct.map_comp]
    exact congrArg _ (DFunLike.congr_fun (comul_comp_quotientMap Δ) a)
  exact congrArg (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := M) (N := N)) h

/-- The quotient map takes the counit to the counit. -/
theorem counit_quotientMap {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (a : UnrolledSl2 ℂ (UnrolledSl2.rootQ r)) :
    Δ.counit (quotientMap r a) = Coalgebra.counit (R := ℂ) a := by
  have h : Δ.counit.comp (quotientMap r) =
      Bialgebra.counitAlgHom ℂ (UnrolledSl2 ℂ (UnrolledSl2.rootQ r)) := by
    refine UnrolledSl2.hom_ext (B := ℂ) ?_ ?_ ?_ ?_ ?_ <;>
      simp [Δ.counit_E, Δ.counit_F, Δ.counit_K, Δ.counit_Kinv, Δ.counit_H]
  exact DFunLike.congr_fun h a

/-- The quotient map takes the antipode to the antipode. -/
theorem antipode_quotientMap {r : ℕ} (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (a : UnrolledSl2 ℂ (UnrolledSl2.rootQ r)) :
    Δ.antipode (quotientMap r a) = .op (quotientMap r (HopfAlgebra.antipode ℂ a)) := by
  have h : Δ.antipode.comp (quotientMap r) =
      (AlgHom.op (quotientMap r)).comp UnrolledSl2.antipodeAlgHom := by
    refine UnrolledSl2.hom_ext (B := (Restricted ℂ (qRootUnit r) r)ᵐᵒᵖ) ?_ ?_ ?_ ?_ ?_ <;>
      simp [Δ.antipode_E, Δ.antipode_F, Δ.antipode_K, Δ.antipode_Kinv, Δ.antipode_H]
  rw [UnrolledSl2.antipode_apply]
  exact DFunLike.congr_fun h a

/-- Restriction along the quotient map takes tensor products to tensor products, by the identity
map of the tensor product of the two spaces. -/
theorem exists_tensor_iso {r : ℕ} [NeZero r] (Δ : Restricted.HopfStructure ℂ (qRootUnit r) r)
    (M N : WeightModule.{0} r) :
    ∃ e : (restriction r).obj (WeightModule.tensorObj Δ M N) ≅
      (restriction r).obj M ⊗ (restriction r).obj N, e.hom.hom.1 = LinearMap.id :=
  ⟨(UnrolledSl2.isWeightModule r).isoMk (Hopf.FDRep.isoOfLinearEquiv
    (LinearEquiv.refl ℂ (M ⊗[ℂ] N)) fun a => tensorObj_ρ_quotientMap Δ M N a), rfl⟩

/-! ### The braiding and the twist -/

section

variable {r : ℕ}

/-- `E ^ n` raises the weight by `2 n`. -/
theorem E_pow_mem_eigenspace (M : WeightModule.{0} r) {μ : ℂ} {v : M}
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) (n : ℕ) :
    (M.ρ (Restricted.gen .E) ^ n) v ∈ (M.ρ (Restricted.gen .H)).eigenspace (μ + 2 * n) := by
  have h := UnrolledSl2.WeightModuleB.H_apply_E_pow (V := (restriction r).obj M) (v := v) (μ := μ)
    ((congrArg (fun a => M.ρ a v) (quotientMap_H r)).trans (Module.End.mem_eigenspace_iff.mp hv)) n
  change M.ρ (quotientMap r _) ((M.ρ (quotientMap r _) ^ n) v) =
    (μ + 2 * n) • (M.ρ (quotientMap r _) ^ n) v at h
  rw [quotientMap_H, quotientMap_E] at h
  exact Module.End.mem_eigenspace_iff.mpr h

/-- `F ^ n` lowers the weight by `2 n`. -/
theorem F_pow_mem_eigenspace (M : WeightModule.{0} r) {μ : ℂ} {v : M}
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ) (n : ℕ) :
    (M.ρ (Restricted.gen .F) ^ n) v ∈ (M.ρ (Restricted.gen .H)).eigenspace (μ - 2 * n) := by
  have h := UnrolledSl2.WeightModuleB.H_apply_F_pow (V := (restriction r).obj M) (v := v) (μ := μ)
    ((congrArg (fun a => M.ρ a v) (quotientMap_H r)).trans (Module.End.mem_eigenspace_iff.mp hv)) n
  change M.ρ (quotientMap r _) ((M.ρ (quotientMap r _) ^ n) v) =
    (μ - 2 * n) • (M.ρ (quotientMap r _) ^ n) v at h
  rw [quotientMap_H, quotientMap_F] at h
  exact Module.End.mem_eigenspace_iff.mpr h

/-- The operator `q ^ (H ⊗ H / 2)` on the tensor product of two weight vectors. -/
theorem qHH_apply_tmul (M N : WeightModule.{0} r) {μ ν : ℂ} {v : M} {w : N}
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace ν) :
    WeightModule.qHH M N (v ⊗ₜ[ℂ] w) = qPow r (μ * ν / 2) • (v ⊗ₜ[ℂ] w) :=
  WeightModule.toModule_directSum_tmul M N (fun i => qPow r (i.1 * i.2 / 2)) μ ν v hv w hw

/-- The R-matrix of two restricted modules on the tensor product of two weight vectors. -/
theorem R_apply_tmul (M N : WeightModule.{0} r) {μ ν : ℂ} {v : M} {w : N}
    (hv : v ∈ (M.ρ (Restricted.gen .H)).eigenspace μ)
    (hw : w ∈ (N.ρ (Restricted.gen .H)).eigenspace ν) :
    WeightModule.R M N (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
      (UnrolledSl2.WeightModuleB.rCoeff r n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((M.ρ (Restricted.gen .E) ^ n) v ⊗ₜ[ℂ] (N.ρ (Restricted.gen .F) ^ n) w) := by
  rw [WeightModule.R, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LinearMap.smul_apply, map_smul, TensorProduct.map_tmul, qHH_apply_tmul M N
    (E_pow_mem_eigenspace M hv n) (F_pow_mem_eigenspace N hw n), smul_smul]
  rfl

/-- The R-matrices of the two categories are the same operators. -/
theorem rMatrix_restriction (M N : WeightModule.{0} r) :
    UnrolledSl2.WeightModuleB.rMatrix ((restriction r).obj M) ((restriction r).obj N) =
      WeightModule.R M N := by
  refine Module.End.ext_tmul_of_iSup_eigenspace ((restriction r).obj M).iSup_eigenspace
    ((restriction r).obj N).iSup_eigenspace fun μ ν v w hv hw => ?_
  refine (UnrolledSl2.WeightModuleB.rMatrix_apply_tmul hv hw).trans ?_
  refine Eq.trans ?_ (R_apply_tmul M N (v := v) (w := w) (μ := μ) (ν := ν)
    (Module.End.mem_eigenspace_iff.mpr ?_) (Module.End.mem_eigenspace_iff.mpr ?_)).symm
  · rw [← quotientMap_E, ← quotientMap_F]
    rfl
  · rw [← quotientMap_H]
    exact hv
  · rw [← quotientMap_H]
    exact hw

/-- Restriction along the quotient map takes the braiding to the braiding. -/
theorem braiding_restriction [NeZero r] (M N : WeightModule.{0} r) :
    (β_ ((restriction r).obj M) ((restriction r).obj N)).hom.hom.1 = WeightModule.braiding M N :=
  congrArg (fun f => (TensorProduct.comm ℂ M N).toLinearMap ∘ₗ f) (rMatrix_restriction M N)

/-- The operator `q ^ (-H² / 2)` is a function of the action of `H`. -/
theorem qH2_eq_spectralFun (M : WeightModule.{0} r) : WeightModule.qH2 M =
    Module.End.spectralFun (M.ρ (Restricted.gen .H)) (fun μ => CGP.qPow r (-μ ^ 2 / 2)) := by
  refine Module.End.ext_of_iSup_eigenspace M.iSup_eigenspace fun μ v hv => ?_
  rw [Module.End.spectralFun_apply_of_apply_eq_smul _ _ hv]
  exact WeightModule.toModule_decomp_apply M (fun μ => qPow r (-μ ^ 2 / 2)) μ v
    (Module.End.mem_eigenspace_iff.mpr hv)

/-- The antipode takes `F ^ n` to `(-K F) ^ n`. -/
theorem antipode_F_pow (n : ℕ) : HopfAlgebra.antipode ℂ
    (UnrolledSl2.F ^ n : UnrolledSl2 ℂ (UnrolledSl2.rootQ r)) =
      (-(UnrolledSl2.K * UnrolledSl2.F)) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, HopfAlgebra.antipode_one]
  | succ n ih => rw [pow_succ, UnrolledSl2.antipode_mul, ih, UnrolledSl2.antipode_F, pow_succ']

/-- The ribbon operators of the two categories are the same operators. -/
theorem ribbonOperator_restriction (M : WeightModule.{0} r) :
    UnrolledSl2.WeightModuleB.ribbonOperator ((restriction r).obj M) = WeightModule.theta M := by
  have h (n : ℕ) : M.ρ (quotientMap r (HopfAlgebra.antipode ℂ (UnrolledSl2.F ^ n))) =
      (-(M.ρ (Restricted.gen .K) ∘ₗ M.ρ (Restricted.gen .F))) ^ n := by
    rw [antipode_F_pow, map_pow, map_pow, map_neg, map_neg, map_mul, map_mul, quotientMap_K,
      quotientMap_F]
    rfl
  change M.ρ (quotientMap r _) ^ (r - 1) * ∑ n ∈ Finset.range r, _ •
    (M.ρ (quotientMap r (HopfAlgebra.antipode ℂ (UnrolledSl2.F ^ n))) *
      Module.End.spectralFun (M.ρ (quotientMap r _)) _ * M.ρ (quotientMap r _) ^ n) = _
  rw [quotientMap_K, quotientMap_H, quotientMap_E, ← qH2_eq_spectralFun, WeightModule.theta]
  simp_rw [h]
  rfl

/-- Restriction along the quotient map takes the twist to the twist. -/
theorem twist_restriction [NeZero r] (M : WeightModule.{0} r) :
    ((UnrolledSl2.WeightModuleB.twist r).hom.app ((restriction r).obj M)).hom.1 =
      WeightModule.twist M := by
  let e := UnrolledSl2.WeightModuleB.ribbonOperatorEquiv ((restriction r).obj M)
  have he : (e.toLinearMap : Module.End ℂ M) = WeightModule.theta M := ribbonOperator_restriction M
  let u : (Module.End ℂ M)ˣ :=
    ⟨WeightModule.theta M, e.symm.toLinearMap,
      by rw [← he]; exact LinearMap.ext fun v => e.apply_symm_apply v,
      by rw [← he]; exact LinearMap.ext fun v => e.symm_apply_apply v⟩
  exact (Ring.inverse_unit u).symm

end

end SharedLemmasB.UnrolledWeightModules
