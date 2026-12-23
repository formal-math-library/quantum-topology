/-
Translates of the relations of the moduli algebra.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.FunctionMatrix
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentInvariance

/-!
# Translates of the relations of the moduli algebra

The matrices of the relations are invariant up to an invertible constant factor, so that the
quantum group sends each of the relations to one of the relations.

* `ShortProofs.CharacterVariety.Model.conjMap_lTensor`: conjugation on the second of two factors.
* `ShortProofs.CharacterVariety.Model.relator_tensorAct`: translates of relations are relations.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra WithConv ChainFactorization
open scoped RingTheory.LinearMap

noncomputable section

namespace ShortProofs.CharacterVariety.Model

section Generic

variable {k H V A : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Ring A] [Algebra k A]

/-- A constant function times a function. -/
theorem const_convMul {R : Type*} [Ring R] [Algebra k R] (e : R) (f : H →ₗ[k] R) :
    toConv ((counit (R := k) (A := H)).smulRight e) * toConv f =
        toConv (LinearMap.mulLeft k e ∘ₗ f) ∧
      toConv f * toConv ((counit (R := k) (A := H)).smulRight e) =
        toConv (LinearMap.mulRight k e ∘ₗ f) := by
  constructor <;>
    refine WithConv.ext (LinearMap.ext fun h => ?_) <;>
    rw [(ℛ k h).convMul_apply] <;>
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_mul_assoc, mul_smul_comm]
  · simp only [← mul_smul_comm, ← map_smul]
    rw [← Finset.mul_sum, ← map_sum, Coalgebra.sum_counit_smul]
  · simp only [← smul_mul_assoc, ← map_smul]
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    have := congr(TensorProduct.rid k H $(Coalgebra.sum_tmul_counit_eq (R := k) (ℛ k h)))
    simpa [-Coalgebra.sum_tmul_counit_eq, map_sum] using this

/-- A representation and its composite with the antipode are inverse in the convolution
algebra. -/
theorem convMul_antipode (ρ : H →ₐ[k] Module.End k V) :
    toConv (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k) * toConv ρ.toLinearMap = 1 ∧
      toConv ρ.toLinearMap * toConv (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k) = 1 := by
  constructor <;> refine WithConv.ext (LinearMap.ext fun h => ?_) <;>
    rw [(ℛ k h).convMul_apply, LinearMap.convOne_apply] <;>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_mul, ← map_sum,
      HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit,
      HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, AlgHom.commutes]

/-- Conjugation as a product of functions. -/
theorem conjMap_eq_convMul (ρ : H →ₐ[k] Module.End k V) (e : Module.End k V) :
    toConv ((LinearMap.applyₗ (R := k) e) ∘ₗ conjMap ρ) =
      toConv (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k) *
        toConv ((counit (R := k) (A := H)).smulRight e) * toConv ρ.toLinearMap := by
  rw [mul_assoc, (const_convMul e ρ.toLinearMap).1]
  refine WithConv.ext (LinearMap.ext fun h => ?_)
  rw [(ℛ k h).convMul_apply]
  simp [conjMap_apply ρ _ _ _ (ℛ k h).eq, mul_assoc]

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- **Conjugation of an endomorphism of the second factor.** -/
theorem conjMap_lTensor (ρV : H →ₐ[k] Module.End k V) (ρW : H →ₐ[k] Module.End k W)
    (ρ : H →ₐ[k] Module.End k (V ⊗[k] W))
    (hρ : ∀ h, ρ h = ∑ i ∈ (ℛ k h).index,
      TensorProduct.map (ρV ((ℛ k h).left i)) (ρW ((ℛ k h).right i)))
    (h : H) (e : Module.End k W) :
    conjMap ρ h (e.lTensor V) = (conjMap ρW h e).lTensor V := by
  let r : Module.End k W →ₐ[k] Module.End k (V ⊗[k] W) := Module.End.lTensorAlgHom k W V
  let l : Module.End k V →ₐ[k] Module.End k (V ⊗[k] W) := Module.End.rTensorAlgHom k V W
  let a := toConv (l.toLinearMap ∘ₗ ρV.toLinearMap)
  let b := toConv (r.toLinearMap ∘ₗ ρW.toLinearMap)
  let b' := toConv ((r.comp ρW).toLinearMap ∘ₗ HopfAlgebra.antipode k)
  let E := toConv ((counit (R := k) (A := H)).smulRight (r e))
  let P := toConv ρ.toLinearMap
  have hab : P = a * b := WithConv.ext (LinearMap.ext fun h => by
    rw [(ℛ k h).convMul_apply]
    refine (hρ h).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact (LinearMap.rTensor_comp_lTensor ..).symm)
  have hb : b * b' = 1 := (convMul_antipode (r.comp ρW)).2
  have hE : a * E = E * a := by
    rw [(const_convMul _ _).1, (const_convMul _ _).2]
    refine congrArg toConv (LinearMap.ext fun h => ?_)
    exact (LinearMap.rTensor_comp_lTensor ..).trans (LinearMap.lTensor_comp_rTensor ..).symm
  have hF : toConv (r.toLinearMap ∘ₗ LinearMap.applyₗ (R := k) e ∘ₗ conjMap ρW) = b' * E * b := by
    rw [mul_assoc, (const_convMul _ _).1]
    refine WithConv.ext (LinearMap.ext fun h => ?_)
    rw [(ℛ k h).convMul_apply]
    simp [b', conjMap_apply ρW _ _ _ (ℛ k h).eq, mul_assoc]
  have hL : toConv (LinearMap.applyₗ (R := k) (r e) ∘ₗ conjMap ρ) =
      toConv (r.toLinearMap ∘ₗ LinearMap.applyₗ (R := k) e ∘ₗ conjMap ρW) := by
    rw [conjMap_eq_convMul ρ (r e), hF]
    calc toConv (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k) * E * P
        = toConv (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k) * (P * (b' * E * b)) := by
          rw [mul_assoc, hab]
          congr 1
          calc E * (a * b) = a * E * b := by rw [hE, mul_assoc]
            _ = a * (b * b') * E * b := by rw [hb, mul_one]
            _ = a * b * (b' * E * b) := by simp only [mul_assoc]
      _ = b' * E * b := by rw [← mul_assoc, (convMul_antipode ρ).1, one_mul]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv hL) h

variable (ρ : H →ₐ[k] Module.End k V) (act : Bialgebra.ModuleAlgebra k H A)

/-- The image of an invariant matrix by a map that commutes with conjugation is invariant. -/
theorem isInvariantMatrix_map {ρ' : H →ₐ[k] Module.End k W}
    (φ : Module.End k W →ₐ[k] Module.End k V) (hφ : ∀ h m, φ (conjMap ρ' h m) = conjMap ρ h (φ m))
    {X : Module.End k W ⊗[k] A} (hX : IsInvariantMatrix ρ' act X) :
    IsInvariantMatrix ρ act (Algebra.TensorProduct.map φ (AlgHom.id k A) X) := fun h => by
  have e₁ : ∀ t : Module.End k W ⊗[k] A, (act.act h).lTensor _
      (Algebra.TensorProduct.map φ (AlgHom.id k A) t) =
        Algebra.TensorProduct.map φ (AlgHom.id k A) ((act.act h).lTensor _ t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  have e₂ : ∀ t : Module.End k W ⊗[k] A, (conjMap ρ h).rTensor A
      (Algebra.TensorProduct.map φ (AlgHom.id k A) t) =
        Algebra.TensorProduct.map φ (AlgHom.id k A) ((conjMap ρ' h).rTensor A t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [hφ]
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [e₁, hX h, e₂]

theorem isInvariantMatrix_sub {X Y : Module.End k V ⊗[k] A} (hX : IsInvariantMatrix ρ act X)
    (hY : IsInvariantMatrix ρ act Y) : IsInvariantMatrix ρ act (X - Y) := fun h => by
  rw [map_sub, map_sub, hX, hY]

variable [Module.Finite k V] [Module.Free k V]

/-- **The translates of the entries of a matrix that is invariant up to a constant factor.** -/
theorem exists_act_entriesOf (u : (Module.End k V)ˣ) {N : Module.End k V ⊗[k] A}
    (hN : IsInvariantMatrix ρ act N) (ξ : Module.Dual k (Module.End k V)) (h : H) :
    ∃ ζ', act.act h (entriesOf (u.1 ⊗ₜ[k] 1 * N) ξ) = entriesOf (u.1 ⊗ₜ[k] 1 * N) ζ' := by
  have e : ∀ (ζ : Module.Dual k (Module.End k V)) (m : Module.End k V) (t : Module.End k V ⊗[k] A),
      entriesOf (m ⊗ₜ[k] 1 * t) ζ = entriesOf t (ζ ∘ₗ LinearMap.mulLeft k m) := fun ζ m t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul]
    | add s t hs ht => simp only [mul_add, map_add, LinearMap.add_apply, hs, ht]
  refine ⟨ξ ∘ₗ LinearMap.mulLeft k u.1 ∘ₗ conjMap ρ h ∘ₗ LinearMap.mulLeft k u⁻¹.1, ?_⟩
  rw [e, e, hN.act_entriesOf_eq]
  congr 1
  ext m
  simp

omit [Module.Finite k V] [Module.Free k V] in
/-- The equation of one handle with the factor `r` taken out. -/
theorem handle_eq {R : Type*} [Ring R] {r r' a b o : R} (h : r * r' = 1) :
    r * (r' * a * r * b - b * (o * r) * (r' * a * r)) = a * r * b - r * b * o * a * r := by
  simp only [mul_sub, mul_assoc]
  rw [← mul_assoc r r' (a * (r * b)), ← mul_assoc r r' (a * r), h, one_mul, one_mul]

end Generic

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}

open ModuliGenerators ClassicalPoint

variable (G q g) in
/-- The action of the quantum group on the free algebra of the generators. -/
abbrev generatorsAction :
    Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) (TensorAlgebra ℂ (Space G q g)) :=
  tensorAlgebraAction (ModuliGenerators.action G q g)

/-- The matrices of the generators are invariant. -/
theorem isInvariantMatrix_matrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    IsInvariantMatrix V.obj.ρ (generatorsAction G q g) (ModuliGenerators.matrix l V) := fun h => by
  classical
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine eq_of_entriesOf fun ξ => ?_
  have hgen : ∀ ζ', entriesOf (ModuliGenerators.matrix l V) ζ' =
      TensorAlgebra.ι ℂ (DFinsupp.single (l, V) ζ') := fun ζ' => by
    rw [ModuliGenerators.matrix, universalMatrix, entriesOf_ofEntries, LinearMap.comp_apply,
      DFinsupp.lsingle_apply]
  have e1 : ∀ t : Module.End ℂ V.obj.V ⊗[ℂ] TensorAlgebra ℂ (Space G q g),
      entriesOf (((generatorsAction G q g).act h).lTensor _ t) ξ =
        tensorAct (ModuliGenerators.action G q g) h (entriesOf t ξ) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul]; rfl
    | add s t hs ht => simp [hs, ht]
  have e2 : ∀ t : Module.End ℂ V.obj.V ⊗[ℂ] TensorAlgebra ℂ (Space G q g),
      entriesOf ((conjMap V.obj.ρ h).rTensor _ t) ξ =
        entriesOf t (coadjointAction V.obj.ρ h ξ) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul, coadjointAction_apply]
    | add s t hs ht => simp [hs, ht]
  rw [e1, e2, hgen, hgen, tensorAct_ι]
  congr 1
  exact entryAction_single (fun j : SurfaceLoop g × FreeLusztigRep G ℂ q => j.2.obj.ρ) h (l, V) ξ

variable (V W : FreeLusztigRep G ℂ q)

/-- The matrix of an object on the second factor is invariant. -/
theorem isInvariantMatrix_rightFactor {A : Type*} [Ring A] [Algebra ℂ A]
    {act : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A}
    {X : Module.End ℂ W.obj.V ⊗[ℂ] A} (hX : IsInvariantMatrix W.obj.ρ act X) :
    IsInvariantMatrix (tensorRho V W) act (rightFactor V.obj.V X) :=
  isInvariantMatrix_map _ _ (Module.End.lTensorAlgHom ℂ W.obj.V V.obj.V) (fun h m =>
    (conjMap_lTensor V.obj.ρ W.obj.ρ _ (tensorObj_rho_apply V.obj W.obj) h m).symm) hX

/-- The R-matrix carries a matrix on the first factor to an invariant one. -/
theorem isInvariantMatrix_inv_leftFactor {A : Type*} [Ring A] [Algebra ℂ A]
    {act : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A}
    {X : Module.End ℂ V.obj.V ⊗[ℂ] A} (hX : IsInvariantMatrix V.obj.ρ act X) :
    IsInvariantMatrix (tensorRho V W) act
      (Ring.inverse (rMatrix D V W) ⊗ₜ[ℂ] 1 * leftFactor W.obj.V X *
        rMatrix D V W ⊗ₜ[ℂ] 1) := by
  obtain ⟨c, hc⟩ := exists_braiding D V W
  let u := (ChainFactorization.isUnit_rMatrix D V W).unit
  let e : V.obj.V ⊗[ℂ] W.obj.V ≃ₗ[ℂ] W.obj.V ⊗[ℂ] V.obj.V :=
    (LinearMap.GeneralLinearGroup.toLinearEquiv u).trans (TensorProduct.comm ℂ V.obj.V W.obj.V)
  let φ : Module.End ℂ (W.obj.V ⊗[ℂ] V.obj.V) →ₐ[ℂ] Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) :=
    (e.symm.conjAlgEquiv ℂ).toAlgHom
  have he : ∀ h, e.toLinearMap ∘ₗ tensorRho V W h = tensorRho W V h ∘ₗ e.toLinearMap := fun h => by
    have := c.hom.2.1 h
    rw [hc] at this
    exact this
  have hφ : ∀ h m, φ (conjMap (tensorRho W V) h m) = conjMap (tensorRho V W) h (φ m) :=
      fun h m => by
    have hr : ∀ h, φ (tensorRho W V h) = tensorRho V W h := fun h => LinearMap.ext fun x => by
      simpa [φ] using (congrArg e.symm (LinearMap.congr_fun (he h) x)).symm
    rw [conjMap_apply _ _ _ _ (ℛ ℂ h).eq, conjMap_apply _ _ _ _ (ℛ ℂ h).eq, map_sum]
    simp only [map_mul, hr]
  have key := isInvariantMatrix_map (tensorRho V W) act φ hφ
    (isInvariantMatrix_rightFactor W V hX)
  have hX' : ∀ X : Module.End ℂ V.obj.V ⊗[ℂ] A,
      Ring.inverse (rMatrix D V W) ⊗ₜ[ℂ] 1 * leftFactor W.obj.V X * rMatrix D V W ⊗ₜ[ℂ] 1 =
        Algebra.TensorProduct.map φ (AlgHom.id ℂ A) (rightFactor W.obj.V X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul f a =>
      simp only [leftFactor, rightFactor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      congr 1
      rw [show rMatrix D V W = u.1 from rfl, Ring.inverse_unit]
      refine LinearMap.ext fun x => ?_
      change u⁻¹.1 (f.rTensor W.obj.V (u.1 x)) = u⁻¹.1 ((TensorProduct.comm ℂ _ _).symm
        (f.lTensor W.obj.V (TensorProduct.comm ℂ _ _ (u.1 x))))
      congr 1
      generalize u.1 x = y
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp
      | add y z hy hz => simp only [map_add, hy, hz]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  exact (hX' X).symm ▸ key

set_option maxHeartbeats 1600000 in
-- the six kinds of relation, each in a tensor product over the free algebra
/-- **Translates of relations are relations.** -/
theorem relator_tensorAct {r : TensorAlgebra ℂ (Space G q g)} (hr : Relator D g r)
    (h : RestrictedUq G.latticeDatum ℂ q) :
    Relator D g (tensorAct (ModuliGenerators.action G q g) h r) := by
  cases hr with
  | unit l hl V hV hV₀ ξ =>
    have := V.property.1; have := V.property.2
    have hi := isInvariantMatrix_sub _ (generatorsAction G q g) (isInvariantMatrix_matrix l V)
      (isInvariantMatrix_one V.obj.ρ (generatorsAction G q g))
    change Relator D g ((generatorsAction G q g).act h _)
    rw [hi.act_entriesOf_eq]
    exact .unit l hl V hV hV₀ _
  | @naturality l hl V W f ξ =>
    have := V.property.1; have := V.property.2; have := W.property.1; have := W.property.2
    let K : (V.obj.V →ₗ[ℂ] W.obj.V) →ₗ[ℂ] V.obj.V →ₗ[ℂ] W.obj.V := ∑ i ∈ (ℛ ℂ h).index,
      (LinearMap.llcomp ℂ V.obj.V W.obj.V W.obj.V
        (W.obj.ρ (HopfAlgebra.antipode ℂ ((ℛ ℂ h).left i)))) ∘ₗ
        LinearMap.lcomp ℂ W.obj.V (V.obj.ρ ((ℛ ℂ h).right i))
    have hc : (LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1) ∘ₗ conjMap V.obj.ρ h =
        K ∘ₗ LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1 := by
      refine LinearMap.ext fun m => LinearMap.ext fun v => ?_
      rw [LinearMap.comp_apply, conjMap_apply _ _ _ _ (ℛ ℂ h).eq]
      simp only [K, LinearMap.llcomp_apply, map_sum, LinearMap.sum_apply, Module.End.mul_apply,
        LinearMap.comp_apply, LinearMap.lcomp_apply]
      exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (f.hom.2.1 _) (m (V.obj.ρ _ v))
    have hc' : (LinearMap.lcomp ℂ W.obj.V f.hom.1) ∘ₗ conjMap W.obj.ρ h =
        K ∘ₗ LinearMap.lcomp ℂ W.obj.V f.hom.1 := by
      refine LinearMap.ext fun m => LinearMap.ext fun v => ?_
      rw [LinearMap.comp_apply, conjMap_apply _ _ _ _ (ℛ ℂ h).eq]
      simp only [K, LinearMap.llcomp_apply, map_sum, LinearMap.sum_apply, Module.End.mul_apply,
        LinearMap.comp_apply, LinearMap.lcomp_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun x => W.obj.ρ _ (m x))
        (LinearMap.congr_fun (f.hom.2.1 _) v).symm
    have e : ∀ {U : Type _} [AddCommGroup U] [Module ℂ U] (F : U →ₗ[ℂ] (V.obj.V →ₗ[ℂ] W.obj.V))
        (X : U ⊗[ℂ] TensorAlgebra ℂ (Space G q g)) (ζ : Module.Dual ℂ (V.obj.V →ₗ[ℂ] W.obj.V)),
        entriesOf (F.rTensor _ X) ζ = entriesOf X (ζ ∘ₗ F) := fun {U} _ _ F X ζ => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul e a => simp [entriesOf_tmul]
      | add s t hs ht => simp [hs, ht]
    have hV := isInvariantMatrix_matrix (g := g) l V
    have hW := isInvariantMatrix_matrix (g := g) l W
    have eV : (generatorsAction G q g).act h (entriesOf ((LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V
          f.hom.1).rTensor _ (matrix l V)) ξ) =
        entriesOf ((LinearMap.llcomp ℂ V.obj.V V.obj.V W.obj.V f.hom.1).rTensor _ (matrix l V))
          (ξ ∘ₗ K) := by
      refine (congrArg _ (e _ _ ξ)).trans ((hV.act_entriesOf_eq _ h).trans ?_)
      refine Eq.trans ?_ (e _ _ (ξ ∘ₗ K)).symm
      exact congrArg (entriesOf (matrix l V)) (congrArg (ξ ∘ₗ ·) hc)
    have eW : (generatorsAction G q g).act h (entriesOf
        ((LinearMap.lcomp ℂ W.obj.V f.hom.1).rTensor _
          (matrix l W)) ξ) =
        entriesOf ((LinearMap.lcomp ℂ W.obj.V f.hom.1).rTensor _ (matrix l W)) (ξ ∘ₗ K) := by
      refine (congrArg _ (e _ _ ξ)).trans ((hW.act_entriesOf_eq _ h).trans ?_)
      refine Eq.trans ?_ (e _ _ (ξ ∘ₗ K)).symm
      exact congrArg (entriesOf (matrix l W)) (congrArg (ξ ∘ₗ ·) hc')
    change Relator D g ((generatorsAction G q g).act h _)
    rw [map_sub, LinearMap.sub_apply, map_sub, eV, eW, ← LinearMap.sub_apply, ← map_sub]
    exact .naturality l hl f _
  | fusion l hl V W ξ =>
    have := V.property.1; have := V.property.2; have := W.property.1; have := W.property.2
    have hi := isInvariantMatrix_sub (tensorRho V W) (generatorsAction G q g)
      (isInvariantMatrix_matrix l (ModuliGenerators.tensorObj V W))
      ((isInvariantMatrix_inv_leftFactor D V W (isInvariantMatrix_matrix l V)).mul _ _
        (isInvariantMatrix_rightFactor V W (isInvariantMatrix_matrix l W)))
    change Relator D g ((generatorsAction G q g).act h _)
    exact (hi.act_entriesOf_eq ξ h).symm ▸ Relator.fusion l hl V W _
  | mulInv l V ξ =>
    have := V.property.1; have := V.property.2
    have hi := isInvariantMatrix_sub _ (generatorsAction G q g)
      ((isInvariantMatrix_matrix l V).mul _ _ (isInvariantMatrix_matrix l.inv V))
      (isInvariantMatrix_one V.obj.ρ (generatorsAction G q g))
    change Relator D g ((generatorsAction G q g).act h _)
    rw [hi.act_entriesOf_eq]
    exact .mulInv l V _
  | handle i V W ξ =>
    have := V.property.1; have := V.property.2; have := W.property.1; have := W.property.2
    let u := (ChainFactorization.isUnit_rMatrix D V W).unit
    have hQ := isInvariantMatrix_inv_leftFactor D V W
      (isInvariantMatrix_matrix (g := g) (.a i) V)
    have hR := isInvariantMatrix_rightFactor V W (isInvariantMatrix_matrix (g := g) (.b i) W)
    have hO : IsInvariantMatrix (tensorRho V W) (generatorsAction G q g)
        ((rMatrixOp D V W * rMatrix D V W) ⊗ₜ[ℂ] 1) := by
      obtain ⟨c, hc⟩ := exists_braiding D V W
      obtain ⟨c', hc'⟩ := exists_braiding D W V
      refine isInvariantMatrix_const fun h => ?_
      have := (c ≫ c').hom.2.1 h
      exact (show (c ≫ c').hom.1 = rMatrixOp D V W * rMatrix D V W by
        change c'.hom.1 ∘ₗ c.hom.1 = _
        rw [hc, hc']
        rfl) ▸ this
    have hN := isInvariantMatrix_sub _ (generatorsAction G q g) (hQ.mul _ _ hR)
        ((hR.mul _ _ hO).mul _ _ hQ)
    obtain ⟨ζ', hζ⟩ := exists_act_entriesOf (tensorRho V W) (generatorsAction G q g) u hN ξ h
    have hM : (u.1 ⊗ₜ[ℂ] (1 : TensorAlgebra ℂ (Space G q g))) *
        (Ring.inverse (rMatrix D V W) ⊗ₜ[ℂ] 1 * leftFactor W.obj.V (matrix (.a i) V) *
            rMatrix D V W ⊗ₜ[ℂ] 1 * rightFactor V.obj.V (matrix (.b i) W) -
          rightFactor V.obj.V (matrix (.b i) W) *
              (rMatrixOp D V W * rMatrix D V W) ⊗ₜ[ℂ] 1 *
            (Ring.inverse (rMatrix D V W) ⊗ₜ[ℂ] 1 * leftFactor W.obj.V (matrix (.a i) V) *
              rMatrix D V W ⊗ₜ[ℂ] 1)) =
        leftFactor W.obj.V (matrix (.a i) V) * const g (rMatrix D V W) *
            rightFactor V.obj.V (matrix (.b i) W) -
          const g (rMatrix D V W) * rightFactor V.obj.V (matrix (.b i) W) *
            const g (rMatrixOp D V W) * leftFactor W.obj.V (matrix (.a i) V) *
            const g (rMatrix D V W) := by
      have h1 : (rMatrix D V W ⊗ₜ[ℂ] (1 : TensorAlgebra ℂ (Space G q g))) *
          Ring.inverse (rMatrix D V W) ⊗ₜ[ℂ] 1 = 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul,
          Ring.mul_inverse_cancel _ (ChainFactorization.isUnit_rMatrix D V W), one_mul]; rfl
      rw [show u.1 = rMatrix D V W from rfl,
        show (rMatrixOp D V W * rMatrix D V W) ⊗ₜ[ℂ] (1 : TensorAlgebra ℂ (Space G q g)) =
          (rMatrixOp D V W ⊗ₜ[ℂ] 1) * (rMatrix D V W ⊗ₜ[ℂ] 1) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
      exact handle_eq (R := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ]
        TensorAlgebra ℂ (Space G q g)) (by exact h1)
    change Relator D g ((generatorsAction G q g).act h _)
    rw [← hM, hζ, hM]
    exact .handle i V W ζ'
  | handles l m hl hm hlt V W ξ =>
    have := V.property.1; have := V.property.2; have := W.property.1; have := W.property.2
    have hQ := isInvariantMatrix_inv_leftFactor D V W (isInvariantMatrix_matrix m V)
    have hR := isInvariantMatrix_rightFactor V W (isInvariantMatrix_matrix l W)
    have hi := isInvariantMatrix_sub _ (generatorsAction G q g) (hQ.mul _ _ hR) (hR.mul _ _ hQ)
    have e := hi.act_entriesOf_eq ξ h
    simp only [← mul_assoc] at e
    change Relator D g ((generatorsAction G q g).act h _)
    exact e.symm ▸ Relator.handles l m hl hm hlt V W _

end ShortProofs.CharacterVariety.Model

end
