/-
A ribbon Hopf algebra with charges in a finite commutative ring.
-/
import Canon.Bridge.Proofs.Hopf.UniversalInvariant
import Mathlib.Algebra.Group.AddChar

/-!
# A ribbon Hopf algebra with charges

Let `H` be a ribbon Hopf algebra over a commutative ring `k` and `Γ` a finite commutative ring. The
functions from `Γ` to `H` form a Hopf algebra whose coproduct is dual to the addition of `Γ`: the
value of `Δ f` at `(a, b)` is `Δ (f (a + b))`. An additive character `ψ` of `Γ` makes it a ribbon
Hopf algebra with the R-matrix `(a, b) ↦ ψ (a b) R` and the ribbon element `a ↦ ψ (-a²) v`.

## Main definitions

* `QuantumInvariant.ChargedAlgebra Γ H`: this Hopf algebra.
* `QuantumInvariant.ChargedAlgebra.ev k a`: the value at the charge `a`, an algebra map to `H`.
* `QuantumInvariant.ChargedAlgebra.rMatrix`, `QuantumInvariant.ChargedAlgebra.ribbon`.

## Main results

* `QuantumInvariant.ChargedAlgebra.isRibbonElement_ribbon`
* `QuantumInvariant.ChargedAlgebra.ev_balancedElement`: the balanced element is constant.
-/

open scoped TensorProduct
open Coalgebra HopfAlgebra

noncomputable section

namespace QuantumInvariant

section Partition

variable {k : Type*} [CommRing k]

/-- Two partitions of the identity give one on the tensor product. -/
theorem sum_map_comp_map {ι κ M N M' N' : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    [Module k M] [AddCommMonoid N] [Module k N] [AddCommMonoid M'] [Module k M'] [AddCommMonoid N']
    [Module k N'] {s : ι → M' →ₗ[k] M} {f : ι → M →ₗ[k] M'} (hs : ∑ i, s i ∘ₗ f i = LinearMap.id)
    {t : κ → N' →ₗ[k] N} {g : κ → N →ₗ[k] N'} (ht : ∑ j, t j ∘ₗ g j = LinearMap.id) :
    ∑ p : ι × κ, TensorProduct.map (s p.1) (t p.2) ∘ₗ TensorProduct.map (f p.1) (g p.2) =
      LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  have ha := LinearMap.congr_fun hs a
  have hb := LinearMap.congr_fun ht b
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] at ha hb
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.map_tmul]
  rw [Fintype.sum_prod_type]
  simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, ha, hb]

/-- A partition of the identity separates the elements. -/
theorem eq_of_sum_comp_eq_id {ι M M' : Type*} [Fintype ι] [AddCommMonoid M] [Module k M]
    [AddCommMonoid M'] [Module k M'] {s : ι → M' →ₗ[k] M} {f : ι → M →ₗ[k] M'}
    (hs : ∑ i, s i ∘ₗ f i = LinearMap.id) {x y : M} (h : ∀ i, f i x = f i y) : x = y := by
  rw [← LinearMap.id_apply (R := k) x, ← LinearMap.id_apply (R := k) y, ← hs]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, h]

end Partition

/-- The functions from `Γ` to `H`. -/
def ChargedAlgebra (Γ H : Type*) : Type _ := Γ → H

namespace ChargedAlgebra

variable {k Γ H : Type*}

instance [Ring H] : Ring (ChargedAlgebra Γ H) := inferInstanceAs (Ring (Γ → H))

variable [CommRing k] [Ring H]

instance [Algebra k H] : Algebra k (ChargedAlgebra Γ H) := inferInstanceAs (Algebra k (Γ → H))

section Evaluation

variable (k) [Algebra k H]

/-- The value at a charge. -/
def ev (a : Γ) : ChargedAlgebra Γ H →ₐ[k] H := Pi.evalAlgHom k (fun _ : Γ => H) a

/-- The function with one value. -/
def put [DecidableEq Γ] (a : Γ) : H →ₗ[k] ChargedAlgebra Γ H :=
  LinearMap.single k (fun _ : Γ => H) a

/-- The values at two charges. -/
def evPair (a b : Γ) : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H →ₐ[k] H ⊗[k] H :=
  Algebra.TensorProduct.map (ev k a) (ev k b)

/-- The values at three charges. -/
def evTriple (a b c : Γ) :
    ChargedAlgebra Γ H ⊗[k] (ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) →ₐ[k]
      H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (ev k a) (evPair k b c)

theorem ext_ev {x y : ChargedAlgebra Γ H} (h : ∀ a, ev k a x = ev k a y) : x = y := funext h

variable {k}

theorem ev_put [DecidableEq Γ] (a b : Γ) (x : H) : ev k b (put k a x) = if b = a then x else 0 := by
  change Pi.single (M := fun _ => H) a x b = _
  exact Pi.single_apply ..

theorem evPair_map_put [DecidableEq Γ] (a b c d : Γ) (z : H ⊗[k] H) :
    evPair k a b (TensorProduct.map (put k c) (put k d) z) = if a = c ∧ b = d then z else 0 := by
  induction z with
  | zero => simp
  | tmul x y =>
    change ev k a (put k c x) ⊗ₜ[k] ev k b (put k d y) = _
    by_cases h : a = c <;> by_cases h' : b = d <;> simp [ev_put, h, h']
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    split <;> simp

theorem evTriple_assoc (a b c : Γ) (w : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H)
    (y : ChargedAlgebra Γ H) :
    evTriple k a b c (TensorProduct.assoc k _ _ _ (w ⊗ₜ y)) =
      TensorProduct.assoc k _ _ _ (evPair k a b w ⊗ₜ ev k c y) := by
  induction w with
  | zero => simp
  | tmul x z => rfl
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz]

variable [Fintype Γ] [DecidableEq Γ]

theorem sum_put_comp_ev :
    ∑ a : Γ, put k a ∘ₗ (ev k a).toLinearMap = (LinearMap.id : ChargedAlgebra Γ H →ₗ[k] _) :=
  LinearMap.ext fun x => ext_ev k fun b => by simp [ev_put]

theorem pair_ext {x y : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H}
    (h : ∀ a b, evPair k a b x = evPair k a b y) : x = y :=
  eq_of_sum_comp_eq_id (sum_map_comp_map sum_put_comp_ev sum_put_comp_ev) fun p => h p.1 p.2

theorem triple_ext {x y : ChargedAlgebra Γ H ⊗[k] (ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H)}
    (h : ∀ a b c, evTriple k a b c x = evTriple k a b c y) : x = y :=
  eq_of_sum_comp_eq_id (sum_map_comp_map sum_put_comp_ev
    (sum_map_comp_map sum_put_comp_ev sum_put_comp_ev)) fun p => h p.1 p.2.1 p.2.2

/-- The tensor with given values. -/
def ofPair (z : Γ → Γ → H ⊗[k] H) : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H :=
  ∑ a, ∑ b, TensorProduct.map (put k a) (put k b) (z a b)

theorem evPair_ofPair (z : Γ → Γ → H ⊗[k] H) (a b : Γ) : evPair k a b (ofPair z) = z a b := by
  simp only [ofPair, map_sum, evPair_map_put]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  all_goals simp +contextual [eq_comm]

end Evaluation

section Hopf

variable [HopfAlgebra k H] [CommRing Γ]

variable (k Γ H) in
/-- The counit. -/
def counitHom : ChargedAlgebra Γ H →ₐ[k] k := (Bialgebra.counitAlgHom k H).comp (ev k 0)

variable (k Γ H) in
/-- The antipode. -/
def antipodeMap : ChargedAlgebra Γ H →ₗ[k] ChargedAlgebra Γ H :=
  LinearMap.pi (φ := fun _ : Γ => H) fun a => antipode k ∘ₗ (ev k (-a)).toLinearMap

theorem ev_lid_counitHom (b : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    ev k b (TensorProduct.lid k _
      (TensorProduct.map (counitHom k Γ H).toLinearMap LinearMap.id z)) =
      TensorProduct.lid k H (counit.rTensor H (evPair k 0 b z)) := by
  induction z with
  | zero => simp
  | tmul x y => exact map_smul (ev k b : ChargedAlgebra Γ H →ₐ[k] H) _ _
  | add x y hx hy => simp only [map_add, hx, hy]

theorem ev_rid_counitHom (a : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    ev k a (TensorProduct.rid k _
      (TensorProduct.map LinearMap.id (counitHom k Γ H).toLinearMap z)) =
      TensorProduct.rid k H (counit.lTensor H (evPair k a 0 z)) := by
  induction z with
  | zero => simp
  | tmul x y => exact map_smul (ev k a : ChargedAlgebra Γ H →ₐ[k] H) _ _
  | add x y hx hy => simp only [map_add, hx, hy]

theorem ev_mul_antipodeMap_left (a : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    ev k a (LinearMap.mul' k _ ((antipodeMap k Γ H).rTensor _ z)) =
      LinearMap.mul' k H ((antipode k).rTensor H (evPair k (-a) a z)) := by
  induction z with
  | zero => simp
  | tmul x y => exact map_mul (ev k a : ChargedAlgebra Γ H →ₐ[k] H) _ _
  | add x y hx hy => simp only [map_add, hx, hy]

theorem ev_mul_antipodeMap_right (a : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    ev k a (LinearMap.mul' k _ ((antipodeMap k Γ H).lTensor _ z)) =
      LinearMap.mul' k H ((antipode k).lTensor H (evPair k a (-a) z)) := by
  induction z with
  | zero => simp
  | tmul x y => exact map_mul (ev k a : ChargedAlgebra Γ H →ₐ[k] H) _ _
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Fintype Γ] [DecidableEq Γ]

variable (k Γ H) in
/-- The coproduct. -/
def comulHom : ChargedAlgebra Γ H →ₐ[k] ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H :=
  AlgHom.ofLinearMap
    { toFun x := ofPair fun a b => comul (ev k (a + b) x)
      map_add' x y := pair_ext fun a b => by simp only [map_add, evPair_ofPair]
      map_smul' c x := pair_ext fun a b => by
        simp only [map_smul, evPair_ofPair, RingHom.id_apply] }
    (pair_ext fun a b => (evPair_ofPair ..).trans (by simp only [map_one, Bialgebra.comul_one]))
    fun x y => pair_ext fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, evPair_ofPair, Bialgebra.comul_mul]

theorem evPair_comulHom (a b : Γ) (x : ChargedAlgebra Γ H) :
    evPair k a b (comulHom k Γ H x) = comul (ev k (a + b) x) :=
  evPair_ofPair ..

theorem evTriple_comulHom_left (a b c : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    evTriple k a b c (TensorProduct.assoc k _ _ _
      (TensorProduct.map (comulHom k Γ H).toLinearMap LinearMap.id z)) =
      TensorProduct.assoc k _ _ _ (comul.rTensor H (evPair k (a + b) c z)) := by
  induction z with
  | zero => simp
  | tmul x y =>
    refine (evTriple_assoc ..).trans ?_
    exact congrArg (fun w => TensorProduct.assoc k H H H (w ⊗ₜ ev k c y)) (evPair_comulHom ..)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem evTriple_comulHom_right (a b c : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    evTriple k a b c (TensorProduct.map LinearMap.id (comulHom k Γ H).toLinearMap z) =
      comul.lTensor H (evPair k a (b + c) z) := by
  induction z with
  | zero => simp
  | tmul x y => exact congrArg (ev k a x ⊗ₜ ·) (evPair_comulHom ..)
  | add x y hx hy => simp only [map_add, hx, hy]

instance : Bialgebra k (ChargedAlgebra Γ H) :=
  Bialgebra.ofAlgHom (comulHom k Γ H) (counitHom k Γ H)
    (AlgHom.ext fun x => triple_ext fun a b c => by
      refine (evTriple_comulHom_left ..).trans (.trans ?_ (evTriple_comulHom_right ..).symm)
      refine (congrArg (fun w => TensorProduct.assoc k H H H (comul.rTensor H w))
        (evPair_comulHom ..)).trans (.trans ?_ (congrArg (comul.lTensor H)
        (evPair_comulHom ..)).symm)
      rw [add_assoc]
      exact coassoc_apply _)
    (AlgHom.ext fun x => (TensorProduct.lid k (ChargedAlgebra Γ H)).injective <|
        ext_ev k fun b => by
      refine (ev_lid_counitHom ..).trans ((congrArg (fun w => TensorProduct.lid k H
        (counit.rTensor H w)) (evPair_comulHom ..)).trans ?_)
      rw [rTensor_counit_comul, zero_add]
      simp)
    (AlgHom.ext fun x => (TensorProduct.rid k (ChargedAlgebra Γ H)).injective <|
        ext_ev k fun a => by
      refine (ev_rid_counitHom ..).trans ((congrArg (fun w => TensorProduct.rid k H
        (counit.lTensor H w)) (evPair_comulHom ..)).trans ?_)
      rw [lTensor_counit_comul, add_zero]
      simp)

theorem evPair_comul (a b : Γ) (x : ChargedAlgebra Γ H) :
    evPair k a b (comul x) = comul (ev k (a + b) x) :=
  evPair_comulHom ..

theorem counit_eq (x : ChargedAlgebra Γ H) : counit (R := k) x = counit (R := k) (ev k 0 x) := rfl

instance : HopfAlgebra k (ChargedAlgebra Γ H) where
  antipode := antipodeMap k Γ H
  mul_antipode_rTensor_comul := LinearMap.ext fun x => ext_ev k fun a => by
    refine (ev_mul_antipodeMap_left ..).trans ?_
    rw [evPair_comul, neg_add_cancel]
    exact mul_antipode_rTensor_comul_apply _
  mul_antipode_lTensor_comul := LinearMap.ext fun x => ext_ev k fun a => by
    refine (ev_mul_antipodeMap_right ..).trans ?_
    rw [evPair_comul, add_neg_cancel]
    exact mul_antipode_lTensor_comul_apply _

theorem ev_antipode (a : Γ) (x : ChargedAlgebra Γ H) :
    ev k a (antipode k x) = antipode k (ev k (-a) x) :=
  rfl

end Hopf

section Ribbon

open Canon

variable [HopfAlgebra k H] [CommRing Γ] (ψ : AddChar Γ k)

/-- The ribbon element `a ↦ ψ (-a²) v`. -/
def ribbon (v : H) : ChargedAlgebra Γ H := fun a => ψ (-(a * a)) • v

theorem ev_ribbon (v : H) (a : Γ) : ev k a (ribbon ψ v) = ψ (-(a * a)) • v := rfl

variable [Fintype Γ] [DecidableEq Γ]

/-- The R-matrix `(a, b) ↦ ψ (a b) R`. -/
def rMatrix (R : H ⊗[k] H) : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H :=
  ofPair fun a b => ψ (a * b) • R

theorem evPair_rMatrix (R : H ⊗[k] H) (a b : Γ) :
    evPair k a b (rMatrix ψ R) = ψ (a * b) • R :=
  evPair_ofPair ..

theorem evPair_tensorFlip (a b : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    evPair k a b (tensorFlip k z) = tensorFlip k (evPair k b a z) := by
  induction z with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem evTriple_tensorLeg12 (a b c : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    evTriple k a b c (tensorLeg12 k z) = tensorLeg12 k (evPair k a b z) := by
  induction z with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem evTriple_tensorLeg13 (a b c : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    evTriple k a b c (tensorLeg13 k z) = tensorLeg13 k (evPair k a c z) := by
  induction z with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem evTriple_tensorLeg23 (a b c : Γ) (z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H) :
    evTriple k a b c (tensorLeg23 k z) = tensorLeg23 k (evPair k b c z) := by
  induction z with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable {R : H ⊗[k] H} {v : H}

theorem rMatrix_mul_rMatrix_inv {R' : H ⊗[k] H} (h : R * R' = 1) :
    rMatrix ψ R * rMatrix ψ⁻¹ R' = 1 := pair_ext fun a b => by
  rw [map_mul, evPair_rMatrix, evPair_rMatrix, smul_mul_smul_comm, h, AddChar.inv_apply,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_smul, map_one]

theorem isUniversalRMatrix_rMatrix (hR : IsUniversalRMatrix R) :
    IsUniversalRMatrix (rMatrix ψ R) where
  isUnit := by
    obtain ⟨u, hu⟩ := hR.isUnit
    refine ⟨⟨rMatrix ψ R, rMatrix ψ⁻¹ (u⁻¹ : (H ⊗[k] H)ˣ), ?_, ?_⟩, rfl⟩
    · exact rMatrix_mul_rMatrix_inv ψ (by rw [← hu, Units.mul_inv])
    · have := rMatrix_mul_rMatrix_inv ψ⁻¹ (R := (u⁻¹ : (H ⊗[k] H)ˣ)) (R' := R)
        (by rw [← hu, Units.inv_mul])
      rwa [inv_inv] at this
  flip_comul_mul x := pair_ext fun a b => by
    rw [map_mul, map_mul, evPair_tensorFlip, evPair_comul, evPair_comul, evPair_rMatrix,
      mul_smul_comm, smul_mul_assoc, add_comm b a, hR.flip_comul_mul]
  comul_rTensor := triple_ext fun a b c => by
    refine (evTriple_comulHom_left ..).trans ?_
    rw [map_mul, evTriple_tensorLeg13, evTriple_tensorLeg23, evPair_rMatrix, evPair_rMatrix,
      evPair_rMatrix, map_smul, map_smul, map_smul, map_smul, hR.comul_rTensor, smul_mul_smul_comm,
      add_mul, AddChar.map_add_eq_mul]
  comul_lTensor := triple_ext fun a b c => by
    refine (evTriple_comulHom_right ..).trans ?_
    rw [map_mul, evTriple_tensorLeg13, evTriple_tensorLeg12, evPair_rMatrix, evPair_rMatrix,
      evPair_rMatrix, map_smul, map_smul, map_smul, hR.comul_lTensor, smul_mul_smul_comm,
      mul_add, AddChar.map_add_eq_mul, mul_comm (ψ _)]

theorem ev_drinfeldElement (a : Γ) (R : H ⊗[k] H) :
    ev k a (drinfeldElement (rMatrix ψ R)) = ψ (-(a * a)) • drinfeldElement R := by
  refine (ev_mul_antipodeMap_left ..).trans ?_
  refine (congrArg (fun w => LinearMap.mul' k H ((antipode k).rTensor H w))
    (evPair_tensorFlip (-a) a _)).trans ?_
  rw [evPair_rMatrix, map_smul, map_smul, map_smul, mul_neg]
  rfl

/-- The functions with values in a ribbon Hopf algebra form a ribbon Hopf algebra. -/
theorem isRibbonElement_ribbon (hv : IsRibbonElement R v) :
    IsRibbonElement (rMatrix ψ R) (ribbon ψ v) where
  isUniversalRMatrix := isUniversalRMatrix_rMatrix ψ hv.isUniversalRMatrix
  mem_center x := ext_ev k fun a => by
    rw [map_mul, map_mul, ev_ribbon, smul_mul_assoc, hv.mem_center, mul_smul_comm]
  mul_self := ext_ev k fun a => by
    rw [map_mul, map_mul, ev_antipode, ev_drinfeldElement, ev_drinfeldElement, ev_ribbon,
      neg_mul_neg, map_smul, smul_mul_smul_comm, smul_mul_smul_comm, hv.mul_self]
  antipode_eq := ext_ev k fun a => by
    rw [ev_antipode, ev_ribbon, ev_ribbon, map_smul, neg_mul_neg, hv.antipode_eq]
  counit_eq := by
    rw [counit_eq, ev_ribbon, map_smul, hv.counit_eq, mul_zero, neg_zero, AddChar.map_zero_eq_one,
      one_smul]
  monodromy_mul_comul := pair_ext fun a b => by
    have h := hv.monodromy_mul_comul
    rw [monodromy] at h ⊢
    refine .trans ?_ (TensorProduct.smul_tmul_smul (ψ (-(a * a))) (ψ (-(b * b))) v v).symm
    rw [map_mul, map_mul, evPair_tensorFlip, evPair_rMatrix, evPair_rMatrix, evPair_comul,
      ev_ribbon, map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm, h,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring

/-- The balanced element is constant. -/
theorem ev_balancedElement (hv : IsRibbonElement R v) (a : Γ) :
    ev k a (balancedElement (isRibbonElement_ribbon ψ hv)) = balancedElement hv := by
  have h := congrArg (ev k a) (balancedElement_mul_ribbon (isRibbonElement_ribbon ψ hv))
  rw [map_mul, ev_drinfeldElement, ev_ribbon, mul_smul_comm, ← balancedElement_mul_ribbon hv] at h
  exact hv.isUnit.mul_right_cancel ((ψ.val_isUnit _).smul_left_cancel.1 h)

/-- An invariant functional of the value at a charge is invariant. -/
theorem isAdInvariant_comp_ev {χ : H →ₗ[k] k} (hχ : IsAdInvariant χ) (a : Γ) :
    IsAdInvariant (χ ∘ₗ (ev k a).toLinearMap) := fun h x => by
  have key : ∀ z : ChargedAlgebra Γ H ⊗[k] ChargedAlgebra Γ H,
      ev k a (LinearMap.mul' k _ (TensorProduct.map (LinearMap.mulRight k x) (antipode k) z)) =
        LinearMap.mul' k H (TensorProduct.map (LinearMap.mulRight k (ev k a x)) (antipode k)
          (evPair k a (-a) z)) := fun z => by
    induction z with
    | zero => simp
    | tmul y z =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, map_mul, LinearMap.mulRight_apply]
      rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  refine (congrArg χ ((key _).trans ?_)).trans (hχ (ev k 0 h) (ev k a x))
  rw [evPair_comul, add_neg_cancel]
  rfl

end Ribbon

end ChargedAlgebra

end QuantumInvariant
