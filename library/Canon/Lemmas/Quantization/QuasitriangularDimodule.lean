import Canon.Lemmas.Quantization.DrinfeldYetter.Tensor
import Canon.Lemmas.Quantization.QuasitriangularBialgebra

/-!
# Modules of a quasitriangular Lie bialgebra as dimodules

Let the cobracket of a Lie bialgebra be `x ↦ ⁅x, r⁆` for a solution `r = ∑ aᵢ ⊗ bᵢ` of the
classical Yang–Baxter equation with `r + r₂₁` invariant.  Every `g`-module becomes a dimodule with
the coaction `v ↦ ∑ bᵢ ⊗ aᵢ v`; the tensor product of two of these is again of this form, the
morphisms are the morphisms of modules, and the infinitesimal braiding is the action of
`r + r₂₁`.

## Main definitions

* `LieBialgebra.Dimodule.IsCanonical`: the coaction is `v ↦ ∑ bᵢ ⊗ aᵢ v`.
* `LieBialgebra.Dimodule.ofAction`: the dimodule of a module.
* `LieBialgebra.Dimodule.pairAction`: the action of `g ⊗ g` on a tensor product of two modules.

## Main results

* `LieBialgebra.Dimodule.IsCanonical.tensor`, `LieBialgebra.Dimodule.IsCanonical.isHom`,
  `LieBialgebra.Dimodule.IsCanonical.casimir_eq`.
-/

open TensorProduct

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra.Dimodule

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g} {r : g ⊗[k] g}
  {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W] [Module k W]

/-- The coaction is `v ↦ ∑ bᵢ ⊗ aᵢ v` for `r = ∑ aᵢ ⊗ bᵢ`. -/
def IsCanonical (r : g ⊗[k] g) (a : Dimodule L V) : Prop :=
  a.coact = insertAct a.act (TensorProduct.comm k g g r)

/-- The map `(x, y, z) ↦ (v ↦ y ⊗ z ⊗ x v)`. -/
noncomputable def rotateInsert (act : g →ₗ[k] Module.End k V) (v : V) :
    g ⊗[k] (g ⊗[k] g) →ₗ[k] g ⊗[k] (g ⊗[k] V) :=
  ((((LinearMap.applyₗ v).comp act).lTensor g).lTensor g).comp
    (((TensorProduct.comm k g g).toLinearMap.lTensor g).comp
      ((TensorProduct.leftComm k g g g).toLinearMap))

/-- The value of `rotateInsert`. -/
theorem rotateInsert_tmul (act : g →ₗ[k] Module.End k V) (v : V) (x y z : g) :
    rotateInsert act v (x ⊗ₜ (y ⊗ₜ z)) = y ⊗ₜ (z ⊗ₜ act x v) := by
  simp [rotateInsert]

/-- The bracket of an action in the middle of an inserted tensor. -/
theorem insertAct_comm_act (act : g →ₗ[k] Module.End k V)
    (h : ∀ x y, act ⁅x, y⁆ = act x * act y - act y * act x) (s : g ⊗[k] g) (x : g) (v : V) :
    insertAct act s (act x v) =
      ((LieModule.toEnd k g g x).rTensor V + (act x).lTensor g) (insertAct act s v) -
        insertAct act ⁅x, s⁆ v := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply,
      insertAct_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h, LinearMap.sub_apply,
      Module.End.mul_apply, tmul_sub, LieModule.toEnd_apply_apply]
    abel
  | add s t hs ht =>
    simp only [map_add, LinearMap.add_apply, lie_add] at hs ht ⊢
    rw [hs, ht]
    abel

/-- The co-Jacobi law of the coactions of two tensors, in terms of the polarised Yang–Baxter
expression. -/
theorem coassoc_defect (act : g →ₗ[k] Module.End k V)
    (h : ∀ x y, act ⁅x, y⁆ = act x * act y - act y * act x) (r s : g ⊗[k] g) (v : V) :
    (insertAct act (TensorProduct.comm k g g s)).lTensor g
        (insertAct act (TensorProduct.comm k g g r) v) -
      TensorProduct.leftComm k g g V ((insertAct act (TensorProduct.comm k g g r)).lTensor g
        (insertAct act (TensorProduct.comm k g g s) v)) -
      TensorProduct.assoc k g g V ((LieAlgebra.coboundaryCobracket k s).rTensor V
        (insertAct act (TensorProduct.comm k g g r) v)) =
      -rotateInsert act v (LieAlgebra.yangBaxterMap k g (r ⊗ₜ s)) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [TensorProduct.comm_tmul, insertAct_tmul, LinearMap.lTensor_tmul,
        TensorProduct.leftComm_tmul, LinearMap.rTensor_tmul,
        LieAlgebra.coboundaryCobracket_apply, TensorProduct.LieModule.lie_tmul_right, add_tmul,
        map_add, TensorProduct.assoc_tmul, LieAlgebra.yangBaxterMap_tmul, rotateInsert_tmul,
        neg_add]
      rw [h a c]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, tmul_sub]
      abel
    | add s t hs ht =>
      simp only [map_add, LinearMap.add_apply, LinearMap.lTensor_add, tmul_add, neg_add] at hs ht ⊢
      rw [← hs, ← ht]
      have e : LieAlgebra.coboundaryCobracket k (s + t) =
          LieAlgebra.coboundaryCobracket k s + LieAlgebra.coboundaryCobracket k t :=
        LinearMap.ext fun x => by simp [LieAlgebra.coboundaryCobracket_apply]
      simp only [e, LinearMap.rTensor_add, LinearMap.add_apply, map_add]
      abel
  | add r r' hr hr' =>
    simp only [map_add, LinearMap.add_apply, LinearMap.lTensor_add, add_tmul, neg_add] at hr hr' ⊢
    rw [← hr, ← hr']
    abel

/-- The dimodule of a module of a quasitriangular Lie bialgebra. -/
noncomputable def ofAction (hL : ∀ x, L.cobracket x = ⁅x, r⁆)
    (hr : LieAlgebra.IsClassicalYangBaxter k r)
    (hinv : ∀ x : g, ⁅x, r + TensorProduct.comm k g g r⁆ = 0)
    (act : g →ₗ[k] Module.End k V)
    (hact : ∀ x y, act ⁅x, y⁆ = act x * act y - act y * act x) : Dimodule L V where
  act := act
  coact := insertAct act (TensorProduct.comm k g g r)
  act_lie := hact
  coact_act x := LinearMap.ext fun v => by
    have h := hinv x
    rw [lie_add, add_eq_zero_iff_eq_neg] at h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, insertAct_comm_act act hact, hL, h,
      map_neg, LinearMap.neg_apply, sub_eq_add_neg]
  coassoc := LinearMap.ext fun v => by
    have h := coassoc_defect act hact r r v
    have hδ : L.cobracket = LieAlgebra.coboundaryCobracket k r := LinearMap.ext fun x => by
      rw [hL, LieAlgebra.coboundaryCobracket_apply]
    rw [LieAlgebra.yangBaxterMap_self, show LieAlgebra.classicalYangBaxter k r = 0 from hr,
      map_zero, neg_zero, sub_sub, sub_eq_zero] at h
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearEquiv.coe_coe, hδ]
    exact h.trans (add_comm _ _)

/-- `ofAction` is canonical. -/
theorem isCanonical_ofAction (hL : ∀ x, L.cobracket x = ⁅x, r⁆)
    (hr : LieAlgebra.IsClassicalYangBaxter k r)
    (hinv : ∀ x : g, ⁅x, r + TensorProduct.comm k g g r⁆ = 0)
    (act : g →ₗ[k] Module.End k V)
    (hact : ∀ x y, act ⁅x, y⁆ = act x * act y - act y * act x) :
    IsCanonical r (ofAction (L := L) hL hr hinv act hact) :=
  rfl

/-- The zero structure is canonical. -/
theorem isCanonical_trivial : IsCanonical r (trivial L V) := by
  have h : insertAct (0 : g →ₗ[k] Module.End k V) = 0 := by ext; simp
  simp [IsCanonical, h]

/-- The tensor product of two canonical structures is canonical. -/
theorem IsCanonical.tensor {a : Dimodule L V} {b : Dimodule L W} (ha : IsCanonical r a)
    (hb : IsCanonical r b) : IsCanonical r (a.tensor b) := by
  rw [IsCanonical, Dimodule.tensor, add_coact, add_act, insertAct_add, LinearMap.add_apply,
    rTensor_coact, lTensor_coact, show a.coact = _ from ha, show b.coact = _ from hb]
  congr 1
  · induction TensorProduct.comm k g g r using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => exact TensorProduct.ext' fun v w => by simp
    | add s t hs ht => simp only [map_add, LinearMap.rTensor_add, LinearMap.comp_add, hs, ht]
  · induction TensorProduct.comm k g g r using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => exact TensorProduct.ext' fun v w => by simp
    | add s t hs ht => simp only [map_add, LinearMap.lTensor_add, LinearMap.comp_add, hs, ht]

/-- A morphism of modules between canonical structures is a morphism of dimodules. -/
theorem IsCanonical.isHom {a : Dimodule L V} {b : Dimodule L W} (ha : IsCanonical r a)
    (hb : IsCanonical r b) {f : V →ₗ[k] W} (hf : ∀ x v, f (a.act x v) = b.act x (f v)) :
    IsHom LinearMap.id a b f where
  map_act x := LinearMap.ext (hf x)
  map_coact := by
    rw [show a.coact = _ from ha, show b.coact = _ from hb]
    refine LinearMap.ext fun v => ?_
    induction TensorProduct.comm k g g r using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hf]
    | add s t hs ht =>
      simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply] at hs ht ⊢
      rw [hs, ht]

/-- The action of `g ⊗ g` on a tensor product of two modules. -/
noncomputable def pairAction (a : Dimodule L V) (b : Dimodule L W) :
    g ⊗[k] g →ₗ[k] Module.End k (V ⊗[k] W) :=
  TensorProduct.lift (LinearMap.compl₁₂ (TensorProduct.mapBilinear (RingHom.id k) V W V W)
    a.act b.act)

/-- The value of `pairAction`. -/
theorem pairAction_tmul (a : Dimodule L V) (b : Dimodule L W) (x y : g) :
    pairAction a b (x ⊗ₜ y) = TensorProduct.map (a.act x) (b.act y) := by
  simp [pairAction]

/-- The infinitesimal braiding of two canonical structures is the action of `r + r₂₁`. -/
theorem IsCanonical.casimir_eq {a : Dimodule L V} {b : Dimodule L W} (ha : IsCanonical r a)
    (hb : IsCanonical r b) :
    casimir (a.rTensor W) (b.lTensor V) = pairAction a b (r + TensorProduct.comm k g g r) := by
  rw [casimir, contract, contract, rTensor_coact, lTensor_coact, show a.coact = _ from ha,
    show b.coact = _ from hb, map_add, add_comm (pairAction a b r)]
  congr 1
  · clear ha hb
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => exact TensorProduct.ext' fun v w => by simp [pairAction_tmul]
    | add s t hs ht => simp only [map_add, LinearMap.lTensor_add, LinearMap.comp_add, hs, ht]
  · clear ha hb
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => exact TensorProduct.ext' fun v w => by simp [pairAction_tmul]
    | add s t hs ht => simp only [map_add, LinearMap.rTensor_add, LinearMap.comp_add, hs, ht]

end LieBialgebra.Dimodule
