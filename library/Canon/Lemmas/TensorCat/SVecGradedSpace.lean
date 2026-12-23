/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.VecG.GradedBraiding
import Canon.Lemmas.TensorCat.VecG.SVecBridge

/-!
# Super vector spaces as graded vector spaces

The category `TensorCat.SVec` of representations of `ℤ/2` is equivalent, as a braided category, to
the category of finite-dimensional vector spaces graded by `ℤ/2`, whose braiding takes `v ⊗ w` to
`(-1)^(a b) w ⊗ v` for elements `v`, `w` of degrees `a`, `b`.  The equivalence keeps the vector
space, and the generator of `ℤ/2` acts by `(-1)^a` on the elements of degree `a`.

## Main results

* `TensorCat.SVec.ofGraded`: the functor from graded vector spaces to super vector spaces.
* `TensorCat.SVec.exists_isEquivalence_ofGraded`: it is a braided linear equivalence.
-/

open CategoryTheory MonoidalCategory TensorProduct groupCohomology

noncomputable section

namespace TensorCat.SVec

/-- The finite-dimensional complex vector spaces graded by `ℤ/2`, with the braiding that takes
`v ⊗ w` to `(-1)^(a b) w ⊗ v` for elements `v`, `w` of degrees `a`, `b`. -/
abbrev KoszulSpace : Type 1 :=
  GradedSpace ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))

namespace KoszulSpace

variable {V W : KoszulSpace} {a b : Multiplicative (ZMod 2)}

/-- The action of an element `a` of `ℤ/2` on a graded vector space: it multiplies the elements of
degree `b` by `(-1)^(a b)`. -/
def act (V : KoszulSpace) (a : Multiplicative (ZMod 2)) : V.carrier →ₗ[ℂ] V.carrier :=
  (GradedSpace.scaleEquiv (fun b => VecG.zsign ℂ (a.toAdd * b.toAdd)) V).toLinearMap

theorem act_of_mem (a : Multiplicative (ZMod 2)) {v : V.carrier} (hv : v ∈ V.piece b) :
    V.act a v = (VecG.zsign ℂ (a.toAdd * b.toAdd) : ℂ) • v :=
  GradedSpace.scaleEquiv_of_mem _ hv

theorem act_one (V : KoszulSpace) : V.act 1 = LinearMap.id :=
  GradedSpace.linearMap_ext fun b v hv => by
    rw [act_of_mem 1 hv, toAdd_one, zero_mul, VecG.zsign_zero, Units.val_one, one_smul,
      LinearMap.id_apply]

theorem act_mul (V : KoszulSpace) (a b : Multiplicative (ZMod 2)) :
    V.act (a * b) = V.act a ∘ₗ V.act b :=
  GradedSpace.linearMap_ext fun c v hv => by
    rw [act_of_mem _ hv, LinearMap.comp_apply, act_of_mem b hv, map_smul, act_of_mem a hv,
      smul_smul, toAdd_mul, add_mul, VecG.zsign_add, Units.val_mul, mul_comm]

theorem comp_act (f : V ⟶ W) (a : Multiplicative (ZMod 2)) :
    f.toLinearMap ∘ₗ V.act a = W.act a ∘ₗ f.toLinearMap :=
  GradedSpace.linearMap_ext fun b v hv => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, act_of_mem a hv, map_smul,
      act_of_mem a (f.mem b v hv)]

theorem act_tensor (V W : KoszulSpace) (a : Multiplicative (ZMod 2)) :
    act (V ⊗ W) a = TensorProduct.map (V.act a) (W.act a) :=
  GradedSpace.tensor_ext fun b c v hv w hw => by
    refine (act_of_mem (V := V ⊗ W) a (GradedSpace.tmul_mem rfl hv hw)).trans ?_
    rw [TensorProduct.map_tmul, act_of_mem a hv, act_of_mem a hw, smul_tmul_smul, toAdd_mul,
      mul_add, VecG.zsign_add, Units.val_mul]

theorem one_mem : (1 : ℂ) ∈ (𝟙_ KoszulSpace).piece 1 :=
  have h : (𝟙_ KoszulSpace).piece 1 = ⊤ := if_pos rfl
  h ▸ Submodule.mem_top

end KoszulSpace

/-- The super vector space of a graded vector space: the same vector space, on which the generator
of `ℤ/2` acts by `(-1)^a` on the elements of degree `a`. -/
def ofGraded : KoszulSpace ⥤ SVec.1 where
  obj V :=
    { V := FGModuleCat.of ℂ V.carrier
      ρ :=
        { toFun a := FGModuleCat.ofHom (V.act a)
          map_one' := FGModuleCat.hom_ext V.act_one
          map_mul' a b := FGModuleCat.hom_ext (V.act_mul a b) } }
  map f :=
    { hom := FGModuleCat.ofHom f.toLinearMap
      comm a := FGModuleCat.hom_ext (KoszulSpace.comp_act f a) }

namespace ofGraded

theorem parity_apply {V : KoszulSpace} {a : Multiplicative (ZMod 2)} {v : V.carrier}
    (hv : v ∈ V.piece a) :
    (parity (ofGraded.obj V)).hom.hom.hom v = (VecG.zsign ℂ a.toAdd : ℂ) • v :=
  (KoszulSpace.act_of_mem (.ofAdd 1) hv).trans (by rw [toAdd_ofAdd, one_mul])

instance : ofGraded.Additive where
  map_add := rfl

/-- The unit object is the complex line in degree zero. -/
def unitIso : 𝟙_ SVec.1 ≅ ofGraded.obj (𝟙_ KoszulSpace) :=
  Action.mkIso (M := 𝟙_ SVec.1) (N := ofGraded.obj (𝟙_ KoszulSpace))
    (Iso.refl (𝟙_ (FGModuleCat.{0} ℂ))) fun a => FGModuleCat.hom_ext <| LinearMap.ext_ring <| by
      refine Eq.symm ((KoszulSpace.act_of_mem a KoszulSpace.one_mem).trans ?_)
      rw [toAdd_one, mul_zero, VecG.zsign_zero, Units.val_one, one_smul]
      rfl

/-- The tensor product of two graded vector spaces is that of their super vector spaces. -/
def tensorIso (V W : KoszulSpace) : ofGraded.obj V ⊗ ofGraded.obj W ≅ ofGraded.obj (V ⊗ W) :=
  Action.mkIso (M := ofGraded.obj V ⊗ ofGraded.obj W) (N := ofGraded.obj (V ⊗ W))
    (Iso.refl (FGModuleCat.of ℂ V.carrier ⊗ FGModuleCat.of ℂ W.carrier)) fun a =>
      FGModuleCat.hom_ext (KoszulSpace.act_tensor V W a).symm

instance : ofGraded.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso
      μIso := tensorIso
      μIso_hom_natural_left _ _ := rfl
      μIso_hom_natural_right _ _ := rfl
      associativity _ _ _ := Action.Hom.ext <| FGModuleCat.hom_ext <|
        GradedSpace.tensor_ext₃ fun _ _ _ _ hv _ hw _ hu =>
          (GradedSpace.assocEquiv_tmul hv hw hu).trans (one_smul ℂ _)
      left_unitality _ := Action.Hom.ext <| FGModuleCat.hom_ext <| TensorProduct.ext <|
        LinearMap.ext_ring <| GradedSpace.linearMap_ext fun _ v hv =>
          (one_smul ℂ v).trans (((GradedSpace.leftUnitor_tmul 1 hv).trans
            (one_smul ℂ _)).trans (one_smul ℂ v)).symm
      right_unitality _ := Action.Hom.ext <| FGModuleCat.hom_ext <| TensorProduct.ext <|
        GradedSpace.linearMap_ext fun _ v hv => LinearMap.ext_ring <|
          (one_smul ℂ v).trans (((GradedSpace.rightUnitor_tmul 1 hv).trans
            (one_smul ℂ _)).trans (one_smul ℂ v)).symm }

theorem koszul_smul_tmul {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (v : V) (w : W) (a b : Multiplicative (ZMod 2)) :
    (VecG.zsign ℂ (a.toAdd * b.toAdd) : ℂ) • w ⊗ₜ[ℂ] v = (2⁻¹ : ℂ) • (w ⊗ₜ[ℂ] v +
      w ⊗ₜ[ℂ] ((VecG.zsign ℂ a.toAdd : ℂ) • v) + ((VecG.zsign ℂ b.toAdd : ℂ) • w) ⊗ₜ[ℂ] v -
        ((VecG.zsign ℂ b.toAdd : ℂ) • w) ⊗ₜ[ℂ] ((VecG.zsign ℂ a.toAdd : ℂ) • v)) := by
  simp only [tmul_smul, ← smul_tmul']
  obtain rfl | rfl := SVec.eq_one_or_eq_ofAdd_one a <;>
  obtain rfl | rfl := SVec.eq_one_or_eq_ofAdd_one b <;>
  simp only [toAdd_one, toAdd_ofAdd, mul_zero, mul_one, VecG.zsign_zero, VecG.zsign_one,
    Units.val_one, Units.val_neg] <;>
  module

instance : ofGraded.Braided where
  braided X Y := Action.Hom.ext <| FGModuleCat.hom_ext <|
    GradedSpace.tensor_ext fun a b v hv w hw => by
      refine (GradedSpace.braidingIso_tmul _ hv hw).trans ?_
      refine Eq.trans ?_ (SVec.braiding_hom_tmul (ofGraded.obj X) (ofGraded.obj Y) v w).symm
      rw [parity_apply hv, parity_apply hw]
      exact koszul_smul_tmul v w a b

/-- On the matrix model of graded vector spaces the functor is `TensorCat.VecG.toSVec`. -/
def compIso : VecG.toGradedSpace ⋙ ofGraded ≅ VecG.toSVec _ :=
  NatIso.ofComponents (fun X => Action.mkIso (M := ofGraded.obj (VecG.toGradedSpace.obj X))
    (N := (VecG.toSVec _).obj X) (Iso.refl ((VecG.toFGModuleCat _).obj X)) fun a =>
      FGModuleCat.hom_ext <| LinearMap.pi_ext' fun i => LinearMap.ext_ring <| by
        refine (KoszulSpace.act_of_mem a (VecG.single_mem X i 1)).trans (Eq.symm ?_)
        refine funext fun j => (VecG.toLinearMapRight'_parityHom_apply a X _ j).trans ?_
        rw [← VecG.sVecCocycle_braid_eq_koszulSign, mul_comm]
        obtain rfl | h := eq_or_ne j i
        · rfl
        · have h0 : (Pi.single i 1 : X.ι → ℂ) j = 0 := Pi.single_eq_of_ne h 1
          exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm) fun _ => rfl

instance : ofGraded.IsEquivalence :=
  have := Functor.isEquivalence_of_iso compIso.symm
  have := VecG.toGradedSpace_isEquivalence
    (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
  Functor.isEquivalence_of_comp_left VecG.toGradedSpace ofGraded

end ofGraded

/-- **Super vector spaces are graded vector spaces.**  The category `TensorCat.SVec` is equivalent
to the category of finite-dimensional complex vector spaces graded by `ℤ/2`, whose braiding takes
`v ⊗ w` to `(-1)^(a b) w ⊗ v` for elements `v`, `w` of degrees `a`, `b`.  The equivalence is linear
and braided, it keeps the vector space, and the parity involution is `(-1)^a` on the elements of
degree `a`. -/
theorem exists_isEquivalence_ofGraded :
    ∃ (F : KoszulSpace ⥤ SVec.1) (_ : F.Braided) (_ : F.Additive)
      (e : ∀ V : KoszulSpace, V.carrier ≃ₗ[ℂ] (F.obj V).V),
      F.IsEquivalence ∧ F.Linear ℂ ∧ ∀ V a, ∀ v ∈ V.piece a,
        (parity (F.obj V)).hom.hom.hom (e V v) = (VecG.zsign ℂ a.toAdd : ℂ) • e V v :=
  ⟨ofGraded, inferInstance, inferInstance, fun V => .refl ℂ V.carrier, inferInstance,
    { map_smul _ _ := rfl }, fun _ _ _ => ofGraded.parity_apply⟩

end TensorCat.SVec
