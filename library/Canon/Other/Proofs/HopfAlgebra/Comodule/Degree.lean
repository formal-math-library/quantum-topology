import Canon.Other.Proofs.Category.Fusion.CocycleTwist
import Canon.Other.Proofs.HopfAlgebra.Comodule.CentralHom
import Canon.Other.Proofs.HopfAlgebra.Comodule.Monoidal

/-!
# Degrees of comodules from a central character

A central bialgebra map `π` from `H` to the algebra of a finite group `G` (see
`Canon.HopfAlgebra.Comodule.CentralHom`) splits every right `H`-comodule naturally by
degrees in `G`: the part of degree `g` is where the coaction followed by `π` is `v ↦ v ⊗ g`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Finset

namespace Canon.FDComodule

universe v u

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- The action of a linear functional on a comodule: `v ↦ ∑ f (v₁) v₀`. -/
def act (f : H →ₗ[k] k) (V : FDComodule k H) : V →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ f.lTensor V ∘ₗ V.coact

theorem act_natural (f : H →ₗ[k] k) {V W : FDComodule k H} (φ : V ⟶ W) :
    φ.hom ∘ₗ act f V = act f W ∘ₗ φ.hom := by
  refine LinearMap.ext fun x => ?_
  simp only [act, LinearMap.comp_apply, comm_apply, LinearEquiv.coe_coe]
  induction V.coact x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a h => simp

theorem act_add (f f' : H →ₗ[k] k) (V : FDComodule k H) : act (f + f') V = act f V + act f' V := by
  simp [act, LinearMap.lTensor_add, LinearMap.comp_add, LinearMap.add_comp]

theorem act_zero (V : FDComodule k H) : act (0 : H →ₗ[k] k) V = 0 := by
  simp [act]

theorem act_sum {ι : Type*} (s : Finset ι) (f : ι → H →ₗ[k] k) (V : FDComodule k H) :
    act (∑ i ∈ s, f i) V = ∑ i ∈ s, act (f i) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, act_add, ih]

theorem act_counit (V : FDComodule k H) : act (Coalgebra.counit (R := k)) V = LinearMap.id :=
  V.counit

theorem act_comp (f f' : H →ₗ[k] k) (V : FDComodule k H) :
    act f V ∘ₗ act f' V =
      act (LinearMap.mul' k k ∘ₗ TensorProduct.map f f' ∘ₗ Coalgebra.comul) V := by
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun V.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
  let e : V ⊗[k] (H ⊗[k] H) →ₗ[k] V :=
    (TensorProduct.rid k V).toLinearMap ∘ₗ (LinearMap.mul' k k ∘ₗ TensorProduct.map f f').lTensor V
  have h₂ : act (LinearMap.mul' k k ∘ₗ TensorProduct.map f f' ∘ₗ Coalgebra.comul) V x =
      e ((Coalgebra.comul (R := k) (A := H)).lTensor V (V.coact x)) := by
    simp only [act, e, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply,
      LinearMap.comp_assoc]
  rw [h₂, ← hx]
  simp only [act, LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction V.coact x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a h =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
    induction V.coact a using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc =>
      simp only [map_add, smul_add, TensorProduct.add_tmul, hb, hc]
    | tmul b l => simp [e, smul_smul, mul_comm]

theorem coact_act (f : H →ₗ[k] k)
    (hf : (TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H ∘ₗ Coalgebra.comul =
      (TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H ∘ₗ Coalgebra.comul)
    (V : FDComodule k H) : V.coact ∘ₗ act f V = (act f V).rTensor H ∘ₗ V.coact := by
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun V.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
  let l : V ⊗[k] (H ⊗[k] H) →ₗ[k] V ⊗[k] H :=
    ((TensorProduct.lid k H).toLinearMap ∘ₗ f.rTensor H).lTensor V
  let r : V ⊗[k] (H ⊗[k] H) →ₗ[k] V ⊗[k] H :=
    ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H).lTensor V
  have e : l ((Coalgebra.comul (R := k) (A := H)).lTensor V (V.coact x)) =
      r ((Coalgebra.comul (R := k) (A := H)).lTensor V (V.coact x)) := by
    simp only [l, r, ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc, hf]
  rw [← hx] at e
  simp only [act, LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine Eq.trans ?_ (Eq.trans e.symm ?_)
  · induction V.coact x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a h =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      induction V.coact a using TensorProduct.induction_on with
      | zero => simp
      | add b c hb hc => simp only [map_add, smul_add, TensorProduct.add_tmul, hb, hc]
      | tmul b l' => simp [r]
  · induction V.coact x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a h =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      induction V.coact a using TensorProduct.induction_on with
      | zero => simp
      | add b c hb hc => simp only [map_add, TensorProduct.add_tmul, hb, hc]
      | tmul b l' => simp [l, TensorProduct.smul_tmul]

section Degree

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (π : H →ₐc[k] MonoidAlgebra k G)

/-- The coefficient at `g` of an element of the group algebra. -/
def coeffAt (g : G) : MonoidAlgebra k G →ₗ[k] k where
  toFun p := p.coeff g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Group G] [Fintype G] in
theorem coeffAt_single (g a : G) (r : k) :
    coeffAt g (MonoidAlgebra.single a r) = if a = g then r else 0 := by
  change (MonoidAlgebra.single a r).coeff g = _
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The functional picking the coefficient of `g` in the image under `π`. -/
def degreeFunctional (g : G) : H →ₗ[k] k :=
  coeffAt g ∘ₗ π.toAlgHom.toLinearMap

omit [Fintype G] [DecidableEq G] in
theorem degreeFunctional_apply (g : G) (h : H) : degreeFunctional π g h = coeffAt g (π h) := rfl

theorem sum_degreeFunctional : ∑ g, degreeFunctional π g = Coalgebra.counit := by
  refine LinearMap.ext fun h => ?_
  rw [← CoalgHomClass.counit_comp_apply π h, LinearMap.sum_apply]
  simp only [degreeFunctional_apply]
  generalize π h = p
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [sum_add_distrib, ha, hb]
  | single a r => simp [coeffAt_single]

theorem degreeFunctional_convolution (g g' : G) :
    LinearMap.mul' k k ∘ₗ TensorProduct.map (degreeFunctional π g) (degreeFunctional π g') ∘ₗ
        Coalgebra.comul = if g = g' then degreeFunctional π g else 0 := by
  refine LinearMap.ext fun h => ?_
  have e : TensorProduct.map (degreeFunctional π g) (degreeFunctional π g')
      (Coalgebra.comul h) = TensorProduct.map (coeffAt g)
        (coeffAt g') (Coalgebra.comul (R := k) (π h)) := by
    rw [← CoalgHomClass.map_comp_comul_apply π h]
    exact (LinearMap.congr_fun (TensorProduct.map_comp _ _ _ _) _)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  have e' : (if g = g' then degreeFunctional π g else 0) h = if g =
    g' then coeffAt g (π h) else 0 := by
    split_ifs <;> rfl
  rw [e']
  generalize π h = p
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp
  | single a r =>
    rw [MonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      MonoidAlgebra.lsingle_apply, coeffAt_single]
    split_ifs <;> simp_all

theorem degreeFunctional_mul (g : G) (x y : H) :
    degreeFunctional π g (x * y) =
      ∑ a, ∑ b, if a * b = g then degreeFunctional π a x * degreeFunctional π b y else 0 := by
  simp only [degreeFunctional_apply, map_mul]
  change (π x * π y).coeff g = _
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (by simp)]
  exact sum_congr rfl fun a _ => Finsupp.sum_fintype _ _ (by simp)

variable {π}

theorem IsCentralHom.functional_comm (hπ : IsCentralHom π) (g : G) :
    (TensorProduct.lid k H).toLinearMap ∘ₗ (degreeFunctional π g).rTensor H ∘ₗ Coalgebra.comul =
      (TensorProduct.rid k H).toLinearMap ∘ₗ (degreeFunctional π g).lTensor H ∘ₗ
        Coalgebra.comul := by
  refine LinearMap.ext fun h => ?_
  let p : MonoidAlgebra k G ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ (coeffAt g).rTensor H
  have e := congrArg p (AlgHom.congr_fun hπ h)
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply] at e
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  refine Eq.trans ?_ (e.trans ?_) <;> induction Coalgebra.comul (R := k) h using
    TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [p, degreeFunctional_apply]

theorem act_tensor_tmul (π : H →ₐc[k] MonoidAlgebra k G) (g : G) (V W : FDComodule k H) (v : V)
    (w : W) : act (degreeFunctional π g) (tensor V W) (v ⊗ₜ[k] w) = ∑ a, ∑ b, if a * b = g then
      act (degreeFunctional π a) V v ⊗ₜ[k] act (degreeFunctional π b) W w else 0 := by
  change TensorProduct.rid k (V ⊗[k] W) ((degreeFunctional π g).lTensor (V ⊗[k] W)
      (combine V W H (V.coact v ⊗ₜ[k] W.coact w))) = ∑ a, ∑ b, if a * b = g then
    TensorProduct.rid k V ((degreeFunctional π a).lTensor V (V.coact v)) ⊗ₜ[k]
      TensorProduct.rid k W ((degreeFunctional π b).lTensor W (W.coact w)) else 0
  induction V.coact v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, TensorProduct.add_tmul, ha, hb, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp
  | tmul a h =>
    induction W.coact w using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc =>
      simp only [map_add, TensorProduct.tmul_add, hb, hc, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp
    | tmul b l =>
      rw [combine_tmul]
      change TensorProduct.rid k (V ⊗[k] W)
        ((degreeFunctional π g).lTensor (V ⊗[k] W) ((a ⊗ₜ[k] b) ⊗ₜ[k] (h * l))) = _
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, degreeFunctional_mul, sum_smul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
        split_ifs <;> simp [TensorProduct.smul_tmul, smul_smul, mul_comm]

/-- The decomposition of comodules by degree along a central map to a group algebra; for
`O_q(SL(n))` and its central map to the group algebra of `ℤ/n` it is the grading by the characters
of the centre. -/
def degreeDecomposition (hπ : IsCentralHom π) : DegreeDecomposition (FDComodule k H) G where
  proj g V := ⟨act (degreeFunctional π g) V, coact_act _ (hπ.functional_comm g) V⟩
  naturality g _ _ f := Hom.ext (act_natural _ f).symm
  proj_comp g h V := Hom.ext <| by
    change act _ V ∘ₗ act _ V = _
    rw [act_comp, degreeFunctional_convolution]
    rcases eq_or_ne g h with rfl | hgh
    · simp
    · rw [if_neg hgh, if_neg (Ne.symm hgh), act_zero]
      rfl
  sum_proj V := Hom.ext <| by
    change homLinearMap V V (∑ g, _) = _
    rw [map_sum]
    exact (act_sum _ _ V).symm.trans ((congrArg (act · V) (sum_degreeFunctional π)).trans
      (act_counit V))
  proj_tensor g V W := Hom.ext <| TensorProduct.ext' fun v w => by
    let ev : (tensor V W ⟶ tensor V W) →ₗ[k] V ⊗[k] W :=
      { toFun := fun φ => φ.hom (v ⊗ₜ[k] w)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change act (degreeFunctional π g) (tensor V W) (v ⊗ₜ[k] w) = ev (∑ a, ∑ b, _)
    rw [map_sum]
    simp only [map_sum, apply_ite ev, map_zero]
    exact act_tensor_tmul π g V W v w

end Degree

end Canon.FDComodule
