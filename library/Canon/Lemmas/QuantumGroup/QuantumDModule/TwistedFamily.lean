/-
The twist of a crossed pair of fusion families along the first.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentFusion

/-!
# The twisted pair

For fusion families `a`, `b` with the cross relation the family `c = ν b a⁻¹` is again a fusion
family and is crossed with `a` (`isFusionFamily_twist`, `isCrossed_twist`): the Dehn twist of the
punctured torus on canonical matrices.
-/

universe u v w

open TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hopf.RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X : Type w} [Ring X] [Algebra k X] {a b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

/-- The twisted family `ν b a⁻¹`. -/
def twistFamily (a b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X) (W : FDRep k U)
    (hW : 𝓡.category W) : Module.End k W.V ⊗[k] X :=
  ((𝓡.ribbon W hW : Module.End k W.V) ⊗ₜ[k] 1) * (b W hW * Ring.inverse (a W hW))

/-- The ribbon element as a unit over `X`. -/
private abbrev nu (𝓡 : RibbonCompletion k U) (X : Type w) [Ring X] [Algebra k X] (W : FDRep k U)
    (hW : 𝓡.category W) : (Module.End k W.V ⊗[k] X)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft :
    Module.End k W.V →ₐ[k] Module.End k W.V ⊗[k] X).toMonoidHom (𝓡.ribbon W hW)

/-- The twisted family as a product of units. -/
private theorem twistFamily_eq (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b) (W : FDRep k U)
    (hW : 𝓡.category W) :
    twistFamily a b W hW = ↑(nu 𝓡 X W hW * (hb.unit W hW * (ha.unit W hW)⁻¹)) := by
  simp only [twistFamily, Units.val_mul]
  rw [← Ring.inverse_unit (ha.unit W hW)]
  rfl

/-- `R₂₁ b₁ a₁⁻¹ R a₂ = a₂ R₂₁ b₁ a₁⁻¹ R₂₁⁻¹` in a group. -/
private theorem cross_aux {G : Type*} [Group G] {r s a₁ a₂ b₁ : G}
    (href : r * a₂ * s * a₁ = a₁ * r * a₂ * s)
    (hx : s * b₁ * r * a₂ = a₂ * s * b₁ * s⁻¹) :
    s * (b₁ * a₁⁻¹) * r * a₂ = a₂ * s * (b₁ * a₁⁻¹) * s⁻¹ := by
  have h : a₁⁻¹ * r * a₂ = r * a₂ * s * a₁⁻¹ * s⁻¹ := by
    calc a₁⁻¹ * r * a₂ = a₁⁻¹ * (r * a₂ * s * a₁) * a₁⁻¹ * s⁻¹ := by group
      _ = _ := by rw [href]; group
  calc s * (b₁ * a₁⁻¹) * r * a₂ = s * b₁ * (a₁⁻¹ * r * a₂) := by group
    _ = s * b₁ * r * a₂ * (s * a₁⁻¹ * s⁻¹) := by rw [h]; group
    _ = _ := by rw [hx]; group

/-- `b₁ a₁⁻¹ R b₂ a₂⁻¹ = R b₁₂ a₁₂⁻¹ R⁻¹ R₂₁⁻¹` in a group, with `x₁₂ = R⁻¹ x₁ R x₂`. -/
private theorem fusion_aux {G : Type*} [Group G] {r s a₁ a₂ b₁ b₂ : G}
    (hA : s * a₁ * r * a₂ = a₂ * s * a₁ * r)
    (hx' : r * b₂ * s * a₁ = a₁ * r * b₂ * r⁻¹) :
    b₁ * a₁⁻¹ * r * (b₂ * a₂⁻¹) =
      r * ((r⁻¹ * b₁ * r * b₂) * (r⁻¹ * a₁ * r * a₂)⁻¹) * (r⁻¹ * s⁻¹) := by
  have h₁ : a₁⁻¹ * r * b₂ = r * b₂ * r⁻¹ * a₁⁻¹ * s⁻¹ := by
    calc a₁⁻¹ * r * b₂ = a₁⁻¹ * (r * b₂ * s * a₁) * a₁⁻¹ * s⁻¹ := by group
      _ = _ := by rw [hx']; group
  have h₂ : a₂⁻¹ * r⁻¹ * a₁⁻¹ * s⁻¹ = r⁻¹ * a₁⁻¹ * s⁻¹ * a₂⁻¹ := by
    calc a₂⁻¹ * r⁻¹ * a₁⁻¹ * s⁻¹ = (s * a₁ * r * a₂)⁻¹ := by group
      _ = _ := by rw [hA]; group
  calc b₁ * a₁⁻¹ * r * (b₂ * a₂⁻¹) = b₁ * (a₁⁻¹ * r * b₂) * a₂⁻¹ := by group
    _ = b₁ * r * b₂ * (r⁻¹ * a₁⁻¹ * s⁻¹ * a₂⁻¹) := by rw [h₁]; group
    _ = _ := by rw [← h₂]; group

set_option maxHeartbeats 1000000 in
/-- The twisted family is a fusion family. -/
theorem isFusionFamily_twist (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b)
    (hx : 𝓡.IsCrossed a b) : 𝓡.IsFusionFamily (twistFamily a b) where
  trivial := by
    rw [twistFamily, ha.trivial, hb.trivial, ribbon_trivial, Ring.inverse_one]
    simp [← Algebra.TensorProduct.one_def]
  natural V W hV hW f hf := by
    show Intertwines f (twistFamily a b V hV) (twistFamily a b W hW)
    rw [twistFamily_eq ha hb, twistFamily_eq ha hb]
    simp only [Units.val_mul]
    have hA : Intertwines f (ha.unit V hV).val (ha.unit W hW).val := ha.natural V W hV hW f hf
    exact (Intertwines.of_comp (𝓡.ribbon_natural V W hV hW f hf)).mul
      ((show Intertwines f (b V hV) (b W hW) from hb.natural V W hV hW f hf).mul
        (Intertwines.inv hA))
  fusion V W hV hW := by
    set νT := 𝓡.ribbon (V.tensor W) (𝓡.tensor_mem V W hV hW)
    let f1 : Module.End k V.V →* Module.End k (V.V ⊗[k] W.V) :=
      (Module.End.rTensorAlgHom k V.V W.V).toMonoidHom
    let f2 : Module.End k W.V →* Module.End k (V.V ⊗[k] W.V) :=
      (Module.End.lTensorAlgHom k W.V V.V).toMonoidHom
    have hsplit : νT * (𝓡.rMatrixSwap V W hV hW * 𝓡.rMatrix V W hV hW) =
        Units.map f1 (𝓡.ribbon V hV) * Units.map f2 (𝓡.ribbon W hW) := by
      refine Units.ext ((𝓡.ribbon_tensor V W hV hW).trans ?_)
      exact TensorProduct.ext' fun v w => rfl
    have hfst : scalarUnit X (Units.map f1 (𝓡.ribbon V hV)) =
        Units.map (firstLeg k V.V W.V X).toMonoidHom (nu 𝓡 X V hV) :=
      Units.ext (congrArg (· ⊗ₜ[k] (1 : X)) (TensorProduct.ext' fun v w => rfl))
    have hsnd : scalarUnit X (Units.map f2 (𝓡.ribbon W hW)) =
        Units.map (secondLeg k V.V W.V X).toMonoidHom (nu 𝓡 X W hW) :=
      Units.ext (congrArg (· ⊗ₜ[k] (1 : X)) (TensorProduct.ext' fun v w => rfl))
    have hT : nu 𝓡 X (V.tensor W) (𝓡.tensor_mem V W hV hW) *
        (scalarUnit X (𝓡.rMatrixSwap V W hV hW) * scalarUnit X (𝓡.rMatrix V W hV hW)) =
        Units.map (firstLeg k V.V W.V X).toMonoidHom (nu 𝓡 X V hV) *
          Units.map (secondLeg k V.V W.V X).toMonoidHom (nu 𝓡 X W hW) := by
      rw [← hfst, ← hsnd]
      simp only [scalarUnit, nu, ← map_mul]
      exact congrArg _ hsplit
    have hR1 : Commute (scalarUnit X (𝓡.rMatrix V W hV hW))
        (Units.map (firstLeg k V.V W.V X).toMonoidHom (nu 𝓡 X V hV)) := by
      rw [← hfst]
      exact (show Commute (𝓡.rMatrix V W hV hW) (Units.map f1 (𝓡.ribbon V hV)) from
        Units.ext (𝓡.rMatrix_natural_left V W hV hW hV (𝓡.ribbon_isRepHom V hV)).symm).map _
    have hR2 : Commute (scalarUnit X (𝓡.rMatrix V W hV hW))
        (Units.map (secondLeg k V.V W.V X).toMonoidHom (nu 𝓡 X W hW)) := by
      rw [← hsnd]
      exact (show Commute (𝓡.rMatrix V W hV hW) (Units.map f2 (𝓡.ribbon W hW)) from
        Units.ext (𝓡.rMatrix_natural_right V W hV hW hW (𝓡.ribbon_isRepHom W hW)).symm).map _
    have h21 : Commute (Units.map (secondLeg k V.V W.V X).toMonoidHom (nu 𝓡 X W hW))
        (Units.map (firstLeg k V.V W.V X).toMonoidHom (hb.unit V hV * (ha.unit V hV)⁻¹)) := by
      refine Units.ext ?_
      show secondLeg k V.V W.V X _ * firstLeg k V.V W.V X _ =
        firstLeg k V.V W.V X _ * secondLeg k V.V W.V X _
      generalize ((hb.unit V hV * (ha.unit V hV)⁻¹ : (Module.End k V.V ⊗[k] X)ˣ).val) = Y
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
      | tmul h x =>
        change (_ ⊗ₜ[k] (1 : X)) * (_ ⊗ₜ[k] x) = (_ ⊗ₜ[k] x) * (_ ⊗ₜ[k] (1 : X))
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => rfl)
    have hA := reflection_units ha V W hV hW
    have hx' := exchange_units hx ha hb V W hV hW
    have hQ : ∀ {c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X} (hc : 𝓡.IsFusionFamily c),
        Commute (scalarUnit X (𝓡.rMatrixSwap V W hV hW) * scalarUnit X (𝓡.rMatrix V W hV hW))
          (hc.unit (V.tensor W) (𝓡.tensor_mem V W hV hW)) := fun hc => by
      rw [← show scalarUnit X (𝓡.rMatrixSwap V W hV hW * 𝓡.rMatrix V W hV hW) = _ from
        map_mul _ _ _]
      exact Units.ext (hc.commute_monodromy V W hV hW).eq
    have hQA := hQ ha
    have hQB := hQ hb
    clear hQ
    rw [twistFamily_eq ha hb, twistFamily_eq ha hb, twistFamily_eq ha hb]
    rw [ha.unit_tensor V W hV hW] at hQA
    rw [hb.unit_tensor V W hV hW] at hQB
    rw [ha.unit_tensor V W hV hW, hb.unit_tensor V W hV hW]
    refine Eq.trans (b := ((Units.map (firstLeg k V.V W.V X).toMonoidHom
          (nu 𝓡 X V hV * (hb.unit V hV * (ha.unit V hV)⁻¹)) *
        scalarUnit X (𝓡.rMatrix V W hV hW) *
        Units.map (secondLeg k V.V W.V X).toMonoidHom
          (nu 𝓡 X W hW * (hb.unit W hW * (ha.unit W hW)⁻¹))) :
        (Module.End k (V.V ⊗[k] W.V) ⊗[k] X)ˣ).val) rfl ?_
    refine Eq.trans (congrArg Units.val (?_ : _ = scalarUnit X (𝓡.rMatrix V W hV hW) * _)) rfl
    simp only [map_mul, map_inv] at h21 ⊢
    generalize nu 𝓡 X (V.tensor W) (𝓡.tensor_mem V W hV hW) = NT at *
    generalize scalarUnit X (𝓡.rMatrixSwap V W hV hW) = s at *
    generalize scalarUnit X (𝓡.rMatrix V W hV hW) = r at *
    generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (nu 𝓡 X V hV) = n₁ at *
    generalize Units.map (secondLeg k V.V W.V X).toMonoidHom (nu 𝓡 X W hW) = n₂ at *
    generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) = a₁ at *
    generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (hb.unit V hV) = b₁ at *
    generalize Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) = a₂ at *
    generalize Units.map (secondLeg k V.V W.V X).toMonoidHom (hb.unit W hW) = b₂ at *
    have hf := fusion_aux (b₁ := b₁) hA hx'
    have hn : NT = n₁ * n₂ * (r⁻¹ * s⁻¹) := by rw [← hT]; group
    have hc : Commute (r⁻¹ * s⁻¹) ((r⁻¹ * b₁ * r * b₂) * (r⁻¹ * a₁ * r * a₂)⁻¹) := by
      rw [← mul_inv_rev]
      exact (hQB.mul_right hQA.inv_right).inv_left
    have hr : Commute r (n₁ * n₂) := hR1.mul_right hR2
    calc n₁ * (b₁ * a₁⁻¹) * r * (n₂ * (b₂ * a₂⁻¹))
        = n₁ * (b₁ * a₁⁻¹ * (r * n₂)) * (b₂ * a₂⁻¹) := by group
      _ = n₁ * (n₂ * (b₁ * a₁⁻¹)) * r * (b₂ * a₂⁻¹) := by rw [hR2.eq, h21.eq]; group
      _ = n₁ * n₂ * (b₁ * a₁⁻¹ * r * (b₂ * a₂⁻¹)) := by group
      _ = n₁ * n₂ * r * ((r⁻¹ * b₁ * r * b₂) * (r⁻¹ * a₁ * r * a₂)⁻¹ * (r⁻¹ * s⁻¹)) := by
        rw [hf]; group
      _ = r * (n₁ * n₂) * ((r⁻¹ * s⁻¹) * ((r⁻¹ * b₁ * r * b₂) * (r⁻¹ * a₁ * r * a₂)⁻¹)) := by
        rw [← hc.eq, hr.eq]
      _ = _ := by rw [hn]; group

set_option maxHeartbeats 1000000 in
/-- The twisted family is crossed with the first. -/
theorem isCrossed_twist (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b)
    (hx : 𝓡.IsCrossed a b) : 𝓡.IsCrossed a (twistFamily a b) := by
  intro V W hV hW
  rw [twistFamily_eq ha hb]
  have hcomm : ∀ (g : Module.End k V.V) (Y : Module.End k W.V ⊗[k] X),
      Commute (firstLeg k V.V W.V X (g ⊗ₜ[k] 1)) (secondLeg k V.V W.V X Y) := by
    intro g Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | tmul h x =>
      change (_ ⊗ₜ[k] (1 : X)) * (_ ⊗ₜ[k] x) = (_ ⊗ₜ[k] x) * (_ ⊗ₜ[k] (1 : X))
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => rfl)
  have hna : Commute (Units.map (firstLeg k V.V W.V X).toMonoidHom (nu 𝓡 X V hV))
      (Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW)) := Units.ext (hcomm _ _)
  have hns : Commute (scalarUnit X (𝓡.rMatrixSwap V W hV hW))
      (Units.map (firstLeg k V.V W.V X).toMonoidHom (nu 𝓡 X V hV)) :=
    Units.ext (commute_rMatrixSwap_rTensor V W hV hW (𝓡.ribbon_isRepHom V hV)).eq
  have hA := reflection_units ha W V hW hV
  have href : scalarUnit X (𝓡.rMatrix V W hV hW) *
      Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) *
      scalarUnit X (𝓡.rMatrixSwap V W hV hW) *
      Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) =
    Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) *
      scalarUnit X (𝓡.rMatrix V W hV hW) *
      Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) *
      scalarUnit X (𝓡.rMatrixSwap V W hV hW) := by
    refine Units.ext ?_
    have h := congrArg (conjLeg X (TensorProduct.comm k W.V V.V)) (ha.reflection W V hW hV)
    have e₁ : (TensorProduct.comm k W.V V.V).conj (𝓡.rMatrixSwap W V hW hV).val =
        (𝓡.rMatrix V W hV hW).val := TensorProduct.ext' fun x y => by
      simp [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
    have e₂ : (TensorProduct.comm k W.V V.V).conj (𝓡.rMatrix W V hW hV).val =
        (𝓡.rMatrixSwap V W hV hW).val := rfl
    simp only [map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg, conjLeg_tmul, e₁, e₂] at h
    simp only [Units.val_mul]
    exact h
  clear hA
  have hx₀ := cross_units hx ha hb V W hV hW
  refine (congrArg Units.val (?_ :
    scalarUnit X (𝓡.rMatrixSwap V W hV hW) * Units.map (firstLeg k V.V W.V X).toMonoidHom
        (nu 𝓡 X V hV * (hb.unit V hV * (ha.unit V hV)⁻¹)) * scalarUnit X (𝓡.rMatrix V W hV hW) *
        Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) =
      Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) *
        scalarUnit X (𝓡.rMatrixSwap V W hV hW) * Units.map (firstLeg k V.V W.V X).toMonoidHom
          (nu 𝓡 X V hV * (hb.unit V hV * (ha.unit V hV)⁻¹)) *
        (scalarUnit X (𝓡.rMatrixSwap V W hV hW))⁻¹))
  simp only [map_mul, map_inv]
  generalize scalarUnit X (𝓡.rMatrixSwap V W hV hW) = s at *
  generalize scalarUnit X (𝓡.rMatrix V W hV hW) = r at *
  generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (nu 𝓡 X V hV) = n₁ at *
  generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) = a₁ at *
  generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (hb.unit V hV) = b₁ at *
  generalize Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) = a₂ at *
  calc s * (n₁ * (b₁ * a₁⁻¹)) * r * a₂ = s * n₁ * (b₁ * a₁⁻¹ * r * a₂) := by group
    _ = n₁ * (s * (b₁ * a₁⁻¹) * r * a₂) := by rw [hns.eq]; group
    _ = n₁ * a₂ * (s * (b₁ * a₁⁻¹) * s⁻¹) := by rw [cross_aux href hx₀]; group
    _ = a₂ * (n₁ * s) * (b₁ * a₁⁻¹) * s⁻¹ := by rw [hna.eq]; group
    _ = _ := by rw [← hns.eq]; group

end Hopf.RibbonCompletion

end
