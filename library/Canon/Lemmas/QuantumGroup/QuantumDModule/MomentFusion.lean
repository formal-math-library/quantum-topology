/-
The quantum moment map of two crossed fusion families: naturality and fusion.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.Intertwines
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentInvariants

/-!
# Fusion of the quantum moment map

For fusion families `a`, `b` with the cross relation the moment map `μ = ν² b a⁻¹ b⁻¹ a` is
invertible, natural and `1` on the trivial module, and satisfies the fusion
`μ_{V ⊗ W} = R₁₂⁻¹ μ₁ R₁₂ μ₂` (`momentMatrix_fusion`): it respects the braided product, so that it
is a fusion family itself (`isFusionFamily_momentMatrix`).
-/

universe u v w

open TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hopf

namespace RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X : Type w} [Ring X] [Algebra k X]

variable {a b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

/-- The matrix of a module as a unit. -/
abbrev IsFusionFamily.unit (ha : 𝓡.IsFusionFamily a) (W : FDRep k U) (hW : 𝓡.category W) :
    (Module.End k W.V ⊗[k] X)ˣ :=
  (ha.isUnit W hW).unit

/-- The fusion rule in units. -/
theorem IsFusionFamily.unit_tensor (ha : 𝓡.IsFusionFamily a) (V W : FDRep k U)
    (hV : 𝓡.category V) (hW : 𝓡.category W) :
    ha.unit (V.tensor W) (𝓡.tensor_mem V W hV hW) =
      (scalarUnit X (𝓡.rMatrix V W hV hW))⁻¹ *
        Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) *
          scalarUnit X (𝓡.rMatrix V W hV hW) *
        Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) := by
  rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc]
  exact Units.ext (ha.fusion V W hV hW).symm

/-- The square of the ribbon element as a unit over `X`. -/
abbrev ribbonSq (𝓡 : RibbonCompletion k U) (X : Type w) [Ring X] [Algebra k X] (W : FDRep k U)
    (hW : 𝓡.category W) : (Module.End k W.V ⊗[k] X)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft :
    Module.End k W.V →ₐ[k] Module.End k W.V ⊗[k] X).toMonoidHom
    (𝓡.ribbon W hW * 𝓡.ribbon W hW)

/-- The moment map as a product of units. -/
theorem momentMatrix_eq (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b) (W : FDRep k U)
    (hW : 𝓡.category W) :
    𝓡.momentMatrix W hW (a W hW) (b W hW) =
      ↑(ribbonSq 𝓡 X W hW *
        (hb.unit W hW * (ha.unit W hW)⁻¹ * (hb.unit W hW)⁻¹ * ha.unit W hW)) := by
  simp only [momentMatrix, Units.val_mul]
  rw [← Ring.inverse_unit (ha.unit W hW), ← Ring.inverse_unit (hb.unit W hW)]
  rfl

/-- The moment map is invertible. -/
theorem momentMatrix_isUnit (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b)
    (W : FDRep k U) (hW : 𝓡.category W) : IsUnit (𝓡.momentMatrix W hW (a W hW) (b W hW)) :=
  momentMatrix_eq ha hb W hW ▸ Units.isUnit _

/-- The moment map is natural. -/
theorem momentMatrix_natural (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b)
    (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V)
    (hf : IsRepHom V.ρ W.ρ f) :
    Intertwines f (𝓡.momentMatrix V hV (a V hV) (b V hV))
      (𝓡.momentMatrix W hW (a W hW) (b W hW)) := by
  have hν : f ∘ₗ ((𝓡.ribbon V hV : Module.End k V.V) * (𝓡.ribbon V hV : Module.End k V.V)) =
      ((𝓡.ribbon W hW : Module.End k W.V) * (𝓡.ribbon W hW : Module.End k W.V)) ∘ₗ f := by
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      𝓡.ribbon_natural V W hV hW f hf, LinearMap.comp_assoc, 𝓡.ribbon_natural V W hV hW f hf,
      ← LinearMap.comp_assoc]
  have hA : Intertwines f (a V hV) (a W hW) := ha.natural V W hV hW f hf
  have hB : Intertwines f (b V hV) (b W hW) := hb.natural V W hV hW f hf
  rw [momentMatrix_eq ha hb, momentMatrix_eq ha hb]
  simp only [Units.val_mul]
  refine (Intertwines.of_comp hν).mul (((hB.mul ?_).mul ?_).mul hA)
  · exact Intertwines.inv hA
  · exact Intertwines.inv hB

/-- The moment map is `1` on the trivial module. -/
theorem momentMatrix_trivial (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b)
    (h : 𝓡.category (FDRep.trivial k U)) :
    𝓡.momentMatrix _ h (a (FDRep.trivial k U) h) (b (FDRep.trivial k U) h) = 1 := by
  rw [momentMatrix, ha.trivial, hb.trivial, ribbon_trivial, Ring.inverse_one]
  simp [← Algebra.TensorProduct.one_def]

/-- `R₂₁ R` commutes with `R₂₁ a₁ R₁₂ a₂`. -/
theorem commute_monodromy_units (ha : 𝓡.IsFusionFamily a) (V W : FDRep k U)
    (hV : 𝓡.category V) (hW : 𝓡.category W) :
    Commute (scalarUnit X (𝓡.rMatrixSwap V W hV hW) * scalarUnit X (𝓡.rMatrix V W hV hW))
      (scalarUnit X (𝓡.rMatrixSwap V W hV hW) *
          Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) *
          scalarUnit X (𝓡.rMatrix V W hV hW) *
        Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW)) := by
  have key : Commute (scalarUnit X (𝓡.rMatrixSwap V W hV hW * 𝓡.rMatrix V W hV hW))
      (ha.unit (V.tensor W) (𝓡.tensor_mem V W hV hW)) :=
    Units.ext (ha.commute_monodromy V W hV hW).eq
  rw [ha.unit_tensor V W hV hW] at key
  have e : scalarUnit X (𝓡.rMatrixSwap V W hV hW * 𝓡.rMatrix V W hV hW) =
      scalarUnit X (𝓡.rMatrixSwap V W hV hW) * scalarUnit X (𝓡.rMatrix V W hV hW) := map_mul _ _ _
  rw [e] at key
  generalize scalarUnit X (𝓡.rMatrixSwap V W hV hW) = s at *
  generalize scalarUnit X (𝓡.rMatrix V W hV hW) = r at *
  generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) = a₁ at *
  generalize Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) = a₂ at *
  rw [show s * a₁ * r * a₂ = s * r * (r⁻¹ * a₁ * r * a₂) by group]
  exact (Commute.refl _).mul_right key

/-- The reflection equation in units. -/
theorem reflection_units (ha : 𝓡.IsFusionFamily a) (V W : FDRep k U)
    (hV : 𝓡.category V) (hW : 𝓡.category W) :
    scalarUnit X (𝓡.rMatrixSwap V W hV hW) *
            Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) *
          scalarUnit X (𝓡.rMatrix V W hV hW) *
        Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) =
      Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) *
            scalarUnit X (𝓡.rMatrixSwap V W hV hW) *
          Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) *
        scalarUnit X (𝓡.rMatrix V W hV hW) :=
  Units.ext (ha.reflection V W hV hW)

/-- The cross relation in units. -/
theorem cross_units (hab : 𝓡.IsCrossed a b) (ha : 𝓡.IsFusionFamily a)
    (hb : 𝓡.IsFusionFamily b) (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    scalarUnit X (𝓡.rMatrixSwap V W hV hW) *
            Units.map (firstLeg k V.V W.V X).toMonoidHom (hb.unit V hV) *
          scalarUnit X (𝓡.rMatrix V W hV hW) *
        Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) =
      Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) *
            scalarUnit X (𝓡.rMatrixSwap V W hV hW) *
          Units.map (firstLeg k V.V W.V X).toMonoidHom (hb.unit V hV) *
        (scalarUnit X (𝓡.rMatrixSwap V W hV hW))⁻¹ :=
  Units.ext (hab V W hV hW)

/-- The cross relation with the factors exchanged, in units. -/
theorem exchange_units (hab : 𝓡.IsCrossed a b) (ha : 𝓡.IsFusionFamily a)
    (hb : 𝓡.IsFusionFamily b) (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    scalarUnit X (𝓡.rMatrix V W hV hW) *
            Units.map (secondLeg k V.V W.V X).toMonoidHom (hb.unit W hW) *
          scalarUnit X (𝓡.rMatrixSwap V W hV hW) *
        Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) =
      Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) *
            scalarUnit X (𝓡.rMatrix V W hV hW) *
          Units.map (secondLeg k V.V W.V X).toMonoidHom (hb.unit W hW) *
        (scalarUnit X (𝓡.rMatrix V W hV hW))⁻¹ :=
  Units.ext (hab.exchange V W hV hW)

set_option maxHeartbeats 1000000 in
/-- **The fusion rule of the moment map**, `μ_{V ⊗ W} = R₁₂⁻¹ μ₁ R₁₂ μ₂`. -/
theorem momentMatrix_fusion (hab : 𝓡.IsCrossed a b) (ha : 𝓡.IsFusionFamily a)
    (hb : 𝓡.IsFusionFamily b) (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    𝓡.momentMatrix (V.tensor W) (𝓡.tensor_mem V W hV hW)
        (a (V.tensor W) (𝓡.tensor_mem V W hV hW)) (b (V.tensor W) (𝓡.tensor_mem V W hV hW)) =
      ((↑(𝓡.rMatrix V W hV hW)⁻¹ : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          firstLeg k V.V W.V X (𝓡.momentMatrix V hV (a V hV) (b V hV)) *
          ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
        secondLeg k V.V W.V X (𝓡.momentMatrix W hW (a W hW) (b W hW)) := by
  set νT := 𝓡.ribbon (V.tensor W) (𝓡.tensor_mem V W hV hW)
  set Q := 𝓡.rMatrixSwap V W hV hW * 𝓡.rMatrix V W hV hW
  let f1 : Module.End k V.V →* Module.End k (V.V ⊗[k] W.V) :=
    (Module.End.rTensorAlgHom k V.V W.V).toMonoidHom
  let f2 : Module.End k W.V →* Module.End k (V.V ⊗[k] W.V) :=
    (Module.End.lTensorAlgHom k W.V V.V).toMonoidHom
  have hνQ : Commute νT Q := Units.ext (𝓡.ribbon_natural _ _ (𝓡.tensor_mem V W hV hW)
    (𝓡.tensor_mem V W hV hW) _ (𝓡.monodromy_isRepHom V W hV hW)).symm
  have hsplit : νT * Q = Units.map f1 (𝓡.ribbon V hV) * Units.map f2 (𝓡.ribbon W hW) := by
    refine Units.ext ((𝓡.ribbon_tensor V W hV hW).trans ?_)
    exact TensorProduct.ext' fun v w => rfl
  have h12 : Commute (Units.map f1 (𝓡.ribbon V hV)) (Units.map f2 (𝓡.ribbon W hW)) :=
    Units.ext (TensorProduct.ext' fun v w => rfl)
  have hν2 : νT * νT * (Q * Q) =
      Units.map f1 (𝓡.ribbon V hV * 𝓡.ribbon V hV) *
        Units.map f2 (𝓡.ribbon W hW * 𝓡.ribbon W hW) := by
    rw [hνQ.mul_mul_mul_comm, hsplit, h12.symm.mul_mul_mul_comm, ← map_mul, ← map_mul]
  have hr1 : Commute (𝓡.rMatrix V W hV hW) (Units.map f1 (𝓡.ribbon V hV * 𝓡.ribbon V hV)) := by
    rw [map_mul]
    have h : Commute (𝓡.rMatrix V W hV hW) (Units.map f1 (𝓡.ribbon V hV)) :=
      Units.ext (𝓡.rMatrix_natural_left V W hV hW hV (𝓡.ribbon_isRepHom V hV)).symm
    exact h.mul_right h
  have hr2 : Commute (𝓡.rMatrix V W hV hW) (Units.map f2 (𝓡.ribbon W hW * 𝓡.ribbon W hW)) := by
    rw [map_mul]
    have h : Commute (𝓡.rMatrix V W hV hW) (Units.map f2 (𝓡.ribbon W hW)) :=
      Units.ext (𝓡.rMatrix_natural_right V W hV hW hW (𝓡.ribbon_isRepHom W hW)).symm
    exact h.mul_right h
  have hfst : scalarUnit X (Units.map f1 (𝓡.ribbon V hV * 𝓡.ribbon V hV)) =
      Units.map (firstLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X V hV) :=
    Units.ext (congrArg (· ⊗ₜ[k] (1 : X)) (TensorProduct.ext' fun v w => rfl))
  have hsnd : scalarUnit X (Units.map f2 (𝓡.ribbon W hW * 𝓡.ribbon W hW)) =
      Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X W hW) :=
    Units.ext (congrArg (· ⊗ₜ[k] (1 : X)) (TensorProduct.ext' fun v w => rfl))
  have hcomm : ∀ (g : Module.End k W.V) (Y : Module.End k V.V ⊗[k] X),
      Commute (secondLeg k V.V W.V X (g ⊗ₜ[k] 1)) (firstLeg k V.V W.V X Y) := by
    intro g Y
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | tmul h x =>
      change (_ ⊗ₜ[k] (1 : X)) * (_ ⊗ₜ[k] x) = (_ ⊗ₜ[k] x) * (_ ⊗ₜ[k] (1 : X))
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => rfl)
  rw [momentMatrix_eq ha hb, momentMatrix_eq ha hb, momentMatrix_eq ha hb,
    ha.unit_tensor V W hV hW, hb.unit_tensor V W hV hW,
    QuantumDModule.moment_fusion (reflection_units ha V W hV hW) (reflection_units hb V W hV hW)
      (cross_units hab ha hb V W hV hW) (exchange_units hab ha hb V W hV hW)
      (commute_monodromy_units ha V W hV hW) (commute_monodromy_units hb V W hV hW)]
  have hT : ribbonSq 𝓡 X (V.tensor W) (𝓡.tensor_mem V W hV hW) *
      (scalarUnit X (𝓡.rMatrixSwap V W hV hW) * scalarUnit X (𝓡.rMatrix V W hV hW)) ^ 2 =
      Units.map (firstLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X V hV) *
        Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X W hW) := by
    rw [← hfst, ← hsnd]
    simp only [scalarUnit, ribbonSq, pow_two, ← map_mul]
    exact congrArg _ hν2
  have hR1 : Commute (scalarUnit X (𝓡.rMatrix V W hV hW))⁻¹
      (Units.map (firstLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X V hV)) := by
    rw [← hfst]; exact (hr1.map _).inv_left
  have hR2 : Commute (scalarUnit X (𝓡.rMatrix V W hV hW))
      (Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X W hW)) := by
    rw [← hsnd]; exact hr2.map _
  have h21 : Commute (Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X W hW))
      (Units.map (firstLeg k V.V W.V X).toMonoidHom
        (hb.unit V hV * (ha.unit V hV)⁻¹ * (hb.unit V hV)⁻¹ * ha.unit V hV)) :=
    Units.ext (hcomm _ _)
  refine Eq.trans (b := (((scalarUnit X (𝓡.rMatrix V W hV hW))⁻¹ *
      Units.map (firstLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X V hV *
        (hb.unit V hV * (ha.unit V hV)⁻¹ * (hb.unit V hV)⁻¹ * ha.unit V hV)) *
      scalarUnit X (𝓡.rMatrix V W hV hW) *
      Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonSq 𝓡 X W hW *
        (hb.unit W hW * (ha.unit W hW)⁻¹ * (hb.unit W hW)⁻¹ * ha.unit W hW))) :
      (Module.End k (V.V ⊗[k] W.V) ⊗[k] X)ˣ).val) (congrArg Units.val ?_) rfl
  generalize ribbonSq 𝓡 X (V.tensor W) (𝓡.tensor_mem V W hV hW) = NT at *
  generalize ribbonSq 𝓡 X V hV = N₁ at *
  generalize ribbonSq 𝓡 X W hW = N₂ at *
  simp only [map_mul, map_inv] at h21 hT ⊢
  generalize scalarUnit X (𝓡.rMatrix V W hV hW) = r at *
  generalize Units.map (firstLeg k V.V W.V X).toMonoidHom N₁ = n₁ at *
  generalize Units.map (secondLeg k V.V W.V X).toMonoidHom N₂ = n₂ at *
  generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (ha.unit V hV) = a₁ at *
  generalize Units.map (firstLeg k V.V W.V X).toMonoidHom (hb.unit V hV) = b₁ at *
  generalize Units.map (secondLeg k V.V W.V X).toMonoidHom (ha.unit W hW) = a₂ at *
  generalize Units.map (secondLeg k V.V W.V X).toMonoidHom (hb.unit W hW) = b₂ at *
  have hmid : Commute n₂ (r⁻¹ * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r) :=
    ((hR2.symm.inv_right).mul_right h21).mul_right hR2.symm
  calc _ = NT * (scalarUnit X (𝓡.rMatrixSwap V W hV hW) * r) ^ 2 *
        (r⁻¹ * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r) * (b₂ * a₂⁻¹ * b₂⁻¹ * a₂) := by group
    _ = n₁ * (n₂ * (r⁻¹ * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁) * r)) * (b₂ * a₂⁻¹ * b₂⁻¹ * a₂) := by
      rw [hT]; group
    _ = n₁ * r⁻¹ * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁ * r * n₂ * (b₂ * a₂⁻¹ * b₂⁻¹ * a₂)) := by
      rw [hmid.eq]; group
    _ = r⁻¹ * n₁ * (b₁ * a₁⁻¹ * b₁⁻¹ * a₁ * r * n₂ * (b₂ * a₂⁻¹ * b₂⁻¹ * a₂)) := by rw [hR1.eq]
    _ = _ := by group

/-- The moment map of two crossed fusion families is a fusion family. -/
theorem isFusionFamily_momentMatrix (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b)
    (hab : 𝓡.IsCrossed a b) :
    𝓡.IsFusionFamily fun W hW => 𝓡.momentMatrix W hW (a W hW) (b W hW) where
  trivial := momentMatrix_trivial ha hb 𝓡.trivial_mem
  natural V W hV hW f hf := momentMatrix_natural ha hb V W hV hW f hf
  fusion V W hV hW := by
    rw [momentMatrix_fusion hab ha hb V W hV hW, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul, ← Algebra.TensorProduct.one_def,
      one_mul]

end RibbonCompletion

end Hopf

end
