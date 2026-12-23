/-
Yang–Baxter equations and naturality of twisting, for the model of the moduli algebra.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.NaturalFamilies

/-!
# Auxiliary equations for operators on natural families

* `ShortProofs.CharacterVariety.Model.p13_p12_p23_inv`, `p13_p23_p12_inv`, `p12_p23_inv_p13_inv`:
  Yang–Baxter equations with inverses.
* `ShortProofs.CharacterVariety.Model.intertwines_of_bracket`: operator matrices are intertwined
  by a morphism when their values are.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

universe u

noncomputable section

namespace ShortProofs.CharacterVariety.Model

/-- An equation `t a b = b' a' t` of units, with `t` moved to the other sides. -/
theorem eq_inv_mul_of_eq {M : Type*} [Monoid M] (t : Mˣ) {x y : M} (h : (t : M) * x = y * t) :
    x * ((t⁻¹ : Mˣ) : M) = ((t⁻¹ : Mˣ) : M) * y :=
  (SemiconjBy.units_inv_symm_left (a := t) (show SemiconjBy (t : M) x y from h)).eq.symm

section Contraction

variable {k : Type*} [CommRing k] {U W W' : Type*} [AddCommGroup U] [Module k U] [Module.Finite k U]
  [Module.Free k U] [AddCommGroup W] [Module k W] [Module.Finite k W] [Module.Free k W]
  [AddCommGroup W'] [Module k W'] [Module.Finite k W'] [Module.Free k W']

variable (U) in
/-- The contraction of the second factor of a map between tensor products with the same first
factor. -/
def contractSecond' (ξ : Module.Dual k (W →ₗ[k] W')) :
    (U ⊗[k] W →ₗ[k] U ⊗[k] W') →ₗ[k] Module.End k U :=
  (TensorProduct.rid k (Module.End k U)).toLinearMap ∘ₗ ξ.lTensor (Module.End k U) ∘ₗ
    (homTensorHomEquiv k U W U W').symm.toLinearMap

omit [Module.Finite k W'] [Module.Free k W'] in
theorem contractSecond'_map (ξ : Module.Dual k (W →ₗ[k] W')) (e : Module.End k U)
    (g : W →ₗ[k] W') : contractSecond' U ξ (TensorProduct.map e g) = ξ g • e := by
  have h : TensorProduct.map e g = homTensorHomEquiv k U W U W' (e ⊗ₜ g) := by simp
  rw [h]
  simp only [contractSecond', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

theorem contractSecond'_comp (f : W →ₗ[k] W') (ξ : Module.Dual k (W →ₗ[k] W'))
    (S : Module.End k (U ⊗[k] W)) (S' : Module.End k (U ⊗[k] W')) :
    contractSecond U U (ξ ∘ₗ LinearMap.compRight k f (M := W)) S =
        contractSecond' U ξ (f.lTensor U ∘ₗ S) ∧
      contractSecond U U (ξ ∘ₗ LinearMap.lcomp k W' f) S' =
        contractSecond' U ξ (S' ∘ₗ f.lTensor U) := by
  constructor
  · obtain ⟨x, rfl⟩ := (homTensorHomEquiv k U W U W).surjective S
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e g =>
      rw [homTensorHomEquiv_apply, homTensorHomMap_apply, contractSecond_map, LinearMap.lTensor,
        ← TensorProduct.map_comp, LinearMap.id_comp, contractSecond'_map]
      rfl
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]
  · obtain ⟨x, rfl⟩ := (homTensorHomEquiv k U W' U W').surjective S'
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e g =>
      rw [homTensorHomEquiv_apply, homTensorHomMap_apply, contractSecond_map, LinearMap.lTensor,
        ← TensorProduct.map_comp, LinearMap.comp_id, contractSecond'_map]
      rfl
    | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]

end Contraction

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {R T : RFamily G k q}

/-- `R₁₃ R₁₂ T₂₃⁻¹ = T₂₃⁻¹ R₁₂ R₁₃`. -/
theorem p13_p12_p23_inv (hR : IsRMatrixFamily R) (hT : IsRMatrixFamily T)
    (U V W : FreeLusztigRep G k q) :
    Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W).1 * Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V).1 *
        Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W)⁻¹.1 =
      Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W)⁻¹.1 *
        (Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V).1 *
          Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W).1) :=
  eq_inv_mul_of_eq (Units.map (Slot.p23 k U.obj.V V.obj.V W.obj.V).toMonoidHom (T V W))
    ((mul_assoc _ _ _).symm.trans (hR.braid_right hT U V W))

/-- `R₁₃ R₂₃ T₁₂⁻¹ = T₁₂⁻¹ R₂₃ R₁₃`. -/
theorem p13_p23_p12_inv (hR : IsRMatrixFamily R) (hT : IsRMatrixFamily T)
    (U V W : FreeLusztigRep G k q) :
    Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W).1 * Slot.p23 k U.obj.V V.obj.V W.obj.V (R V W).1 *
        Slot.p12 k U.obj.V V.obj.V W.obj.V (T U V)⁻¹.1 =
      Slot.p12 k U.obj.V V.obj.V W.obj.V (T U V)⁻¹.1 *
        (Slot.p23 k U.obj.V V.obj.V W.obj.V (R V W).1 *
          Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W).1) :=
  eq_inv_mul_of_eq (Units.map (Slot.p12 k U.obj.V V.obj.V W.obj.V).toMonoidHom (T U V))
    ((mul_assoc _ _ _).symm.trans (hR.braid_left hT U V W))

/-- `R₁₂ T₂₃⁻¹ R₁₃⁻¹ = R₁₃⁻¹ T₂₃⁻¹ R₁₂`. -/
theorem p12_p23_inv_p13_self_inv (hR : IsRMatrixFamily R) (hT : IsRMatrixFamily T)
    (U V W : FreeLusztigRep G k q) :
    Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V).1 *
          Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W)⁻¹.1 *
        Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W)⁻¹.1 =
      Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W)⁻¹.1 *
        (Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W)⁻¹.1 *
          Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V).1) :=
  eq_inv_mul_of_eq (Units.map (Slot.p13 k U.obj.V V.obj.V W.obj.V).toMonoidHom (R U W))
    (((mul_assoc _ _ _).symm.trans (p13_p12_p23_inv hR hT U V W)).trans (mul_assoc _ _ _).symm)

/-- `R₂₃ T₁₂⁻¹ R₁₃⁻¹ = R₁₃⁻¹ T₁₂⁻¹ R₂₃`. -/
theorem p23_p12_inv_p13_self_inv (hR : IsRMatrixFamily R) (hT : IsRMatrixFamily T)
    (U V W : FreeLusztigRep G k q) :
    Slot.p23 k U.obj.V V.obj.V W.obj.V (R V W).1 *
          Slot.p12 k U.obj.V V.obj.V W.obj.V (T U V)⁻¹.1 *
        Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W)⁻¹.1 =
      Slot.p13 k U.obj.V V.obj.V W.obj.V (R U W)⁻¹.1 *
        (Slot.p12 k U.obj.V V.obj.V W.obj.V (T U V)⁻¹.1 *
          Slot.p23 k U.obj.V V.obj.V W.obj.V (R V W).1) :=
  eq_inv_mul_of_eq (Units.map (Slot.p13 k U.obj.V V.obj.V W.obj.V).toMonoidHom (R U W))
    (((mul_assoc _ _ _).symm.trans (p13_p23_p12_inv hR hT U V W)).trans (mul_assoc _ _ _).symm)

/-- `R₁₂ T₂₃⁻¹ T₁₃⁻¹ = T₁₃⁻¹ T₂₃⁻¹ R₁₂`. -/
theorem p12_p23_inv_p13_inv (hR : IsRMatrixFamily R) (hT : IsRMatrixFamily T)
    (U V W : FreeLusztigRep G k q) :
    Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V).1 *
        (Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W)⁻¹.1 *
          Slot.p13 k U.obj.V V.obj.V W.obj.V (T U W)⁻¹.1) =
      Slot.p13 k U.obj.V V.obj.V W.obj.V (T U W)⁻¹.1 *
          Slot.p23 k U.obj.V V.obj.V W.obj.V (T V W)⁻¹.1 *
        Slot.p12 k U.obj.V V.obj.V W.obj.V (R U V).1 := by
  let u12 := Units.map (Slot.p12 k U.obj.V V.obj.V W.obj.V).toMonoidHom (R U V)
  let u13 := Units.map (Slot.p13 k U.obj.V V.obj.V W.obj.V).toMonoidHom (T U W)
  let u23 := Units.map (Slot.p23 k U.obj.V V.obj.V W.obj.V).toMonoidHom (T V W)
  have h : u12 * (u13 * u23) = (u23 * u13) * u12 :=
    Units.ext ((mul_assoc _ _ _).symm.trans (hT.braid_left hR U V W))
  have h' := (SemiconjBy.inv_right (show SemiconjBy u12 (u13 * u23) (u23 * u13) from h)).eq
  rw [mul_inv_rev, mul_inv_rev] at h'
  exact congrArg Units.val h'

section Intertwining

variable {B : Type*} [Ring B] [Algebra k B]

/-- The product of the twist with a map of the second factor. -/
theorem lTensor_comp_twist {U W W' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup W]
    [Module k W] [AddCommGroup W'] [Module k W'] (f : W →ₗ[k] W')
    (a : Module.End k U ⊗[k] Module.End k W) (a' : Module.End k U ⊗[k] Module.End k W')
    (ha : (LinearMap.compRight k f (M := W)).lTensor (Module.End k U) a =
      (LinearMap.lcomp k W' f).lTensor (Module.End k U) a') (S : Module.End k (U ⊗[k] W))
    (S' : Module.End k (U ⊗[k] W')) :
    f.lTensor U ∘ₗ twist a S = sandwich U a' (f.lTensor U ∘ₗ S) ∧
      twist a' S' ∘ₗ f.lTensor U = sandwich U a' (S' ∘ₗ f.lTensor U) := by
  constructor
  · have h₁ : ∀ a : Module.End k U ⊗[k] Module.End k W, f.lTensor U ∘ₗ twist a S =
        sandwich U ((LinearMap.compRight k f (M := W)).lTensor (Module.End k U) a) S := fun a => by
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [LinearMap.lTensor_comp, LinearMap.comp_assoc]
      | add x y hx hy => simp [hx, hy, LinearMap.comp_add]
    have h₂ : ∀ a' : Module.End k U ⊗[k] Module.End k W',
        sandwich U ((LinearMap.lcomp k W' f).lTensor (Module.End k U) a') S =
          sandwich U a' (f.lTensor U ∘ₗ S) := fun a' => by
      induction a' using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [LinearMap.lcomp_apply', LinearMap.lTensor_comp, LinearMap.comp_assoc]
      | add x y hx hy => simp [hx, hy]
    rw [h₁, ha, h₂]
  · clear ha
    induction a' using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp [LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    | add x y hx hy => simp [hx, hy, LinearMap.add_comp]

variable (hR : IsRMatrixFamily R) {W W' : FreeLusztigRep G k q}

include hR

theorem compRight_element (U : FreeLusztigRep G k q) (f : W ⟶ W') :
    (LinearMap.compRight k f.hom.1 (M := W.obj.V)).lTensor (Module.End k U.obj.V)
        (IsRMatrixFamily.element R U W) =
      (LinearMap.lcomp k W'.obj.V f.hom.1).lTensor (Module.End k U.obj.V)
        (IsRMatrixFamily.element R U W') := by
  let μ := homTensorHomEquiv k U.obj.V W.obj.V U.obj.V W'.obj.V
  have h₁ : ∀ x, μ ((LinearMap.compRight k f.hom.1 (M := W.obj.V)).lTensor _ x) =
      f.hom.1.lTensor U.obj.V ∘ₗ endTensor k U.obj.V W.obj.V x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [μ, ← TensorProduct.map_comp, LinearMap.lTensor]
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, ha, hb]
  have h₂ : ∀ x, μ ((LinearMap.lcomp k W'.obj.V f.hom.1).lTensor _ x) =
      endTensor k U.obj.V W'.obj.V x ∘ₗ f.hom.1.lTensor U.obj.V := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [μ, ← TensorProduct.map_comp, LinearMap.lTensor, LinearMap.lcomp_apply']
    | add a b ha hb => simp only [map_add, LinearMap.add_comp, ha, hb]
  refine μ.injective ?_
  rw [h₁, h₂]
  refine (congrArg (f.hom.1.lTensor U.obj.V ∘ₗ ·) (LinearEquiv.apply_symm_apply _ _)).trans
    ((hR.natural (𝟙 U) f).trans ?_)
  exact (congrArg (· ∘ₗ f.hom.1.lTensor U.obj.V) (LinearEquiv.apply_symm_apply _ _)).symm

/-- Operator matrices whose values a morphism intertwines are intertwined by it. -/
theorem intertwines_of_bracket (f : W ⟶ W')
    {X : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B}
    {X' : Module.End k W'.obj.V ⊗[k] FamilyOperators G k q B}
    (h : ∀ (U : FreeLusztigRep G k q) (z : NaturalFamily G k q B),
      EndIntertwines (f.hom.1.lTensor U.obj.V)
        (bracket (slotLeft U W) (scOp (R U W).1 * rightFactor U.obj.V X) z)
        (bracket (slotLeft U W') (scOp (R U W').1 * rightFactor U.obj.V X') z)) :
    EndIntertwines f.hom.1 X X' := by
  refine eq_of_entriesOf fun ξ => LinearMap.ext fun z => NaturalFamily.ext fun U => ?_
  have ea : ∀ Y : Module.End k W.obj.V ⊗[k] FamilyOperators G k q B,
      entriesOf (afterMap _ f.hom.1 Y) ξ =
        entriesOf Y (ξ ∘ₗ LinearMap.compRight k f.hom.1 (M := W.obj.V)) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [entriesOf_tmul]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  have eb : ∀ Y : Module.End k W'.obj.V ⊗[k] FamilyOperators G k q B,
      entriesOf (beforeMap _ f.hom.1 Y) ξ =
        entriesOf Y (ξ ∘ₗ LinearMap.lcomp k W'.obj.V f.hom.1) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [entriesOf_tmul, LinearMap.lcomp_apply']
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [ea, eb, ← contractRight_bracket, ← contractRight_bracket]
  let a := IsRMatrixFamily.element R U W
  let a' := IsRMatrixFamily.element R U W'
  set m := bracket (slotLeft U W) (rightFactor U.obj.V X) z
  set m' := bracket (slotLeft U W') (rightFactor U.obj.V X') z
  have hm : EndIntertwines (f.hom.1.lTensor U.obj.V) ((twist a).rTensor B m)
      ((twist a').rTensor B m') := by
    have h' := h U z
    rw [show (R U W).1 = endTensor k _ _ a from (LinearEquiv.apply_symm_apply _ _).symm,
      show (R U W').1 = endTensor k _ _ a' from (LinearEquiv.apply_symm_apply _ _).symm,
      bracket_sc_element, bracket_sc_element] at h'
    exact h'
  let F := f.hom.1.lTensor U.obj.V
  have e₁ : ∀ m : Module.End k (U.obj.V ⊗[k] W.obj.V) ⊗[k] B,
      afterMap B F ((twist a).rTensor B m) =
        (sandwich U.obj.V a').rTensor B (afterMap B F m) := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul S b =>
      simp [F, (lTensor_comp_twist f.hom.1 a a' (compRight_element hR U f) S 0).1]
    | add u v hu hv => simp only [map_add, hu, hv]
  have e₂ : ∀ m : Module.End k (U.obj.V ⊗[k] W'.obj.V) ⊗[k] B,
      beforeMap B F ((twist a').rTensor B m) =
        (sandwich U.obj.V a').rTensor B (beforeMap B F m) := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul S b =>
      simp [F, (lTensor_comp_twist f.hom.1 a a' (compRight_element hR U f) 0 S).2]
    | add u v hu hv => simp only [map_add, hu, hv]
  have hmm : afterMap B F m = beforeMap B F m' := by
    have hb : ∀ x : (U.obj.V ⊗[k] W.obj.V →ₗ[k] U.obj.V ⊗[k] W'.obj.V) ⊗[k] B,
        (sandwich U.obj.V (IsRMatrixFamily.dualElement R U W')).rTensor B
          ((sandwich U.obj.V a').rTensor B x) = x := fun x => by
      have h1 : twistMul (IsRMatrixFamily.dualElement R U W') a' = 1 :=
        twistMul_eq_one_symm (hR.twistMul_dualElement U W')
      rw [← LinearMap.rTensor_comp_apply,
        show sandwich U.obj.V (IsRMatrixFamily.dualElement R U W') ∘ₗ sandwich U.obj.V a' =
          LinearMap.id from LinearMap.ext fun T => by
            rw [LinearMap.comp_apply, ← sandwich_twistMul, h1, sandwich_one]; rfl,
        LinearMap.rTensor_id, LinearMap.id_apply]
    unfold EndIntertwines at hm
    rw [e₁, e₂] at hm
    rw [← hb (afterMap B F m), hm, hb]
  -- the contraction by `ξ` of both sides
  let κ := (contractSecond' U.obj.V ξ).rTensor B
  have k₁ : ∀ m : Module.End k (U.obj.V ⊗[k] W.obj.V) ⊗[k] B,
      contractRight U.obj.V B (ξ ∘ₗ LinearMap.compRight k f.hom.1 (M := W.obj.V)) m =
        κ (afterMap B F m) := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul S b =>
      simp [ChainFactorization.contractRight, κ, F, (contractSecond'_comp f.hom.1 ξ S 0).1]
    | add u v hu hv => simp only [map_add, hu, hv]
  have k₂ : ∀ m : Module.End k (U.obj.V ⊗[k] W'.obj.V) ⊗[k] B,
      contractRight U.obj.V B (ξ ∘ₗ LinearMap.lcomp k W'.obj.V f.hom.1) m =
        κ (beforeMap B F m) := fun m => by
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul S b =>
      simp [ChainFactorization.contractRight, κ, F, (contractSecond'_comp f.hom.1 ξ 0 S).2]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [k₁, k₂, hmm]

end Intertwining

section Factors

variable {k : Type*} [CommRing k] {U W W' B : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] [Ring B] [Algebra k B]

/-- Intertwining behind a further factor. -/
theorem intertwines_rightFactor_map (U : Type*) [AddCommGroup U] [Module k U] {F : W →ₗ[k] W'}
    {m : Module.End k W ⊗[k] B} {m' : Module.End k W' ⊗[k] B} (h : EndIntertwines F m m') :
    EndIntertwines (F.lTensor U) (rightFactor U m) (rightFactor U m') := by
  let Φ : (W →ₗ[k] W') ⊗[k] B →ₗ[k] (U ⊗[k] W →ₗ[k] U ⊗[k] W') ⊗[k] B :=
    TensorProduct.map (LinearMap.lTensorHom U) LinearMap.id
  have h₁ : ∀ x : Module.End k W ⊗[k] B,
      afterMap B (F.lTensor U) (rightFactor U x) = Φ (afterMap B F x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [rightFactor, Φ, LinearMap.lTensor_comp, Module.End.lTensorAlgHom]; rfl
    | add a b ha hb => simp [ha, hb]
  have h₂ : ∀ x : Module.End k W' ⊗[k] B,
      beforeMap B (F.lTensor U) (rightFactor U x) = Φ (beforeMap B F x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [rightFactor, Φ, LinearMap.lTensor_comp, Module.End.lTensorAlgHom]; rfl
    | add a b ha hb => simp [ha, hb]
  unfold EndIntertwines at *
  rw [h₁, h₂, h]

/-- A matrix of the first factor is intertwined with itself. -/
theorem intertwines_leftFactor_lTensor (F : W →ₗ[k] W') (m : Module.End k U ⊗[k] B) :
    EndIntertwines (F.lTensor U) (leftFactor W m) (leftFactor W' m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp [EndIntertwines]
  | tmul e b =>
    change (F.lTensor U ∘ₗ e.rTensor W) ⊗ₜ[k] b = (e.rTensor W' ∘ₗ F.lTensor U) ⊗ₜ[k] b
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  | add a b ha hb => unfold EndIntertwines at *; simp [ha, hb]

end Factors

end ShortProofs.CharacterVariety.Model

end
