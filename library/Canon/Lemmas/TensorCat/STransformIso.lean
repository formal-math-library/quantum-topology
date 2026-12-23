/-
The S-transformation of the integral of a factorizable ribbon category is invertible.
-/
import Canon.Lemmas.TensorCat.FactorizableAntipode
import Canon.TensorCat.CoendSTransform

/-!
# The S-transformation of the integral

For an element `a` of the coend put `S_a(y) = ω(y, a₁) a₂`; then `ω(x, S_a y) = ω(x y, a)`.
Twisting `a` twists the result, so the loop formula of the twisted integral gives
`ω(x, N S_Λ y) = δ₊ ω(N⁻¹ x, N⁻¹ y)`, which is non-degenerate.  Hence `S_Λ` is invertible,
`ω(Λ, Λ) = δ₊ δ₋`, and this is not zero.

* `TensorCat.IsDualCoend.pairing_contract`: `ω(x, S_a y) = ω(x y, a)`.
* `TensorCat.IsDualCoend.contract_twist`: `S_{N a} = N S_a`.
* `TensorCat.IsDualCoend.pairing_contract_integral`: the loop formula for two strands.
* `TensorCat.IsDualCoend.isIso_contract_integral`: `S_Λ` is invertible.
* `TensorCat.IsDualCoend.pairing_integral_self`: `ω(Λ, Λ) = δ₊ δ₋`.
* `TensorCat.IsCoendMonodromy.sTransformMinus_eq`, `TensorCat.isIso_sTransformMinus`: the same
  for `S_-(Λ)`.
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F}
  {m : F ⊗ F ⟶ F} {γ : F ⟶ F} {e : F ⟶ 𝟙_ C} {N : F ≅ F} {Λ : 𝟙_ C ⟶ F}

/-- Pairing with `ω(y, a₁) a₂` is pairing the product with `a`. -/
theorem IsLegFamily.pairing_contract (hi : IsLegFamily i)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) (hm : IsLegMul i m)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) (a : 𝟙_ C ⟶ F) :
    F ◁ ((ρ_ F).inv ≫ F ◁ (a ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω =
      m ≫ (ρ_ F).inv ≫ F ◁ a ≫ ω := by
  calc _ = 𝟙 _ ⊗≫ (F ⊗ F) ◁ a ≫ (α_ F F F).hom ≫
        F ◁ (F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω := by monoidal
    _ = 𝟙 _ ⊗≫ ((F ⊗ F) ◁ a ≫ m ▷ F) ≫ ω := by
        rw [← hi.pairing_mul hω hm hΔ, Category.assoc]
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Pairing with `ω(y, a₁) a₂` is pairing the product with `a`. -/
theorem IsDualCoend.pairing_contract (hF : IsDualCoend (𝟭 C) F i)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsDualCoendMul (𝟭 C) hF m)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) (a : 𝟙_ C ⟶ F) :
    F ◁ ((ρ_ F).inv ≫ F ◁ (a ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω =
      m ≫ (ρ_ F).inv ≫ F ◁ a ≫ ω :=
  hF.isLegFamily.pairing_contract hω hm.isLegMul hΔ a

omit [BraidedCategory C] in
/-- The twist passes to the second factor of the coproduct. -/
theorem IsLegFamily.twist_comp_comul (hi : IsLegFamily i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) :
    N.hom ≫ Δ = Δ ≫ F ◁ N.hom := by
  refine hi.hom_ext fun X => ?_
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hN' : ∀ X : C, i X ≫ N.hom = t X ▷ (ᘁX : C) ≫ i X := fun X => by
    subst ht; exact hN X
  rw [reassoc_of% hN' X, hΔ, reassoc_of% hΔ X, ← id_tensorHom F N.hom, tensorHom_comp_tensorHom,
    Category.comp_id, hN' X]
  calc t X ▷ (ᘁX : C) ≫ coendComulLeg X ≫ (i X ⊗ₘ i X)
      = 𝟙 _ ⊗≫ (t X ▷ 𝟙_ C ≫ X ◁ η_ (ᘁX : C) X) ▷ (ᘁX : C) ⊗≫ (i X ⊗ₘ i X) := by
        simp only [coendComulLeg]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η_ (ᘁX : C) X) ▷ (ᘁX : C) ⊗≫
          ((t X ▷ (ᘁX : C) ≫ i X) ⊗ₘ i X) := by
        rw [← whisker_exchange]
        simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ (η_ (ᘁX : C) X ≫ (ᘁ(t X)) ▷ X)) ▷ (ᘁX : C) ⊗≫ (i X ⊗ₘ i X) := by
        rw [hi.dinatural (t X)]
        simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
        monoidal
    _ = _ := by
        rw [coevaluation_comp_leftAdjointMate]
        simp only [coendComulLeg, MonoidalCategory.tensorHom_def',
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal

omit [BraidedCategory C] in
/-- The twist of the coend passes to the second factor of the coproduct. -/
theorem IsDualCoend.twist_comp_comul (hF : IsDualCoend (𝟭 C) F i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) :
    N.hom ≫ Δ = Δ ≫ F ◁ N.hom :=
  hF.isLegFamily.twist_comp_comul hΔ hN

omit [BraidedCategory C] in
/-- Twisting the element twists its S-transformation. -/
theorem IsLegFamily.contract_twist (hi : IsLegFamily i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) (a : 𝟙_ C ⟶ F) :
    (ρ_ F).inv ≫ F ◁ ((a ≫ N.hom) ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom =
      ((ρ_ F).inv ≫ F ◁ (a ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ N.hom := by
  rw [Category.assoc a, hi.twist_comp_comul hΔ hN]
  calc _ = 𝟙 _ ⊗≫ F ◁ (a ≫ Δ) ⊗≫ ((F ⊗ F) ◁ N.hom ≫ ω ▷ F) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [BraidedCategory C] in
/-- Twisting the element twists its S-transformation. -/
theorem IsDualCoend.contract_twist (hF : IsDualCoend (𝟭 C) F i)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) (a : 𝟙_ C ⟶ F) :
    (ρ_ F).inv ≫ F ◁ ((a ≫ N.hom) ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom =
      ((ρ_ F).inv ≫ F ◁ (a ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ N.hom :=
  hF.isLegFamily.contract_twist hΔ hN a

/-- The loop formula of the twisted integral for two strands:
`ω(x, N S_Λ y) = δ₊ ω(N⁻¹ x, N⁻¹ y)`. -/
theorem IsLegFamily.pairing_contract_integral (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsLegMul i m)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
    (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    F ◁ (((ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ N.hom) ≫ ω =
      (N.inv ⊗ₘ N.inv) ≫ ω ≫ Λ ≫ N.hom ≫ e := by
  rw [← hi.contract_twist hΔ hN, hi.pairing_contract hω hm hΔ,
    hi.loop_twist hθ hω hm he hγ hN hΛ, ← Category.assoc N.inv, ← Category.assoc m,
    hi.mul_comp_inv_twist hθ hω hm he hN', Category.assoc]

/-- The loop formula of the twisted integral for two strands:
`ω(x, N S_Λ y) = δ₊ ω(N⁻¹ x, N⁻¹ y)`. -/
theorem IsDualCoend.pairing_contract_integral (hF : IsDualCoend (𝟭 C) F i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsDualCoendMul (𝟭 C) hF m)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
    (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    F ◁ (((ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ N.hom) ≫ ω =
      (N.inv ⊗ₘ N.inv) ≫ ω ≫ Λ ≫ N.hom ≫ e :=
  hF.isLegFamily.pairing_contract_integral hθ hω hm.isLegMul hΔ he (fun X => hγ.2 X) hN hN' hΛ

/-- The pairing of the integral with itself is `δ₊ δ₋`. -/
theorem IsLegFamily.pairing_integral_self (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsLegMul i m)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
    (hnd : IsNondegeneratePairing ω)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
    (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    Λ ≫ (λ_ F).inv ≫ Λ ▷ F ≫ ω = (Λ ≫ N.inv ≫ e) ≫ Λ ≫ N.hom ≫ e := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  let c : 𝟙_ C ⟶ 𝟙_ C ⊗ (ᘁ(𝟙_ C) : C) :=
    η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom ≫ (λ_ _).inv
  have hu : coendUnit (𝟭 C) i = c ≫ i (𝟙_ C) := by simp [coendUnit, c]
  have huN : coendUnit (𝟭 C) i ≫ N.hom = coendUnit (𝟭 C) i := by
    obtain ⟨t, ht⟩ : ∃ t : 𝟙_ C ⟶ 𝟙_ C, t = θ.hom.app (𝟙_ C) := ⟨_, rfl⟩
    have h1 : t = 𝟙 _ := ht.trans hθ.1.app_tensorUnit
    have h2 : i (𝟙_ C) ≫ N.hom = t ▷ (ᘁ(𝟙_ C) : C) ≫ i (𝟙_ C) := by subst ht; exact hN _
    rw [hu, Category.assoc, h2, h1, id_whiskerRight, Category.id_comp]
  have hS : Λ ≫ (ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom =
      (Λ ≫ (λ_ F).inv ≫ Λ ▷ F ≫ ω) ≫ coendUnit (𝟭 C) i := by
    rw [Category.assoc Λ, ← hi.pairing_cointegral hΔ hω hnd hm he hΛ]
    calc _ = 𝟙 _ ⊗≫ (Λ ▷ 𝟙_ C ≫ F ◁ (Λ ≫ Δ)) ⊗≫ ω ▷ F ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have h := congrArg (fun x => F ◁ Λ ≫ x)
    (hi.pairing_contract_integral hθ hω hm hΔ he hγ hN hN' hΛ)
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc Λ, hS, Category.assoc,
    huN, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.tensorHom_def',
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
    ← cancel_epi (ρ_ F).inv, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← rightUnitor_inv_naturality_assoc,
    reassoc_of% hi.loop_inv_twist hθ hω hm he hN' hΛ, Iso.inv_hom_id_assoc] at h
  -- evaluate at the unit of the coend
  have hue : coendUnit (𝟭 C) i ≫ e = 𝟙 _ := by
    calc coendUnit (𝟭 C) i ≫ e = c ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) := by rw [hu, Category.assoc, he]
      _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ _ _ _).inv ≫
            ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ≫ (λ_ _).hom := by
          simp only [c, unitors_equal]; monoidal
      _ = 𝟙 _ := by rw [ExactPairing.coevaluation_evaluation]; simp
  have h' := congrArg (fun x => coendUnit (𝟭 C) i ≫ x) h
  simp only [reassoc_of% hue] at h'
  calc Λ ≫ (λ_ F).inv ≫ Λ ▷ F ≫ ω
      = coendUnit (𝟭 C) i ≫ (ρ_ F).inv ≫ F ◁ (Λ ≫ (λ_ F).inv ≫ Λ ▷ F ≫ ω) ≫
          F ◁ coendUnit (𝟭 C) i ≫ ω := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          MonoidalCategory.whiskerRight_id_assoc, hi.pairing_unit hω he, hue]
        simp [unitors_equal, unitors_inv_equal]
    _ = _ := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, h']
        simp

/-- The pairing of the integral with itself is `δ₊ δ₋`. -/
theorem IsDualCoend.pairing_integral_self (hF : IsDualCoend (𝟭 C) F i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hm : IsDualCoendMul (𝟭 C) hF m)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
    (hnd : IsNondegeneratePairing ω)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
    (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) :
    Λ ≫ (λ_ F).inv ≫ Λ ▷ F ≫ ω = (Λ ≫ N.inv ≫ e) ≫ Λ ≫ N.hom ≫ e :=
  hF.isLegFamily.pairing_integral_self hθ hω hm.isLegMul hΔ he (fun X => hγ.2 X) hnd hN hN' hΛ

section Invertible

variable (k : Type w) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Simple (𝟙_ C)] [FiniteDimensional k (F ⟶ F)]

include k in
omit [MonoidalLinear k C] in
/-- The S-transformation of a nonzero integral is invertible when the pairing is
non-degenerate. -/
theorem IsLegFamily.isIso_contract_integral (hi : IsLegFamily i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) (hm : IsLegMul i m)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
    (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hΛ0 : Λ ≠ 0) :
    IsIso ((ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) := by
  have hd := hi.integral_comp_twist_ne_zero hθ hω hnd hγ hm he hN hΛ hΛ0
  have := isIso_of_hom_simple hd
  set S := (ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom
  have hS : F ◁ (S ≫ N.hom) ≫ ω = (N.inv ⊗ₘ N.inv) ≫ ω ≫ Λ ≫ N.hom ≫ e :=
    hi.pairing_contract_integral hθ hω hm hΔ he hγ hN hN' hΛ
  have hmono : ∀ (a : F ⟶ F), a ≫ S = 0 → a = 0 := by
    intro a ha
    have h1 : F ◁ a ≫ F ◁ (S ≫ N.hom) ≫ ω = 0 := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% ha]; simp
    rw [hS, MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc] at h1
    rw [← cancel_mono N.inv, zero_comp]
    refine hnd.hom_ext_right ?_
    have h2 := (cancel_mono (Λ ≫ N.hom ≫ e)).1 (show (N.inv ▷ F ≫ F ◁ (a ≫ N.inv) ≫ ω) ≫ _ =
      0 ≫ (Λ ≫ N.hom ≫ e) by simpa only [Category.assoc, zero_comp] using h1)
    simpa only [MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero] using
      (cancel_epi (N.inv ▷ F)).1 (h2.trans comp_zero.symm)
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective (f := Linear.rightComp k F S)).1
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 hmono)) (𝟙 F)
  refine ⟨⟨b, ?_, hb⟩⟩
  refine sub_eq_zero.1 (hmono _ ?_)
  change b ≫ S = 𝟙 F at hb
  rw [Preadditive.sub_comp, Category.assoc, hb, Category.comp_id, Category.id_comp, sub_self]

include k in
omit [MonoidalLinear k C] in
/-- The S-transformation of a nonzero integral is invertible when the pairing is
non-degenerate. -/
theorem IsDualCoend.isIso_contract_integral (hF : IsDualCoend (𝟭 C) F i) (hθ : IsRibbon θ)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) (hm : IsDualCoendMul (𝟭 C) hF m)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (hγ : IsDualCoendAntipode (𝟭 C) F i γ)
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hΛ0 : Λ ≠ 0) :
    IsIso ((ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) := by
  obtain ⟨N, hN, hN'⟩ := hF.exists_twistAuto θ
  exact hF.isLegFamily.isIso_contract_integral k hθ hω hnd hm.isLegMul hΔ he (fun X => hγ.2 X)
    hN hN' hΛ hΛ0

end Invertible

/-- The counit after the monodromy is the contraction of the coproduct by the pairing. -/
theorem IsCoendMonodromy.sTransformMinus_eq {Ω : F ⊗ F ≅ F ⊗ F}
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω.hom) (hε : IsCoendCounit (𝟭 C) F i e)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) (a : 𝟙_ C ⟶ F) :
    sTransformMinus (𝟭 C) hε hΩ a =
      (ρ_ F).inv ≫ F ◁ (a ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom := by
  have he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  have key : Ω.hom ≫ e ▷ F ≫ (λ_ F).hom =
      F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom := by
    refine hΩ.2.1 _ _ fun L M => ?_
    have hR : (i L ⊗ₘ i M) ≫ F ◁ Δ ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom =
        ((L ⊗ (ᘁL : C)) ◁ coendComulLeg M ≫ (α_ _ _ _).inv ≫
          coendPairingTangle L M ▷ (M ⊗ (ᘁM : C)) ≫ (λ_ _).hom) ≫ i M := by
      have e1 : (i L ⊗ₘ i M) ≫ F ◁ Δ = (L ⊗ (ᘁL : C)) ◁ coendComulLeg M ≫
          (i L ⊗ₘ (i M ⊗ₘ i M)) := by
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          hΔ, Category.comp_id, Category.id_comp]
      rw [reassoc_of% e1, MonoidalCategory.associator_inv_naturality_assoc, ← tensorHom_id ω F,
        tensorHom_comp_tensorHom_assoc, Category.comp_id, hω, MonoidalCategory.tensorHom_def,
        Category.assoc, leftUnitor_naturality]
      simp only [Category.assoc]
    rw [hR, coendComulLeg_comp_tangle, reassoc_of% hΩ.2.2 L M]
    have hL : (i L ⊗ₘ i M) ≫ e ▷ F ≫ (λ_ F).hom =
        ε_ (ᘁL : C) L ▷ (M ⊗ (ᘁM : C)) ≫ (λ_ _).hom ≫ i M := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, he, Category.comp_id,
        MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
    rw [hL]
    simp only [onTensor, Functor.id_map, Functor.id_obj, Functor.LaxMonoidal.id_μ,
      Functor.OplaxMonoidal.id_δ, Category.id_comp, Category.comp_id]
    monoidal
  rw [sTransformMinus, key, MonoidalCategory.whiskerLeft_comp_assoc]

end TensorCat

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

variable (k : Type v) [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsTensor k C]
  [IsFiniteAbelian k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}

include k in
omit [IsAlgClosed k] in
/-- `S_-(Λ)` is invertible for a nonzero integral of a ribbon finite tensor category with
non-degenerate pairing. -/
theorem isIso_sTransformMinus (hθ : IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i) {Δ : F ⟶ F ⊗ F}
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) {m : F ⊗ F ⟶ F} (hm : IsDualCoendMul (𝟭 C) hF m)
    {e : F ⟶ 𝟙_ C} (hε : IsCoendCounit (𝟭 C) F i e) {Ω : F ⊗ F ≅ F ⊗ F}
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω.hom) {γ : F ⟶ F}
    (hγ : IsDualCoendAntipode (𝟭 C) F i γ) {Λ : 𝟙_ C ⟶ F}
    (hΛ : (ρ_ F).inv ≫ F ◁ Λ ≫ m = e ≫ Λ) (hΛ0 : Λ ≠ 0) :
    IsIso (sTransformMinus (𝟭 C) hε hΩ Λ) := by
  have := isFiniteTensorCategory_of_isTensor k C
  have := simple_tensorUnit_of_isTensor k C
  have : FiniteDimensional k (F ⟶ F) := IsFiniteAbelian.finiteDimensional_hom (k := k) _ _
  rw [hΩ.sTransformMinus_eq hε hω hΔ]
  exact hF.isIso_contract_integral k hθ hω hnd hm hΔ (fun X => by simpa using hε.2 X) hγ hΛ hΛ0

end TensorCat
