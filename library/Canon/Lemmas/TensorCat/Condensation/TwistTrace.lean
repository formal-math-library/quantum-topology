import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim
import Canon.TensorCat.RightModule.Monoidal

/-!
# The trace of the inverse twist on a simple module that is not local

Let `A` be a commutative algebra in a braided category with a central copairing
`κ : 𝟙 ⟶ A ⊗ A` and a twist `θ` with `θ_A = 𝟙`.  An endomorphism `a` of the object of a right
module is averaged to a module map `RightMod.average κ M a`; the trace of the average is a fixed
multiple of the trace of `a`.  The loop `RightMod.encircle κ M` of `A` around `M` is a module map
too and is the average of the inverse twist followed by the twist (Kirillov–Ostrik, the
projector on the local modules).

* `TensorCat.RightMod.endScalar_ribbonTrace_inv_app_eq_zero`: over a condensable algebra the
  inverse twist has trace zero on every module that is not local and has only scalar
  endomorphisms.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory MonObj

namespace TensorCat

namespace RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A : C} [MonObj A]

/-- The copairing inserted beside a module, its first factor acting. -/
def insertAct (κ : 𝟙_ C ⟶ A ⊗ A) (M : RightMod A) : M.X ⟶ M.X ⊗ A :=
  (ρ_ M.X).inv ≫ M.X ◁ κ ≫ (α_ M.X A A).inv ≫ M.act ▷ A

/-- The average of an endomorphism of the underlying object of a module. -/
def average (κ : 𝟙_ C ⟶ A ⊗ A) (M : RightMod A) (a : M.X ⟶ M.X) : M.X ⟶ M.X :=
  insertAct κ M ≫ a ▷ A ≫ M.act

/-- Acting and then inserting the copairing is multiplying into its first factor and acting. -/
theorem act_comp_insertAct (κ : 𝟙_ C ⟶ A ⊗ A) (M : RightMod A) :
    M.act ≫ insertAct κ M =
      M.X ◁ ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (α_ M.X A A).inv ≫
        M.act ▷ A := by
  calc M.act ≫ insertAct κ M
      = 𝟙 _ ⊗≫ (M.act ▷ 𝟙_ C ≫ M.X ◁ κ) ⊗≫ M.act ▷ A := by
        rw [insertAct]; monoidal
    _ = 𝟙 _ ⊗≫ (M.X ⊗ A) ◁ κ ⊗≫ ((α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act) ▷ A := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [← M.act_mul]; monoidal

/-- Acting twice after a morphism `b` on the first factor is multiplying and acting after it. -/
theorem whiskerRight_act_act {X : C} {M : RightMod A} (b : X ⟶ M.X) :
    (b ▷ A ≫ M.act) ▷ A ≫ M.act = (α_ X A A).hom ≫ X ◁ μ[A] ≫ b ▷ A ≫ M.act := by
  rw [whisker_exchange_assoc, M.act_mul, comp_whiskerRight, Category.assoc]
  simp

/-- A central copairing makes every average a module map. -/
theorem act_comp_average {κ : 𝟙_ C ⟶ A ⊗ A}
    (hκ : (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
      (λ_ A).inv ≫ κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) (M : RightMod A) (a : M.X ⟶ M.X) :
    M.act ≫ average κ M a = average κ M a ▷ A ≫ M.act := by
  calc M.act ≫ average κ M a
      = M.X ◁ ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (α_ M.X A A).inv ≫
          M.act ▷ A ≫ a ▷ A ≫ M.act := by
        rw [average, reassoc_of% act_comp_insertAct κ M]
    _ = 𝟙 _ ⊗≫ M.X ◁ κ ▷ A ⊗≫
          ((α_ (M.X ⊗ A) A A).hom ≫ (M.X ⊗ A) ◁ μ[A] ≫ (M.act ≫ a) ▷ A ≫ M.act) := by
        rw [hκ]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ κ ▷ A ⊗≫ (((M.act ≫ a) ▷ A ≫ M.act) ▷ A ≫ M.act) := by
        rw [← whiskerRight_act_act]
    _ = _ := by
        rw [average, insertAct]; monoidal

/-- Inserting the copairing and acting is its value on the unit. -/
theorem average_id [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {κ : 𝟙_ C ⟶ A ⊗ A} {d : k} (hd : κ ≫ μ[A] = d • η[A])
    (M : RightMod A) : average κ M (𝟙 M.X) = d • 𝟙 M.X := by
  calc average κ M (𝟙 M.X)
      = (ρ_ M.X).inv ≫ M.X ◁ κ ≫ (α_ M.X A A).inv ≫ M.act ▷ A ≫ M.act := by
        simp [average, insertAct]
    _ = (ρ_ M.X).inv ≫ M.X ◁ (κ ≫ μ[A]) ≫ M.act := by
        rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, M.act_mul]
    _ = d • 𝟙 M.X := by
        rw [hd, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, M.act_one, Linear.comp_smul,
          Iso.inv_hom_id]

variable [BraidedCategory C]

/-- The loop of the algebra around a module. -/
def encircle (κ : 𝟙_ C ⟶ A ⊗ A) (M : RightMod A) : M.X ⟶ M.X :=
  insertAct κ M ≫ (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act

variable [IsCommMonObj A]

/-- The loop with its copairing crossed first. -/
theorem encircle_eq (κ : 𝟙_ C ⟶ A ⊗ A) (M : RightMod A) :
    encircle κ M = (ρ_ M.X).inv ≫ M.X ◁ (κ ≫ (β_ A A).hom) ≫ (α_ M.X A A).inv ≫
      ((β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act) ▷ A ≫ M.act := by
  calc encircle κ M
      = (ρ_ M.X).inv ≫ M.X ◁ κ ≫ (α_ M.X A A).inv ≫ (β_ (M.X ⊗ A) A).hom ≫
          (β_ A (M.X ⊗ A)).hom ≫ M.act ▷ A ≫ M.act := by
        simp only [encircle, insertAct, Category.assoc]
        rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc]
    _ = 𝟙 _ ⊗≫ M.X ◁ (κ ≫ (β_ A A).hom) ⊗≫ ((β_ M.X A).hom ≫ (β_ A M.X).hom) ▷ A ⊗≫
          M.X ◁ (β_ A A).hom ⊗≫ (M.act ▷ A ≫ M.act) := by
        rw [braiding_tensor_left_hom, braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (κ ≫ (β_ A A).hom) ⊗≫ ((β_ M.X A).hom ≫ (β_ A M.X).hom) ▷ A ⊗≫
          M.X ◁ ((β_ A A).hom ≫ μ[A]) ⊗≫ M.act := by
        rw [show M.act ▷ A ≫ M.act = (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act by
          rw [M.act_mul, Iso.hom_inv_id_assoc]]
        monoidal
    _ = _ := by
        rw [IsCommMonObj.mul_comm]
        rw [show ((β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act) ▷ A ≫ M.act =
          ((β_ M.X A).hom ≫ (β_ A M.X).hom) ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act by
          rw [M.act_mul]; simp]
        monoidal

/-- Braiding the product of `a` with the first factor past the second is crossing `κ` and
multiplying its second factor by `a`. -/
theorem comp_braiding_eq (κ : 𝟙_ C ⟶ A ⊗ A) :
    ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (β_ A A).hom =
      (λ_ A).inv ≫ (κ ≫ (β_ A A).hom) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
  calc ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (β_ A A).hom
      = 𝟙 _ ⊗≫ A ◁ κ ⊗≫ ((β_ (A ⊗ A) A).hom ≫ A ◁ μ[A]) := by
        rw [← braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ κ ⊗≫ A ◁ (β_ A A).hom ⊗≫ (β_ A A).hom ▷ A ⊗≫
          A ◁ ((β_ A A).hom ≫ μ[A]) := by
        rw [braiding_tensor_left_hom, IsCommMonObj.mul_comm]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ (κ ≫ (β_ A A).hom) ≫ (β_ A (A ⊗ A)).hom) ⊗≫ A ◁ μ[A] := by
        rw [braiding_tensor_right_hom]; monoidal
    _ = _ := by
        rw [braiding_naturality_right]
        simp only [braiding_tensorUnit_right]
        monoidal

/-- The loop of a commutative algebra around a module is a module map. -/
theorem act_comp_encircle (κ : 𝟙_ C ⟶ A ⊗ A) (M : RightMod A) :
    M.act ≫ encircle κ M = encircle κ M ▷ A ≫ M.act := by
  calc M.act ≫ encircle κ M
      = M.X ◁ ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (α_ M.X A A).inv ≫
          (β_ (M.X ⊗ A) A).hom ≫ (β_ A (M.X ⊗ A)).hom ≫ M.act ▷ A ≫ M.act := by
        rw [encircle, reassoc_of% act_comp_insertAct κ M, braiding_naturality_left_assoc,
          braiding_naturality_right_assoc]
    _ = M.X ◁ (((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (β_ A A).hom) ≫
          (α_ M.X A A).inv ≫ ((β_ M.X A).hom ≫ (β_ A M.X).hom) ▷ A ≫ (α_ M.X A A).hom ≫
          M.X ◁ ((β_ A A).hom ≫ μ[A]) ≫ M.act := by
        rw [braiding_tensor_left_hom, braiding_tensor_right_hom,
          show M.act ▷ A ≫ M.act = (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act by
            rw [M.act_mul, Iso.hom_inv_id_assoc]]
        monoidal
    _ = 𝟙 _ ⊗≫ M.X ◁ (κ ≫ (β_ A A).hom) ▷ A ⊗≫
          ((α_ (M.X ⊗ A) A A).hom ≫ (M.X ⊗ A) ◁ μ[A] ≫
            ((β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act) ▷ A ≫ M.act) := by
        rw [comp_braiding_eq, IsCommMonObj.mul_comm,
          show ((β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act) ▷ A ≫ M.act =
            ((β_ M.X A).hom ≫ (β_ A M.X).hom) ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act by
            rw [M.act_mul]; simp]
        monoidal
    _ = _ := by
        rw [← whiskerRight_act_act, encircle_eq]; monoidal

omit [IsCommMonObj A] in
/-- For a twist that is trivial on the algebra, the inverse twist followed by the action is the
loop of `A` followed by the action and the inverse twist. -/
theorem inv_app_whiskerRight_act {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)
    (M : RightMod A) :
    θ.inv.app M.X ▷ A ≫ M.act =
      (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act ≫ θ.inv.app M.X := by
  have h : M.act ≫ θ.hom.app M.X =
      (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ θ.hom.app M.X ▷ A ≫ M.act := by
    have h1 : M.act ≫ θ.hom.app M.X = θ.hom.app (M.X ⊗ A) ≫ M.act := θ.hom.naturality M.act
    rw [h1, hθ M.X A, hA]
    erw [tensorHom_id]
    simp
  rw [← cancel_mono (θ.hom.app M.X)]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app, Category.comp_id, h]
  erw [braiding_naturality_left_assoc, braiding_naturality_right_assoc,
    ← comp_whiskerRight_assoc]
  erw [Iso.inv_hom_id_app, id_whiskerRight, Category.id_comp]
  rfl

omit [IsCommMonObj A] in
/-- A module on which the twist is a module map is local. -/
theorem isLocal_of_act_comp_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (hA : θ.hom.app A = 𝟙 A)
    (M : RightMod A) (h : M.act ≫ θ.inv.app M.X = θ.inv.app M.X ▷ A ≫ M.act) :
    isLocal A M := by
  rw [inv_app_whiskerRight_act hθ hA] at h
  show (β_ M.X A).hom ≫ (β_ A M.X).hom ≫ M.act = M.act
  rw [← cancel_mono (θ.inv.app M.X)]
  simpa using h.symm

section Trace

variable [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [IsCommMonObj A] [IsFusion k C] in
/-- Over a connected algebra the trace of an average is a fixed multiple of the trace. -/
theorem exists_forall_ribbonTrace_average (hA : IsCondensable k A) (hθ : IsTwist θ)
    {κ : 𝟙_ C ⟶ A ⊗ A} :
    ∃ c : k, ∀ (M : RightMod A) (a : M.X ⟶ M.X),
      ribbonTrace θ (average κ M a) = c • ribbonTrace θ a := by
  let _ := twistedPairing θ A
  let Δ : A ⟶ A ⊗ A := (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A
  obtain ⟨c, hc⟩ :=
    hA.exists_smul_one_eq (Pivotal.rightPartialTrace A (Aᘁ : C) ((λ_ A).hom ≫ Δ))
  refine ⟨c, fun M a => ?_⟩
  have hg : M.act ≫ insertAct κ M = (ρ_ M.X).inv ▷ A ≫
      ((α_ M.X (𝟙_ C) A).hom ≫ M.X ◁ ((λ_ A).hom ≫ Δ) ≫ (α_ M.X A A).inv) ≫ M.act ▷ A := by
    rw [act_comp_insertAct]; simp only [Δ]; monoidal
  have hp : Pivotal.rightPartialTrace A (Aᘁ : C) (M.act ≫ insertAct κ M) = c • 𝟙 M.X := by
    rw [hg, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right,
      Pivotal.rightPartialTrace_whiskerLeft, ← hc, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, M.act_one, Linear.comp_smul, Iso.inv_hom_id]
  rw [average, ribbonTrace_comm, Category.assoc,
    ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ, Pivotal.rightPartialTrace_comp_left, hp,
    Linear.comp_smul, Category.comp_id, ribbonTrace_smul]

/-- **The inverse twist has trace zero on a simple module that is not local.** -/
theorem endScalar_ribbonTrace_inv_app_eq_zero (hA : IsCondensable k A) (hθ : IsTwist θ)
    (hθA : θ.hom.app A = 𝟙 A) (M : RightMod A)
    (hM : ∀ f : M ⟶ M, ∃ c : k, f.1 = c • 𝟙 M.X) (hloc : ¬ isLocal A M) :
    endScalar k (ribbonTrace θ (θ.inv.app M.X)) = 0 := by
  have hU := IsTensor.unit_end (k := k) (C := C)
  obtain ⟨e, he⟩ := hA.exists_counit
  obtain ⟨κ, d, hd, hκμ, hκ, hzig⟩ := hA.exists_copairing he
  obtain ⟨c, hc⟩ := exists_forall_ribbonTrace_average hA hθ (κ := κ)
  -- the multiple is the dimension of the algebra
  have hc0 : c ≠ 0 := by
    intro h0
    have h := hc (unit A) (𝟙 (unit A).X)
    rw [average_id hκμ, h0, zero_smul] at h
    erw [ribbonTrace_smul] at h
    have hd0 := congrArg (endScalar k) h
    erw [endScalar_smul hU, endScalar_zero] at hd0
    exact (mul_ne_zero hd (hA.ribbonScalarDim_ne_zero hθA)) hd0
  -- the average of the inverse twist is the loop followed by the inverse twist
  have hav : average κ M (θ.inv.app M.X) = encircle κ M ≫ θ.inv.app M.X := by
    rw [average, inv_app_whiskerRight_act hθ hθA, encircle]
    simp
  obtain ⟨l, hl⟩ := hM ⟨encircle κ M ≫ θ.inv.app M.X, by
    rw [← hav]; exact act_comp_average hκ M _⟩
  obtain ⟨q, hq⟩ := hM ⟨encircle κ M, act_comp_encircle κ M⟩
  -- unless the loop vanishes, the twist is a module map and the module is local
  have hl0 : l = 0 ∨ q = 0 := by
    by_contra h
    obtain ⟨hl', hq'⟩ := not_or.1 h
    have h1 : q • θ.inv.app M.X = l • 𝟙 M.X := by
      change encircle κ M ≫ θ.inv.app M.X = l • 𝟙 M.X at hl
      change encircle κ M = q • 𝟙 M.X at hq
      rw [hq, Linear.smul_comp] at hl
      erw [Category.id_comp] at hl
      exact hl
    have h2 : θ.inv.app M.X = (q⁻¹ * l) • 𝟙 M.X := by
      rw [← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hq', one_smul]
    refine hloc (isLocal_of_act_comp_twist hθ hθA M ?_)
    rw [h2]
    erw [Linear.comp_smul, Category.comp_id, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp]
  have hz : average κ M (θ.inv.app M.X) = 0 := by
    rw [hav]
    rcases hl0 with h | h
    · have := hl
      simp only [h, zero_smul] at this
      exact this
    · change encircle κ M = q • 𝟙 M.X at hq
      rw [hq, h, zero_smul, zero_comp]
  have h := congrArg (endScalar k) (hc M (θ.inv.app M.X))
  rw [hz, ribbonTrace_zero, endScalar_zero, endScalar_smul hU] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hc0

end Trace

end RightMod

end TensorCat
