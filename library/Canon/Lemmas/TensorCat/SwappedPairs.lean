import Canon.Lemmas.TensorCat.SignAlgebra
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels

/-!
# The pairs with exchanged coordinates

The functions on two points, with the involution exchanging them, are a Frobenius algebra among
representations of the group with two elements. It is symmetric for the trivial twist, and for
the parity every invariant form for which it is symmetric vanishes.
-/

noncomputable section

namespace TensorCat.SwappedPairs

open CategoryTheory MonoidalCategory MonObj ComonObj Frobenius
open scoped TensorProduct

/-- The shift of the two coordinates by an element of the group. -/
def shift (g : Multiplicative (ZMod 2)) : Fin 2 := g.toAdd

theorem shift_one : shift 1 = 0 := rfl

theorem shift_mul (g h : Multiplicative (ZMod 2)) : shift (g * h) = shift g + shift h := rfl

/-- The exchange of the two coordinates. -/
def exchange : Multiplicative (ZMod 2) →* End (FGModuleCat.of ℂ (Fin 2 → ℂ)) where
  toFun g := FGModuleCat.ofHom (LinearMap.funLeft ℂ ℂ (fun i : Fin 2 => i + shift g))
  map_one' := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
    change v (i + shift 1) = v i
    rw [shift_one, add_zero]
  map_mul' g h := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => ?_)
    change v (i + shift (g * h)) = v (i + shift g + shift h)
    rw [shift_mul, add_assoc]

/-- The pairs with their coordinates exchanged. -/
abbrev obj : SVec.Rep where
  V := FGModuleCat.of ℂ (Fin 2 → ℂ)
  ρ := exchange

/-- The algebra of the pairs. -/
abbrev base : FrobeniusObj (FGModuleCat.of ℂ (Fin 2 → ℂ)) :=
  FGModuleCat.weightedFrobenius ℂ fun _ => 1

/-- The unit. -/
def one : 𝟙_ SVec.Rep ⟶ obj where
  hom := @MonObj.one _ _ _ _ base.toMonObj
  comm g := by
    refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    ext i
    rfl

/-- The product. -/
def mul : obj ⊗ obj ⟶ obj where
  hom := @MonObj.mul _ _ _ _ base.toMonObj
  comm g := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun a b => funext fun i => ?_)
    rfl

/-- The form. -/
def counit : obj ⟶ 𝟙_ SVec.Rep where
  hom := @ComonObj.counit _ _ _ _ base.toComonObj
  comm g := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) (fun i => v (i + shift g)) =
      weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) v
    simp only [weightedForm_apply, Units.val_one, _root_.one_mul]
    exact Fintype.sum_equiv (Equiv.addRight (shift g)) _ _ fun i => rfl

/-- The coproduct. -/
def comul : obj ⟶ obj ⊗ obj where
  hom := @ComonObj.comul _ _ _ _ base.toComonObj
  comm g := by
    refine FGModuleCat.hom_ext ((Pi.basisFun ℂ (Fin 2)).ext fun i => ?_)
    rw [Pi.basisFun_apply]
    have key : ∀ j : Fin 2, (weightedCoalgebra ℂ fun _ : Fin 2 => (1 : ℂˣ)).comul
        (Pi.single j 1) = (Pi.single j (1 : ℂ) : Fin 2 → ℂ) ⊗ₜ[ℂ] Pi.single j 1 := fun j => by
      simp [weightedCoalgebra_comul_single]
    have hex : (fun l : Fin 2 => (Pi.single i (1 : ℂ) : Fin 2 → ℂ) (l + shift g)) =
        Pi.single (i - shift g) 1 := by
      funext l
      simp [Pi.single_apply, eq_sub_iff_add_eq]
    change (weightedCoalgebra ℂ fun _ : Fin 2 => (1 : ℂˣ)).comul
        (fun l : Fin 2 => (Pi.single i (1 : ℂ) : Fin 2 → ℂ) (l + shift g)) =
      TensorProduct.map (LinearMap.funLeft ℂ ℂ fun l : Fin 2 => l + shift g)
        (LinearMap.funLeft ℂ ℂ fun l : Fin 2 => l + shift g)
        ((weightedCoalgebra ℂ fun _ : Fin 2 => (1 : ℂˣ)).comul (Pi.single i 1))
    rw [hex, key, key, TensorProduct.map_tmul]
    exact congrArg₂ (· ⊗ₜ[ℂ] ·) hex.symm hex.symm

/-- The Frobenius algebra of the exchanged pairs. -/
@[instance_reducible]
def frobenius : FrobeniusObj obj where
  one := one
  mul := mul
  one_mul := by
    apply Action.Hom.ext
    simp only [Action.comp_hom, Action.whiskerRight_hom, Action.leftUnitor_hom_hom]
    exact @MonObj.one_mul _ _ _ _ base.toMonObj
  mul_one := by
    apply Action.Hom.ext
    simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.rightUnitor_hom_hom]
    exact @MonObj.mul_one _ _ _ _ base.toMonObj
  mul_assoc := by
    apply Action.Hom.ext
    simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
      Action.associator_hom_hom]
    exact @MonObj.mul_assoc _ _ _ _ base.toMonObj
  counit := counit
  comul := comul
  counit_comul := Action.Hom.ext base.toComonObj.counit_comul
  comul_counit := Action.Hom.ext base.toComonObj.comul_counit
  comul_assoc := Action.Hom.ext base.toComonObj.comul_assoc
  mul_comul := by
    apply Action.Hom.ext
    simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
      Action.associator_hom_hom]
    exact @FrobeniusObj.mul_comul _ _ _ _ base
  mul_comul' := by
    apply Action.Hom.ext
    simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
      Action.associator_inv_hom]
    exact @FrobeniusObj.mul_comul' _ _ _ _ base

attribute [local instance] frobenius

theorem comul_mul : Δ[obj] ≫ μ[obj] = 𝟙 obj := by
  refine Action.Hom.ext (FGModuleCat.hom_ext ((Pi.basisFun ℂ (Fin 2)).ext fun i => ?_))
  rw [Pi.basisFun_apply]
  change LinearMap.mul' ℂ (Fin 2 → ℂ)
      ((weightedCoalgebra ℂ fun _ : Fin 2 => (1 : ℂˣ)).comul (Pi.single i 1)) = Pi.single i 1
  simp [weightedCoalgebra_comul_single, ← Pi.single_mul]

/-- For the trivial twist the exchanged pairs are symmetric. -/
theorem isSymmetric_refl : IsSymmetricAlgebra obj (Iso.refl _) ε[obj] := by
  rw [SymmetricFrobeniusModels.isSymmetricAlgebra_iff_pairing]
  simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight]
  refine Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_))
  exact congrArg (weightedForm ℂ fun _ : Fin 2 => (1 : ℂˣ)) (mul_comm b a)

/-- For the parity an invariant symmetric form on the exchanged pairs vanishes. -/
theorem form_eq_zero (f : obj ⟶ 𝟙_ SVec.Rep)
    (h : (β_ obj obj).hom ≫ SignAlgebra.parityTwist.hom.app obj ▷ obj ≫ μ[obj] ≫ f =
      μ[obj] ≫ f) : f = 0 := by
  have e : ∀ a b : Fin 2 → ℂ, f.hom.hom.hom ((fun l => b (l + 1)) * a) = f.hom.hom.hom (a * b) :=
    fun a b => congrArg (fun t : obj ⊗ obj ⟶ 𝟙_ SVec.Rep => t.hom.hom.hom (a ⊗ₜ[ℂ] b)) h
  have inv : ∀ v : Fin 2 → ℂ, f.hom.hom.hom (fun l => v (l + 1)) = f.hom.hom.hom v := fun v =>
    congrArg (fun t : FGModuleCat.of ℂ (Fin 2 → ℂ) ⟶ 𝟙_ (FGModuleCat ℂ) => t.hom.hom v)
      (f.comm (Multiplicative.ofAdd 1))
  have h0 : f.hom.hom.hom (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) = 0 := by
    have := e (Pi.single 0 1) (Pi.single 0 1)
    rw [← Pi.single_mul, _root_.one_mul] at this
    rw [← this]
    refine Eq.trans (congrArg _ ?_) (map_zero _)
    funext l
    fin_cases l <;> simp [Pi.single_apply] <;> rfl
  refine Action.Hom.ext (FGModuleCat.hom_ext ((Pi.basisFun ℂ (Fin 2)).ext fun i => ?_))
  rw [Pi.basisFun_apply]
  fin_cases i
  · exact h0
  · refine ((congrArg _ ?_).trans (inv _)).trans h0
    funext l
    fin_cases l <;> simp

theorem not_isZero : ¬ Limits.IsZero obj := fun hz => by
  have h := congrArg (fun t : obj ⟶ obj => (t.hom.hom.hom (fun _ => (1 : ℂ)) : Fin 2 → ℂ) 0)
    ((Limits.IsZero.iff_id_eq_zero _).1 hz)
  exact one_ne_zero (α := ℂ) h

/-- The pivotal structure of the parity. -/
@[instance_reducible]
noncomputable def parityPivotal : PivotalCategoryB SVec.Rep :=
  twistPivotal SignAlgebra.parityTwist SignAlgebra.isRibbon_parityTwist.1

/-- The pivotal structure of the trivial twist. -/
@[instance_reducible]
noncomputable def trivialPivotal : PivotalCategoryB SVec.Rep :=
  twistPivotal (Iso.refl _) (isRibbon_refl_of_symmetric (C := SVec.Rep)).1

end TensorCat.SwappedPairs

end
