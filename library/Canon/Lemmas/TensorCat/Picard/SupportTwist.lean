/-
A family of isomorphisms that has every property of an associativity isomorphism but naturality.
-/
import Canon.Lemmas.TensorCat.SquareAction
import Canon.TensorCat.TC.Adjunction
import Canon.TensorCat.TC.Vect
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Associators rescaled by a function of the object

For a bimodule category `M` and a scalar `c x` on each of its objects the family
`c x • αₗ a b x` respects both balancings and both outer actions as soon as `c` is unchanged by
the two actions on objects that stay nonzero. It need not be natural.

* `TensorCat.SupportTwist.twist`: the family, with its four laws.
* `TensorCat.SupportTwist.pairs`: pairs of vector spaces, and
  `TensorCat.SupportTwist.scalar`, the sign that tells whether the first entry vanishes.
* `TensorCat.SupportTwist.not_natural`: that family is not natural.
-/

noncomputable section

namespace TensorCat.SupportTwist

open CategoryTheory CategoryTheory.Limits MonoidalCategory BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C C)
  (c : M.carrier → kˣ)

/-- The associator of the action, multiplied by the scalar of the object acted on. -/
def twist (a b : C.carrier) (x : M.carrier) : (a ⊗ b) ⊙ₗ x ≅ a ⊙ₗ (b ⊙ₗ x) where
  hom := (c x : k) • (αₗ a b x).hom
  inv := ((c x)⁻¹ : kˣ) • (αₗ a b x).inv
  hom_inv_id := by simp [Units.smul_def, Linear.smul_comp, Linear.comp_smul, smul_smul]
  inv_hom_id := by simp [Units.smul_def, Linear.smul_comp, Linear.comp_smul, smul_smul]

variable {M c}

/-- The left action commutes with scalars. -/
theorem actionHomRight_smul (a : C.carrier) {x y : M.carrier} (r : k) (f : x ⟶ y) :
    a ⊴ₗ (r • f) = r • a ⊴ₗ f :=
  (M.leftAction_bilinear.1 a).2.1.map_smul f r

/-- The right action commutes with scalars. -/
theorem actionHomLeft_smul (d : C.carrier) {x y : M.carrier} (r : k) (f : x ⟶ y) :
    (r • f) ⊵ᵣ d = r • f ⊵ᵣ d :=
  (M.rightAction_bilinear.1 d).2.1.map_smul f r

/-- On an object that vanishes or has the same scalar the scalar may be exchanged. -/
theorem twist_hom_eq (a b : C.carrier) {x y : M.carrier} (h : IsZero y ∨ c y = c x) :
    (twist M c a b y).hom = (c x : k) • (αₗ a b y).hom := by
  rcases h with h | h
  · have : ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj (a ⊗ b)).Additive :=
      (M.leftAction_bilinear.1 (a ⊗ b)).1
    exact (((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj (a ⊗ b)).map_isZero h)
      |>.eq_of_src _ _
  · simp only [twist, h]

/-- It carries the first balancing over. -/
theorem twist_balancing_left (a β b : C.carrier) (x : M.carrier) :
    (α_ a β b).hom ⊵ₗ x ≫ (twist M c a (β ⊗ b) x).hom ≫ a ⊴ₗ (αₗ β b x).hom =
      (twist M c (a ⊗ β) b x).hom ≫ (αₗ a β (b ⊙ₗ x)).hom := by
  simp [twist, Linear.smul_comp, Linear.comp_smul, MonoidalLeftAction.associator_actionHom]

/-- It carries the second balancing over. -/
theorem twist_balancing_right (hl : ∀ (γ : C.carrier) (x : M.carrier), IsZero (γ ⊙ₗ x : M.carrier) ∨ c (γ ⊙ₗ x) = c x)
    (a b γ : C.carrier) (x : M.carrier) :
    (α_ a b γ).inv ⊵ₗ x ≫ (αₗ (a ⊗ b) γ x).hom ≫ (twist M c a b (γ ⊙ₗ x)).hom =
      (twist M c a (b ⊗ γ) x).hom ≫ a ⊴ₗ (αₗ b γ x).hom := by
  rw [twist_hom_eq a b (hl γ x)]
  simp only [twist, Linear.smul_comp, Linear.comp_smul]
  rw [← MonoidalLeftAction.associator_actionHom,
    MonoidalLeftAction.inv_hom_actionHomLeft_assoc]

/-- It commutes with the left action. -/
theorem twist_left (α a b : C.carrier) (x : M.carrier) :
    (α_ α a b).hom ⊵ₗ x ≫ (αₗ α (a ⊗ b) x).hom ≫ α ⊴ₗ (twist M c a b x).hom =
      (twist M c (α ⊗ a) b x).hom ≫ (αₗ α a (b ⊙ₗ x)).hom := by
  simp only [twist, actionHomRight_smul, Linear.smul_comp, Linear.comp_smul]
  rw [MonoidalLeftAction.associator_actionHom]

/-- It commutes with the right action. -/
theorem twist_right (hr : ∀ (x : M.carrier) (d : C.carrier), IsZero (x ⊙ᵣ d : M.carrier) ∨ c (x ⊙ᵣ d) = c x)
    (a b : C.carrier) (x : M.carrier) (d : C.carrier) :
    (middleAssocIso (a ⊗ b) x d).inv ≫ (twist M c a b x).hom ⊵ᵣ d =
      (twist M c a b (x ⊙ᵣ d)).hom ≫ a ⊴ₗ (middleAssocIso b x d).inv ≫
        (middleAssocIso a (b ⊙ₗ x) d).inv := by
  rw [twist_hom_eq a b (hr x d)]
  simp only [twist, actionHomLeft_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, ← pentagon_left]
  simp [← MonoidalLeftAction.actionHomRight_comp_assoc]

section Pairs

attribute [local instance] Square.preadditive Square.linear Square.leftAction Square.rightAction
  Square.bimodule

/-- Pairs of vector spaces, with the componentwise tensor product from both sides. -/
abbrev pairs : FinBimodCat ℚ (FinTensorCat.vect ℚ) (FinTensorCat.vect ℚ) :=
  { bimodule := @Square.bimodule (FinTensorCat.vect ℚ).carrier _ _ (FinTensorCat.vect ℚ).carrier
      _ _ (FinTensorCat.vect ℚ).carrier _ _ _ (regularBimoduleCategory _)
    carrier := (FinTensorCat.vect ℚ).carrier × (FinTensorCat.vect ℚ).carrier
    isFiniteAbelian := Square.isFiniteAbelian (k := ℚ) (M := (FinTensorCat.vect ℚ).carrier)
    leftAction_bilinear := Square.isRightExactBilinear_leftAction ℚ _ _
      (FinBimodCat.regular (FinTensorCat.vect ℚ)).leftAction_bilinear
    rightAction_bilinear := Square.isRightExactBilinear_rightAction ℚ _ _
      (FinBimodCat.regular (FinTensorCat.vect ℚ)).rightAction_bilinear }

open Classical in
/-- `-1` on pairs whose first entry vanishes, `1` on the others. -/
def scalar (x : pairs.carrier) : ℚˣ :=
  if IsZero x.1 then -1 else 1

/-- A tensor product of vector spaces vanishes only if a factor does. -/
theorem isZero_or_isZero_of_isZero_tensor {X Y : FGModuleCat ℚ} (h : IsZero (X ⊗ Y)) :
    IsZero X ∨ IsZero Y := by
  have key : ∀ Z : FGModuleCat ℚ, IsZero Z ↔ Module.finrank ℚ Z = 0 := fun Z => by
    rw [Module.finrank_zero_iff]
    constructor
    · intro hz
      refine ⟨fun p q => ?_⟩
      have e := congrArg (fun f => f p) ((IsZero.iff_id_eq_zero _).1 hz)
      have e' := congrArg (fun f => f q) ((IsZero.iff_id_eq_zero _).1 hz)
      exact e.trans e'.symm
    · intro _
      rw [IsZero.iff_id_eq_zero]
      apply FGModuleCat.hom_ext
      exact LinearMap.ext fun p => Subsingleton.elim _ _
  rw [key, key]
  rw [key] at h
  have e : Module.finrank ℚ (TensorProduct ℚ X Y) = 0 := h
  rwa [Module.finrank_tensorProduct, Nat.mul_eq_zero] at e

/-- The sign is unchanged by the actions on pairs that stay nonzero. -/
theorem scalar_eq (γ : (FinTensorCat.vect ℚ).carrier) (x y : pairs.carrier)
    (h₁ : y.1 = γ ⊗ x.1 ∨ y.1 = x.1 ⊗ γ) (h₀ : IsZero γ → IsZero y) :
    IsZero y ∨ scalar y = scalar x := by
  classical
  by_cases hγ : IsZero γ
  · exact Or.inl (h₀ hγ)
  · refine Or.inr ?_
    have hiff : IsZero y.1 ↔ IsZero x.1 := by
      constructor
      · intro hy
        rcases h₁ with e | e <;> rw [e] at hy <;>
          rcases isZero_or_isZero_of_isZero_tensor hy with q | q <;>
          first | exact q | exact absurd q hγ
      · intro hx
        rcases h₁ with e | e <;> rw [e]
        · exact Functor.map_isZero (tensorLeft γ) hx
        · exact Functor.map_isZero (tensorRight γ) hx
    simp only [scalar, hiff]

theorem scalar_left (γ : (FinTensorCat.vect ℚ).carrier) (x : pairs.carrier) :
    IsZero (γ ⊙ₗ x : pairs.carrier) ∨ scalar (γ ⊙ₗ x) = scalar x := by
  refine scalar_eq γ x _ (Or.inl rfl) fun h => ?_
  have : ((MonoidalLeftAction.curriedAction _ pairs.carrier).flip.obj x).Additive :=
    (pairs.leftAction_bilinear.2 x).1
  exact ((MonoidalLeftAction.curriedAction _ pairs.carrier).flip.obj x).map_isZero h

theorem scalar_right (x : pairs.carrier) (d : (FinTensorCat.vect ℚ).carrier) :
    IsZero (x ⊙ᵣ d : pairs.carrier) ∨ scalar (x ⊙ᵣ d) = scalar x := by
  refine scalar_eq d x _ (Or.inr rfl) fun h => ?_
  have : ((MonoidalRightAction.curriedAction _ pairs.carrier).flip.obj x).Additive :=
    (pairs.rightAction_bilinear.2 x).1
  exact ((MonoidalRightAction.curriedAction _ pairs.carrier).flip.obj x).map_isZero h

/-- **The family is not natural**: it has two signs on the two ends of `(0, k) ⟶ (k, k)`. -/
theorem not_natural :
    ¬ ∀ (a b : (FinTensorCat.vect ℚ).carrier) {x x' : pairs.carrier} (h : x ⟶ x'),
      (a ⊗ b) ⊴ₗ h ≫ (twist pairs scalar a b x').hom =
        (twist pairs scalar a b x).hom ≫ a ⊴ₗ b ⊴ₗ h := by
  classical
  intro H
  let V := (FinTensorCat.vect ℚ).carrier
  let I : V := 𝟙_ V
  let Z : V := FGModuleCat.of ℚ PUnit
  have hI : ¬ IsZero I := @Simple.not_isZero _ _ _ _ (fgModuleCat_simple_field (k := ℚ))
  have hZ : IsZero Z := by
    rw [IsZero.iff_id_eq_zero]
    apply FGModuleCat.hom_ext
    exact LinearMap.ext fun p => Subsingleton.elim (α := PUnit) _ _
  let h : ((Z, I) : pairs.carrier) ⟶ (I, I) := (0, 𝟙 I)
  have h₁ : scalar (Z, I) = -1 := if_pos hZ
  have h₂ : scalar (I, I) = 1 := if_neg hI
  have e := congrArg Prod.snd (H I I h)
  simp only [twist, h₁, h₂] at e
  change (I ⊗ I) ◁ 𝟙 I ≫ ((1 : ℚ) • (α_ I I I).hom) =
    ((-1 : ℚ) • (α_ I I I).hom) ≫ I ◁ (I ◁ 𝟙 I) at e
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, one_smul,
    neg_smul] at e
  have h0 : (α_ I I I).hom = 0 := by
    have h2 := eq_neg_iff_add_eq_zero.1 e
    rw [← two_smul ℚ] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hz : IsZero ((I ⊗ I) ⊗ I) := (IsZero.iff_id_eq_zero _).2 (by
    rw [← (α_ I I I).hom_inv_id, h0, Limits.zero_comp])
  exact hI (hz.of_iso ((ρ_ _ ≪≫ ρ_ _).symm))

end Pairs

end TensorCat.SupportTwist

end
