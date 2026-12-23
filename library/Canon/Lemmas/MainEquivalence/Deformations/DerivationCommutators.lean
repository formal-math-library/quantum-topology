import Canon.Lemmas.MainEquivalence.Deformations.CommutingOperators
import Canon.Lemmas.MainEquivalence.Deformations.NaturalDerivation

/-!
# Commutators of natural derivations

The commutator of two natural derivations with coefficients in `L` and `L'` is a natural derivation
with coefficients in `L' ⊗ L`.  If all natural derivations come from one, with coefficients in `Q`,
and there are no maps from the image of `Q` to `L' ⊗ L`, then all commutators vanish.

## Main definitions and results

* `SatakeTheory.MainEquivalence.operatorCommutator`: commutators of operators with coefficients.
* `SatakeTheory.MainEquivalence.operatorCommutator_leibniz`: the Leibniz rule.
* `SatakeTheory.MainEquivalence.NaturalDerivation.commutator`
* `SatakeTheory.MainEquivalence.coefficientsCommute_of_forall_eq_zero`
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Braided

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  {M N L L' : C}

/-- **The commutator** of two operators with coefficients. -/
def operatorCommutator (x : N ⟶ N ⊗ L) (y : N ⟶ N ⊗ L') : N ⟶ N ⊗ L' ⊗ L :=
  x ≫ y ▷ L ≫ (α_ _ _ _).hom - y ≫ x ▷ L' ≫ (α_ _ _ _).hom ≫ N ◁ (β_ L L').hom

/-- Operators commute if their commutator is zero. -/
theorem operatorCommutator_eq_zero_iff {x : N ⟶ N ⊗ L} {y : N ⟶ N ⊗ L'} :
    operatorCommutator x y = 0 ↔ OperatorsCommute x y := by
  rw [operatorCommutator, sub_eq_zero, ← cancel_mono (α_ N L' L).inv]
  simp [OperatorsCommute]

/-- Commutators are natural. -/
theorem comp_operatorCommutator {f : M ⟶ N} {x₀ : M ⟶ M ⊗ L} {y₀ : M ⟶ M ⊗ L'} {x : N ⟶ N ⊗ L}
    {y : N ⟶ N ⊗ L'} (hx : f ≫ x = x₀ ≫ f ▷ L) (hy : f ≫ y = y₀ ≫ f ▷ L') :
    f ≫ operatorCommutator x y = operatorCommutator x₀ y₀ ≫ f ▷ (L' ⊗ L) := by
  rw [operatorCommutator, operatorCommutator, Preadditive.comp_sub, Preadditive.sub_comp,
    reassoc_of% hx, reassoc_of% hy, ← comp_whiskerRight_assoc, hy, ← comp_whiskerRight_assoc, hx]
  simp only [assoc, comp_whiskerRight, associator_naturality_left, associator_naturality_left_assoc,
    whisker_exchange]

/-- Commutators on the second factor. -/
theorem operatorCommutator_leibnizRight [MonoidalPreadditive C] (x : N ⟶ N ⊗ L)
    (y : N ⟶ N ⊗ L') : operatorCommutator (leibnizRight (𝟙 M) x) (leibnizRight (𝟙 M) y) =
      leibnizRight (𝟙 M) (operatorCommutator x y) := by
  have h (f f' : N ⟶ N ⊗ L' ⊗ L) : M ◁ (f - f') = M ◁ f - M ◁ f' := (tensorLeft M).map_sub
  simp only [operatorCommutator, leibnizRight_id, h, Preadditive.sub_comp]
  simp

end Braided

section Symmetric

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  [MonoidalPreadditive C] {M N L L' : C}

/-- **The Leibniz rule** for commutators. -/
theorem operatorCommutator_leibniz (x : M ⟶ M ⊗ L) (x' : N ⟶ N ⊗ L) (y : M ⟶ M ⊗ L')
    (y' : N ⟶ N ⊗ L') :
    operatorCommutator (leibniz (𝟙 M) x (𝟙 N) x') (leibniz (𝟙 M) y (𝟙 N) y') =
      leibniz (𝟙 M) (operatorCommutator x y) (𝟙 N) (operatorCommutator x' y') := by
  have hl (x₁ x₂ : M ⊗ N ⟶ (M ⊗ N) ⊗ L) (y : M ⊗ N ⟶ (M ⊗ N) ⊗ L') :
      operatorCommutator (x₁ + x₂) y = operatorCommutator x₁ y + operatorCommutator x₂ y := by
    simp only [operatorCommutator, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight]
    abel
  have hr (x : M ⊗ N ⟶ (M ⊗ N) ⊗ L) (y₁ y₂ : M ⊗ N ⟶ (M ⊗ N) ⊗ L') :
      operatorCommutator x (y₁ + y₂) = operatorCommutator x y₁ + operatorCommutator x y₂ := by
    simp only [operatorCommutator, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight]
    abel
  have h₁ := operatorCommutator_eq_zero_iff.2 (operatorsCommute_leibnizLeft_leibnizRight x y')
  have h₂ := operatorCommutator_eq_zero_iff.2 (operatorsCommute_leibnizLeft_leibnizRight y x').symm
  have h₃ : operatorCommutator (leibnizLeft x (𝟙 N)) (leibnizLeft y (𝟙 N)) =
      leibnizLeft (operatorCommutator x y) (𝟙 N) := by
    have e {l : C} (z : M ⟶ M ⊗ l) : (β_ M N).hom ≫ leibnizRight (𝟙 N) z =
        leibnizLeft z (𝟙 N) ≫ (β_ M N).hom ▷ l := by
      rw [leibnizLeft_id_eq]
      simp
    rw [← cancel_mono ((β_ M N).hom ▷ (L' ⊗ L)), ← comp_operatorCommutator (e x) (e y),
      operatorCommutator_leibnizRight, e]
  rw [leibniz, leibniz, hl, hr, hr, h₁, h₂, h₃, operatorCommutator_leibnizRight, leibniz, add_zero,
    zero_add]

end Symmetric

section Derivations

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory A] [MonoidalCategory C]
  [SymmetricCategory C] [Preadditive C] [MonoidalPreadditive C] {W : A ⥤ C}

/-- **The commutator** of two natural derivations. -/
def NaturalDerivation.commutator [W.Monoidal] {L L' : C} (D : NaturalDerivation W L)
    (D' : NaturalDerivation W L') : NaturalDerivation W (L' ⊗ L) where
  app V := operatorCommutator (D.app V) (D'.app V)
  naturality f := comp_operatorCommutator (D.naturality f) (D'.naturality f)
  tensor V M := by
    rw [comp_operatorCommutator (D.tensor V M) (D'.tensor V M), operatorCommutator_leibniz]

variable [BraidedCategory A] [Preadditive A] [W.Braided] [W.Additive]

/-- The natural derivation of a functor that comes from one of the identity functor. -/
def NaturalDerivation.push {Q : A} (w : NaturalDerivation (𝟭 A) Q) {L : C} (a : W.obj Q ⟶ L) :
    NaturalDerivation W L where
  app V := withCoefficients W (w.app V) a
  naturality f := by
    rw [map_comp_withCoefficients, withCoefficients_comp_whiskerRight]
    exact congrArg (fun f ↦ withCoefficients W f a) (w.naturality f)
  tensor V M := by
    rw [w.app_tensor, withCoefficients_leibniz, Functor.Monoidal.μ_δ_assoc]

end Derivations

/-- **Coefficients commute where there are no maps to their tensor product**: commutators of natural
derivations come from such maps. -/
theorem coefficientsCommute_of_forall_eq_zero (k : Type*) [Field k] [IsAlgClosed k] {A C : Type*}
    [Category* A] [Category* C] [Abelian A] [Linear k A] [TensorCat.IsSemisimple A]
    [∀ X Y : A, Module.Finite k (X ⟶ Y)] [MonoidalCategory A] [BraidedCategory A]
    [MonoidalPreadditive A] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
    [MonoidalPreadditive C] {W : A ⥤ C} [W.Braided] [W.Additive]
    (hA : ∀ M : A, ∃ M', Nonempty (ExactPairing M M')) {Q V₀ V₀' : A} [ExactPairing V₀ V₀']
    {w : NaturalDerivation (𝟭 A) Q} {j : Q ⟶ V₀' ⊗ V₀}
    (h : ∀ (S : A) (θ : NaturalDerivation (𝟭 A) S) (V : A),
      θ.app V = w.app V ≫ V ◁ (j ≫ (tensorLeftHomEquiv V₀ V₀ V₀' S).symm (θ.app V₀)))
    {L L' : C} (hL : ∀ a : W.obj Q ⟶ L' ⊗ L, a = 0) (κ : W.obj Q ⟶ L) (κ' : W.obj Q ⟶ L') (V : A) :
    CoefficientsCommute W (w.app V) κ κ' := by
  obtain ⟨a, ha⟩ := ((w.push κ).commutator (w.push κ')).exists_eq_withCoefficients (k := k) hA h
  refine operatorCommutator_eq_zero_iff.1 ((ha V).trans ?_)
  rw [hL a]
  simp [withCoefficients]

end SatakeTheory.MainEquivalence
