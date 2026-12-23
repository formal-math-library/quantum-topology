/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.OblomkovRozansky.Convolution

/-!
# Associativity of the convolution

Both ways of bracketing the convolution of three factorizations of the potential of `𝒳_2` are, by
base change and the projection formula, the iterated derived quotient of one product of three
pullbacks to `𝒳_4` by the two middle copies of `B`, taken in the two orders; the exchange of the
two quotients gives the associator, a map with constant coefficients, natural in all three factors.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.associatorConstant`: the associator.
* `OblomkovRozansky.natural_associatorConstant`: it is natural.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open MatrixFactorization.EquivariantFactorization (tensorObj tensorHom ofPotentialEqObj)

namespace MatrixFactorization.BorelSpace

variable {n ℓ ℓ' ℓ'' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The composite of two maps of spaces. -/
def Morphism.comp {S'' : BorelSpace G R₀ n ℓ''} {S' : BorelSpace G R₀ n ℓ'}
    {S : BorelSpace G R₀ n ℓ} (ψ : Morphism S'' S') (φ : Morphism S' S) : Morphism S'' S where
  toFun z := φ.toFun (ψ.toFun z)
  copies := φ.copies.trans ψ.copies
  regular a ha := ψ.regular _ (φ.regular a ha)
  map_smul h z := by rw [ψ.map_smul, φ.map_smul]; rfl

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky

variable (n : ℕ)

/-- The square that pulls the left factor of an iterated convolution back to `𝒳_4`. -/
def baseChangeLeft : BorelSpace.BaseChange (forgetCopy n 3 1) (proj13 n) where
  base := proj12 n
  total := (forgetCopy n 3 3).toMorphism
  fibreMap := Equiv.refl _
  equiv_total z := Prod.ext
    (ConfigPoint.ext rfl (funext fun j => by fin_cases j <;> rfl)
      (funext fun j => by fin_cases j <;> rfl))
    (Subtype.ext (ConfigPoint.ext rfl (funext fun j => by fin_cases j; rfl)
      (funext fun j => by fin_cases j; rfl)))
  copies_outer k := by fin_cases k <;> rfl
  copies_inner := rfl
  fibre_smul _ _ := rfl
  fibre_ring _ := Iff.rfl

/-- The square that pulls the right factor of an iterated convolution back to `𝒳_4`. -/
def baseChangeRight : BorelSpace.BaseChange (forgetCopy n 3 2) (proj13 n) where
  base := proj23 n
  total := (forgetCopy n 3 0).toMorphism
  fibreMap := Equiv.refl _
  equiv_total z := Prod.ext
    (ConfigPoint.ext rfl (funext fun j => by fin_cases j <;> rfl)
      (funext fun j => by fin_cases j <;> rfl))
    (Subtype.ext (ConfigPoint.ext rfl (funext fun j => by fin_cases j; rfl)
      (funext fun j => by fin_cases j; rfl)))
  copies_outer k := by fin_cases k <;> rfl
  copies_inner := rfl
  fibre_smul _ _ := rfl
  fibre_ring _ := Iff.rfl

/-- The two orders of forgetting the middle copies of `𝒳_4`. -/
def middleExchange :
    BorelSpace.PushExchange (proj13 n) (forgetCopy n 3 1) (proj13 n) (forgetCopy n 3 2) where
  outerEquiv := Equiv.refl _
  innerEquiv := Equiv.refl _
  equiv_symm x a b := ConfigPoint.ext rfl (funext fun j => by fin_cases j <;> rfl)
    (funext fun j => by fin_cases j <;> rfl)
  copy_outer := rfl
  copy_inner := rfl
  copies j := by fin_cases j <;> rfl
  outer_smul _ _ := rfl
  inner_smul _ _ := rfl
  outer_ring _ := Iff.rfl
  inner_ring _ := Iff.rfl

/-- The projection `𝒳_4 → 𝒳_2` to the first two copies. -/
abbrev pairFirst : BorelSpace.Morphism (configurationSpace n 4) (configurationSpace n 2) :=
  (forgetCopy n 3 3).toMorphism.comp (proj12 n)

/-- The projection `𝒳_4 → 𝒳_2` to the middle two copies. -/
abbrev pairMiddle : BorelSpace.Morphism (configurationSpace n 4) (configurationSpace n 2) :=
  (forgetCopy n 3 3).toMorphism.comp (proj23 n)

/-- The projection `𝒳_4 → 𝒳_2` to the last two copies. -/
abbrev pairLast : BorelSpace.Morphism (configurationSpace n 4) (configurationSpace n 2) :=
  (forgetCopy n 3 1).toMorphism.comp (proj23 n)

variable {n}

theorem pairMiddle_toFun (z : (configurationSpace n 4).Point) :
    (pairMiddle n).toFun z = (proj12 n).toFun ((forgetCopy n 3 0).toMorphism.toFun z) :=
  ConfigPoint.ext rfl (funext fun j => by fin_cases j <;> rfl)
    (funext fun j => by fin_cases j <;> rfl)

theorem pairLast_toFun (z : (configurationSpace n 4).Point) :
    (pairLast n).toFun z = (proj23 n).toFun ((forgetCopy n 3 0).toMorphism.toFun z) :=
  ConfigPoint.ext rfl (funext fun j => by fin_cases j <;> rfl)
    (funext fun j => by fin_cases j <;> rfl)

theorem pairFirst_toFun (z : (configurationSpace n 4).Point) :
    (pairFirst n).toFun z = (proj12 n).toFun ((forgetCopy n 3 2).toMorphism.toFun z) :=
  ConfigPoint.ext rfl (funext fun j => by fin_cases j <;> rfl)
    (funext fun j => by fin_cases j <;> rfl)

theorem pairMiddle_copies (i : Fin 2) :
    (pairMiddle n).copies i = (forgetCopy n 3 0).toMorphism.copies ((proj12 n).copies i) := by
  fin_cases i <;> rfl

theorem pairLast_copies (i : Fin 2) :
    (pairLast n).copies i = (forgetCopy n 3 0).toMorphism.copies ((proj23 n).copies i) := by
  fin_cases i <;> rfl

theorem pairFirst_copies (i : Fin 2) :
    (pairFirst n).copies i = (forgetCopy n 3 2).toMorphism.copies ((proj12 n).copies i) := by
  fin_cases i <;> rfl

theorem potential_tripleLeft (z : (configurationSpace n 4).Point) :
    potential n ((pairFirst n).toFun z) + potential n ((pairMiddle n).toFun z) +
        potential n ((pairLast n).toFun z) =
      potential n ((proj13 n).toMorphism.toFun ((forgetCopy n 3 1).toMorphism.toFun z)) :=
  (congrArg (· + _) ((potential_proj_add n _).trans
    ((baseChangeLeft n).potential_total (F := potential n) z))).trans (potential_proj_add n _)

theorem potential_tripleRight (z : (configurationSpace n 4).Point) :
    potential n ((pairFirst n).toFun z) +
        (potential n ((pairMiddle n).toFun z) + potential n ((pairLast n).toFun z)) =
      potential n ((proj13 n).toMorphism.toFun ((forgetCopy n 3 2).toMorphism.toFun z)) :=
  ((add_assoc _ _ _).symm.trans (potential_tripleLeft z)).trans
    ((middleExchange n).potential_exchange (F := potential n) z)

variable (X Y Z : MixedFactorization (configurationSpace n 2) (potential n))

/-- The product of the three pullbacks, bracketed to the left. -/
abbrev tripleLeft : MixedFactorization (configurationSpace n 4) fun z =>
    (fun a => potential n ((proj13 n).toMorphism.toFun a))
      ((forgetCopy n 3 1).toMorphism.toFun z) :=
  ofPotentialEqObj potential_tripleLeft (tensorObj (tensorObj ((pairFirst n).pullbackObj X)
    ((pairMiddle n).pullbackObj Y)) ((pairLast n).pullbackObj Z))

/-- The product of the three pullbacks, bracketed to the right. -/
abbrev tripleRight : MixedFactorization (configurationSpace n 4) fun z =>
    (fun a => potential n ((proj13 n).toMorphism.toFun a))
      ((forgetCopy n 3 2).toMorphism.toFun z) :=
  ofPotentialEqObj potential_tripleRight (tensorObj ((pairFirst n).pullbackObj X)
    (tensorObj ((pairMiddle n).pullbackObj Y) ((pairLast n).pullbackObj Z)))

/-- The left convolution, pulled back to `𝒳_4`, is the product of the two pullbacks. -/
def pullKernelLeft : ConstantIso ((baseChangeLeft n).pullbackTotal (convolutionKernel X Y))
    (tensorObj ((pairFirst n).pullbackObj X) ((pairMiddle n).pullbackObj Y)) :=
  (ConstantIso.ofPotentialEq _ _).trans
    (((ConstantIso.ofPotentialEq _ _).pullback (baseChangeLeft n).total).trans
      ((ConstantIso.pullbackTensor ((proj12 n).pullbackObj X) ((proj23 n).pullbackObj Y)
        (baseChangeLeft n).total).trans
        ((ConstantIso.pullbackPullback X (baseChangeLeft n).total (proj12 n) (pairFirst n)
          (fun _ => rfl) fun _ => rfl).tensor
          (ConstantIso.pullbackPullback Y (baseChangeLeft n).total (proj23 n) (pairMiddle n)
            (fun _ => rfl) fun _ => rfl))))

/-- The right convolution, pulled back to `𝒳_4`, is the product of the two pullbacks. -/
def pullKernelRight : ConstantIso ((baseChangeRight n).pullbackTotal (convolutionKernel Y Z))
    (tensorObj ((pairMiddle n).pullbackObj Y) ((pairLast n).pullbackObj Z)) :=
  (ConstantIso.ofPotentialEq _ _).trans
    (((ConstantIso.ofPotentialEq _ _).pullback (baseChangeRight n).total).trans
      ((ConstantIso.pullbackTensor ((proj12 n).pullbackObj Y) ((proj23 n).pullbackObj Z)
        (baseChangeRight n).total).trans
        ((ConstantIso.pullbackPullback Y (baseChangeRight n).total (proj12 n) (pairMiddle n)
          pairMiddle_toFun pairMiddle_copies).tensor
          (ConstantIso.pullbackPullback Z (baseChangeRight n).total (proj23 n) (pairLast n)
            pairLast_toFun pairLast_copies))))

/-- The integrand of the left bracketing is the product of the three pullbacks. -/
def leftTriple : ConstantIso
    ((forgetCopy n 3 1).tensorPull (F := fun x => potential n ((proj12 n).toFun x))
      ((baseChangeLeft n).pullbackTotal (convolutionKernel X Y)) ((proj23 n).pullbackObj Z))
    (tripleLeft X Y Z) :=
  (ConstantIso.ofPotentialEq _ _).trans
    (((pullKernelLeft X Y).tensor (ConstantIso.pullbackPullback Z (forgetCopy n 3 1).toMorphism
      (proj23 n) (pairLast n) (fun _ => rfl) fun _ => rfl)).trans
        (ConstantIso.ofPotentialEq _ potential_tripleLeft).symm)

/-- The integrand of the right bracketing is the product of the three pullbacks. -/
def rightTriple : ConstantIso
    ((forgetCopy n 3 2).pullTensor (F := fun x => potential n ((proj23 n).toFun x))
      ((baseChangeRight n).pullbackTotal (convolutionKernel Y Z)) ((proj12 n).pullbackObj X))
    (tripleRight X Y Z) :=
  (ConstantIso.ofPotentialEq _ _).trans
    (((ConstantIso.pullbackPullback X (forgetCopy n 3 2).toMorphism (proj12 n) (pairFirst n)
      pairFirst_toFun pairFirst_copies).tensor (pullKernelRight Y Z)).trans
        (ConstantIso.ofPotentialEq _ potential_tripleRight).symm)

/-- The kernel of the left bracketing is the quotient of the triple product by one copy. -/
def leftKernel : ConstantIso (convolutionKernel (convolutionObj X Y) Z)
    ((forgetCopy n 3 1).pushObj (F := fun a => potential n ((proj13 n).toMorphism.toFun a))
      (tripleLeft X Y Z)) :=
  (ConstantIso.ofPotentialEq _ _).trans
    ((((baseChangeLeft n).constantIso (convolutionKernel X Y)).tensor
      (ConstantIso.refl ((proj23 n).pullbackObj Z))).trans
      (((forgetCopy n 3 1).tensorPushIso (F := fun x => potential n ((proj12 n).toFun x))
          ((baseChangeLeft n).pullbackTotal (convolutionKernel X Y))
          ((proj23 n).pullbackObj Z)).trans
        ((forgetCopy n 3 1).pushConstantIso (leftTriple X Y Z))))

/-- The kernel of the right bracketing is the quotient of the triple product by one copy. -/
def rightKernel : ConstantIso (convolutionKernel X (convolutionObj Y Z))
    ((forgetCopy n 3 2).pushObj (F := fun a => potential n ((proj13 n).toMorphism.toFun a))
      (tripleRight X Y Z)) :=
  (ConstantIso.ofPotentialEq _ _).trans
    (((ConstantIso.refl ((proj12 n).pullbackObj X)).tensor
      ((baseChangeRight n).constantIso (convolutionKernel Y Z))).trans
      (((forgetCopy n 3 2).pushTensorIso (F := fun x => potential n ((proj23 n).toFun x))
          ((baseChangeRight n).pullbackTotal (convolutionKernel Y Z))
          ((proj12 n).pullbackObj X)).trans
        ((forgetCopy n 3 2).pushConstantIso (rightTriple X Y Z))))

/-- The left product over the exchanged potential is the right one. -/
def tripleAssoc : ConstantIso
    ((middleExchange n).exchangeObj (F := potential n) (tripleLeft X Y Z)) (tripleRight X Y Z) :=
  (ConstantIso.ofPotentialEq _ _).trans ((ConstantIso.ofPotentialEq _ potential_tripleLeft).trans
    ((ConstantIso.assoc _ _ _).trans (ConstantIso.ofPotentialEq _ potential_tripleRight).symm))

/-- **The associator of the convolution.** -/
def associatorConstant : ConstantIso (convolutionObj (convolutionObj X Y) Z)
    (convolutionObj X (convolutionObj Y Z)) :=
  ((proj13 n).pushConstantIso (leftKernel X Y Z)).trans
    (((middleExchange n).constantIso (tripleLeft X Y Z)).trans
      (((proj13 n).pushConstantIso (F := potential n) (F₁ := potential n)
        ((forgetCopy n 3 2).pushConstantIso (F := fun a => potential n ((proj13 n).toMorphism.toFun
            a))
          (F₁ := fun a => potential n ((proj13 n).toMorphism.toFun a))
          (tripleAssoc X Y Z))).trans
        ((proj13 n).pushConstantIso (rightKernel X Y Z)).symm))

variable {X Y Z} {X' Y' Z' : MixedFactorization (configurationSpace n 2) (potential n)}

/-- The convolution of two maps, on kernels. -/
def kernelHom (f : X ⟶ X') (g : Y ⟶ Y') : convolutionKernel X Y ⟶ convolutionKernel X' Y' :=
  (EquivariantFactorization.ofPotentialEq (potential_proj_add n)).map
    (tensorHom ((proj12 n).pullbackMap f) ((proj23 n).pullbackMap g))

/-- The convolution of two maps. -/
def convolutionHom (f : X ⟶ X') (g : Y ⟶ Y') : convolutionObj X Y ⟶ convolutionObj X' Y' :=
  (proj13 n).pushMap (kernelHom f g)

theorem convolution_map (f : X ⟶ X') (g : Y ⟶ Y') :
    (convolution n).map
        (X := ((CategoryTheory.Quotient.functor _).obj X,
          (CategoryTheory.Quotient.functor _).obj Y))
        (Y := ((CategoryTheory.Quotient.functor _).obj X',
          (CategoryTheory.Quotient.functor _).obj Y'))
        ((CategoryTheory.Quotient.functor _).map f, (CategoryTheory.Quotient.functor _).map g) =
      (CategoryTheory.Quotient.functor _).map (convolutionHom f g) :=
  rfl

variable (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z')

/-- The product of three pulled back maps, bracketed to the left. -/
abbrev tripleLeftHom : tripleLeft X Y Z ⟶ tripleLeft X' Y' Z' :=
  (EquivariantFactorization.ofPotentialEq potential_tripleLeft).map
    (tensorHom (tensorHom ((pairFirst n).pullbackMap f) ((pairMiddle n).pullbackMap g))
      ((pairLast n).pullbackMap k))

/-- The product of three pulled back maps, bracketed to the right. -/
abbrev tripleRightHom : tripleRight X Y Z ⟶ tripleRight X' Y' Z' :=
  (EquivariantFactorization.ofPotentialEq potential_tripleRight).map
    (tensorHom ((pairFirst n).pullbackMap f)
      (tensorHom ((pairMiddle n).pullbackMap g) ((pairLast n).pullbackMap k)))

theorem natural_pullKernelLeft :
    ConstantIso.Natural (pullKernelLeft X Y) (pullKernelLeft X' Y')
      ((baseChangeLeft n).pullbackTotalMap (kernelHom f g))
      (tensorHom ((pairFirst n).pullbackMap f) ((pairMiddle n).pullbackMap g)) :=
  (ConstantIso.natural_ofPotentialEq _ _).trans
    (((ConstantIso.natural_ofPotentialEq _ _).pullback _).trans
      ((ConstantIso.natural_pullbackTensor _ _ _).trans
        ((ConstantIso.natural_pullbackPullback _ _ _ _ _ f).tensor
          (ConstantIso.natural_pullbackPullback _ _ _ _ _ g))))

theorem natural_pullKernelRight :
    ConstantIso.Natural (pullKernelRight Y Z) (pullKernelRight Y' Z')
      ((baseChangeRight n).pullbackTotalMap (kernelHom g k))
      (tensorHom ((pairMiddle n).pullbackMap g) ((pairLast n).pullbackMap k)) :=
  (ConstantIso.natural_ofPotentialEq _ _).trans
    (((ConstantIso.natural_ofPotentialEq _ _).pullback _).trans
      ((ConstantIso.natural_pullbackTensor _ _ _).trans
        ((ConstantIso.natural_pullbackPullback _ _ _ _ _ g).tensor
          (ConstantIso.natural_pullbackPullback _ _ _ _ _ k))))

theorem natural_leftTriple :
    ConstantIso.Natural (leftTriple X Y Z) (leftTriple X' Y' Z')
      ((forgetCopy n 3 1).tensorPullMap (F := fun x => potential n ((proj12 n).toFun x))
        ((baseChangeLeft n).pullbackTotalMap (kernelHom f g)) ((proj23 n).pullbackMap k))
      (tripleLeftHom f g k) :=
  (ConstantIso.natural_ofPotentialEq _ _).trans
    (((natural_pullKernelLeft f g).tensor
      (ConstantIso.natural_pullbackPullback _ _ _ _ _ k)).trans
        (ConstantIso.natural_ofPotentialEq potential_tripleLeft _).symm)

theorem natural_rightTriple :
    ConstantIso.Natural (rightTriple X Y Z) (rightTriple X' Y' Z')
      ((forgetCopy n 3 2).pullTensorMap (F := fun x => potential n ((proj23 n).toFun x))
        ((baseChangeRight n).pullbackTotalMap (kernelHom g k)) ((proj12 n).pullbackMap f))
      (tripleRightHom f g k) :=
  (ConstantIso.natural_ofPotentialEq _ _).trans
    (((ConstantIso.natural_pullbackPullback _ _ _ _ _ f).tensor
      (natural_pullKernelRight g k)).trans
        (ConstantIso.natural_ofPotentialEq potential_tripleRight _).symm)

theorem natural_leftKernel :
    ConstantIso.Natural (leftKernel X Y Z) (leftKernel X' Y' Z')
      (kernelHom (convolutionHom f g) k)
      ((forgetCopy n 3 1).pushMap (F := fun a => potential n ((proj13 n).toMorphism.toFun a))
        (tripleLeftHom f g k)) :=
  (ConstantIso.natural_ofPotentialEq _ _).trans
    ((((baseChangeLeft n).natural_constantIso (kernelHom f g)).tensor
      (ConstantIso.natural_refl ((proj23 n).pullbackMap k))).trans
      (((forgetCopy n 3 1).natural_tensorPushIso
          (F := fun x => potential n ((proj12 n).toFun x)) _ _).trans
        ((forgetCopy n 3 1).natural_pushConstantIso (natural_leftTriple f g k))))

theorem natural_rightKernel :
    ConstantIso.Natural (rightKernel X Y Z) (rightKernel X' Y' Z')
      (kernelHom f (convolutionHom g k))
      ((forgetCopy n 3 2).pushMap (F := fun a => potential n ((proj13 n).toMorphism.toFun a))
        (tripleRightHom f g k)) :=
  (ConstantIso.natural_ofPotentialEq _ _).trans
    (((ConstantIso.natural_refl ((proj12 n).pullbackMap f)).tensor
      ((baseChangeRight n).natural_constantIso (kernelHom g k))).trans
      (((forgetCopy n 3 2).natural_pushTensorIso
          (F := fun x => potential n ((proj23 n).toFun x)) _ _).trans
        ((forgetCopy n 3 2).natural_pushConstantIso (natural_rightTriple f g k))))

theorem natural_tripleAssoc :
    ConstantIso.Natural (tripleAssoc X Y Z) (tripleAssoc X' Y' Z')
      ((middleExchange n).exchangeObjMap (F := potential n) (tripleLeftHom f g k))
      (tripleRightHom f g k) :=
  (ConstantIso.natural_ofPotentialEq _ _).trans
    ((ConstantIso.natural_ofPotentialEq potential_tripleLeft _).trans
      ((ConstantIso.natural_assoc _ _ _).trans
        (ConstantIso.natural_ofPotentialEq potential_tripleRight _).symm))

/-- **The associator is natural.** -/
theorem natural_associatorConstant :
    ConstantIso.Natural (associatorConstant X Y Z) (associatorConstant X' Y' Z')
      (convolutionHom (convolutionHom f g) k) (convolutionHom f (convolutionHom g k)) :=
  ((proj13 n).natural_pushConstantIso (natural_leftKernel f g k)).trans
    (((middleExchange n).natural_constantIso (tripleLeftHom f g k)).trans
      (((proj13 n).natural_pushConstantIso (F := potential n) (F₁ := potential n)
        ((forgetCopy n 3 2).natural_pushConstantIso
          (F := fun a => potential n ((proj13 n).toMorphism.toFun a))
          (F₁ := fun a => potential n ((proj13 n).toMorphism.toFun a))
          (natural_tripleAssoc f g k))).trans
        ((proj13 n).natural_pushConstantIso (natural_rightKernel f g k)).symm))

end OblomkovRozansky
