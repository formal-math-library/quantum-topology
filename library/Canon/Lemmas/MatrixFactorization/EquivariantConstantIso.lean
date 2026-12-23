/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantNaturality

/-!
# Isomorphisms of equivariant factorizations with constant coefficients

An equivalence of the underlying spaces that is a map with constant coefficients, between
factorizations of potentials that may be written differently, bundled.  The comparisons that make
up the coherence maps of convolutions are of this kind: base change, the projection formulas, the
exchange of two push-forwards, and associativity; each is natural.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.ConstantIso`: the bundled equivalence.
* `MatrixFactorization.ConstantIso.Natural`: a commuting square of two of them and two maps.
-/

noncomputable section

open CategoryTheory
open MatrixFactorization.EquivariantFactorization (IsConstantMap tensorObj tensorHom
  ofPotentialEqObj)
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F F₁ F₂ F' F₁' : S.Point → ℂ}

/-- An isomorphism with constant coefficients. -/
structure ConstantIso (X : MixedFactorization S F) (Y : MixedFactorization S F₁) where
  /-- The equivalence of the underlying spaces. -/
  toEquiv : X.carrier ≃ₗ[ℂ] Y.carrier
  isConstant : IsConstantMap X Y toEquiv.toLinearMap

namespace ConstantIso

variable {X X' : MixedFactorization S F} {Y Y' : MixedFactorization S F₁}
  {Z Z' : MixedFactorization S F₂}

/-- Two isomorphisms intertwine two maps. -/
def Natural (e : ConstantIso X Y) (e' : ConstantIso X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  S.Intertwines e.toEquiv.toLinearMap e'.toEquiv.toLinearMap f.field g.field

/-- The identity. -/
def refl (X : MixedFactorization S F) : ConstantIso X X where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant := IsConstantMap.id X

theorem natural_refl (f : X ⟶ X') : Natural (refl X) (refl X') f f :=
  BorelSpace.Intertwines.refl f.field

/-- The inverse. -/
def symm (e : ConstantIso X Y) : ConstantIso Y X where
  toEquiv := e.toEquiv.symm
  isConstant := e.isConstant.symm

theorem Natural.symm {e : ConstantIso X Y} {e' : ConstantIso X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : Natural e e' f g) : Natural e.symm e'.symm g f :=
  BorelSpace.Intertwines.symm h

/-- The composite. -/
def trans (e : ConstantIso X Y) (e' : ConstantIso Y Z) : ConstantIso X Z where
  toEquiv := e.toEquiv.trans e'.toEquiv
  isConstant := e.isConstant.comp e'.isConstant

@[simp] theorem trans_apply (e : ConstantIso X Y) (e' : ConstantIso Y Z) (v : X.carrier) :
    (e.trans e').toEquiv v = e'.toEquiv (e.toEquiv v) :=
  rfl

theorem Natural.trans {e : ConstantIso X Y} {e' : ConstantIso X' Y'} {d : ConstantIso Y Z}
    {d' : ConstantIso Y' Z'} {f : X ⟶ X'} {g : Y ⟶ Y'} {k : Z ⟶ Z'} (h : Natural e e' f g)
    (h' : Natural d d' g k) : Natural (e.trans d) (e'.trans d') f k :=
  BorelSpace.Intertwines.comp h h'

section Iso

variable {X Y X' Y' : MixedFactorization S F}

/-- The isomorphism in the category of factorizations. -/
def iso (e : ConstantIso X Y) : X ≅ Y :=
  e.isConstant.iso

theorem Natural.iso_comm {e : ConstantIso X Y} {e' : ConstantIso X' Y'} {f : X ⟶ X'}
    {g : Y ⟶ Y'} (h : Natural e e' f g) : e.iso.hom ≫ g = f ≫ e'.iso.hom :=
  e.isConstant.hom_comp_eq e'.isConstant h

theorem iso_hom_ext {e e' : ConstantIso X Y} (h : ∀ v, e.toEquiv v = e'.toEquiv v) :
    e.iso.hom = e'.iso.hom :=
  IsConstantMap.hom_congr e.isConstant e'.isConstant h

theorem iso_hom_trans {Z : MixedFactorization S F} (e : ConstantIso X Y)
    (e' : ConstantIso Y Z) : (e.trans e').iso.hom = e.iso.hom ≫ e'.iso.hom :=
  (e.isConstant.hom_comp e'.isConstant).symm

end Iso

variable (X) in
/-- A factorization and the same data over an equal potential. -/
def ofPotentialEq {F' : S.Point → ℂ} (h : ∀ z, F z = F' z) :
    ConstantIso (ofPotentialEqObj h X) X where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem natural_ofPotentialEq {F' : S.Point → ℂ} (h : ∀ z, F z = F' z) (f : X ⟶ X') :
    Natural (ofPotentialEq X h) (ofPotentialEq X' h)
      ((EquivariantFactorization.ofPotentialEq h).map f) f :=
  BorelSpace.Intertwines.refl f.field

section Tensor

variable {A A' : MixedFactorization S F'} {B B' : MixedFactorization S F₁'}

/-- The tensor product of two isomorphisms. -/
def tensor (e : ConstantIso X Y) (d : ConstantIso A B) :
    ConstantIso (tensorObj X A) (tensorObj Y B) where
  toEquiv := TensorProduct.congr e.toEquiv d.toEquiv
  isConstant := e.isConstant.tensor d.isConstant

@[simp] theorem tensor_tmul (e : ConstantIso X Y) (d : ConstantIso A B) (x : X.carrier)
    (a : A.carrier) : (e.tensor d).toEquiv (x ⊗ₜ[ℂ] a) = e.toEquiv x ⊗ₜ[ℂ] d.toEquiv a :=
  rfl

theorem Natural.tensor {e : ConstantIso X Y} {e' : ConstantIso X' Y'} {d : ConstantIso A B}
    {d' : ConstantIso A' B'} {f : X ⟶ X'} {g : Y ⟶ Y'} {p : A ⟶ A'} {q : B ⟶ B'}
    (h : Natural e e' f g) (h' : Natural d d' p q) :
    Natural (e.tensor d) (e'.tensor d') (tensorHom f p) (tensorHom g q) :=
  EquivariantFactorization.intertwines_tensorHom e'.isConstant h h'

end Tensor

variable (X Y Z) in
/-- Associativity of the tensor product. -/
def assoc : ConstantIso (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z)) where
  toEquiv := TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier
  isConstant := EquivariantFactorization.isConstantMap_assoc X Y Z

@[simp] theorem assoc_tmul (x : X.carrier) (y : Y.carrier) (z : Z.carrier) :
    (assoc X Y Z).toEquiv (x ⊗ₜ[ℂ] y ⊗ₜ[ℂ] z) = x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z) :=
  rfl

theorem natural_assoc (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z') :
    Natural (assoc X Y Z) (assoc X' Y' Z') (tensorHom (tensorHom f g) k)
      (tensorHom f (tensorHom g k)) :=
  EquivariantFactorization.intertwines_assoc f g k

section Pullback

variable {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'}

/-- The pullback of an isomorphism. -/
def pullback (φ : BorelSpace.Morphism S' S) (e : ConstantIso X Y) :
    ConstantIso (φ.pullbackObj X) (φ.pullbackObj Y) where
  toEquiv := e.toEquiv
  isConstant := e.isConstant.pullback φ

theorem Natural.pullback (φ : BorelSpace.Morphism S' S) {e : ConstantIso X Y}
    {e' : ConstantIso X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'} (h : Natural e e' f g) :
    Natural (e.pullback φ) (e'.pullback φ) (φ.pullbackMap f) (φ.pullbackMap g) :=
  BorelSpace.Intertwines.comap φ h

variable (X Y) in
/-- Pullback commutes with the tensor product. -/
def pullbackTensor (φ : BorelSpace.Morphism S' S) :
    ConstantIso (φ.pullbackObj (tensorObj X Y))
      (tensorObj (φ.pullbackObj X) (φ.pullbackObj Y)) where
  toEquiv := LinearEquiv.refl ℂ (X.carrier ⊗[ℂ] Y.carrier)
  isConstant := EquivariantFactorization.isConstantMap_pullback_tensor X Y φ

theorem natural_pullbackTensor (φ : BorelSpace.Morphism S' S) (f : X ⟶ X') (g : Y ⟶ Y') :
    Natural (pullbackTensor X Y φ) (pullbackTensor X' Y' φ) (φ.pullbackMap (tensorHom f g))
      (tensorHom (φ.pullbackMap f) (φ.pullbackMap g)) :=
  EquivariantFactorization.intertwines_pullback_tensor φ f g

variable (X) in
/-- Two pullbacks in succession are one. -/
def pullbackPullback {ℓ'' : ℕ} {S'' : BorelSpace G R₀ n ℓ''} (ψ : BorelSpace.Morphism S'' S')
    (φ : BorelSpace.Morphism S' S) (χ : BorelSpace.Morphism S'' S)
    (hf : ∀ z, χ.toFun z = φ.toFun (ψ.toFun z)) (hc : ∀ k, χ.copies k = ψ.copies (φ.copies k)) :
    ConstantIso (ψ.pullbackObj (φ.pullbackObj X)) (χ.pullbackObj X) where
  toEquiv := LinearEquiv.refl ℂ X.carrier
  isConstant := EquivariantFactorization.isConstantMap_pullback_pullback X ψ φ χ hf hc

theorem natural_pullbackPullback {ℓ'' : ℕ} {S'' : BorelSpace G R₀ n ℓ''}
    (ψ : BorelSpace.Morphism S'' S') (φ : BorelSpace.Morphism S' S)
    (χ : BorelSpace.Morphism S'' S) (hf : ∀ z, χ.toFun z = φ.toFun (ψ.toFun z))
    (hc : ∀ k, χ.copies k = ψ.copies (φ.copies k)) (f : X ⟶ X') :
    Natural (pullbackPullback X ψ φ χ hf hc) (pullbackPullback X' ψ φ χ hf hc)
      (ψ.pullbackMap (φ.pullbackMap f)) (χ.pullbackMap f) :=
  EquivariantFactorization.intertwines_pullback_pullback φ ψ χ hf hc f

end Pullback

end ConstantIso

namespace BorelSpace

namespace Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} (P : Projection S' S)
  {X X' : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}
  {Y Y' : MixedFactorization S' fun z => F₁ (P.toMorphism.toFun z)}

/-- The push-forward of an isomorphism. -/
def pushConstantIso (e : ConstantIso X Y) : ConstantIso (P.pushObj X) (P.pushObj Y) where
  toEquiv := LinearEquiv.ofLinearMap (P.fibreMap e.toEquiv.toLinearMap e.isConstant.map_rep)
    (P.fibreMap e.symm.toEquiv.toLinearMap e.symm.isConstant.map_rep)
    (LinearMap.ext fun _ => Subtype.ext (funext fun _ => funext fun _ =>
      e.toEquiv.apply_symm_apply _))
    (LinearMap.ext fun _ => Subtype.ext (funext fun _ => funext fun _ =>
      e.toEquiv.symm_apply_apply _))
  isConstant := P.isConstantMap_fibreMap e.isConstant

@[simp] theorem pushConstantIso_apply (e : ConstantIso X Y) (w : P.fibreModule X.rep)
    (V : Finset (Root n 1)) (y : P.fibre.Point) :
    ((P.pushConstantIso e).toEquiv w).1 V y = e.toEquiv (w.1 V y) :=
  rfl

theorem natural_pushConstantIso {e : ConstantIso X Y} {e' : ConstantIso X' Y'} {f : X ⟶ X'}
    {g : Y ⟶ Y'} (h : ConstantIso.Natural e e' f g) :
    ConstantIso.Natural (P.pushConstantIso e) (P.pushConstantIso e') (P.pushMap f) (P.pushMap g) :=
  P.intertwines_fibreMap e.isConstant e'.isConstant h

variable (A : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
  (B : MixedFactorization S F')

/-- The projection formula with the pushed factor on the left. -/
def tensorPushIso : ConstantIso (tensorObj (P.pushObj A) B) (P.pushObj (P.tensorPull A B)) where
  toEquiv := P.tensorFibreEquiv A.rep B.rep
  isConstant := P.isConstantMap_tensorFibre A B

@[simp] theorem tensorPushIso_tmul (w : P.fibreModule A.rep) (u : B.carrier)
    (V : Finset (Root n 1)) (y : P.fibre.Point) :
    ((P.tensorPushIso A B).toEquiv (w ⊗ₜ[ℂ] u)).1 V y = w.1 V y ⊗ₜ[ℂ] u :=
  rfl

/-- The projection formula with the pushed factor on the right. -/
def pushTensorIso : ConstantIso (tensorObj B (P.pushObj A)) (P.pushObj (P.pullTensor A B)) where
  toEquiv := P.tensorFibreRightEquiv A.rep B.rep B.sign B.sign_sign B.sign_rep
  isConstant := P.isConstantMap_tensorFibreRight A B

@[simp] theorem pushTensorIso_tmul (u : B.carrier) (w : P.fibreModule A.rep)
    (V : Finset (Root n 1)) (y : P.fibre.Point) :
    ((P.pushTensorIso A B).toEquiv (u ⊗ₜ[ℂ] w)).1 V y = (B.sign ^ V.card) u ⊗ₜ[ℂ] w.1 V y :=
  rfl

variable {A B} {B' : MixedFactorization S F'}

theorem natural_tensorPushIso (f : A ⟶ X') (g : B ⟶ B') :
    ConstantIso.Natural (P.tensorPushIso A B) (P.tensorPushIso X' B')
      (tensorHom (P.pushMap f) g) (P.pushMap (P.tensorPullMap f g)) :=
  P.intertwines_tensorFibre f g

theorem natural_pushTensorIso (f : A ⟶ X') (g : B ⟶ B') :
    ConstantIso.Natural (P.pushTensorIso A B) (P.pushTensorIso X' B')
      (tensorHom g (P.pushMap f)) (P.pushMap (P.pullTensorMap f g)) :=
  P.intertwines_tensorFibreRight f g

end Projection

namespace BaseChange

variable {m : ℕ} {T' : BorelSpace G R₀ n (m + 1)} {T : BorelSpace G R₀ n m}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {Q : Projection T' T} {P : Projection S' S}
  (c : BaseChange Q P) {X X' : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}

variable (X) in
/-- Base change. -/
def constantIso : ConstantIso (c.base.pullbackObj (P.pushObj X))
    (Q.pushObj (F := fun x => F (c.base.toFun x)) (c.pullbackTotal X)) where
  toEquiv := c.fibreEquiv X.rep
  isConstant := c.isConstantMap_fibreEquiv X

@[simp] theorem constantIso_apply (w : P.fibreModule X.rep) (V : Finset (Root n 1))
    (y : Q.fibre.Point) : ((c.constantIso X).toEquiv w).1 V y = w.1 V (c.fibreMap y) :=
  rfl

theorem natural_constantIso (f : X ⟶ X') :
    ConstantIso.Natural (c.constantIso X) (c.constantIso X')
      (c.base.pullbackMap (P.pushMap f))
      (Q.pushMap (F := fun x => F (c.base.toFun x)) (c.pullbackTotalMap f)) :=
  c.intertwines_fibreEquiv f

end BaseChange

namespace PushExchange

variable {U : BorelSpace G R₀ n (ℓ + 1 + 1)} {A B : BorelSpace G R₀ n (ℓ + 1)}
  {P₁ : Projection A S} {Q₁ : Projection U A} {P₂ : Projection B S} {Q₂ : Projection U B}
  (c : PushExchange P₁ Q₁ P₂ Q₂)
  {X X' : MixedFactorization U fun z =>
    (fun a => F (P₁.toMorphism.toFun a)) (Q₁.toMorphism.toFun z)}

variable (X) in
/-- Two push-forwards commute. -/
def constantIso : ConstantIso
    (P₁.pushObj (Q₁.pushObj (F := fun a => F (P₁.toMorphism.toFun a)) X))
    (P₂.pushObj (Q₂.pushObj (F := fun a => F (P₂.toMorphism.toFun a)) (c.exchangeObj X))) where
  toEquiv := c.exchangeEquiv (ρ := X.rep)
  isConstant := c.isConstantMap_exchangeEquiv X

theorem natural_constantIso (f : X ⟶ X') :
    ConstantIso.Natural (c.constantIso X) (c.constantIso X')
      (P₁.pushMap (Q₁.pushMap (F := fun a => F (P₁.toMorphism.toFun a)) f))
      (P₂.pushMap (Q₂.pushMap (F := fun a => F (P₂.toMorphism.toFun a)) (c.exchangeObjMap f))) :=
  c.intertwines_exchangeEquiv f

end PushExchange

end BorelSpace

end MatrixFactorization
