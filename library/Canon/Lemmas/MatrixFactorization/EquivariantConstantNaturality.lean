/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantPushBaseChange
import Canon.Lemmas.MatrixFactorization.EquivariantPushExchange
import Canon.Lemmas.MatrixFactorization.EquivariantPushTensor
import Canon.Lemmas.MatrixFactorization.EquivariantTensorAssociator

/-!
# Naturality of the constant maps of equivariant factorizations

A field is determined by its values on constants, so a square of two constant maps and two maps of
factorizations commutes as soon as the constant maps intertwine the two fields pointwise.  Base
change, the projection formulas, the exchange of two push-forwards and the associativity of the
tensor product are natural in this sense.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `MatrixFactorization.EquivariantFactorization.IsConstantMap.hom_comp_eq`: commuting squares.
* `MatrixFactorization.BorelSpace.BaseChange.intertwines_fibreEquiv`,
  `MatrixFactorization.BorelSpace.Projection.intertwines_tensorFibre`,
  `MatrixFactorization.BorelSpace.PushExchange.intertwines_exchangeEquiv`: naturality.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {W₁ W₂ W₃ W₁' W₂' W₃' : Type*} [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup W₂] [Module ℂ W₂] [AddCommGroup W₃] [Module ℂ W₃] [AddCommGroup W₁']
  [Module ℂ W₁'] [AddCommGroup W₂'] [Module ℂ W₂'] [AddCommGroup W₃'] [Module ℂ W₃']

/-- The action of a field on a constant is its value there. -/
theorem act_const (σ : W₁ →ₗ[ℂ] W₁) (σ' : W₁' →ₗ[ℂ] W₁') (f : S.Field W₁ W₁') (v : W₁) :
    S.act σ σ' f (Forms.single ∅ fun _ => v) = fun T z => f T z v := by
  rw [act, Forms.mul_single_empty]
  rfl

/-- A linear map sends constants to constants. -/
theorem map_constForm (L : W₁ →ₗ[ℂ] W₂) (v : W₁) :
    (fun T z => L ((Forms.single ∅ fun _ => v : Finset (Root n ℓ) → S.Point → W₁) T z)) =
      Forms.single ∅ fun _ => L v := by
  funext T z
  by_cases h : T = ∅
  · subst h; simp [Forms.single_apply_self]
  · simp [Forms.single_apply_ne h]

variable (S) in
/-- Two linear maps intertwine two fields pointwise. -/
def Intertwines (L : W₁ →ₗ[ℂ] W₂) (L' : W₁' →ₗ[ℂ] W₂') (f : S.Field W₁ W₁')
    (g : S.Field W₂ W₂') : Prop :=
  ∀ T z v, L' (f T z v) = g T z (L v)

variable {L : W₁ →ₗ[ℂ] W₂} {L' : W₁' →ₗ[ℂ] W₂'} {f : S.Field W₁ W₁'} {g : S.Field W₂ W₂'}
  {σ₁ : W₁ →ₗ[ℂ] W₁} {σ₁' : W₁' →ₗ[ℂ] W₁'} {σ₂ : W₂ →ₗ[ℂ] W₂} {σ₂' : W₂' →ₗ[ℂ] W₂'}

theorem Intertwines.refl (f : S.Field W₁ W₁') :
    S.Intertwines LinearMap.id LinearMap.id f f := fun _ _ _ => rfl

theorem Intertwines.comp {M : W₂ →ₗ[ℂ] W₃} {M' : W₂' →ₗ[ℂ] W₃'} {k : S.Field W₃ W₃'}
    (h : S.Intertwines L L' f g) (h' : S.Intertwines M M' g k) :
    S.Intertwines (M ∘ₗ L) (M' ∘ₗ L') f k := fun T z v =>
  (congrArg M' (h T z v)).trans (h' T z (L v))

theorem Intertwines.symm {e : W₁ ≃ₗ[ℂ] W₂} {e' : W₁' ≃ₗ[ℂ] W₂'}
    (h : S.Intertwines e.toLinearMap e'.toLinearMap f g) :
    S.Intertwines e.symm.toLinearMap e'.symm.toLinearMap g f := fun T z v =>
  e'.injective <| by simpa using (h T z (e.symm v)).symm

/-- Intertwined fields act alike on all forms. -/
theorem Intertwines.act (h : S.Intertwines L L' f g) (hL : ∀ w, L (σ₁ w) = σ₂ (L w))
    (hL' : ∀ w, L' (σ₁' w) = σ₂' (L' w)) (m : Finset (Root n ℓ) → S.Point → W₁) :
    (fun T z => L' (S.act σ₁ σ₁' f m T z)) = S.act σ₂ σ₂' g fun T z => L (m T z) := by
  funext T z
  simp only [BorelSpace.act, Forms.mul, map_sum, map_smul, LinearMap.id_coe, id_eq]
  refine Finset.sum_congr rfl fun U _ => congrArg _ ?_
  generalize m (T \ U) z = w
  induction (T \ U).card generalizing w with
  | zero => exact h U z w
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ' (conjParity σ₂ σ₂'), Module.End.mul_apply,
      conjParity_apply, conjParity_apply, hL', ih, hL]

/-- A linear map on the product of two constants. -/
theorem map_constTensor {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (σ : A →ₗ[ℂ] A) (M : A ⊗[ℂ] B →ₗ[ℂ] W₂) (a : A) (b : B) :
    (fun T z => M (Forms.tensor σ (Forms.single ∅ fun _ : S.Point => a)
      (Forms.single (∅ : Finset (Root n ℓ)) fun _ => b) T z)) =
      Forms.single ∅ fun _ => M (a ⊗ₜ[ℂ] b) := by
  rw [Forms.tensor_const]
  exact map_constForm M (a ⊗ₜ[ℂ] b)

/-- Fields out of a tensor product are intertwined once they are on products. -/
theorem Intertwines.of_tmul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] {L : A ⊗[ℂ] B →ₗ[ℂ] W₂} {f : S.Field (A ⊗[ℂ] B) W₁'}
    (h : ∀ T z a b, L' (f T z (a ⊗ₜ[ℂ] b)) = g T z (L (a ⊗ₜ[ℂ] b))) : S.Intertwines L L' f g :=
  fun T z t => LinearMap.congr_fun (TensorProduct.ext' (h T z) :
    L'.comp (f T z) = (g T z).comp L) t

/-- Fields out of a tensor product of three spaces are intertwined once they are on products. -/
theorem Intertwines.of_tmul_tmul {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B]
    [Module ℂ B] [AddCommGroup C] [Module ℂ C] {L : (A ⊗[ℂ] B) ⊗[ℂ] C →ₗ[ℂ] W₂}
    {f : S.Field ((A ⊗[ℂ] B) ⊗[ℂ] C) W₁'}
    (h : ∀ T z a b c, L' (f T z (a ⊗ₜ[ℂ] b ⊗ₜ[ℂ] c)) = g T z (L (a ⊗ₜ[ℂ] b ⊗ₜ[ℂ] c))) :
    S.Intertwines L L' f g :=
  fun T z t => LinearMap.congr_fun (TensorProduct.ext_threefold (h T z) :
    L'.comp (f T z) = (g T z).comp L) t

theorem Intertwines.comap {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} (φ : Morphism S' S)
    (h : S.Intertwines L L' f g) : S'.Intertwines L L' (φ.comap f) (φ.comap g) := fun T z v => by
  by_cases hT : ∃ U : Finset (Root n ℓ), T = U.map (Root.mapCopy φ.copies)
  · obtain ⟨U, rfl⟩ := hT
    rw [Morphism.comap, Forms.comap_apply_map, Morphism.comap, Forms.comap_apply_map]
    exact h U _ v
  · push Not at hT
    rw [Morphism.comap, Forms.comap_apply_of_forall_ne _ _ hT, Morphism.comap,
      Forms.comap_apply_of_forall_ne _ _ hT]
    exact map_zero L'

end BorelSpace

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F F' F'' : S.Point → ℂ}

/-- A square of constant maps and maps of factorizations commutes if the constant maps intertwine
the two fields. -/
theorem IsConstantMap.hom_comp_eq {X X' Y Y' : MixedFactorization S F}
    {L : X.carrier →ₗ[ℂ] Y.carrier} {L' : X'.carrier →ₗ[ℂ] Y'.carrier}
    (hL : IsConstantMap X Y L) (hL' : IsConstantMap X' Y' L') {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.Intertwines L L' f.field g.field) : hL.hom ≫ g = f ≫ hL'.hom := by
  refine Hom.ext (BorelSpace.field_ext_of_const (σ := X.sign) (σ' := Y'.sign) fun v => ?_)
  rw [comp_field, comp_field, BorelSpace.act_compField Y.sign_sign,
    BorelSpace.act_compField X'.sign_sign, hom_field, hom_field, hL.act_eq, hL'.act_eq,
    h.act hL.map_sign hL'.map_sign]

variable {X X' : MixedFactorization S F} {Y Y' : MixedFactorization S F'}
  {Z Z' : MixedFactorization S F''}

/-- The value of the tensor product of two fields on a product. -/
theorem tensorField_tmul (f : S.Field X.carrier X'.carrier) {g : S.Field Y.carrier Y'.carrier}
    (hg : ∀ T z w, Y'.sign (g T z w) = (-1 : ℂ) ^ ((0 : ℤ) + T.card) • g T z (Y.sign w))
    (w : X.carrier) (u : Y.carrier) :
    (fun T z => tensorField X' Y Y' 0 f g T z (w ⊗ₜ[ℂ] u)) =
      Forms.tensor X'.sign (fun T z => f T z w) fun T z => g T z u := by
  rw [← BorelSpace.act_const (tensorSign X Y) (tensorSign X' Y'),
    ← BorelSpace.act_const X.sign X'.sign f, ← BorelSpace.act_const Y.sign Y'.sign g,
    ← Forms.tensor_const X.sign, act_tensorField f hg, Forms.passing_zero]

/-- The value of the tensor product of two maps on a product. -/
theorem tensorHom_field_tmul (f : X ⟶ X') (g : Y ⟶ Y') (w : X.carrier) (u : Y.carrier) :
    (fun T z => (tensorHom f g).field T z (w ⊗ₜ[ℂ] u)) =
      Forms.tensor X'.sign (fun T z => f.field T z w) fun T z => g.field T z u :=
  tensorField_tmul f.field g.homogeneous.parity w u

section Tensor

variable {F₁ F₁' : S.Point → ℂ} {A A' : MixedFactorization S F₁}
  {B B' : MixedFactorization S F₁'} {L : X.carrier →ₗ[ℂ] A.carrier}
  {L' : X'.carrier →ₗ[ℂ] A'.carrier} {M : Y.carrier →ₗ[ℂ] B.carrier}
  {M' : Y'.carrier →ₗ[ℂ] B'.carrier}

/-- Intertwined maps have intertwined tensor products. -/
theorem intertwines_tensorHom (hL' : IsConstantMap X' A' L') {f : X ⟶ X'} {a : A ⟶ A'}
    {g : Y ⟶ Y'} {b : B ⟶ B'} (hf : S.Intertwines L L' f.field a.field)
    (hg : S.Intertwines M M' g.field b.field) :
    S.Intertwines (TensorProduct.map L M) (TensorProduct.map L' M') (tensorHom f g).field
      (tensorHom a b).field :=
  BorelSpace.Intertwines.of_tmul fun T z (w : X.carrier) (u : Y.carrier) => by
    rw [TensorProduct.map_tmul]
    refine (congrArg (TensorProduct.map L' M')
      (congrFun (congrFun (tensorHom_field_tmul f g w u) T) z)).trans ?_
    refine (hL'.map_tensor _ _ T z).trans ?_
    refine Eq.trans ?_ (congrFun (congrFun (tensorHom_field_tmul a b (L w) (M u)) T) z).symm
    rw [funext fun T => funext fun z => hf T z w, funext fun T => funext fun z => hg T z u]

end Tensor

/-- Associativity of the tensor product is natural. -/
theorem intertwines_assoc (f : X ⟶ X') (g : Y ⟶ Y') (k : Z ⟶ Z') :
    S.Intertwines (TensorProduct.assoc ℂ X.carrier Y.carrier Z.carrier).toLinearMap
      (TensorProduct.assoc ℂ X'.carrier Y'.carrier Z'.carrier).toLinearMap
      (tensorHom (tensorHom f g) k).field (tensorHom f (tensorHom g k)).field :=
  BorelSpace.Intertwines.of_tmul_tmul
    fun T z (w : X.carrier) (u : Y.carrier) (c : Z.carrier) => by
    refine (congrArg (TensorProduct.assoc ℂ X'.carrier Y'.carrier Z'.carrier)
      (congrFun (congrFun ((tensorHom_field_tmul (tensorHom f g) k (w ⊗ₜ[ℂ] u) c).trans
        (congrArg (fun m => Forms.tensor (tensorSign X' Y') m _)
          (tensorHom_field_tmul f g w u))) T) z)).trans ?_
    refine (congrFun (congrFun (map_assoc_tensor X' Y' Z' _ _ _) T) z).trans ?_
    exact (congrFun (congrFun ((tensorHom_field_tmul f (tensorHom g k) w (u ⊗ₜ[ℂ] c)).trans
      (congrArg (Forms.tensor X'.sign _) (tensorHom_field_tmul g k u c))) T) z).symm

section Pullback

variable {ℓ' : ℕ} {S' : BorelSpace G R₀ n ℓ'} (φ : BorelSpace.Morphism S' S)

theorem comap_field_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] (σ : W₁ →ₗ[ℂ] W₁) (σ' : W₂ →ₗ[ℂ] W₂) (k : S.Field W₁ W₂) (v : W₁) :
    (fun T z => φ.comap k T z v) = φ.comap fun U x => k U x v := by
  rw [← BorelSpace.act_const σ σ', ← BorelSpace.act_const σ σ' k, ← φ.act_comap,
    φ.comap_single_empty]

/-- The commutation of pullback with the tensor product is natural. -/
theorem intertwines_pullback_tensor (f : X ⟶ X') (g : Y ⟶ Y') :
    S'.Intertwines (LinearMap.id : X.carrier ⊗[ℂ] Y.carrier →ₗ[ℂ] X.carrier ⊗[ℂ] Y.carrier)
      (LinearMap.id : X'.carrier ⊗[ℂ] Y'.carrier →ₗ[ℂ] X'.carrier ⊗[ℂ] Y'.carrier)
      (φ.pullbackMap (tensorHom f g)).field
      (tensorHom (φ.pullbackMap f) (φ.pullbackMap g)).field :=
  BorelSpace.Intertwines.of_tmul fun T z (w : X.carrier) (u : Y.carrier) => by
    show φ.comap (tensorHom f g).field T z (w ⊗ₜ[ℂ] u) =
      (tensorHom (φ.pullbackMap f) (φ.pullbackMap g)).field T z (w ⊗ₜ[ℂ] u)
    refine Eq.trans ?_ (congrFun (congrFun
      (tensorHom_field_tmul (φ.pullbackMap f) (φ.pullbackMap g) w u) T) z).symm
    have hk := comap_field_apply φ (tensorSign X Y) (tensorSign X' Y')
      (tensorField X' Y Y' 0 f.field g.field) (w ⊗ₜ[ℂ] u)
    refine (congrFun (congrFun (hk.trans ((congrArg φ.comap
      (tensorField_tmul f.field g.homogeneous.parity w u)).trans
        (Forms.comap_mul φ.toFun (Root.mapCopy_strictMono φ.copies) _ _ _ _))) T) z).trans ?_
    exact congrFun (congrFun (congrArg₂ (Forms.tensor X'.sign)
      (comap_field_apply φ X.sign X'.sign f.field w).symm
      (comap_field_apply φ Y.sign Y'.sign g.field u).symm) T) z

/-- The composition of pullbacks is natural. -/
theorem intertwines_pullback_pullback {ℓ'' : ℕ} {S'' : BorelSpace G R₀ n ℓ''}
    (ψ : BorelSpace.Morphism S'' S') (χ : BorelSpace.Morphism S'' S)
    (hf : ∀ z, χ.toFun z = φ.toFun (ψ.toFun z))
    (hc : ∀ k, χ.copies k = ψ.copies (φ.copies k)) (f : X ⟶ X') :
    S''.Intertwines (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)
      (LinearMap.id : X'.carrier →ₗ[ℂ] X'.carrier) (ψ.pullbackMap (φ.pullbackMap f)).field
      (χ.pullbackMap f).field := fun T z (v : X.carrier) =>
  congrArg (fun k : X.carrier →ₗ[ℂ] X'.carrier => k v)
    (congrFun (congrFun (ψ.comap_comap_of_comp φ χ hf hc f.field) T) z)

end Pullback

end EquivariantFactorization

namespace BorelSpace

open EquivariantFactorization

namespace Projection

variable {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : Projection S' S)
  {F F₁ F' : S.Point → ℂ} {X X' : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}

theorem pushMap_field_mem (f : X ⟶ X') (w : P.fibreModule X.rep) :
    (fun T z => (P.pushMap f).field T z w) ∈ S.cochains (P.fibreModule X'.rep) :=
  fun T => (P.pushMap f).homogeneous.regular T w

/-- The value of a pushed map on a constant, flattened, is the map on the flattened constant. -/
theorem flattenFibre_pushMap (f : X ⟶ X') (w : P.fibreModule X.rep) :
    P.flattenFibre X'.rep (fun T z => (P.pushMap f).field T z w) =
      S'.act X.sign X'.sign f.field (P.flattenFibre X.rep (Forms.single ∅ fun _ => w)) :=
  (congrArg (P.flattenFibre X'.rep) (act_const (P.fibreSign X.rep X.sign X.sign_rep)
    (P.fibreSign X'.rep X'.sign X'.sign_rep)
    (pushField (P.isFibreOperator_act X.sign_sign f.homogeneous)) w).symm).trans
    (flatten_act_pushField X.sign_rep X'.sign_rep X.sign_sign _ (const_mem_cochains w))

/-- Intertwined maps push forward to intertwined maps. -/
theorem intertwines_fibreMap
    {Y Y' : MixedFactorization S' fun z => F₁ (P.toMorphism.toFun z)}
    {L : X.carrier →ₗ[ℂ] Y.carrier} {L' : X'.carrier →ₗ[ℂ] Y'.carrier}
    (hL : IsConstantMap X Y L) (hL' : IsConstantMap X' Y' L') {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S'.Intertwines L L' f.field g.field) :
    S.Intertwines (P.fibreMap L hL.map_rep) (P.fibreMap L' hL'.map_rep) (P.pushMap f).field
      (P.pushMap g).field := fun T z (w : P.fibreModule X.rep) => by
  refine congrFun (congrFun (P.flattenFibre_injective Y'.rep
    (?_ : P.flattenFibre Y'.rep
        (fun T z => P.fibreMap L' hL'.map_rep ((P.pushMap f).field T z w)) =
      P.flattenFibre Y'.rep fun T z => (P.pushMap g).field T z (P.fibreMap L hL.map_rep w))) T) z
  refine ((P.flattenFibre_fibreMap L' hL'.map_rep _).trans ?_).trans
    (P.flattenFibre_pushMap g (P.fibreMap L hL.map_rep w)).symm
  rw [P.flattenFibre_pushMap f w, h.act hL.map_sign hL'.map_sign,
    ← map_constForm (P.fibreMap L hL.map_rep), P.flattenFibre_fibreMap]

variable {Y Y' : MixedFactorization S F'}

/-- The product of a map and a pulled back map on the right. -/
abbrev tensorPullMap (f : X ⟶ X') (g : Y ⟶ Y') : P.tensorPull X Y ⟶ P.tensorPull X' Y' :=
  (EquivariantFactorization.ofPotentialEq fun _ => rfl).map
    (tensorHom f (P.toMorphism.pullbackMap g))

/-- The product of a map and a pulled back map on the left. -/
abbrev pullTensorMap (f : X ⟶ X') (g : Y ⟶ Y') : P.pullTensor X Y ⟶ P.pullTensor X' Y' :=
  (EquivariantFactorization.ofPotentialEq fun _ => rfl).map
    (tensorHom (P.toMorphism.pullbackMap g) f)

/-- The projection formula with the pushed factor on the left is natural. -/
theorem intertwines_tensorFibre (f : X ⟶ X') (g : Y ⟶ Y') :
    S.Intertwines (P.tensorFibreEquiv X.rep Y.rep).toLinearMap
      (P.tensorFibreEquiv X'.rep Y'.rep).toLinearMap (tensorHom (P.pushMap f) g).field
      (P.pushMap (P.tensorPullMap f g)).field :=
  Intertwines.of_tmul fun T z (w : P.fibreModule X.rep) (u : Y.carrier) => by
    have hw := const_mem_cochains (S := S) w
    refine (congrArg (P.tensorFibreEquiv X'.rep Y'.rep) (congrFun (congrFun
      (tensorHom_field_tmul (P.pushMap f) g w u) T) z)).trans ?_
    refine congrFun (congrFun (P.flattenFibre_injective _
      (?_ : P.flattenFibre (P.tensorPull X' Y').rep (fun T z => P.tensorFibreEquiv X'.rep Y'.rep
          (Forms.tensor (P.fibreSign X'.rep X'.sign X'.sign_rep)
            (fun T z => (P.pushMap f).field T z w) (fun T z => g.field T z u) T z)) =
        P.flattenFibre (P.tensorPull X' Y').rep fun T z => (P.pushMap (P.tensorPullMap f g)).field
          T z (P.tensorFibreEquiv X.rep Y.rep (w ⊗ₜ[ℂ] u)))) T) z
    refine (P.flattenFibre_tensor X'.sign_rep (θ := Y'.rep) (P.pushMap_field_mem f w) _).trans ?_
    refine Eq.trans ?_ (P.flattenFibre_pushMap (P.tensorPullMap f g)
      (P.tensorFibreEquiv X.rep Y.rep (w ⊗ₜ[ℂ] u))).symm
    refine Eq.trans ?_ (congrArg _
        ((congrArg (P.flattenFibre _) ?_).trans
          (P.flattenFibre_tensor X.sign_rep (θ := Y.rep) hw (Forms.single ∅ fun _ => u)))).symm
    · refine Eq.trans ?_ ((act_tensorField f.field
        (P.toMorphism.pullbackMap g).homogeneous.parity _ _).trans
        (by rw [Forms.passing_zero])).symm
      exact congrArg₂ (Forms.tensor X'.sign) (P.flattenFibre_pushMap f w)
        ((congrArg P.toMorphism.comap (act_const Y.sign Y'.sign g.field u).symm).trans
          (P.toMorphism.act_comap _ _ _ _).symm)
    · exact (map_constTensor (W₂ := P.fibreModule (X.rep.tprod (P.toMorphism.pullRep Y.rep)))
        (P.fibreSign X.rep X.sign X.sign_rep) (P.tensorFibreEquiv X.rep Y.rep).toLinearMap w
        u).symm

/-- The projection formula with the pushed factor on the right is natural. -/
theorem intertwines_tensorFibreRight (f : X ⟶ X') (g : Y ⟶ Y') :
    S.Intertwines (P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep).toLinearMap
      (P.tensorFibreRightEquiv X'.rep Y'.rep Y'.sign Y'.sign_sign Y'.sign_rep).toLinearMap
      (tensorHom g (P.pushMap f)).field (P.pushMap (P.pullTensorMap f g)).field :=
  Intertwines.of_tmul fun T z (u : Y.carrier) (w : P.fibreModule X.rep) => by
    have hu := const_mem_cochains (S := S) u
    refine (congrArg (P.tensorFibreRightEquiv X'.rep Y'.rep Y'.sign Y'.sign_sign Y'.sign_rep)
      (congrFun (congrFun (tensorHom_field_tmul g (P.pushMap f) u w) T) z)).trans ?_
    refine congrFun (congrFun (P.flattenFibre_injective _
      (?_ : P.flattenFibre (P.pullTensor X' Y').rep (fun T z =>
          P.tensorFibreRightEquiv X'.rep Y'.rep Y'.sign Y'.sign_sign Y'.sign_rep
            (Forms.tensor Y'.sign (fun T z => g.field T z u)
              (fun T z => (P.pushMap f).field T z w) T z)) =
        P.flattenFibre (P.pullTensor X' Y').rep fun T z => (P.pushMap (P.pullTensorMap f g)).field
          T z (P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep
            (u ⊗ₜ[ℂ] w)))) T) z
    refine (P.flattenFibre_tensor_right (θ := Y'.rep) Y'.sign_sign Y'.sign_rep
      (fun T => g.homogeneous.regular T u) _).trans ?_
    refine Eq.trans ?_ (P.flattenFibre_pushMap (P.pullTensorMap f g)
      (P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep (u ⊗ₜ[ℂ] w))).symm
    refine Eq.trans ?_ (congrArg _
        ((congrArg (P.flattenFibre _) ?_).trans (P.flattenFibre_tensor_right (θ := Y.rep)
          Y.sign_sign Y.sign_rep hu (Forms.single ∅ fun _ => w)))).symm
    · refine Eq.trans ?_ ((act_tensorField (P.toMorphism.pullbackMap g).field
        f.homogeneous.parity _ _).trans (by rw [Forms.passing_zero])).symm
      exact congrArg₂ (Forms.tensor Y'.sign)
        ((congrArg P.toMorphism.comap (act_const Y.sign Y'.sign g.field u).symm).trans
          (P.toMorphism.act_comap _ _ _ _).symm) (P.flattenFibre_pushMap f w)
    · exact (map_constTensor (W₂ := P.fibreModule ((P.toMorphism.pullRep Y.rep).tprod X.rep))
        Y.sign (P.tensorFibreRightEquiv X.rep Y.rep Y.sign Y.sign_sign Y.sign_rep).toLinearMap u
        w).symm

end Projection

namespace BaseChange

variable {m : ℕ} {T' : BorelSpace G R₀ n (m + 1)} {T : BorelSpace G R₀ n m}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} {Q : Projection T' T}
  {P : Projection S' S} (c : BaseChange Q P) {F : S.Point → ℂ}
  {X X' : MixedFactorization S' fun z => F (P.toMorphism.toFun z)}

/-- The pullback of a map to the source of the square. -/
abbrev pullbackTotalMap (f : X ⟶ X') : c.pullbackTotal X ⟶ c.pullbackTotal X' :=
  (EquivariantFactorization.ofPotentialEq c.potential_total).map (c.total.pullbackMap f)

theorem flattenFibre_const (w : P.fibreModule X.rep) :
    Q.flattenFibre (c.total.pullRep X.rep) (Forms.single ∅ fun _ => c.fibreEquiv X.rep w) =
      c.total.comap (P.flattenFibre X.rep (Forms.single ∅ fun _ => w)) := by
  rw [← c.flattenFibre_comap, c.base.comap_single_empty]
  exact congrArg _ (map_constForm (c.fibreEquiv X.rep).toLinearMap w).symm

/-- Base change is natural. -/
theorem intertwines_fibreEquiv (f : X ⟶ X') :
    T.Intertwines (c.fibreEquiv X.rep).toLinearMap (c.fibreEquiv X'.rep).toLinearMap
      (c.base.pullbackMap (P.pushMap f)).field
      (Q.pushMap (F := fun x => F (c.base.toFun x)) (c.pullbackTotalMap f)).field :=
  fun T₀ z (w : P.fibreModule X.rep) => by
  refine congrFun (congrFun (Q.flattenFibre_injective (c.total.pullRep X'.rep)
    (?_ : Q.flattenFibre (c.total.pullRep X'.rep) (fun U x => c.fibreEquiv X'.rep
        (c.base.comap (fun U x => (P.pushMap f).field U x w) U x)) =
      Q.flattenFibre (c.total.pullRep X'.rep) fun U x =>
        (Q.pushMap (F := fun x => F (c.base.toFun x)) (c.pullbackTotalMap f)).field U x
          (c.fibreEquiv X.rep w))) T₀) z |> fun h => Eq.trans (congrArg (c.fibreEquiv X'.rep)
    (congrFun (congrFun (comap_field_apply c.base (P.fibreSign X.rep X.sign X.sign_rep)
      (P.fibreSign X'.rep X'.sign X'.sign_rep)
      (Projection.pushField (P.isFibreOperator_act X.sign_sign f.homogeneous)) w) T₀) z)) h
  refine (c.flattenFibre_comap X'.rep _).trans (Eq.trans ?_ (Q.flattenFibre_pushMap
    (F := fun x => F (c.base.toFun x)) (c.pullbackTotalMap f) (c.fibreEquiv X.rep w)).symm)
  rw [P.flattenFibre_pushMap f w, ← c.total.act_comap]
  exact congrArg _ (c.flattenFibre_const w).symm

end BaseChange

namespace PushExchange

variable {U : BorelSpace G R₀ n (ℓ + 1 + 1)} {A B : BorelSpace G R₀ n (ℓ + 1)}
  {S : BorelSpace G R₀ n ℓ} {P₁ : Projection A S} {Q₁ : Projection U A} {P₂ : Projection B S}
  {Q₂ : Projection U B} (c : PushExchange P₁ Q₁ P₂ Q₂) {F : S.Point → ℂ}
  {X X' : MixedFactorization U fun z =>
    (fun a => F (P₁.toMorphism.toFun a)) (Q₁.toMorphism.toFun z)}

/-- The same map over the potential pulled back along the second way. -/
abbrev exchangeObjMap (f : X ⟶ X') : c.exchangeObj X ⟶ c.exchangeObj X' :=
  (EquivariantFactorization.ofPotentialEq c.potential_exchange).map f

/-- The exchange of two push-forwards is natural. -/
theorem intertwines_exchangeEquiv (f : X ⟶ X') :
    S.Intertwines (c.exchangeEquiv (ρ := X.rep)).toLinearMap
      (c.exchangeEquiv (ρ := X'.rep)).toLinearMap
      (P₁.pushMap (Q₁.pushMap (F := fun a => F (P₁.toMorphism.toFun a)) f)).field
      (P₂.pushMap (Q₂.pushMap (F := fun a => F (P₂.toMorphism.toFun a))
        (c.exchangeObjMap f))).field :=
  fun T z (w : P₁.fibreModule (Q₁.fibreRep X.rep)) => by
  let f₁ := Q₁.pushMap (F := fun a => F (P₁.toMorphism.toFun a)) f
  let f₂ := Q₂.pushMap (F := fun a => F (P₂.toMorphism.toFun a)) (c.exchangeObjMap f)
  refine congrFun (congrFun (P₂.flattenFibre_injective (Q₂.fibreRep X'.rep)
    (Q₂.flattenFibre_injective X'.rep
      (?_ : Q₂.flattenFibre X'.rep (P₂.flattenFibre (Q₂.fibreRep X'.rep) fun T z =>
          c.exchangeEquiv ((P₁.pushMap f₁).field T z w)) =
        Q₂.flattenFibre X'.rep (P₂.flattenFibre (Q₂.fibreRep X'.rep) fun T z =>
          (P₂.pushMap f₂).field T z (c.exchangeEquiv w))))) T) z
  refine (c.flattenFibre_exchangeEquiv _).trans ?_
  refine ((congrArg (Q₁.flattenFibre X'.rep) (P₁.flattenFibre_pushMap f₁ w)).trans
    (Projection.flatten_act_pushField X.sign_rep X'.sign_rep X.sign_sign
      (Q₁.isFibreOperator_act X.sign_sign f.homogeneous)
      (P₁.flatten_mem_cochains _ (const_mem_cochains w)))).trans ?_
  refine Eq.trans ?_ ((congrArg (Q₂.flattenFibre X'.rep)
    (P₂.flattenFibre_pushMap f₂ (c.exchangeEquiv w))).trans
    (Projection.flatten_act_pushField X.sign_rep X'.sign_rep X.sign_sign
      (Q₂.isFibreOperator_act X.sign_sign (c.exchangeObjMap f).homogeneous)
      (P₂.flatten_mem_cochains _ (const_mem_cochains _)))).symm
  refine congrArg _ ((c.flattenFibre_exchangeEquiv _).symm.trans (congrArg
    (fun m => Q₂.flattenFibre X.rep (P₂.flattenFibre (Q₂.fibreRep X.rep) m)) ?_))
  exact map_constForm (S := S) (W₁ := P₁.fibreModule (Q₁.fibreRep X.rep))
    (W₂ := P₂.fibreModule (Q₂.fibreRep X.rep)) (c.exchangeEquiv (ρ := X.rep)).toLinearMap w

end PushExchange

end BorelSpace

end MatrixFactorization
