/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.MatrixFactorization.StrictMap

/-!
# Pullbacks along maps of copies up to constant isomorphisms

A linear equivalence that commutes with the groups, the parities and the fields is an isomorphism
with constant coefficients.  Pulling back along a map of copies commutes with tensor products, and
composes with pulling back along a map of spaces.

## Main definitions

* `MatrixFactorization.ConstantIso.ofStrict`: the isomorphism of such an equivalence.
* `MatrixFactorization.BorelSpace.CopyMap.pullbackTensorIso`: pullback of a tensor product.
* `MatrixFactorization.BorelSpace.CopyMap.pullbackMorphismIso`: two pullbacks as one.
-/

noncomputable section

open scoped TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F F₁ : S.Point → ℂ} {X : MixedFactorization S F}
  {Y : MixedFactorization S F₁} {L : X.carrier →ₗ[ℂ] Y.carrier}

/-- A strict map that commutes with the group is a map with constant coefficients. -/
theorem IsStrictMap.isConstantMap (hL : IsStrictMap X Y L)
    (hrep : ∀ h v, L (X.rep h v) = Y.rep h (L v)) : IsConstantMap X Y L where
  map_rep := hrep
  map_sign := hL.sign
  map_total v T z := by
    refine (congrFun (congrFun (hL.mapValues_total (BorelSpace.const_mem_cochains v)) T) z).trans ?_
    rw [show Forms.mapValues L (Forms.single (∅ : Finset (Root n ℓ)) fun _ : S.Point => v) =
      Forms.single ∅ fun _ => L v from IsConstantMap.comp_single L v]

end EquivariantFactorization

/-- An equivalence commuting with the group, the parities and the fields, as an isomorphism with
constant coefficients. -/
def ConstantIso.ofStrict {S : BorelSpace G R₀ n ℓ} {F F₁ : S.Point → ℂ}
    {X : MixedFactorization S F} {Y : MixedFactorization S F₁}
    (e : X.carrier ≃ₗ[ℂ] Y.carrier) (hrep : ∀ h v, e (X.rep h v) = Y.rep h (e v))
    (hsign : ∀ v, e (X.sign v) = Y.sign (e v))
    (hdiff : ∀ T z v, e (X.diff T z v) = Y.diff T z (e v)) : ConstantIso X Y where
  toEquiv := e
  isConstant :=
    EquivariantFactorization.IsStrictMap.isConstantMap
      ⟨fun a t => hrep (rootSubgroup a t), hsign, hdiff⟩ hrep

namespace BorelSpace.CopyMap

variable {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)} {ℓ' : ℕ}
  {T : BorelSpace G' R₀' n ℓ'} {S : BorelSpace G R₀ n ℓ} (φ : CopyMap T S)

/-- The values of a field carried to the source. -/
theorem pull_apply_apply {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (f : S.Field W V) (U : Finset (Root n ℓ')) (z : T.Point) (w : W) :
    φ.pull f U z w = ∑ A, Forms.reindexCoeff φ.rootMap A U • f A (φ.toFun z) w := by
  rw [Forms.reindex_apply]
  simp [LinearMap.sum_apply]

variable {F F' : S.Point → ℂ} (X : MixedFactorization S F)
  (Y : MixedFactorization S F')

/-- Pulling back commutes with tensor products. -/
def pullbackTensorIso
    (hX : ∀ w, ∃ f ∈ regularMaps S.ring X.carrier,
      (∀ (r : Root n ℓ') t, S.mapRep X.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w)
    (hY : ∀ w, ∃ f ∈ regularMaps S.ring Y.carrier,
      (∀ (r : Root n ℓ') t, S.mapRep Y.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w)
    (hXY : ∀ w, ∃ f ∈ regularMaps S.ring (EquivariantFactorization.tensorObj X Y).carrier,
      (∀ (r : Root n ℓ') t,
        S.mapRep (EquivariantFactorization.tensorObj X Y).rep (φ.rootPart r t) f = f) ∧
          ∀ z, f (φ.toFun z) = w) :
    ConstantIso (φ.pullbackObj (EquivariantFactorization.tensorObj X Y) hXY)
      (EquivariantFactorization.tensorObj (φ.pullbackObj X hX) (φ.pullbackObj Y hY)) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ (X.carrier ⊗[ℂ] Y.carrier)) (fun _ _ => rfl)
    (fun _ => rfl) fun U z v => by
      show φ.pull (EquivariantFactorization.tensorDiff X Y) U z v =
        T.leftField Y.carrier (φ.pull X.diff) U z v +
          T.rightField X.sign 1 (φ.pull Y.diff) U z v
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul w u =>
        simp only [pull_apply_apply, EquivariantFactorization.tensorDiff, Pi.add_apply,
          LinearMap.add_apply, leftField, rightField, LinearMap.rTensor_tmul,
          TensorProduct.map_tmul, smul_add, Finset.sum_add_distrib, TensorProduct.sum_tmul,
          TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
        congr 1
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases h : Forms.reindexCoeff φ.rootMap A U = 0
        · simp [h]
        · rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ h).2]
      | add a b ha hb => simp only [map_add, ha, hb]; abel

variable {m : ℕ} {R : BorelSpace G R₀ n m} {F₀ : R.Point → ℂ}
  (Z : MixedFactorization R F₀)

/-- A pullback along a map of spaces followed by one along a map of copies is one along the
composite. -/
def pullbackMorphismIso (p : Morphism S R) (χ : CopyMap T R)
    (hf : ∀ z, χ.toFun z = p.toFun (φ.toFun z)) (hc : ∀ k, χ.copies k = φ.copies (p.copies k))
    (hg : ∀ h, χ.groupPart h = φ.groupPart h)
    (hφ : ∀ w, ∃ f ∈ regularMaps S.ring (p.pullbackObj Z).carrier,
      (∀ (r : Root n ℓ') t, S.mapRep (p.pullbackObj Z).rep (φ.rootPart r t) f = f) ∧
        ∀ z, f (φ.toFun z) = w)
    (hχ : ∀ w, ∃ f ∈ regularMaps R.ring Z.carrier,
      (∀ (r : Root n ℓ') t, R.mapRep Z.rep (χ.rootPart r t) f = f) ∧
        ∀ z, f (χ.toFun z) = w) :
    ConstantIso (φ.pullbackObj (p.pullbackObj Z) hφ) (χ.pullbackObj Z hχ) :=
  ConstantIso.ofStrict (LinearEquiv.refl ℂ Z.carrier)
    (fun h v => by
      have e : restrictHom G n p.copies (φ.groupHom h) = χ.groupHom h :=
        Prod.ext (hg h).symm (Prod.ext (funext fun k => by simp [groupHom, hc]) rfl)
      show Z.rep (restrictHom G n p.copies (φ.groupHom h)) v = Z.rep (χ.groupHom h) v
      rw [e])
    (fun _ => rfl) fun U z v => by
      show φ.pull (p.comap Z.diff) U z v = χ.pull Z.diff U z v
      rw [pull, pull, Morphism.comap,
        Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono p.copies), Forms.reindex_reindex,
        show φ.rootMap ∘ Root.mapCopy p.copies = χ.rootMap from funext fun a =>
          Root.ext' (hc a.copy).symm rfl rfl,
        show p.toFun ∘ φ.toFun = χ.toFun from funext fun z => (hf z).symm]

end BorelSpace.CopyMap

end MatrixFactorization
