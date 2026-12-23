/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.MatrixFactorization.Equivariant.Category

/-!
# Pulling back maps of factorisations along maps of copies

A map of factorisations commutes with the strongly acting group, so along a map of copies it
carries fixed lifts of constants to fixed cochains and pulls back to a map of the pullbacks.
Isomorphic factorisations have isomorphic pullbacks.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.BorelSpace.CopyMap.pullbackHom`: the pullback of a map.
* `MatrixFactorization.BorelSpace.CopyMap.pullbackIso`: the pullback of an isomorphism.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization.BorelSpace.CopyMap

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n ℓ'} {S : BorelSpace G R₀ n ℓ}
  (φ : CopyMap S' S) {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- The image of a fixed cochain under a map of factorisations is fixed. -/
theorem isRootFixed_act (f : X ⟶ Y) {M : Finset (Root n ℓ) → S.Point → X.carrier}
    (hfix : φ.IsRootFixed X.rep M) :
    φ.IsRootFixed Y.rep (S.act X.sign Y.sign f.field M) := fun r t T => by
  have hinc : ∀ g : G, (strongIncl G n ℓ ((g, 1, 1) : StrongGroup G n ℓ)) = (g, 1, 1) := fun g =>
    Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  have hrep : ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (EquivGroup G n ℓ) W) (m : Finset (Root n ℓ) → S.Point → W) U,
      S.formRep ρ (φ.groupPart (rootSubgroup r t), 1, 1) m U =
        S.mapRep ρ (φ.rootPart r t) (m U) := fun ρ m U => by
    have h1 : monomialWeight G U
        ((φ.groupPart (rootSubgroup r t), 1, 1) : StrongGroup G n ℓ) = 1 := by
      simp [monomialWeight, rootWeight]
    simp only [formRep, h1, hinc, Units.val_one, one_smul]
  have h := act_formRep (φ.groupPart (rootSubgroup r t), 1, 1) X.sign_sign f.homogeneous M
  rw [show S.formRep X.rep (φ.groupPart (rootSubgroup r t), 1, 1) M = M from
    funext fun U => by rw [hrep, hfix r t U]] at h
  conv_rhs => rw [h]
  rw [← hrep, zpow_zero, one_smul]

variable
  (hX : ∀ w, ∃ f ∈ regularMaps S.ring X.carrier,
    (∀ (r : Root n ℓ') t, S.mapRep X.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w)
  (hY : ∀ w, ∃ f ∈ regularMaps S.ring Y.carrier,
    (∀ (r : Root n ℓ') t, S.mapRep Y.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w)

/-- The pullback of a map of factorisations. -/
def pullbackHom (f : X ⟶ Y) : φ.pullbackObj X hX ⟶ φ.pullbackObj Y hY where
  field := φ.pull f.field
  homogeneous := φ.isHomogeneous_pull f.homogeneous
  comm := EquivariantFactorization.comm_of_const (φ.isRationalRep_pullRep X.rational)
    (φ.isRationalRep_pullRep Y.rational) X.sign_sign Y.sign_sign
    (φ.isHomogeneous_pull f.homogeneous).regular (φ.isHomogeneous_pull f.homogeneous).parity
    (φ.isHomogeneous_pull X.homogeneous).parity (φ.isHomogeneous_pull Y.homogeneous).parity
    fun (v : X.carrier) => by
      obtain ⟨u, hu, hfix, hv⟩ := hX v
      have hM : Forms.single (∅ : Finset (Root n ℓ)) u ∈ S.cochains X.carrier :=
        single_mem_cochains _ hu
      have hMfix := φ.isRootFixed_single hfix
      have e : φ.pull (Forms.single ∅ u) = Forms.single ∅ fun _ => v := by
        rw [pull, Forms.reindex_single_empty]
        simp only [hv]
      show S'.act X.sign Y.sign (φ.pull f.field) (S'.totalOp (φ.pullRep X.rep) X.sign
          (φ.pull X.diff) (Forms.single ∅ fun _ => v)) =
        S'.totalOp (φ.pullRep Y.rep) Y.sign (φ.pull Y.diff)
          (S'.act X.sign Y.sign (φ.pull f.field) (Forms.single ∅ fun _ => v))
      rw [← e, φ.totalOp_pull X (φ.isRationalRep_pullRep X.rational) (fun _ _ _ => rfl) rfl hM
          hMfix, φ.act_pull rfl, φ.act_pull rfl,
        φ.totalOp_pull Y (φ.isRationalRep_pullRep Y.rational) (fun _ _ _ => rfl) rfl
          (act_mem_cochains f.homogeneous.regular hM) (φ.isRootFixed_act f hMfix)]
      exact congrArg φ.pull (f.comm _ hM)

theorem pullbackHom_id : φ.pullbackHom hX hX (𝟙 X) = 𝟙 (φ.pullbackObj X hX) :=
  EquivariantFactorization.Hom.ext <| by
    show φ.pull (S.idField X.carrier) = S'.idField X.carrier
    rw [idField, pull, Forms.reindex_single_empty]
    rfl

theorem pullbackHom_comp {Z : MixedFactorization S F}
    (hZ : ∀ w, ∃ f ∈ regularMaps S.ring Z.carrier,
      (∀ (r : Root n ℓ') t, S.mapRep Z.rep (φ.rootPart r t) f = f) ∧ ∀ z, f (φ.toFun z) = w)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    φ.pullbackHom hX hZ (f ≫ g) = φ.pullbackHom hX hY f ≫ φ.pullbackHom hY hZ g :=
  EquivariantFactorization.Hom.ext
    (Forms.reindex_mul φ.rootMap φ.toFun _ _ g.field f.field)

/-- The pullback of an isomorphism. -/
def pullbackIso (e : X ≅ Y) : φ.pullbackObj X hX ≅ φ.pullbackObj Y hY where
  hom := φ.pullbackHom hX hY e.hom
  inv := φ.pullbackHom hY hX e.inv
  hom_inv_id := by rw [← pullbackHom_comp, e.hom_inv_id, pullbackHom_id]
  inv_hom_id := by rw [← pullbackHom_comp, e.inv_hom_id, pullbackHom_id]

end MatrixFactorization.BorelSpace.CopyMap
