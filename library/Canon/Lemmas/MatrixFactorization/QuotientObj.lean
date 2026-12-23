/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.StrictMap
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation

/-!
# Quotients of factorisations

A surjection of the space of a factorisation whose kernel is stable under the group, the parity and
the field carries a factorisation to its target.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `MatrixFactorization.descend`: a map carried along a surjection.
* `MatrixFactorization.EquivariantFactorization.quotientObj`: the quotient.
-/

noncomputable section

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

section Descend

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
  {π : W →ₗ[ℂ] V}

/-- A map carried along a surjection, through a right inverse of it. -/
def descend (hπ : Function.Surjective π) (L : W →ₗ[ℂ] W) : V →ₗ[ℂ] V :=
  π ∘ₗ L ∘ₗ Classical.choose
    (LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.2 hπ))

/-- It commutes with the surjection when the map preserves the kernel. -/
theorem descend_apply (hπ : Function.Surjective π) {L : W →ₗ[ℂ] W}
    (hL : ∀ w, π w = 0 → π (L w) = 0) (w : W) : descend hπ L (π w) = π (L w) := by
  set s := Classical.choose
    (LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.2 hπ))
  have hs : π ∘ₗ s = LinearMap.id := Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.2 hπ))
  show π (L (s (π w))) = π (L w)
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact hL _ (by rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self])

/-- Maps out of the target agree when they agree through the surjection. -/
theorem ext_of_surjective (hπ : Function.Surjective π) {L L' : V →ₗ[ℂ] V}
    (h : ∀ w, L (π w) = L' (π w)) : L = L' :=
  LinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := hπ v
    exact h w

end Descend

namespace EquivariantFactorization

open BorelSpace

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (X : MixedFactorization S F)
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.carrier →ₗ[ℂ] V}
  (hπ : Function.Surjective π) (hrep : ∀ h w, π w = 0 → π (X.rep h w) = 0)
  (hsign : ∀ w, π w = 0 → π (X.sign w) = 0)
  (hdiff : ∀ T z w, π w = 0 → π (X.diff T z w) = 0)

/-- The representation of the quotient. -/
def quotientRep : Representation ℂ (EquivGroup G n ℓ) V where
  toFun h := descend hπ (X.rep h)
  map_one' := ext_of_surjective hπ fun w => by
    rw [descend_apply hπ (hrep 1), map_one]
    rfl
  map_mul' g h := ext_of_surjective hπ fun w => by
    rw [descend_apply hπ (hrep _), Module.End.mul_apply, descend_apply hπ (hrep h),
      descend_apply hπ (hrep g), map_mul]
    rfl

theorem quotientRep_apply (h : EquivGroup G n ℓ) (w : X.carrier) :
    X.quotientRep hπ hrep h (π w) = π (X.rep h w) :=
  descend_apply hπ (hrep h) w

theorem isRationalRep_quotientRep : IsRationalRep R₀ (X.quotientRep hπ hrep) := fun v => by
  obtain ⟨w, rfl⟩ := hπ v
  simp only [quotientRep_apply]
  exact linearMap_comp_mem_regularMaps π (X.rational w)

/-- The field of the quotient. -/
def quotientField : S.Field V V :=
  fun T z => descend hπ (X.diff T z)

include hdiff in
theorem quotientField_apply (T : Finset (Root n ℓ)) (z : S.Point) (w : X.carrier) :
    X.quotientField hπ T z (π w) = π (X.diff T z w) :=
  descend_apply hπ (hdiff T z) w

include hsign hdiff in
theorem quotientField_parity (T : Finset (Root n ℓ)) (z : S.Point) (v : V) :
    descend hπ X.sign (X.quotientField hπ T z v) =
      (-1 : ℂ) ^ (1 + (T.card : ℤ)) • X.quotientField hπ T z (descend hπ X.sign v) := by
  obtain ⟨w, rfl⟩ := hπ v
  rw [X.quotientField_apply hπ hdiff, descend_apply hπ hsign, descend_apply hπ hsign,
    X.quotientField_apply hπ hdiff, X.homogeneous.parity, map_smul]

include hsign hdiff in
/-- The surjection commutes with the total operators. -/
theorem totalOp_quotient {m : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.cochains X.carrier) :
    S.totalOp (X.quotientRep hπ hrep) (descend hπ X.sign) (X.quotientField hπ)
        (Forms.mapValues π m) = Forms.mapValues π (X.total m) := by
  have hσ : ∀ v, descend hπ X.sign (descend hπ X.sign v) = v := fun v => by
    obtain ⟨w, rfl⟩ := hπ v
    rw [descend_apply hπ hsign, descend_apply hπ hsign, X.sign_sign]
  funext T z
  simp only [totalOp, ce, Pi.add_apply, Forms.mapValues_apply, map_add]
  congr 1
  · exact congrFun (congrFun (ceOn_applyMap (S := S) (L := fun _ : S.Point => π) X.rational
      (ρ' := X.quotientRep hπ hrep) (fun a t _ w => (X.quotientRep_apply hπ hrep _ w).symm)
      Finset.univ hm) T) z
  · simp only [act, Forms.mul, map_sum, map_smul, LinearMap.id_apply,
      conjParity_pow_of_parity (σ := descend hπ X.sign) (σ' := descend hπ X.sign) hσ
        (fun T z v => X.quotientField_parity hπ hsign hdiff T z v),
      X.homogeneous.conjParity_pow X.sign_sign, LinearMap.smul_apply, Forms.mapValues_apply,
      X.quotientField_apply hπ hdiff]

/-- **The quotient of a factorisation.** -/
def quotientObj : MixedFactorization S F where
  carrier := V
  rep := X.quotientRep hπ hrep
  rational := X.isRationalRep_quotientRep hπ hrep
  sign := descend hπ X.sign
  sign_sign v := by
    obtain ⟨w, rfl⟩ := hπ v
    rw [descend_apply hπ hsign, descend_apply hπ hsign, X.sign_sign]
  sign_rep h v := by
    obtain ⟨w, rfl⟩ := hπ v
    rw [quotientRep_apply, descend_apply hπ hsign, X.sign_rep, descend_apply hπ hsign,
      quotientRep_apply]
  diff := X.quotientField hπ
  homogeneous :=
    { regular := fun T v => by
        obtain ⟨w, rfl⟩ := hπ v
        simp only [X.quotientField_apply hπ hdiff]
        exact linearMap_comp_mem_regularMaps π (X.homogeneous.regular T w)
      parity := X.quotientField_parity hπ hsign hdiff
      equivariant := fun s T z v => by
        obtain ⟨w, rfl⟩ := hπ v
        rw [quotientRep_apply, X.quotientField_apply hπ hdiff, X.quotientField_apply hπ hdiff,
          X.homogeneous.equivariant, map_smul, quotientRep_apply] }
  filtered := by
    obtain ⟨N, Φ, h0, hN, hanti, hr, hs, hd⟩ := X.filtered
    refine ⟨N, fun k => (Φ k).map π, ?_, ?_, fun i j h => Submodule.map_mono (hanti h),
      fun k h v hv => ?_, fun k v hv => ?_, fun T hT z k v hv => ?_⟩
    · show (Φ 0).map π = ⊤
      rw [h0, Submodule.map_top, LinearMap.range_eq_top.2 hπ]
    · show (Φ N).map π = ⊥
      rw [hN, Submodule.map_bot]
    all_goals obtain ⟨w, hw, rfl⟩ := hv
    · exact ⟨_, hr k h w hw, (X.quotientRep_apply hπ hrep h w).symm⟩
    · exact ⟨_, hs k w hw, (descend_apply hπ hsign w).symm⟩
    · exact ⟨_, hd T hT z k w hw, (X.quotientField_apply hπ hdiff T z w).symm⟩
  total_total := total_total_of_const (X.isRationalRep_quotientRep hπ hrep)
    (fun v => by
      obtain ⟨w, rfl⟩ := hπ v
      rw [descend_apply hπ hsign, descend_apply hπ hsign, X.sign_sign])
    (fun T v => by
      obtain ⟨w, rfl⟩ := hπ v
      simp only [X.quotientField_apply hπ hdiff]
      exact linearMap_comp_mem_regularMaps π (X.homogeneous.regular T w))
    (X.quotientField_parity hπ hsign hdiff) fun v => by
      obtain ⟨w, rfl⟩ := hπ v
      have hw := const_mem_cochains (S := S) w
      have e : Forms.mapValues π (Forms.single (∅ : Finset (Root n ℓ)) fun _ : S.Point => w) =
          Forms.single ∅ fun _ => π w := by
        funext T z
        by_cases hT : T = ∅ <;> simp [Forms.single, hT]
      rw [← e, X.totalOp_quotient hπ hrep hsign hdiff hw,
        X.totalOp_quotient hπ hrep hsign hdiff (X.total_mem_cochains hw),
        show X.total (X.total _) = _ from X.total_total _ hw]
      funext T z
      exact map_smul π (F z) _

theorem quotientObj_rep (h : EquivGroup G n ℓ) (w : X.carrier) :
    (X.quotientObj hπ hrep hsign hdiff).rep h (π w) = π (X.rep h w) :=
  X.quotientRep_apply hπ hrep h w

theorem quotientObj_sign (w : X.carrier) :
    (X.quotientObj hπ hrep hsign hdiff).sign (π w) = π (X.sign w) :=
  descend_apply hπ hsign w

theorem quotientObj_diff (T : Finset (Root n ℓ)) (z : S.Point) (w : X.carrier) :
    (X.quotientObj hπ hrep hsign hdiff).diff T z (π w) = π (X.diff T z w) :=
  X.quotientField_apply hπ hdiff T z w

end EquivariantFactorization

end MatrixFactorization
