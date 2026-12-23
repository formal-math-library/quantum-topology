/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.NormalSurfaces.SeifertClass.CoverSheets
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass

/-!
# Injective loops on a fibre

Two injective loops at one point that run in one fibre give one class up to sign, and a central
class of a loop based at the base point is the class of that loop.

## Main results

* `NormalSurfaces.SeifertClass.eq_or_eq_inv_of_fibre_loops`: the two classes.
* `NormalSurfaces.SeifertClass.eq_mapOfEq_of_commute`: the central class.
-/

open Set Topology Manifold3 FundamentalGroup

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- **Two injective loops of a fibre have one class up to sign.** -/
theorem eq_or_eq_inv_of_fibre_loops {A : Set M} {x₀ : A} (F G : C(Circle, A)) (hF : F 1 = x₀)
    (hG : G 1 = x₀) (hFi : Function.Injective F) (hGi : Function.Injective G)
    (hFb : ∀ u, S.fibreMk (F u : M) = S.fibreMk (x₀ : M))
    (hGb : ∀ u, S.fibreMk (G u : M) = S.fibreMk (x₀ : M)) :
    mapOfEq G hG (Circle.positiveGenerator 1) = mapOfEq F hF (Circle.positiveGenerator 1) ∨
      mapOfEq G hG (Circle.positiveGenerator 1) =
        (mapOfEq F hF (Circle.positiveGenerator 1))⁻¹ := by
  obtain ⟨e⟩ := S.nonempty_fibre_homeomorph (x₀ : M)
  let F' : C(Circle, Circle) := ⟨fun u => e ⟨(F u : M), S.fibreMk_eq_iff.1 (hFb u)⟩,
    e.continuous.comp ((continuous_subtype_val.comp F.continuous).subtype_mk _)⟩
  let G' : C(Circle, Circle) := ⟨fun u => e ⟨(G u : M), S.fibreMk_eq_iff.1 (hGb u)⟩,
    e.continuous.comp ((continuous_subtype_val.comp G.continuous).subtype_mk _)⟩
  have hF'i : Function.Injective F' := fun u v h =>
    hFi (Subtype.ext (congrArg (fun z : {y | S.fibres.r y (x₀ : M)} => (z : M)) (e.injective h)))
  let φ : Circle ≃ₜ Circle := F'.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F'
      ⟨hF'i, Circle.surjective_of_continuous_of_injective F'.continuous hF'i⟩)
  let σ : C(Circle, Circle) := (φ.symm : C(Circle, Circle)).comp G'
  have hσ : G = F.comp σ := ContinuousMap.ext fun u => by
    have h : F' (σ u) = G' u := φ.apply_symm_apply (G' u)
    exact Subtype.ext
      (congrArg (fun z : {y | S.fibres.r y (x₀ : M)} => (z : M)) (e.injective h)).symm
  have hσ1 : σ 1 = 1 := hFi ((DFunLike.congr_fun hσ 1).symm.trans (hG.trans hF.symm))
  have hσi : Function.Injective σ := fun u v h =>
    hGi (by rw [hσ]; exact congrArg F h)
  have hc : (F.comp σ) 1 = x₀ := (congrArg F hσ1).trans hF
  rw [mapOfEq_congr hσ hG hc, ← mapOfEq_mapOfEq F σ hσ1 hF]
  rcases mapOfEq_positiveGenerator_of_injective σ hσi hσ1 with h | h
  · exact Or.inl (congrArg _ h)
  · exact Or.inr ((congrArg _ h).trans (map_inv _ _))

/-- A central class of a loop based at the base point is its class. -/
theorem eq_mapOfEq_of_commute {X : Type*} [TopologicalSpace X] {x₀ : X} {γ : C(Circle, X)}
    (h1 : γ 1 = x₀) {c : FundamentalGroup X x₀} (hc : RepresentsLoop c γ)
    (hcomm : ∀ a, Commute c a) : c = mapOfEq γ h1 (Circle.positiveGenerator 1) := by
  subst h1
  have h : RepresentsLoop (FundamentalGroup.map γ 1 (circleClass (ContinuousMap.id Circle))) γ :=
    (representsLoop_circleClass (ContinuousMap.id Circle)).map γ
  obtain ⟨a, ha⟩ := isConj_iff.1 (hc.isConj h)
  rw [mapOfEq_rfl, positiveGenerator_one, ← ha, ← (hcomm a).eq, mul_inv_cancel_right]

end NormalSurfaces.SeifertClass
