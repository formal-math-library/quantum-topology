/-
The reversal of a taut sutured manifold is taut.
-/
import Canon.Lemmas.Sutured.Reversal

/-!
# Tautness of reversed sutured manifolds

Exchanging `R₊` and `R₋` and reversing the orientation changes neither `R(γ)` nor, up to sign, its
class relative to the sutures: a map to the circle that represents the class is replaced by its
inverse.  So the reversal of a taut sutured manifold is taut.

## Main results

* `Sutured.SuturedManifold.IsReversal.isHomologousToR`
* `Sutured.SuturedManifold.IsReversal.isTaut`
-/

open scoped Manifold ContDiff
open Set

namespace Sutured.SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- The reversal has the same surface `R(γ)`. -/
theorem IsReversal.surfaceR_eq (h : γ.IsReversal γ') : γ'.surfaceR = γ.surfaceR := by
  rw [surfaceR, surfaceR, h.rPlus_eq, h.rMinus_eq, union_comm]

/-- A surface that represents the class of `R(γ)` represents that of the reversal. -/
theorem IsReversal.isHomologousToR (h : γ.IsReversal γ') {S : Set M} (hS : γ.IsHomologousToR S) :
    γ'.IsHomologousToR S := by
  classical
  obtain ⟨f, p, U, e, h1, hp, hU, hpU, hfS, he, hd⟩ := hS
  have hpre : (fun x => (f x)⁻¹) ⁻¹' (Inv.inv ⁻¹' U) = f ⁻¹' U := by
    ext x
    simp only [mem_preimage, inv_inv]
  refine ⟨⟨fun x => (f x)⁻¹, f.continuous.inv⟩, p⁻¹, Inv.inv ⁻¹' U,
    (Homeomorph.setCongr hpre).trans (e.trans (((Homeomorph.inv Circle).subtype
      (q := fun z => z ∈ Inv.inv ⁻¹' U) fun z => by
        simp only [Homeomorph.coe_inv, mem_preimage, inv_inv]).prodCongr (Homeomorph.refl S))),
    fun x hx => ?_, inv_ne_one.2 hp, hU.preimage continuous_inv, ?_, ?_, fun x => ?_,
    fun c θ hθ => ?_⟩
  · exact inv_eq_one.2 (h1 x (h.surfaceR_eq ▸ hx))
  · rwa [mem_preimage, inv_inv]
  · rw [← hfS]
    ext x
    exact inv_inj
  · exact congrArg Inv.inv (he _)
  · obtain ⟨hl, ha⟩ := hd c ⟨fun t => -θ t, θ.continuous.neg⟩ fun t => by
      show Circle.exp (-θ t) = _
      rw [Circle.exp_neg, hθ t]
      exact inv_inv _
    refine ⟨fun hc => neg_injective (hl hc), fun h0 h1 => ?_⟩
    have key : ∀ x ∈ γ'.surfaceR,
        (if x ∈ γ'.rPlus then (1 : ℝ) else 0) = 1 - if x ∈ γ.rPlus then 1 else 0 := by
      intro x hx
      rw [h.rPlus_eq]
      rcases h.surfaceR_eq ▸ hx with hx' | hx'
      · rw [if_pos hx', if_neg (disjoint_left.1 γ.disjoint_rPlus_rMinus hx'), sub_self]
      · rw [if_pos hx', if_neg (disjoint_right.1 γ.disjoint_rPlus_rMinus hx'), sub_zero]
    have h' := ha (h.surfaceR_eq ▸ h0) (h.surfaceR_eq ▸ h1)
    rw [key _ h0, key _ h1]
    change -θ 1 - -θ 0 = _ at h'
    linarith

/-- **The reversal of a taut sutured manifold is taut.** -/
theorem IsReversal.isTaut (h : γ.IsReversal γ') (hγ : γ.IsTaut) : γ'.IsTaut := by
  obtain ⟨hi, hs, hl, c, hc, hmin⟩ := hγ
  rw [IsTaut, h.surfaceR_eq]
  exact ⟨hi, hs, hl, c, hc, fun S c' hS => hmin S c' (h.symm.isHomologousToR hS)⟩

end Sutured.SuturedManifold
