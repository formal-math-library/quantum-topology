/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapBasis
import Canon.Lemmas.NormalSurfaces.SeifertClass.StandardBasis
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.OfStrips

/-!
# A non-orientable base has bases on reflected strips

The basis of a non-orientable surface less one point reads the circle round the point as the
product of the squares or its inverse.  In the second case the reversal of the generators puts it
right: each new generator is a conjugate of an old strip run backwards, which is again a strip.

## Main results

* `NormalSurfaces.SeifertClass.hasCrosscapBasis`: the basis.
-/

open Set Function Topology FundamentalGroup
open NormalSurfaces.SeifertClass.Crosscap (boundaryWord boundaryWord_last
  exists_mulEquiv_crosscap_punctured)

noncomputable section

namespace NormalSurfaces.SeifertClass

/-- The generators of a non-orientable surface less one point as those of the base. -/
def crosscapEquiv (g : ℕ) : Fin g ⊕ Fin 0 ≃ Gen false g 0 where
  toFun := Sum.elim (fun j => Sum.inr (j, ())) fun k => k.elim0
  invFun := Sum.elim (fun k => k.elim0) fun p => Sum.inl p.1
  left_inv := by rintro (j | k) <;> first | rfl | exact k.elim0
  right_inv := by rintro (k | ⟨j, u⟩) <;> first | rfl | exact k.elim0

/-- The word of the one puncture is the relator of the surface. -/
theorem map_crosscapEquiv_boundaryWord (g : ℕ) :
    FreeGroup.freeGroupCongr (crosscapEquiv g) (boundaryWord g 0 (Fin.last 0)) =
      surfaceWord false g 0 := by
  simp only [boundaryWord_last, List.finRange_zero, List.map_nil, List.prod_nil, one_mul,
    surfaceWord, map_list_prod, List.map_map]
  exact congrArg List.prod (congrArg₂ List.map (funext fun j => by simp [crosscapEquiv]) rfl)

/-- A reflected strip run backwards is a reflected strip. -/
theorem strip_neg {X : Type*} [TopologicalSpace X] {G : C(ℝ × ℝ, X)} (hG : IsLocallyInjective G)
    (hper : ∀ t v, G (t + 1, v) = G (t, -v)) {c : C(Circle, X)}
    (hc : ∀ t : ℝ, G (t, 0) = c (Circle.exp (2 * Real.pi * t))) :
    ∃ (c' : C(Circle, X)) (G' : C(ℝ × ℝ, X)), (∀ z, c' z = c z⁻¹) ∧ IsLocallyInjective G' ∧
      (∀ t v, G' (t + 1, v) = G' (t, -v)) ∧
      ∀ t : ℝ, G' (t, 0) = c' (Circle.exp (2 * Real.pi * t)) := by
  refine ⟨c.comp ⟨fun z => z⁻¹, continuous_inv⟩, G.comp ⟨fun p => (-p.1, p.2), by fun_prop⟩,
    fun z => rfl, fun p => ?_, fun t v => ?_, fun t => ?_⟩
  · obtain ⟨U, hU, hp, hi⟩ := hG (-p.1, p.2)
    refine ⟨(fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' U, hU.preimage (by fun_prop), hp,
      fun a ha b hb e => ?_⟩
    have := hi ha hb e
    exact Prod.ext (neg_injective (congrArg Prod.fst this)) (congrArg Prod.snd this :)
  · show G (-(t + 1), v) = G (-t, -v)
    have h := hper (-(t + 1)) (-v)
    rw [neg_neg] at h
    rw [← h, show -(t + 1) + 1 = -t by ring]
  · show G (-t, 0) = c (Circle.exp (2 * Real.pi * t))⁻¹
    rw [hc, ← Circle.exp_neg, mul_neg]

/-- **A non-orientable base has a basis on reflected strips.** -/
theorem hasCrosscapBasis {B : Type*} [TopologicalSpace B] [T2Space B] {g : ℕ}
    (hB : Surface.IsNonorientableOfGenus B g) (hplanar : ∀ x : B, Surface.IsPlanarAt x)
    {D : ℂ → B} (hD : IsOpenEmbedding D) : HasCrosscapBasis (D 0) D g := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  have he : ∀ z : Circle, e (Surface.circlePlane z) = z := fun z => by
    show Complex.orthonormalBasisOneI.repr.symm _ = _
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext i
    fin_cases i <;> simp [Surface.circlePlane, Complex.orthonormalBasisOneI_repr_apply]
  let x₀ : ↥({D 0}ᶜ : Set B) := ⟨D 1, hD.injective.ne one_ne_zero⟩
  obtain ⟨ψ₀, hψ, hstrip⟩ := exists_mulEquiv_crosscap_punctured (m := 0) hB hplanar
    (ι := (Subtype.val : ↥({D 0}ᶜ : Set B) → B)) IsEmbedding.subtypeVal
    (D := fun _ => D ∘ e) (fun _ => hD.comp e.isOpenEmbedding)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h)
    (by
      rw [Subtype.range_coe, Set.range_const, comp_apply]
      simp [e]) x₀
  obtain ⟨s, hs⟩ := hψ (Fin.last 0)
  let ψ₁ := ψ₀.trans (FreeGroup.freeGroupCongr (crosscapEquiv g))
  have hsymm : ∀ w, ψ₀.symm w = ψ₁.symm (FreeGroup.freeGroupCongr (crosscapEquiv g) w) :=
    fun w => by simp only [ψ₁, MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]
  have hrim : ∀ μ : C(Circle, ↥({D 0}ᶜ : Set B)), (∀ z, (μ z : B) = D z) →
      RepresentsLoop (ψ₁.symm (surfaceWord false g 0) ^ (s : ℤ)) μ := fun μ hμ => by
    have h := hs μ fun z => by rw [hμ, comp_apply, he]
    rwa [map_zpow, hsymm, map_crosscapEquiv_boundaryWord] at h
  have hletter : ∀ p : Fin g × cond false Bool Unit, ∃ (c : C(Circle, ↥({D 0}ᶜ : Set B)))
      (G : C(ℝ × ℝ, ↥({D 0}ᶜ : Set B))),
      RepresentsLoop (ψ₁.symm (FreeGroup.of (Sum.inr p))) c ∧ IsLocallyInjective G ∧
        (∀ t v, G (t + 1, v) = G (t, -v)) ∧
        ∀ t : ℝ, G (t, 0) = c (Circle.exp (2 * Real.pi * t)) := fun p => by
    obtain ⟨G, hGc, -, hGi, hper, c, hcG, hc⟩ := hstrip p.1
    refine ⟨c, ⟨G, hGc⟩, ?_, hGi, hper, fun t => (hcG t).symm⟩
    rw [hsymm] at hc
    obtain ⟨j, ⟨⟩⟩ := p
    simpa [crosscapEquiv] using hc
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨x₀, ψ₁, fun μ hμ => by simpa using hrim μ hμ, hletter⟩
  · refine ⟨x₀, ψ₁.trans (reverseWordEquiv false g 0), fun μ hμ => ?_, fun p => ?_⟩
    · show RepresentsLoop (ψ₁.symm (reverseHom false g 0 (surfaceWord false g 0))) μ
      simpa [reverseHom_surfaceWord] using hrim μ hμ
    · obtain ⟨c, G, hc, hGi, hper, hcG⟩ := hletter p
      obtain ⟨c', G', hc', hG', hper', hcG'⟩ := strip_neg hGi hper hcG
      refine ⟨c', G', ?_, hG', hper', hcG'⟩
      show RepresentsLoop (ψ₁.symm (reverseHom false g 0 (FreeGroup.of (Sum.inr p)))) c'
      refine (hc.inv hc').iff_isConj.2 ?_
      obtain ⟨j, ⟨⟩⟩ := p
      rw [← map_inv]
      refine ψ₁.symm.toMonoidHom.map_isConj
        (isConj_iff.2 ⟨(tailProd (handleWord false g 0) j)⁻¹, ?_⟩)
      simp [reverseHom, reverseHandle]

end NormalSurfaces.SeifertClass
