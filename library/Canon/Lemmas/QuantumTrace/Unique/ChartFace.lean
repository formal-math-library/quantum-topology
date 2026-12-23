/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.DiagramCrossing
import Canon.Lemmas.QuantumTrace.Unique.FaceChart

/-!
# Charts of a face from charts of the plane of barycentric coordinates

Let `κ` be a smooth map of the plane to the plane of barycentric coordinates which, on a
rectangle `s × t`, is injective with a positive Jacobian and has its values in the open
triangle.  Such a map is only controlled on the rectangle, so it is composed with two clamps:
smooth increasing functions `β₁`, `β₂` of the line with values in `s` and in `t`.  In a face
`f₀` of a smooth ideal triangulation of an oriented surface whose three sides lie on three
different edges, the point of the face with the barycentric coordinates
`κ (β₁ (p 0), β₂ (p 1))` then depends smoothly and injectively on the point `p` of the plane,
and this map of the plane to the surface preserves the orientations.

## Main statement

* `Skein.faceChart_of_clamp`: the chart of a face given by a clamped chart of the plane of
  barycentric coordinates is smooth, injective and preserves the orientations.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : Surface.IdealTriangulation S F E} {κ : ℝ × ℝ → Fin 3 → ℝ}

/-- **The chart of a face given by a clamped chart.**  Let `κ` be a smooth map of the plane to
the plane of barycentric coordinates which on the rectangle `s × t` is injective with a
positive Jacobian and has its values in the open triangle, and let `β₁`, `β₂` be smooth
functions of the line with positive derivatives and with values in `s` and in `t`.  In a face
`f₀` of a smooth ideal triangulation whose three sides lie on three different edges, the map
sending the point `p` of the plane to the point of the face with the barycentric coordinates
`κ (β₁ (p 0), β₂ (p 1))` is smooth, injective and preserves the orientations. -/
theorem faceChart_of_clamp (h : lam.IsSmooth (𝓡∂ 2) o) {f₀ : F}
    (hf : Function.Injective (lam.side f₀)) (hκ : ContDiff ℝ ∞ κ) {s t : Set ℝ}
    (hinj : InjOn κ (s ×ˢ t)) (hpos : ∀ u ∈ s, ∀ v ∈ t, ∀ i, 0 < κ (u, v) i)
    (hsum : ∀ u ∈ s, ∀ v ∈ t, κ (u, v) 0 + κ (u, v) 1 + κ (u, v) 2 = 1)
    (hjac : ∀ u ∈ s, ∀ v ∈ t, 0 < planeJac κ (u, v)) {β₁ β₂ : ℝ → ℝ}
    (hβ₁ : ContDiff ℝ ∞ β₁) (hβ₂ : ContDiff ℝ ∞ β₂) (hd₁ : ∀ x, 0 < deriv β₁ x)
    (hd₂ : ∀ x, 0 < deriv β₂ x) (hm₁ : ∀ x, β₁ x ∈ s) (hm₂ : ∀ x, β₂ x ∈ t) :
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (fun p : EuclideanSpace ℝ (Fin 2) =>
        lam.arcCurve f₀ (fun _ => κ (β₁ (p 0), β₂ (p 1))) 0) ∧
      Function.Injective (fun p : EuclideanSpace ℝ (Fin 2) =>
        lam.arcCurve f₀ (fun _ => κ (β₁ (p 0), β₂ (p 1))) 0) ∧
      (Manifold.Orientation.euclidean 2).Preserves o (fun p : EuclideanSpace ℝ (Fin 2) =>
        lam.arcCurve f₀ (fun _ => κ (β₁ (p 0), β₂ (p 1))) 0) := by
  -- the clamped chart, and its two plane coordinates in the face
  set G : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun w => (β₁ (w 0), β₂ (w 1)) with hG
  set Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => !₂[κ (G w) 1, κ (G w) 2] with hQ
  have hQκ : ∀ w, Surface.planeToTriangle (Q w) = κ (G w) := by
    intro w
    have hs := hsum _ (hm₁ (w 0)) _ (hm₂ (w 1))
    funext i
    fin_cases i
    · change 1 - κ (G w) 1 - κ (G w) 2 = κ (G w) 0
      change κ (G w) 0 + κ (G w) 1 + κ (G w) 2 = 1 at hs
      linarith
    · rfl
    · rfl
  have hmem : ∀ w, Surface.planeToTriangle (Q w) ∈ Surface.idealTriangle := by
    intro w
    refine Surface.planeToTriangle_mem_of_pos fun i => ?_
    rw [hQκ w]
    exact hpos _ (hm₁ (w 0)) _ (hm₂ (w 1)) i
  set ψ : EuclideanSpace ℝ (Fin 2) → S :=
    fun w => lam.faceMap f₀ ⟨Surface.planeToTriangle (Q w), hmem w⟩ with hψ
  have hψeq : (fun p : EuclideanSpace ℝ (Fin 2) =>
      lam.arcCurve f₀ (fun _ => κ (β₁ (p 0), β₂ (p 1))) 0) = ψ := by
    funext w
    have hm : κ (G w) ∈ Surface.idealTriangle := by
      have := hmem w
      rwa [hQκ] at this
    rw [lam.arcCurve_of_mem f₀ (x := fun _ => κ (β₁ (w 0), β₂ (w 1))) (τ := 0) hm]
    exact congrArg (lam.faceMap f₀) (Subtype.ext (hQκ w).symm)
  rw [hψeq]
  refine ⟨?_, fun w w' hww => ?_, fun x => ?_⟩
  · -- smoothness
    have hGs : ContDiff ℝ ∞ G :=
      (hβ₁.comp
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).prodMk
      (hβ₂.comp (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
    have hQs : ContDiff ℝ ∞ Q := by
      have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun w => κ (G w) j := fun j =>
        contDiff_pi.1 (hκ.comp hGs) j
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact hc 1
      · exact hc 2
    obtain ⟨_, hg⟩ := h
    obtain ⟨g, hgf, hgsm, -⟩ := hg f₀
    have e : ψ = g ∘ Q := funext fun w => (hgf _ (hmem w)).symm
    rw [e]
    exact hgsm.comp_contMDiff hQs.contMDiff hmem
  · -- injectivity
    have e : Surface.planeToTriangle (Q w) = Surface.planeToTriangle (Q w') :=
      congrArg Subtype.val ((lam.faceMap_injective_iff f₀).2 hf hww)
    rw [hQκ, hQκ] at e
    have hGm : ∀ v, G v ∈ s ×ˢ t := fun v => ⟨hm₁ _, hm₂ _⟩
    have e' := hinj (hGm w) (hGm w') e
    ext k
    fin_cases k
    · exact (strictMono_of_deriv_pos hd₁).injective (congrArg Prod.fst e')
    · exact (strictMono_of_deriv_pos hd₂).injective (congrArg Prod.snd e')
  · -- orientation: the Jacobian of the clamped chart is positive
    set G' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
      (deriv β₁ (x 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).prod
        (deriv β₂ (x 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) with hG'
    have hGd : HasFDerivAt G G' x :=
      ((hβ₁.differentiable (by simp) (x 0)).hasDerivAt.comp_hasFDerivAt x
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).prodMk
      ((hβ₂.differentiable (by simp) (x 1)).hasDerivAt.comp_hasFDerivAt x
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt)
    have hκd : HasFDerivAt (fun w => κ (G w)) ((fderiv ℝ κ (G x)).comp G') x :=
      ((hκ.differentiable (by simp)) (G x)).hasFDerivAt.comp x hGd
    have hL : ∀ j : Fin 3, HasFDerivAt (fun w => κ (G w) j)
        ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
          ((fderiv ℝ κ (G x)).comp G')) x := fun j =>
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x hκd
    have e0 : G' (EuclideanSpace.single 0 1) = deriv β₁ (x 0) • ((1 : ℝ), (0 : ℝ)) := by
      simp [hG']
    have e1 : G' (EuclideanSpace.single 1 1) = deriv β₂ (x 1) • ((0 : ℝ), (1 : ℝ)) := by
      simp [hG']
    have hJ := hjac _ (hm₁ (x 0)) _ (hm₂ (x 1))
    refine preservesAt_of_faceMap_euclidean h f₀ hmem (fun _ => rfl) x (hL 1) (hL 2) ?_
    simp only [ContinuousLinearMap.comp_apply, e0, e1, map_smul, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    have e : deriv β₁ (x 0) * fderiv ℝ κ (G x) (1, 0) 1 *
          (deriv β₂ (x 1) * fderiv ℝ κ (G x) (0, 1) 2) -
        deriv β₂ (x 1) * fderiv ℝ κ (G x) (0, 1) 1 *
          (deriv β₁ (x 0) * fderiv ℝ κ (G x) (1, 0) 2) =
        deriv β₁ (x 0) * deriv β₂ (x 1) * planeJac κ (G x) := by
      rw [planeJac]
      ring
    rw [e]
    exact mul_pos (mul_pos (hd₁ _) (hd₂ _)) hJ

end Skein
