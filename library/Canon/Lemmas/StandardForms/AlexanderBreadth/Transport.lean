/-
Seifert surfaces under ambient isotopy.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertSurfaceFamily
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Transport of Seifert surfaces

An ambient isotopy carries an oriented surface of a link to one of the image link, and isotopic
links are joined by an ambient isotopy.

## Main results

* `StandardForms.AlexanderBreadth.exists_isOrientedSurface_image`: the image surface.
* `StandardForms.AlexanderBreadth.exists_ambient_of_isotopicB`: the isotopy between isotopic
  links, read in both directions.
* `StandardForms.AlexanderBreadth.exists_isOrientedSurface_of_isotopicB`: a surface of an
  isotopic link is carried over, with an ambient isotopy back to the given one.
-/

noncomputable section

open scoped Manifold ContDiff

namespace StandardForms.AlexanderBreadth

open Knot

variable {n : ℕ}

/-- **The end of an ambient isotopy carries Seifert surfaces to Seifert surfaces**, with the type
unchanged. -/
theorem exists_isOrientedSurface_image {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : SmoothAmbientIsotopic (𝓡 3) id Φ) (hL : ∀ i t, L' i t = Φ (L i t))
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface L F ν) :
    (∃ ν', IsSeifertMatrix.IsOrientedSurface L' (Φ '' F) ν') ∧
      ∀ {g k p : ℕ}, Surface.IsOfType F g k p → Surface.IsOfType (Φ '' F) g k p := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hΦ.exists_family
  obtain rfl : ψ 1 = Φ := hψ1
  have hmap : L.mapDiffeo (ψ 1) = L' := by
    ext i t
    simp [hL]
  refine ⟨⟨_, hmap ▸ hF.image_of_diffeomorph_family ψ
      (Link.contMDiff_prod_self_iff_contDiff.mp hψ) hψ0⟩,
    fun {g k p} hg => hg.of_homeomorph ((ψ 1).toHomeomorph.image F)⟩

/-- **Isotopic links are joined by an ambient isotopy**, whose end and its inverse are both
ambient isotopic to the identity. -/
theorem exists_ambient_of_isotopicB {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') :
    ∃ e : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      SmoothAmbientIsotopic (𝓡 3) id e ∧ SmoothAmbientIsotopic (𝓡 3) id e.symm ∧
        ∀ i t, e (L i t) = L' i t := by
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := h.exists_diffeomorph_family
  have he : SmoothAmbientIsotopic (𝓡 3) id (ψ 1) :=
    SmoothAmbientIsotopic.of_family ψ hψ hψ0 rfl
  refine ⟨ψ 1, he, ?_, hψ1⟩
  have h1 := (he.comp_right (ψ 1).symm).symm
  rwa [Function.id_comp, show (ψ 1 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ∘
    (ψ 1).symm = id from funext (ψ 1).apply_symm_apply] at h1

/-- **A Seifert surface of an isotopic link gives one of the given link**: some surface of `L` is
carried back to the given one by an ambient isotopy which carries `L` to `L₀`. -/
theorem exists_isOrientedSurface_of_isotopicB {L L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L₀) {F₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF₀ : IsSeifertMatrix.IsOrientedSurface L₀ F₀ ν₀) :
    ∃ (Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (F : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      SmoothAmbientIsotopic (𝓡 3) id Φ ∧ (∀ i t, L₀ i t = Φ (L i t)) ∧ Φ '' F = F₀ ∧
        IsSeifertMatrix.IsOrientedSurface L F ν ∧
        ∀ {g k p : ℕ}, Surface.IsOfType F₀ g k p → Surface.IsOfType F g k p := by
  obtain ⟨e, he, he', heq⟩ := exists_ambient_of_isotopicB h
  obtain ⟨⟨ν, hν⟩, htype⟩ := exists_isOrientedSurface_image he'
    (L' := L) (fun i t => by rw [← heq, e.symm_apply_apply]) hF₀
  refine ⟨e, e.symm '' F₀, ν, he, fun i t => (heq i t).symm, ?_, hν, fun {g k p} => htype⟩
  rw [Set.image_image]
  simp

end StandardForms.AlexanderBreadth
