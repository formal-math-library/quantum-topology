/-
Crossings and codes of Heegaard diagrams carried by a diffeomorphism.
-/
import Canon.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Codes of Heegaard diagrams under diffeomorphisms

A diffeomorphism `φ` of oriented manifolds which preserves orientation carries a transverse
crossing of two curves on a Heegaard surface to a transverse crossing of the same sign
(`Manifold3.IsHeegaardCrossing.map_diffeomorph`), and a code of a Heegaard diagram to a code of
the image diagram, with the same lists and signs (`Manifold3.IsHeegaardCode.map_diffeomorph`).
-/

open scoped Manifold ContDiff Real
open Set

namespace Manifold3

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']

/-- A diffeomorphism which preserves orientation carries a transverse crossing of two curves on
a Heegaard surface to a transverse crossing of the image curves, with the same sign. -/
theorem IsHeegaardCrossing.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' M'} (hφ : o.Preserves o' φ) {H₁ H₂ : Set M}
    {a b : Circle → M} {s t : Circle} {ε : ℤˣ} (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    IsHeegaardCrossing o' (φ '' H₁) (φ '' H₂) (fun z => φ (a z)) (fun z => φ (b z)) s t ε := by
  obtain ⟨⟨hT, g, hs⟩, ha, hb, hra, hrb, ψ, hψ, hψi, hψo, hψa, hψb, hψ₁, hψ₂, hψx, hψy⟩ := h
  have hinj : Function.Injective (φ : M → M') := φ.injective
  have hT' : T2Space M' := φ.toHomeomorph.t2Space
  have himg : ∀ c : Circle → M, range c ⊆ H₁ ∩ H₂ →
      range (fun z => φ (c z)) ⊆ φ '' H₁ ∩ φ '' H₂ := by
    rintro c hc _ ⟨z, rfl⟩
    exact ⟨mem_image_of_mem _ (hc ⟨z, rfl⟩).1, mem_image_of_mem _ (hc ⟨z, rfl⟩).2⟩
  refine ⟨⟨hT', g, hs.image φ.toHomeomorph⟩, φ.toHomeomorph.isEmbedding.comp ha,
    φ.toHomeomorph.isEmbedding.comp hb, himg a hra, himg b hrb, φ ∘ ψ, φ.contMDiff.comp hψ,
    hinj.comp hψi, fun v => ?_, congrArg φ hψa, congrArg φ hψb, fun v => ?_, fun v => ?_,
    fun x => ?_, fun y => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hφ (ψ v)) (hψo v)
      (φ.contMDiff.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
  · change φ (ψ v) ∈ φ '' H₁ ↔ _
    rw [hinj.mem_set_image]
    exact hψ₁ v
  · change φ (ψ v) ∈ φ '' H₂ ↔ _
    rw [hinj.mem_set_image]
    exact hψ₂ v
  · obtain ⟨θ, hθ, hxθ, he⟩ := hψx x
    exact ⟨θ, hθ, hxθ, congrArg φ he⟩
  · obtain ⟨θ, hθ, hyθ, he⟩ := hψy y
    exact ⟨θ, hθ, hyθ, congrArg φ he⟩

/-- A diffeomorphism which preserves orientation carries a code of a Heegaard diagram to a code
of the image diagram: the lists of the circles and the signs of the crossings are the same. -/
theorem IsHeegaardCode.map_diffeomorph [T2Space M] [T2Space M'] (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} (hφ : o.Preserves o' φ)
    {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*}
    {lower upper : Fin g → List X} {ε : X → ℤˣ} (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    IsHeegaardCode o' (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z)) (fun j z => φ (β j z))
      lower upper ε := by
  obtain ⟨hd, i, j, s, t, hst, hx, hinj, hall, hl, hu⟩ := h
  exact ⟨hd.image φ.toHomeomorph, i, j, s, t, hst, fun x => (hx x).map_diffeomorph φ hφ,
    fun x y hxy => hinj x y (φ.injective hxy), fun i₀ j₀ u v huv => by
      obtain ⟨x, hx⟩ := hall i₀ j₀ u v (φ.injective huv)
      exact ⟨x, congrArg φ hx⟩, hl, hu⟩

end Manifold3

