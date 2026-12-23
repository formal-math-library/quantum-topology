/-
A surgery map followed by an orientation-preserving diffeomorphism is a surgery map.
-/
import Canon.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Surgery maps and diffeomorphisms of the result

If `g : Y → M` exhibits the oriented manifold `M` as the result of a surgery on `Y` and
`ψ : M → M'` is an orientation-preserving diffeomorphism, possibly onto a manifold with another
model, then `ψ ∘ g` exhibits `M'` as the result of the same surgery.

## Main results

* `Manifold3.IsSurgeryMap.comp_diffeomorph`: a surgery map followed by an orientation-preserving
  diffeomorphism is a surgery map.
-/

open scoped Manifold ContDiff
open Set

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oM : Manifold.Orientation I' M}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H'' M']
  [IsManifold I'' ∞ M'] {oM' : Manifold.Orientation I'' M'}

/-- A surgery map followed by an orientation-preserving diffeomorphism of the result, possibly
onto a manifold with another model, is a surgery map for the same tube and coefficients. -/
theorem IsSurgeryMap.comp_diffeomorph {g : Y → M} (hg : IsSurgeryMap oY T p q oM g)
    (ψ : M ≃ₘ^∞⟮I', I''⟯ M') (hψ : oM.Preserves oM' ψ) :
    IsSurgeryMap oY T p q oM' (fun y => ψ (g y)) := by
  obtain ⟨hT2, hTo, h, r, s, he, hgs, ⟨oU, hoU, hgo⟩, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ :=
    hg
  refine ⟨ψ.toHomeomorph.t2Space, hTo, fun i z => ψ (h i z), r, s,
    ψ.toHomeomorph.isOpenEmbedding.comp he, ψ.contMDiff.comp hgs,
    ⟨oU, hoU, fun y => (hψ _).comp (hgo y) (ψ.mdifferentiable (by simp) _)
      ((hgs y).mdifferentiableAt (by simp))⟩,
    fun i => ψ.contMDiff.comp (hhs i),
    fun i z => (hψ _).comp (hho i z) (ψ.mdifferentiable (by simp) _)
      ((hhs i z).mdifferentiableAt (by simp)),
    ?_, hdet, fun i y t u θ hy => congrArg ψ (hglue i y t u θ hy),
    fun i j t t' w w' e => hinj i j t t' w w' (ψ.injective e),
    fun i t ⟨y, hy⟩ => hcore i t ⟨y, ψ.injective hy⟩⟩
  rw [eq_univ_iff_forall]
  intro m
  have hm : ψ.symm m ∈ range (fun y : L.complement => g y) ∪ ⋃ i, range (h i) :=
    hcov ▸ mem_univ _
  rcases hm with ⟨y, hy⟩ | hm
  · exact Or.inl ⟨y, by simp [hy]⟩
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
    exact Or.inr (mem_iUnion.2 ⟨i, z, by simp [hz]⟩)

end Manifold3
