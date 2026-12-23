/-
Naturality of the filtration of the skein algebra by intersection numbers.
-/
import Canon.Lemmas.Skein.EvenTransfer
import Canon.Lemmas.Surface.Intersection
import Canon.Skein.IntersectionFiltration

/-!
# The filtration by intersection numbers and diffeomorphisms

The isomorphism of skein algebras induced by an orientation-preserving diffeomorphism `Φ` of
surfaces without boundary points carries the filtration associated to a finite set `𝒜` of subsets to
the filtration associated to the images of the members of `𝒜`.

## Main results

* `Skein.mapAlgEquiv_mem_intersectionFiltration_iff`: the isomorphism and the filtrations.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'} {R : Type*} [CommRing R]
  {A : Rˣ}

/-- The sum of the intersection numbers of a subset with finitely many others does not change under
a homeomorphism. -/
theorem sum_map_geometricIntersection_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (𝒜 : Finset (Set X)) (α : Set X) :
    ∑ a ∈ 𝒜.map ⟨image e, e.injective.image_injective⟩, geometricIntersection (e '' α) a =
      ∑ a ∈ 𝒜, geometricIntersection α a := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => geometricIntersection_image e α a

/-- **Naturality of the filtration.**  A skein lies in a term of the filtration associated to `𝒜`
exactly when its image under the isomorphism of skein algebras induced by an orientation-preserving
diffeomorphism lies in the same term of the filtration associated to the images. -/
theorem mapAlgEquiv_mem_intersectionFiltration_iff (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (hΦ : o.Preserves o' Φ)
    (hF : ∀ x : F, I.IsInteriorPoint x) (𝒜 : Finset (Set F)) {n : ℕ} {x : SkeinAlgebra o R A} :
    SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ x ∈ intersectionFiltration o' R A
        (𝒜.map ⟨image Φ, Φ.injective.image_injective⟩) n ↔
      x ∈ intersectionFiltration o R A 𝒜 n := by
  have key : (intersectionFiltration o R A 𝒜 n).map
      (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).toLinearMap =
      intersectionFiltration o' R A (𝒜.map ⟨image Φ, Φ.injective.image_injective⟩) n := by
    unfold intersectionFiltration
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨α, ⟨hα, hn⟩, rfl⟩, rfl⟩
      exact ⟨Φ '' α, ⟨hα.image_homeomorph Φ.toHomeomorph,
        (sum_map_geometricIntersection_image Φ.toHomeomorph 𝒜 α).trans_le hn⟩,
        (SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ hΦ hF α).symm⟩
    · rintro ⟨β, ⟨hβ, hn⟩, rfl⟩
      have hΦβ : Φ '' (Φ.symm '' β) = β := by
        rw [image_image]
        simp
      refine ⟨_, ⟨Φ.symm '' β, ⟨hβ.image_homeomorph Φ.symm.toHomeomorph, ?_⟩, rfl⟩, ?_⟩
      · refine (sum_map_geometricIntersection_image Φ.toHomeomorph 𝒜 _).symm.trans_le ?_
        exact (congrArg (fun γ => ∑ a ∈ 𝒜.map ⟨image Φ, Φ.injective.image_injective⟩,
          geometricIntersection γ a) hΦβ).trans_le hn
      · exact (SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ hΦ hF _).trans
          (congrArg _ hΦβ)
  rw [← key]
  exact (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).injective.mem_set_image

end Skein
