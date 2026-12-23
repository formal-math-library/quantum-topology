/-
The homomorphisms induced by composites of gluings.
-/
import Canon.Lemmas.StableMappingClass.Gluing.InducedHom

/-!
# Extension by the identity along a composite

Extending by the identity along `e' ∘ e` is extending along `e` and then along `e'`, so the
composite of the homomorphisms of mapping class groups induced along `e` and `e'` is induced along
`e' ∘ e`.

## Main results

* `StableMappingClass.IsExtensionHom.comp_of_apply_mk`: the composite of the induced
  homomorphisms.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- The extension of an extension is the extension along the composite. -/
theorem extendMap_comp {S X Y : Type*} {e : S → X} {e' : X → Y} (he : Injective e)
    (he' : Injective e') (f : S → S) (y : Y) :
    extendMap e' (extendMap e f) y = extendMap (e' ∘ e) f y := by
  by_cases hy : y ∈ range e'
  · obtain ⟨x, rfl⟩ := hy
    rw [extendMap_apply he']
    by_cases hx : x ∈ range e
    · obtain ⟨s, rfl⟩ := hx
      rw [extendMap_apply he]
      exact (extendMap_apply (he'.comp he) f s).symm
    · rw [extendMap_of_notMem e f hx, extendMap_of_notMem (e' ∘ e) f]
      rintro ⟨s, hs⟩
      exact hx ⟨s, he' hs⟩
  · rw [extendMap_of_notMem e' _ hy, extendMap_of_notMem (e' ∘ e) f]
    rintro ⟨s, hs⟩
    exact hy ⟨e s, hs⟩

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  {o' : Manifold.Orientation (𝓡∂ 2) X} {e : S → X}

omit [T2Space S] [CompactSpace X] in
/-- The extension of a diffeomorphism that is the identity near the boundary is one again, the
image missing the boundary of the target. -/
theorem extendHom_mem_nearFixing (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) e x)) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) ((𝓡∂ 2).boundary X)) (f : nearFixing o) :
    (extendHom hes hcl.injective hed heo f : X ≃ₜ X) ∈ nearFixing o' :=
  ⟨(extendHom hes hcl.injective hed heo f).2, fun _ hb =>
    extendMap_eventuallyEq_id_of_notMem hes.continuous _ (Set.disjoint_right.1 hd hb)⟩

variable {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace H' Y]
  [IsManifold I' ∞ Y] {o'' : Manifold.Orientation I' Y} {e' : X → Y}

omit [CompactSpace Y] in
/-- **The composite of induced homomorphisms is induced along the composite.**  The image of the
first map misses the boundary of the middle surface; of the second homomorphism only the values on
representatives that are the identity near the boundary are asked. -/
theorem IsExtensionHom.comp_of_apply_mk
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set X)}
    {ψ : Surface.Mod o' (∅ : Set X) →* Surface.Mod o'' (∅ : Set Y)}
    (hφ : IsExtensionHom o o' e φ) (hcl : IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) ((𝓡∂ 2).boundary X))
    (hcl' : IsClosedEmbedding e') (hes' : ContMDiff (𝓡∂ 2) I' ∞ e') (heo' : o'.Preserves o'' e')
    (hψ : ∀ k : nearFixing o', ψ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩) =
      QuotientGroup.mk
        (extendHom hes' hcl'.injective (bijective_mfderiv_of_preserves heo') heo' k)) :
    IsExtensionHom o o'' (e' ∘ e) (ψ.comp φ) := by
  have hed := bijective_mfderiv_of_preserves heo
  have hsc : ContMDiff (𝓡∂ 2) I' ∞ (e' ∘ e) := hes'.comp hes
  have hoc : o.Preserves o'' (e' ∘ e) := fun x =>
    Manifold.Orientation.PreservesAt.comp (f := e) (g := e') (heo' _) (heo x)
      ((hes' _).mdifferentiableAt (by simp)) ((hes x).mdifferentiableAt (by simp))
  obtain ⟨χ, hχ, -⟩ := existsUnique_isExtensionHom (hcl'.comp hcl) hsc hoc
  have h : ψ.comp φ = χ := MonoidHom.ext fun x => by
    obtain ⟨k, rfl⟩ := exists_mem_nearFixing_mk_eq x
    rw [MonoidHom.comp_apply, hφ.apply_mk hes hcl.injective heo k,
      hψ ⟨_, extendHom_mem_nearFixing hcl hes hed heo hd k⟩,
      hχ.apply_mk hsc (hcl'.injective.comp hcl.injective) hoc k]
    exact congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun y =>
      extendMap_comp hcl.injective hcl'.injective _ y))
  rwa [h]

end StableMappingClass
