import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Transport of slabs

An injective continuous map of a compact body carries slabs in it to slabs in the image, and the
complement of the open slabs to the complement of their images.

## Main results

* `exists_homeomorph_image_of_injOn`;
* `SlabsInBody.transport`, `SlabsInBody.slabComplement_transport`;
* `SlabsInBody.nonempty_homeomorph_component_transport`.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {m : ℕ}

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The slab. -/
private abbrev Slab := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

omit [T2Space X] in
/-- A map continuous and injective on a compact set restricts to a homeomorphism onto the image. -/
theorem exists_homeomorph_image_of_injOn {f : X → Y} {A : Set X} (hA : IsCompact A)
    (hf : ContinuousOn f A) (hinj : InjOn f A) : ∃ φ : A ≃ₜ f '' A, ∀ a : A, (φ a : Y) = f a := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hc : Continuous fun a : A => (⟨f a, mem_image_of_mem f a.2⟩ : f '' A) :=
    (hf.comp_continuous continuous_subtype_val fun a => a.2).subtype_mk _
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f A hinj), fun a => rfl⟩

namespace SlabsInBody

variable {e : Fin m → Slab → X} {U F : Set X} {f : X → Y}

omit [T2Space X] [TopologicalSpace Y] [T2Space Y] in
/-- The complement of the image slabs is the image of the complement. -/
theorem slabComplement_transport (h : SlabsInBody e U F) (hinj : InjOn f U) :
    slabComplement (fun i => f ∘ e i) (f '' U) = f '' slabComplement e U := by
  have hsub : (⋃ i, slabInterior e i) ⊆ U := iUnion_subset fun i =>
    (image_subset_range _ _).trans (h.range_subset i)
  rw [slabComplement, slabComplement, hinj.image_sdiff_subset hsub, image_iUnion]
  simp only [slabInterior, image_comp]

variable (h : SlabsInBody e U F) (hf : ContinuousOn f U) (hinj : InjOn f U)
include h hf hinj

omit [T2Space X] in
/-- The images of slabs are slabs in the image. -/
theorem transport : SlabsInBody (fun i => f ∘ e i) (f '' U) (f '' F) := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image_of_injOn h.isCompact hf hinj
  refine ⟨h.isManifold.of_homeomorph φ, h.isCompact.image_of_continuousOn hf, ?_, fun i => ?_,
    fun i => ?_, fun i w => ?_, fun i j hij => ?_⟩
  · rw [← image_manifoldBoundary φ, image_image, ← h.boundary_eq, image_image]
    exact image_congr fun a _ => hφ a
  · exact ((hf.comp_continuous (h.isEmbedding i).continuous fun w =>
      h.range_subset i
        (mem_range_self w)).isClosedEmbedding fun w w' e' => (h.isEmbedding i).injective
        (hinj (h.range_subset i (mem_range_self w))
          (h.range_subset i (mem_range_self w')) e')).isEmbedding
  · rw [range_comp]
    exact image_mono (h.range_subset i)
  · show f (e i w) ∈ f '' F ↔ _
    rw [hinj.mem_image_iff (h.boundary_eq ▸ fun x ⟨a, _, ha⟩ => ha ▸ a.2)
      (h.range_subset i (mem_range_self w))]
    exact h.mem_iff i w
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, rfl⟩ ⟨w', hw'⟩
    exact disjoint_left.1 (h.disjoint hij) (mem_range_self w)
      ⟨w', hinj (h.range_subset j (mem_range_self w')) (h.range_subset i (mem_range_self w)) hw'⟩

omit [T2Space X] in
/-- If the complement of the slabs falls into balls, so does that of their images. -/
theorem nonempty_homeomorph_component_transport
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ closedBall (0 : E3) 1))
    {z : Y} (hz : z ∈ slabComplement (fun i => f ∘ e i) (f '' U)) :
    Nonempty (connectedComponentIn (slabComplement (fun i => f ∘ e i) (f '' U)) z ≃ₜ
      closedBall (0 : E3) 1) := by
  rw [h.slabComplement_transport hinj] at hz ⊢
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨φ, hφ⟩ := exists_homeomorph_image_of_injOn h.isCompact_slabComplement
    (hf.mono sdiff_subset) (hinj.mono sdiff_subset)
  obtain ⟨ψ⟩ := hball z hz
  have hcomp : connectedComponentIn (f '' slabComplement e U) (f z) =
      f '' connectedComponentIn (slabComplement e U) z := by
    rw [connectedComponentIn_eq_image hz, connectedComponentIn_eq_image (mem_image_of_mem f hz),
      show (⟨f z, mem_image_of_mem f hz⟩ : f '' slabComplement e U) = φ ⟨z, hz⟩ from
        Subtype.ext (hφ ⟨z, hz⟩).symm, ← connectedComponentIn_univ,
      ← φ.surjective.range_eq, ← image_univ, ← φ.image_connectedComponentIn (mem_univ _),
      connectedComponentIn_univ, image_image, image_image]
    exact image_congr fun a _ => hφ a
  have hcU := (connectedComponentIn_subset (slabComplement e U) z).trans sdiff_subset
  obtain ⟨χ, -⟩ := exists_homeomorph_image_of_injOn
    (isCompact_iff_compactSpace.2 ψ.symm.compactSpace) (hf.mono hcU) (hinj.mono hcU)
  exact ⟨(Homeomorph.setCongr hcomp).trans (χ.symm.trans ψ)⟩

end SlabsInBody

end Canon
