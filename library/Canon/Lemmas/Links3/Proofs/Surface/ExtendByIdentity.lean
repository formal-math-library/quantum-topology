import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.StableMappingClass.Gluing.Extend
import Canon.Published2.DiffeoGroupNear
import Canon.Published2.Subsurface.Extension

/-!
# Extension of diffeomorphisms by the identity

The diffeomorphisms of a surface that are the identity near the boundary, and their extensions by
the identity along a smooth embedding of a compact surface, are the official ones.  On mapping
classes the extension is the official homomorphism `Published2.Subsurface.extendHom`.

## Main results

* `Published3.Links.ExtendByIdentity.nearFixing_eq`
* `Published3.Links.ExtendByIdentity.extendHomeo_eq`
* `Published3.Links.ExtendByIdentity.extendHom_mk`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.ExtendByIdentity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

variable (o) in
/-- **The group of the diffeomorphisms that are the identity near the boundary** is the official
one, `Published2.diffeoGroupNear` of the boundary. -/
theorem nearFixing_eq : StableMappingClass.nearFixing o =
    Published2.diffeoGroupNear o ((𝓡∂ 2).boundary S) :=
  Subgroup.ext fun _ => ⟨fun h => ⟨h.1.1.1, eventually_nhdsSet_iff_forall.2 h.2⟩, fun h =>
    have h' := eventually_nhdsSet_iff_forall.1 h.2
    ⟨⟨⟨h.1, fun x hx => (h' x hx).self_of_nhds⟩, image_empty _⟩, h'⟩⟩

variable {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] {e : S → X}

/-- An immersion of surfaces is open on the interior. -/
theorem isOpen_image_interior (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (hed : ∀ x, Function.Bijective (mfderiv (𝓡∂ 2) I' e x)) :
    IsOpen (e '' (𝓡∂ 2).interior S) :=
  Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)) fun _ hx =>
      StableMappingClass.isLocalDiffeomorphAt_of_interior hes hed hx

variable [CompactSpace S] [T2Space X] (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Function.Injective e)
  (hed : ∀ x, Function.Bijective (mfderiv (𝓡∂ 2) I' e x)) (f : StableMappingClass.nearFixing o)

include hes hed in
/-- A diffeomorphism that is the identity near the boundary fixes the frontier of the image. -/
theorem mem_fixing :
    (f : S ≃ₜ S) ∈ Homeomorph.fixing (e ⁻¹' frontier (range e)) := fun x hx => by
  refine (eventually_nhdsSet_iff_forall.1 ((nearFixing_eq o).le f.2).2 x ?_).self_of_nhds
  rw [← (𝓡∂ 2).compl_interior (M := S)]
  exact fun h => hx.2 (mem_interior.2 ⟨_, image_subset_range _ _, isOpen_image_interior hes hed,
    mem_image_of_mem e h⟩)

/-- **The extension by the identity** along a smooth embedding of a compact surface is the official
one. -/
theorem extendHomeo_eq : StableMappingClass.extendHomeo hes he hed f =
    Published2.Subsurface.extendHomeomorph (hes.continuous.isClosedEmbedding he)
      ⟨f, mem_fixing hes hed f⟩ :=
  Homeomorph.ext fun _ => rfl

/-- **On mapping classes** the extension by the identity is the official homomorphism, for every
group of homeomorphisms of the larger surface that contains the extension. -/
theorem extendHom_mk {G : Subgroup (X ≃ₜ X)}
    (hG : StableMappingClass.extendHomeo hes he hed f ∈ G) :
    Published2.Subsurface.extendHom (hes.continuous.isClosedEmbedding he) G
        (QuotientGroup.mk ⟨f, mem_fixing hes hed f, extendHomeo_eq hes he hed f ▸ hG⟩) =
      QuotientGroup.mk ⟨_, hG⟩ :=
  congrArg QuotientGroup.mk (Subtype.ext (extendHomeo_eq hes he hed f).symm)

end Published3.Links.ExtendByIdentity
