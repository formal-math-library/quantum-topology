/-
Filling one boundary circle of a surface by a disc.
-/
import Canon.Lemmas.StableMappingClass.Bridge.CollarStraightening
import Canon.Lemmas.StableMappingClass.Gluing.ExtendIsotopy
import Canon.Lemmas.StableMappingClass.Gluing.Homotopy

/-!
# Filling a hole

A surface `S` sits in the surface `S'` obtained by filling one of its circles with a disc, as the
complement of the open disc; the other circles remain in the boundary.  Diffeomorphisms that are
the identity near the boundary extend by the identity, and this induces a homomorphism of mapping
class groups.

## Main definitions

* `StableMappingClass.DiscFilling o o'`: the data.
* `StableMappingClass.DiscFilling.extend`, `StableMappingClass.DiscFilling.fill`: the extension
  and the homomorphism.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] (o' : Manifold.Orientation (𝓡∂ 2) S')

/-- **A filling of one circle of a surface by a disc.** -/
structure DiscFilling where
  /-- The surface in the filled one. -/
  map : S → S'
  /-- The plane about the disc. -/
  disc : EuclideanSpace ℝ (Fin 2) → S'
  /-- The embedding is smooth. -/
  contMDiff_map : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ map
  /-- The embedding is injective. -/
  injective_map : Injective map
  /-- The embedding keeps the orientation. -/
  preserves : o.Preserves o' map
  /-- The plane is smoothly mapped. -/
  contMDiff_disc : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ disc
  /-- The plane is embedded. -/
  injective_disc : Injective disc
  /-- The plane has bijective differentials. -/
  bijective_mfderiv_disc : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) disc z)
  /-- The plane lies in the interior. -/
  interior_disc : ∀ z, (𝓡∂ 2).IsInteriorPoint (disc z)
  /-- The surface is the complement of the open unit disc. -/
  range_map : range map = (disc '' ball 0 1)ᶜ
  /-- The boundary of the surface is that of the filled one and the unit circle. -/
  image_boundary : map '' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary S' ∪ disc '' sphere 0 1

namespace DiscFilling

variable {o o'} (Φ : DiscFilling o o')

/-- The centre of the disc. -/
def centre : S' := Φ.disc 0

/-- The map is a closed embedding. -/
theorem isClosedEmbedding_map [CompactSpace S] [T2Space S'] : IsClosedEmbedding Φ.map :=
  Φ.contMDiff_map.continuous.isClosedEmbedding Φ.injective_map

/-- The surface misses the centre. -/
theorem centre_notMem_range : Φ.centre ∉ range Φ.map := by
  rw [Φ.range_map, notMem_compl_iff]
  exact ⟨0, by simp, rfl⟩

/-- The differentials of the map are bijective. -/
theorem bijective_mfderiv_map (x : S) : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ.map x) :=
  bijective_mfderiv_of_preserves Φ.preserves x

/-- The boundary of the filled surface lies in the image of the boundary. -/
theorem boundary_subset : (𝓡∂ 2).boundary S' ⊆ Φ.map '' (𝓡∂ 2).boundary S :=
  Φ.image_boundary ▸ subset_union_left

variable [CompactSpace S] [T2Space S']

/-- The extension of a diffeomorphism that is the identity near the boundary. -/
def extend : nearFixing o →* Surface.diffeoGroup o' (∅ : Set S') :=
  extendHom Φ.contMDiff_map Φ.injective_map Φ.bijective_mfderiv_map Φ.preserves

/-- On the surface the extension is the diffeomorphism. -/
theorem extend_map (k : nearFixing o) (x : S) :
    (Φ.extend k : S' ≃ₜ S') (Φ.map x) = Φ.map ((k : S ≃ₜ S) x) :=
  extendMap_apply Φ.injective_map _ x

/-- Off the surface the extension is the identity. -/
theorem extend_of_notMem (k : nearFixing o) {y : S'} (hy : y ∉ range Φ.map) :
    (Φ.extend k : S' ≃ₜ S') y = y :=
  extendMap_of_notMem Φ.map _ hy

/-- The extension fixes the centre. -/
theorem extend_centre (k : nearFixing o) : (Φ.extend k : S' ≃ₜ S') Φ.centre = Φ.centre :=
  Φ.extend_of_notMem k Φ.centre_notMem_range

variable [T2Space S]

/-- The class of a diffeomorphism that is the identity near the boundary. -/
def classHom (o : Manifold.Orientation (𝓡∂ 2) S) : nearFixing o →* Surface.Mod o (∅ : Set S) :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion nearFixing_le)

/-- Every class has such a representative. -/
theorem classHom_surjective (o : Manifold.Orientation (𝓡∂ 2) S) :
    Surjective (classHom o) :=
  exists_mem_nearFixing_mk_eq

/-- Isotopic diffeomorphisms have isotopic extensions. -/
theorem ker_classHom_le :
    (classHom o).ker ≤ ((QuotientGroup.mk' _).comp Φ.extend : nearFixing o →*
      Surface.Mod o' (∅ : Set S')).ker := fun k hk => by
  rw [MonoidHom.mem_ker] at hk ⊢
  refine (mk_extendHom_eq Φ.contMDiff_map Φ.injective_map Φ.bijective_mfderiv_map Φ.preserves
    (f := k) (k := 1)
    (Surface.Mod.mk_eq_mk_iff.1 (hk.trans (QuotientGroup.mk_one _).symm))).trans ?_
  rw [map_one]
  exact QuotientGroup.mk_one _

/-- **Filling the hole**, on mapping classes. -/
def fill : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S') :=
  (classHom o).liftOfSurjective (classHom_surjective o) ⟨_, Φ.ker_classHom_le⟩

/-- The value of filling on a representative that is the identity near the boundary. -/
theorem fill_mk (k : nearFixing o) :
    Φ.fill (classHom o k) = QuotientGroup.mk (Φ.extend k) :=
  (classHom o).liftOfRightInverse_comp_apply _ _ ⟨_, Φ.ker_classHom_le⟩ k

end DiscFilling

end StableMappingClass
