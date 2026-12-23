import Canon.Lemmas.Published5.StringNet.CollarMap

/-!
# Boundary values of a surface with parametrised boundary circles

Boundary values on the circle, one for each boundary circle of a surface with parametrised boundary,
are a boundary value of the surface.

## Main definitions

* `Published5.StringNet.Collars.value`: this boundary value.
-/

open Set
open BordismPresentation.StringNet FurtherTheorems.AnnularNets
open scoped Manifold

universe s u

namespace Published5.StringNet.Collars

variable {C : Type u} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]

/-- The strands of a family `V` of boundary values on the circle along the boundary circles of `Σ`:
at each point of `V a` a strand that runs out of `Σ` across the circle `a`, with the object at this
point as its colour. -/
noncomputable def legs (c : Collars σ A) (V : A → CircleValue C) : List ((ℝ → S) × C) :=
  Finset.univ.toList.flatMap fun a => (V a).points.map fun x =>
    (c.map a ∘ (vertical (1 / 4) (-1) x).1, x.2)

/-- They are legs near the boundary of `Σ`. -/
theorem isLegFamily_legs (c : Collars σ A) (V : A → CircleValue C) :
    IsLegFamily c.interior (c.legs V) := by
  refine ⟨c.isClosed.isOpen_compl, List.pairwise_flatMap.2 ⟨fun a _ => ?_,
    (Finset.nodup_toList _).imp fun hab => ?_⟩, fun p hp => ?_⟩
  · refine List.pairwise_map.2 ((disjoint_vertical (V a) (1 / 4) (-1)).imp fun h => ?_)
    rw [image_comp, image_comp]
    exact (disjoint_image_iff (c.isSurfaceEmbedding a).injective).2 h
  · refine List.forall_mem_map.2 fun x _ => List.forall_mem_map.2 fun y _ => ?_
    rw [image_comp, image_comp]
    exact (c.disjoint hab).mono (image_subset_range _ _) (image_subset_range _ _)
  · obtain ⟨a, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    have hc : Continuous (vertical (1 / 4) (-1) x).1 :=
      isLocalHomeomorph_proj.continuous.comp AffineMap.lineMap_continuous
    refine ⟨(c.isSurfaceEmbedding a).path (isPLPath_proj _),
      (c.isSurfaceEmbedding a).injective.comp_injOn (injOn_vertical (by norm_num)),
      .inl (.of_continuousOn ((c.isSurfaceEmbedding a).continuous.comp hc).continuousOn
        (t := 1 / 5) (by norm_num) (fun t ht => (c.map_mem_interior a _).2 ?_) fun t ht h => ?_)⟩
    · change 0 < (AffineMap.lineMap _ _ t : ℂ).im
      rw [lineMap_im]
      norm_num
      linarith [ht.2]
    · have ho : IsOpen (c.map a '' {x | x.2 < 0}) :=
        (c.isSurfaceEmbedding a).isOpenMap _ (isOpen_Iio.preimage continuous_snd)
      have ht : ((vertical (1 / 4) (-1) x).1 t).2 < 0 := by
        refine (lineMap_im _ _ _).trans_lt ?_
        norm_num
        linarith [ht.1]
      obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := mem_closure_iff.1 h _ ho ⟨_, ht, rfl⟩
      exact lt_asymm hy ((c.map_mem_interior a y).1 hy')

/-- The boundary value with the points and objects of `V a` on the boundary circle `a`, for each of
the parametrised boundary circles of a surface. -/
noncomputable abbrev value (c : Collars σ A) (V : A → CircleValue C) : LegFamily C c.interior :=
  ⟨c.legs V, c.isLegFamily_legs V⟩

end Published5.StringNet.Collars
