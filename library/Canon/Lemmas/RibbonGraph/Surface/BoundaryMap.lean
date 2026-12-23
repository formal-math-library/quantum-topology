/-
Images of boundaries of ribbon diagrams under embeddings of surfaces: their points, and the
images under identities and composites.
-/
import Canon.Lemmas.RibbonGraph.Surface.Category
import Canon.Lemmas.RibbonGraph.Surface.PlaneMaps

/-!
# Images of boundaries under embeddings of surfaces

The image of a boundary over a surface under an embedding of the surface is
`RibbonGraphB.SurfaceBoundary.map`. This file computes it: the image of a single point, the
positions and the number of the image points, the images under the identity, under an inclusion
and under a composite.
-/

open CategoryTheory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace (ℝ × ℝ) P]

namespace SurfaceBoundary

variable {U : Opens M}

/-- The image under an embedding of the boundary with a single point is the boundary with the
single image point: its position is moved by the map, its framing by the differential, and its
colour and direction are kept. -/
theorem map_single (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U) (hv : ξ.snd ≠ 0) (X : C)
    (ε : Bool) (f : M → N) (V : Opens N) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (single U ξ hξ hv X ε).map f V hV hinj hd =
      single V (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f ξ) (hV _ hξ)
        ((map_ne_zero_iff _ (hd _ hξ)).2 hv) X ε :=
  ext_pts (image_singleton (f := fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool =>
    (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2)))

/-- The boundaries with a single point framed by equal tangent vectors are equal. -/
theorem single_congr {ξ η : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (h : ξ = η) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (hη : η.proj ∈ U) (hw : η.snd ≠ 0) (X : C) (ε : Bool) :
    single U ξ hξ hv X ε = single U η hη hw X ε := by
  subst h
  rfl

/-- The positions of the points of the image of a boundary are the images of the positions of
its points. -/
theorem image_proj_map (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (fun b : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool => b.1.proj) '' (A.map f V hV hinj hd).pts =
      f '' ((fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool => a.1.proj) '' A.pts) := by
  show _ '' (_ '' A.pts) = _
  rw [image_image, image_image]
  rfl

/-- The tangent map of a map that is injective on `U` with injective differentials at the
points of `U` is injective on the tangent vectors at the points of `U`. -/
theorem tangentMap_injOn {f : M → N} {U : Set M} (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    {ξ η : TangentBundle 𝓘(ℝ, ℝ × ℝ) M} (hξ : ξ.proj ∈ U) (hη : η.proj ∈ U)
    (h : tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f ξ = tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f η) :
    ξ = η := by
  obtain ⟨x, v⟩ := ξ
  obtain ⟨y, w⟩ := η
  have hxy : x = y := hinj hξ hη (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) N => z.proj) h)
  subst hxy
  have hvw : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f x v = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f x w :=
    eq_of_heq (TotalSpace.mk.inj h).2
  rw [hd x hξ hvw]

/-- The map of points that gives the image of a boundary is injective on the points of the
boundary. -/
theorem injOn_map (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {f : M → N} (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    InjOn (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool =>
      (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2)) A.pts := by
  intro a ha b hb h
  exact Prod.ext (tangentMap_injOn hinj hd (A.mem_surface a ha) (A.mem_surface b hb)
    (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool => z.1) h))
    (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool => z.2) h)

/-- The image of a boundary under an embedding has as many points as the boundary. -/
theorem ncard_map (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    (A.map f V hV hinj hd).pts.ncard = A.pts.ncard :=
  (A.injOn_map hinj hd).ncard_image

/-- Boundaries with the same image under an embedding are equal. -/
theorem map_injective {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    (h : A.map f V hV hinj hd = B.map f V hV hinj hd) : A = B := by
  have key : ∀ {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C},
      A.map f V hV hinj hd = B.map f V hV hinj hd → A.pts ⊆ B.pts := by
    intro A B h a ha
    have h1 : (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2) ∈ (B.map f V hV hinj hd).pts := by
      rw [← h]
      exact ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := h1
    have e : b = a := Prod.ext (tangentMap_injOn hinj hd (B.mem_surface b hb)
      (A.mem_surface a ha) (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool => z.1) hba))
      (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) N × C × Bool => z.2) hba)
    rwa [← e]
  exact ext_pts (Subset.antisymm (key h) (key h.symm))

/-- The image of a boundary under the identity is the boundary. -/
theorem map_id (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (V : Opens M) (hV : ∀ p ∈ U, id p ∈ V)
    (hinj : InjOn (id : M → M) U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : M → M) p)) :
    (A.map id V hV hinj hd).pts = A.pts := by
  show _ '' A.pts = A.pts
  rw [tangentMap_id]
  exact image_id _

/-- The image of a boundary over `U` under the identity, as a boundary over a larger open subset
`V`, is the boundary itself over `V`. -/
theorem map_id_eq_inclusion (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {V : Opens M} (h : U ≤ V)
    (hV : ∀ p ∈ U, id p ∈ V) (hinj : InjOn (id : M → M) U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (id : M → M) p)) :
    A.map id V hV hinj hd = A.inclusion h :=
  ext_pts (A.map_id V hV hinj hd)

/-- The image of the image of a boundary is its image under the composite, for differentiable
maps. -/
theorem map_map (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) (f : M → N) (V : Opens N)
    (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hd : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p))
    (g : N → P) (W : Opens P) (hW : ∀ p ∈ V, g p ∈ W) (hinj' : InjOn g V)
    (hd' : ∀ p ∈ V, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p))
    (hf : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)
    (hg : ∀ p ∈ V, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p)
    (hW' : ∀ p ∈ U, (g ∘ f) p ∈ W) (hinj'' : InjOn (g ∘ f) U)
    (hd'' : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g ∘ f) p)) :
    (A.map f V hV hinj hd).map g W hW hinj' hd' = A.map (g ∘ f) W hW' hinj'' hd'' := by
  apply ext_pts
  show _ '' (_ '' A.pts) = _ '' A.pts
  rw [image_image]
  refine image_congr fun a ha => ?_
  have h := tangentMap_comp_at a.1 (hg _ (hV _ (A.mem_surface a ha))) (hf _ (A.mem_surface a ha))
  exact Prod.ext h.symm rfl

/-- The image under a translation of the plane of the point at `p` framed by `v` is the point
at `p + a` framed by `v`. -/
theorem map_single_add_const (a p v : ℝ × ℝ) (hv : v ≠ 0) (X : C) (ε : Bool)
    (U V : Opens (ℝ × ℝ)) (hp : p ∈ U) (hV : ∀ q ∈ U, q + a ∈ V)
    (hinj : InjOn (fun q : ℝ × ℝ => q + a) U)
    (hd : ∀ p ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => q + a) p)) :
    (single U (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε).map
        (fun q : ℝ × ℝ => q + a) V hV hinj hd =
      single V (⟨p + a, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hV p hp) hv X ε :=
  (map_single _ hp hv X ε _ V hV hinj hd).trans
    (single_congr (tangentMap_add_const_plane a p v) _ _ _ _ X ε)

/-- The image under the dilation of the plane with ratio `c` of the point at `p` framed by `v`
is the point at `c • p` framed by `c • v`. -/
theorem map_single_const_smul (c : ℝ) (p v : ℝ × ℝ) (hv : v ≠ 0) (hcv : c • v ≠ 0) (X : C)
    (ε : Bool) (U V : Opens (ℝ × ℝ)) (hp : p ∈ U) (hV : ∀ q ∈ U, c • q ∈ V)
    (hinj : InjOn (fun q : ℝ × ℝ => c • q) U)
    (hd : ∀ p ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ => c • q) p)) :
    (single U (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) hp hv X ε).map
        (fun q : ℝ × ℝ => c • q) V hV hinj hd =
      single V (⟨c • p, c • v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (hV p hp) hcv X ε :=
  (map_single _ hp hv X ε _ V hV hinj hd).trans
    (single_congr (tangentMap_const_smul_plane c p v) _ _ _ _ X ε)

end SurfaceBoundary

end RibbonGraphB
