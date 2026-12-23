import Canon.Lemmas.Supplements.StringNet.OpenPart
import Canon.Published5.StringNet.Collars

/-!
# Collars that run into marked points

A surface without finitely many points is a surface of its own. Cylinders in the surface that miss
these points, and run into them downwards, are collars of the surface without the points.

## Main results

* `RefinedNotions.StringNet.isSurfaceEmbedding_codRestrict`: an embedding into an open part.
* `RefinedNotions.StringNet.exists_collars`: the collars.
-/

namespace RefinedNotions.StringNet

open Set Function TopologicalSpace Topology
open BordismPresentation.StringNet FurtherTheorems.AnnularNets Published5.StringNet
open Supplements.StringNet (openOrientation)
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] {T : Type t} [TopologicalSpace T]
  [ChartedSpace ℂ T] {σ : SurfaceOrientation S} {τ : SurfaceOrientation T} {U : Opens T}

/-- An embedding into a surface whose values lie in an open part is one into this part. -/
theorem isSurfaceEmbedding_codRestrict {φ : S → T} (hφ : IsSurfaceEmbedding σ τ φ)
    (hU : ∀ x, φ x ∈ U) :
    IsSurfaceEmbedding σ (openOrientation τ U) fun x => (⟨φ x, hU x⟩ : U) where
  continuous := hφ.continuous.subtype_mk hU
  injective x y h := hφ.injective (congrArg Subtype.val h)
  positive := by
    rintro e he _ ⟨e', he', hn, rfl⟩ x hx hx'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hx'
    exact hφ.positive e he e' he' x hx hx'

/-- **Cylinders that run into marked points are collars** of the surface without these points. -/
theorem exists_collars {A : Type} {E : A → Cylinder → T}
    (hE : ∀ a, IsSurfaceEmbedding orientation τ (E a)) (hU : ∀ a x, E a x ∈ U)
    (hd : Pairwise fun a b => Disjoint (range (E a)) (range (E b)))
    (hc : IsClosed ((⋃ a, E a '' {x | x.2 ≤ 0}) ∪ (U : Set T)ᶜ)) :
    ∃ c : Collars (openOrientation τ U) A, ∀ a x, (c.map a x : T) = E a x :=
  ⟨{ map := fun a x => ⟨E a x, hU a x⟩
     isSurfaceEmbedding := fun a => isSurfaceEmbedding_codRestrict (hE a) (hU a)
     disjoint := fun a b hab => disjoint_left.2 (by
       rintro _ ⟨x, rfl⟩ ⟨y, h⟩
       exact disjoint_left.1 (hd hab) ⟨x, rfl⟩ ⟨y, congrArg Subtype.val h⟩)
     isClosed := by
       convert hc.preimage continuous_subtype_val using 1
       ext ⟨x, hx⟩
       simp only [mem_iUnion, mem_image, mem_preimage, mem_union, mem_compl_iff, SetLike.mem_coe,
         hx, not_true, or_false, Subtype.mk.injEq] }, fun _ _ => rfl⟩

end RefinedNotions.StringNet
