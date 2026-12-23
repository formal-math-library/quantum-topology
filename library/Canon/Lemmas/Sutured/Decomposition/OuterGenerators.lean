/-
The generators of a decomposed surface diagram are the outer generators of the diagram.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.Sutured.Decomposition.DoubledRegion
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Outer generators

In a surface diagram the lower circles avoid the second edges and lift to the first copy of the
region, the upper ones avoid the first edges and lift to the second copy.  The lifts meet only
over the outside of the region, so the points common to the two lifted tori are the outer
generators: those with no point in the region.

## Main definitions and results

* `Sutured.SurfaceCut.lowerLift`, `Sutured.SurfaceCut.upperLift`: the lifted circles.
* `Sutured.SurfaceCut.mem_lowerLift_inter_upperLift`: where they meet.
* `Sutured.SurfaceCut.outerEquiv`: the bijection of generators.
-/

noncomputable section

open Set HeegaardFloer

namespace Sutured.SurfaceCut

variable {S : Type} [TopologicalSpace S] (C : SurfaceCut S) {d : ℕ}

/-- The lift to the first copy of a family of sets. -/
def lowerLift (a : Fin d → Set S) (k : Fin d) : Set C.Decomposed :=
  C.liftA '' (Subtype.val ⁻¹' a k)

/-- The lift to the second copy of a family of sets. -/
def upperLift (b : Fin d → Set S) (k : Fin d) : Set C.Decomposed :=
  C.liftB '' (Subtype.val ⁻¹' b k)

/-- The one lift of a point outside the region. -/
def outsideLift (p : S) : C.Decomposed :=
  C.liftA (C.intoPieceA p)

theorem proj_outsideLift {p : S} (hp : p ∉ C.region) : C.proj (C.outsideLift p) = p :=
  C.coe_intoPieceA hp

/-- Where a lift to the first copy meets one to the second, the point is over the outside, over
a common point of the two sets. -/
theorem mem_lowerLift_inter_upperLift {a b : Fin d → Set S} {k l : Fin d} {z : C.Decomposed}
    (hk : z ∈ C.lowerLift a k) (hl : z ∈ C.upperLift b l) :
    C.proj z ∈ a k ∩ b l ∧ C.proj z ∉ C.region ∧ C.outsideLift (C.proj z) = z := by
  obtain ⟨x, hx, rfl⟩ := hk
  obtain ⟨y, hy, he⟩ := hl
  obtain ⟨hxy, hout⟩ := C.liftA_eq_liftB_iff.1 he.symm
  rw [mem_preimage] at hx hy
  refine ⟨⟨by rwa [proj_liftA], by rw [proj_liftA, hxy]; exact hy⟩, by rwa [proj_liftA], ?_⟩
  rw [proj_liftA]
  exact congrArg C.liftA (Subtype.ext (C.coe_intoPieceA hout))

/-- Over the outside the one lift of a point lies on the lifts of the sets through it. -/
theorem outsideLift_mem {a : Fin d → Set S} {k : Fin d} {p : S} (hp : p ∉ C.region) :
    (p ∈ a k → C.outsideLift p ∈ C.lowerLift a k) ∧
      (p ∈ a k → C.outsideLift p ∈ C.upperLift a k) := by
  have hy : C.liftB (C.intoPieceB p) = C.outsideLift p :=
    (C.liftA_eq_liftB_iff.2 ⟨by rw [C.coe_intoPieceA hp, C.coe_intoPieceB hp],
      by rwa [C.coe_intoPieceA hp]⟩).symm
  refine ⟨fun h => ⟨_, ?_, rfl⟩, fun h => ⟨_, ?_, hy⟩⟩
  · rwa [mem_preimage, C.coe_intoPieceA hp]
  · rwa [mem_preimage, C.coe_intoPieceB hp]

/-- A point of the lifted tori projects to an outer point of the tori and is recovered from it. -/
theorem map_proj_mem {a b : Fin d → Set S} {x : SymmetricProductSpace C.Decomposed d}
    (hx : x ∈ torus (C.lowerLift a) ∩ torus (C.upperLift b)) :
    (SymmetricProductSpace.map C.proj x ∈ torus a ∩ torus b ∧
      ∀ p ∈ SymmetricProductSpace.points (SymmetricProductSpace.map C.proj x), p ∉ C.region) ∧
      SymmetricProductSpace.map C.outsideLift (SymmetricProductSpace.map C.proj x) = x := by
  obtain ⟨⟨p, hp, rfl⟩, q, hq, hqp⟩ := hx
  have key : ∀ k, C.proj (p k) ∉ C.region ∧ C.outsideLift (C.proj (p k)) = p k := fun k => by
    obtain ⟨l, hl⟩ : ∃ l, q l = p k := by
      have : p k ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk q) := by
        rw [hqp, SymmetricProductSpace.mem_points_mk]; exact ⟨k, rfl⟩
      exact (SymmetricProductSpace.mem_points_mk ..).1 this
    exact (C.mem_lowerLift_inter_upperLift (hp k) (hl ▸ hq l)).2
  refine ⟨⟨⟨⟨C.proj ∘ p, fun k => ?_, ?_⟩, C.proj ∘ q, fun k => ?_, ?_⟩, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨x, hx, he⟩ := hp k
    simpa [← he] using hx
  · exact (SymmetricProductSpace.map_mk ..).symm
  · obtain ⟨y, hy, he⟩ := hq k
    simpa [← he] using hy
  · rw [← hqp]; exact (SymmetricProductSpace.map_mk ..).symm
  · rw [SymmetricProductSpace.map_mk, SymmetricProductSpace.mem_points_mk] at hz
    obtain ⟨k, rfl⟩ := hz
    exact (key k).1
  · rw [SymmetricProductSpace.map_mk, SymmetricProductSpace.map_mk]
    exact congrArg SymmetricProductSpace.mk (funext fun k => (key k).2)

/-- An outer point of the tori lifts to the lifted tori and is recovered by projecting. -/
theorem map_outsideLift_mem {a b : Fin d → Set S} {x : SymmetricProductSpace S d}
    (hx : x ∈ torus a ∩ torus b)
    (hout : ∀ p ∈ SymmetricProductSpace.points x, p ∉ C.region) :
    SymmetricProductSpace.map C.outsideLift x ∈
        torus (C.lowerLift a) ∩ torus (C.upperLift b) ∧
      SymmetricProductSpace.map C.proj (SymmetricProductSpace.map C.outsideLift x) = x := by
  obtain ⟨⟨p, hp, rfl⟩, q, hq, hqp⟩ := hx
  have hpo : ∀ k, p k ∉ C.region := fun k =>
    hout _ ((SymmetricProductSpace.mem_points_mk ..).2 ⟨k, rfl⟩)
  have hqo : ∀ k, q k ∉ C.region := fun k => hout _ (by
    rw [← hqp]; exact (SymmetricProductSpace.mem_points_mk ..).2 ⟨k, rfl⟩)
  refine ⟨⟨⟨C.outsideLift ∘ p, fun k => (C.outsideLift_mem (hpo k)).1 (hp k), ?_⟩,
    C.outsideLift ∘ q, fun k => (C.outsideLift_mem (hqo k)).2 (hq k), ?_⟩, ?_⟩
  · exact (SymmetricProductSpace.map_mk ..).symm
  · rw [← hqp]; exact (SymmetricProductSpace.map_mk ..).symm
  · rw [SymmetricProductSpace.map_mk, SymmetricProductSpace.map_mk]
    exact congrArg SymmetricProductSpace.mk (funext fun k => C.proj_outsideLift (hpo k))

/-- **Generators of the decomposed diagram.**  Projection is a bijection from the common points
of the lifted tori onto the common points of the tori with no entry in the region. -/
def outerEquiv (a b : Fin d → Set S) :
    ↥(torus (C.lowerLift a) ∩ torus (C.upperLift b)) ≃
      {x : ↥(torus a ∩ torus b) //
        ∀ p ∈ SymmetricProductSpace.points (x : SymmetricProductSpace S d), p ∉ C.region} where
  toFun x := ⟨⟨_, (C.map_proj_mem x.2).1.1⟩, (C.map_proj_mem x.2).1.2⟩
  invFun x := ⟨_, (C.map_outsideLift_mem x.1.2 x.2).1⟩
  left_inv x := Subtype.ext (C.map_proj_mem x.2).2
  right_inv x := Subtype.ext (Subtype.ext (C.map_outsideLift_mem x.1.2 x.2).2)

end Sutured.SurfaceCut
