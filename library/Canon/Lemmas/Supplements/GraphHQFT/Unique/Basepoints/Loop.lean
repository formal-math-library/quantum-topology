/-
The loop of a base point that is moved by an isotopy.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Along
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Slide

/-!
# The loop of a base point that is moved by an isotopy

## Main definitions

* `Supplements.GraphHQFT.slideLoop`: the image in `X` of the way of a base point.

## Main results

* `Supplements.GraphHQFT.differsBy_way`: the element of `G` that belongs to the way.
-/

open Set Topology TopologicalSpace RibbonGraphB Clasper FundamentalGroup
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w' v'

noncomputable section

namespace Supplements.GraphHQFT

/-- A homotopy of maps on an open and closed set, outside of which the maps are equal. -/
theorem homotopicRel_of_clopens {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : Clopens Y) {f g f' g' : C(Y, X)} {A : Set Y} {y : Y} (H : f.HomotopicRel g {y})
    (hA : ∀ z ∈ A, z ∈ D → z = y) (hf : ∀ z ∈ D, f' z = f z) (hg : ∀ z ∈ D, g' z = g z)
    (h : ∀ z ∉ D, f' z = g' z) : f'.HomotopicRel g' A := by
  classical
  obtain ⟨F⟩ := H
  have hD : IsClopen {q : I × Y | q.2 ∈ D} := D.isClopen.preimage continuous_snd
  refine ⟨⟨⟨⟨fun q => if q.2 ∈ D then F q else f' q.2, continuous_if (by simp [hD.frontier_eq])
    F.continuous.continuousOn (f'.continuous.comp continuous_snd).continuousOn⟩, fun z => ?_,
      fun z => ?_⟩, fun t z hz => ?_⟩⟩
  · by_cases hz : z ∈ D
    · exact (if_pos hz).trans ((F.apply_zero z).trans (hf z hz).symm)
    · exact if_neg hz
  · by_cases hz : z ∈ D
    · exact (if_pos hz).trans ((F.apply_one z).trans (hg z hz).symm)
    · exact (if_neg hz).trans (h z hz)
  · by_cases hD : z ∈ D
    · exact (if_pos hD).trans ((F.eq_fst t (hA z hz hD)).trans (hf z hD).symm)
    · exact if_neg hD

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {h : P.mapClass.Rep}
  {B : Basing P h} {ψ : SupportedIsotopy (𝓡∂ (2 + 1)) P.space.W}
  (hψ : Disjoint ψ.support P.graph.support) (hp : ψ.toFun 1 '' P.points = B.points)

/-- The image in `X` of the way of a base point. -/
def slideLoop (p : P.Point) : Path x x :=
  (((slide hψ).evalAt p.1).map h.1.1.continuous).cast (h.1.2 p.1 p.2).symm
    (B.map_eq _ (slidePoint hψ hp p).2).symm

theorem homotopicAlong_slide (p : P.Point) : HomotopicAlong h.1.1 (h.1.1.comp (slideAt hψ 1)) p.1
    (Concat.mk (slideLoop hψ hp p)) :=
  ⟨⟨⟨fun q => h.1.1 (slide hψ q), by fun_prop⟩, fun _ => by simp, fun _ => by simp⟩, _,
    fun _ => rfl, rfl⟩

/-- The way of a base point differs from a constant path by the inverse of the loop. -/
theorem differsBy_way {G : Type w'} [Group G] {φ : Concat X x ≃* G} (p : P.Point) :
    GGraph.DiffersBy φ B.graph.rep h (.refl (slidePoint hψ hp p).1) (way hψ hp p)
      (φ (Concat.mk (slideLoop hψ hp p)))⁻¹ := by
  have key : ∀ {y : X} (e : x = y) (δ : Path.Homotopic.Quotient x y),
      φ (.op (fromPath (((Path.Homotopic.Quotient.refl y).cast e rfl).trans
        (δ.symm.cast rfl rfl)))) = (φ (.op (fromPath (δ.cast rfl e))))⁻¹ := by
    rintro _ rfl δ
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.refl_trans]
    exact map_inv φ (.op (fromPath δ))
  exact ⟨rfl, key _ _⟩

end Supplements.GraphHQFT

end
