/-
Inserting the stated tangles of the half-plane through a stretched chart at a boundary point.
-/
import Canon.Lemmas.Skein.HalfDiscInsertion
import Canon.Lemmas.Skein.Wall.ChartStretch

/-!
# Insertion through a stretched chart at a boundary point

The local form of a value in the half-plane, `Skein.StatedSkein.mk_union_image_eq_smul`, asks
that the stated tangle `T` of the surface miss the image of the whole standard half-ball of the
chart.  When `T` misses only the part `x₀ ≤ c` of the half-ball, the chart is first composed with
a stretch `(x₀, x₁) ↦ (g x₀, x₁)` of the half-plane, `g` an increasing function with `g 0 = 0`
and `g 3 ≤ c`: the half-ball of the composed chart is the part `x₀ ≤ g 3` of the half-ball, and
the two standard ends, which lie over the boundary line, are not moved.

## Main statements

* `Skein.StatedSkein.mk_union_image_stretch_eq_smul`: a stated tangle `A` of the half-plane in the
  box of the standard pictures, with the two standard ends, whose class is a multiple of the
  class of the empty tangle, has, stretched and put next to `T`, the class which is the same
  multiple of the class of `T`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The local form of a value in the half-plane, through a stretched chart.**  Let `ψ` be an
orientation-preserving chart of the surface at a boundary point, `f` a change of heights, `g` an
increasing smooth function with `g 0 = 0` and `g 3 ≤ 3`, and `T` a stated tangle which does not
meet the image under `ψ × f` of the part `x₀ ≤ g 3` of the standard half-ball and has no end,
over the boundary component of `ψ 0`, between the images of the two standard ends.  If the
stated tangle `A` of the half-plane lies in the box of the standard pictures, has the two
standard ends with the states `μ` and `ν`, and its class is `v` times the class of the empty
tangle, then the class of the union of `T` with the image of the stretched `A` is `v` times the
class of `T`. -/
theorem mk_union_image_stretch_eq_smul {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    (hψ : IsOrientedHalfDisc o ψ) (hf : IsHeightChange f) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ x, 0 < deriv g x) (hg0 : g 0 = 0) (hg3 : g 3 ≤ 3)
    {T V : StatedTangle I (I.boundary S) ℤˣ}
    (hdisj : Disjoint (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ g 3})) T.1.1)
    (hno : NoEndBetween I T.1.1 (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd))
    {A : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ} {μ ν : ℤˣ}
    (hA : ∀ p ∈ A.1.1, (∀ k, |p.1.val k| ≤ 2) ∧ |p.2 - 1 / 2| ≤ 3 / 4)
    (hAe : ∀ l p, p ∈ A.1.2 l ↔ p ∈ upperEnd ∧ μ = l ∨ p ∈ lowerEnd ∧ ν = l)
    (hV : V.1.1 = T.1.1 ∪ Prod.map ψ f '' (Prod.map (KRel.halfPlaneStretch g) id '' A.1.1))
    (hV' : V.1.2 = addEnds T.1.2 (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν)
    {v : R} (hv : mk halfPlaneOrientation R r A =
      v • mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) :
    mk o R r V = v • mk o R r T := by
  obtain ⟨hup, hlo, h0⟩ := KRel.image_comp_halfPlaneStretch_ends (ψ := ψ) (f := f) hg0
  have hlow : Prod.map ψ f (HalfPlaneBoundary.bpt 1, (-1 / 4 : ℝ)) ∈ Prod.map ψ f '' lowerEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1, HalfPlaneBoundary.bpt_val_one 1,
      by norm_num [abs_le]⟩
  have hupp : Prod.map ψ f (HalfPlaneBoundary.bpt (-1), (5 / 4 : ℝ)) ∈
      Prod.map ψ f '' upperEnd :=
    mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1), HalfPlaneBoundary.bpt_val_one (-1),
      by norm_num [abs_le]⟩
  refine mk_union_image_eq_smul R r (hψ.comp_halfPlaneStretch hg hg' hg0 hg3) hf ?_
    (fun q hq hqb hqc => hno q hq hqb (by rw [hqc, h0]) _ hlow _ hupp) hA ?_ (fun l => ?_) hv
  · rw [KRel.image_comp_halfPlaneStretch_standardHalfBall hg hg' hg0 hg3]
    exact hdisj
  · rw [hV, KRel.image_comp_halfPlaneStretch]
  · rw [hV']
    ext p
    simp only [addEnds, mem_union, mem_ofPred_eq]
    have key : p ∈ Prod.map (ψ ∘ KRel.halfPlaneStretch g) f '' A.1.2 l ↔
        p ∈ Prod.map ψ f '' upperEnd ∧ μ = l ∨ p ∈ Prod.map ψ f '' lowerEnd ∧ ν = l := by
      rw [← hup, ← hlo]
      constructor
      · rintro ⟨q, hq, rfl⟩
        rcases (hAe l q).1 hq with ⟨hq, e⟩ | ⟨hq, e⟩
        · exact Or.inl ⟨mem_image_of_mem _ hq, e⟩
        · exact Or.inr ⟨mem_image_of_mem _ hq, e⟩
      · rintro (⟨⟨q, hq, rfl⟩, e⟩ | ⟨⟨q, hq, rfl⟩, e⟩)
        · exact mem_image_of_mem _ ((hAe l q).2 (Or.inl ⟨hq, e⟩))
        · exact mem_image_of_mem _ ((hAe l q).2 (Or.inr ⟨hq, e⟩))
    rw [key, or_assoc]

end StatedSkein

end Skein
