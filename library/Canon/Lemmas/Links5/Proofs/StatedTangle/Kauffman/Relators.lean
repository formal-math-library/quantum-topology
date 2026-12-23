/-
The Kauffman relators of stated tangles of bands and of framed curves.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.FromCurves
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.ToCurves
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.TrivialLoops
import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# The Kauffman relators of the two kinds of stated tangles

Stated tangles in a thickened oriented surface with boundary are given by bands or by framed curves,
and both kinds have the same isotopy classes.  Here the relators of the Kauffman bracket, the skein
triples and the trivial loops, are compared.

## Main result

* `Links5.image_tangleSkeinRelators`: the two sets of relators correspond.
-/

open Set Function Skein
open Canon.Skein (TangleClass)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **The Kauffman relations correspond.**  The bijection of the classes of stated tangles takes
the Kauffman relators of tangles of bands to those of tangles of framed curves. -/
theorem image_tangleSkeinRelators (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) (e : (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R) ≃ₗ[R]
      Canon.Skein.TangleModule F R)
    (he : ∀ x, e (Finsupp.single x 1) = MonoidAlgebra.single (tangleClassEquiv o x) 1) :
    e '' tangleSkeinRelators o ((𝓡∂ 2).boundary F) ℤˣ R A =
      Canon.Skein.kauffmanRelators o.toOther A := by
  have hmk : ∀ {T : StatedSurfaceTangle (𝓡∂ 2) F} {α : Canon.Skein.StatedTangle F},
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk α →
        e (Finsupp.single (Quot.mk _ T) 1) = Canon.Skein.freeClass R α := fun h =>
    (he _).trans (congrArg (MonoidAlgebra.single · 1) h)
  have htriple : ∀ {x y z : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R}
      {x' y' z' : Canon.Skein.TangleModule F R}, e x = x' → e y = y' → e z = z' →
      e (x - (A : R) • y - ((A⁻¹ : Rˣ) : R) • z) =
        x' - (A : R) • y' - ((A⁻¹ : Rˣ) : R) • z' := by
    rintro x y z _ _ _ rfl rfl rfl
    rw [map_sub, map_sub, map_smul, map_smul]
  have hloop : ∀ {x y : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R}
      {x' y' : Canon.Skein.TangleModule F R}, e x = x' → e y = y' →
      e (x + ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • y) =
        x' + ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • y' := by
    rintro x y _ _ rfl rfl
    rw [map_add, map_smul, sq, sq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨Tp, TA, TB, h, rfl⟩ | ⟨T, T', h, rfl⟩, rfl⟩
    · obtain ⟨α, αA, αB, h', hp, hA, hB⟩ := exists_isStatedKauffmanTriple_of_isSkeinTriple o h
      exact .inl ⟨α, αA, αB, h', htriple (hmk hp) (hmk hA) (hmk hB)⟩
    · obtain ⟨β, α, h', hβ, hα⟩ := exists_isStatedTrivialLoop_of_isTrivialLoopUnion o h
      exact .inr ⟨β, α, h', hloop (hmk hα) (hmk hβ)⟩
  · rintro _ (⟨α, αA, αB, h, rfl⟩ | ⟨β, α, h, rfl⟩)
    · obtain ⟨Tp, TA, TB, h', hp, hA, hB⟩ := exists_isSkeinTriple_of_isStatedKauffmanTriple o h
      exact ⟨_, .inl ⟨Tp, TA, TB, h', rfl⟩, htriple (hmk hp) (hmk hA) (hmk hB)⟩
    · obtain ⟨T, T', h', hβ, hα⟩ := exists_isTrivialLoopUnion_of_isStatedTrivialLoop o h
      exact ⟨_, .inr ⟨T, T', h', rfl⟩, hloop (hmk hα) (hmk hβ)⟩

end Links5
