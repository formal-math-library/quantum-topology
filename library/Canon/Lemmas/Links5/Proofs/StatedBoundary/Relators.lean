/-
The boundary relations of bands and of framed curves.
-/
import Canon.Lemmas.Links5.Proofs.StatedBoundary.ArcToCap
import Canon.Lemmas.Links5.Proofs.StatedBoundary.CapToArc
import Canon.Lemmas.Links5.Proofs.StatedBoundary.Converse.TurnToCap
import Canon.Lemmas.Links5.Proofs.StatedBoundary.ExchangeToTriple
import Canon.Lemmas.Links5.Proofs.StatedTangle.Algebra
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.Relators
import Canon.Published5.BoundaryRelators

/-!
# The boundary relations of bands and of framed curves

The bijection between the classes of stated tangles of bands and those of stated tangles of framed
curves takes the boundary relations to the boundary relations.

## Main results

* `Links5.exists_isBoundaryTriple_iff`: the triples of the exchange relation correspond.
* `Links5.image_boundaryRelators`: the boundary relators correspond.
* `Links5.hasSameRelations`: the two stated skein algebras have the same relations.
-/

open Set Skein
open Canon.Skein (TangleClass freeClass)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F)

/-- **The triples of the exchange relation correspond.**  Up to isotopy, three stated tangles of
framed curves form a boundary triple when three stated tangles of bands in their classes do. -/
theorem exists_isBoundaryTriple_iff (x y z : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ) :
    (∃ T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) F, Published5.IsBoundaryTriple o T₁ T₂ T₃ ∧
      Quot.mk _ T₁ = x ∧ Quot.mk _ T₂ = y ∧ Quot.mk _ T₃ = z) ↔
    ∃ α α' β : Canon.Skein.StatedTangle F, Canon.Skein.IsBoundaryTriple o.toOther α α' β ∧
      TangleClass.mk α = tangleClassEquiv o x ∧ TangleClass.mk α' = tangleClassEquiv o y ∧
      TangleClass.mk β = tangleClassEquiv o z := by
  constructor
  · rintro ⟨T₁, T₂, T₃, h, rfl, rfl, rfl⟩
    obtain ⟨α, α', β, h', e₁, e₂, e₃⟩ := exists_isBoundaryTriple_of_isStateExchange o h
    exact ⟨α, α', β, h', e₁.symm, e₂.symm, e₃.symm⟩
  · rintro ⟨α, α', β, h, e₁, e₂, e₃⟩
    obtain ⟨T₁, T₂, T₃, h', f₁, f₂, f₃⟩ := exists_isStateExchange_of_isBoundaryTriple o h
    exact ⟨T₁, T₂, T₃, h', (tangleClassEquiv o).injective (f₁.trans e₁),
      (tangleClassEquiv o).injective (f₂.trans e₂), (tangleClassEquiv o).injective (f₃.trans e₃)⟩

/-- **The boundary relations correspond.**  The bijection of the classes of stated tangles takes the
boundary relators of tangles of bands to those of tangles of framed curves. -/
theorem image_boundaryRelators (R : Type*) [CommRing R] (r : Rˣ)
    (e : (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R) ≃ₗ[R]
      Canon.Skein.TangleModule F R)
    (he : ∀ x, e (Finsupp.single x 1) = MonoidAlgebra.single (tangleClassEquiv o x) 1) :
    e '' Published5.boundaryRelators o R r = Canon.Skein.boundaryRelators o.toOther r := by
  have hmk : ∀ {T : StatedSurfaceTangle (𝓡∂ 2) F} {α : Canon.Skein.StatedTangle F},
      tangleClassEquiv o (Quot.mk _ T) = TangleClass.mk α →
        e (Finsupp.single (Quot.mk _ T) 1) = freeClass R α := fun h =>
    (he _).trans (congrArg (MonoidAlgebra.single · 1) h)
  have h₂ : ∀ {x y : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R}
      {x' y' : Canon.Skein.TangleModule F R} (k : R), e x = x' → e y = y' →
      e (x - k • y) = x' - k • y' := fun k hx hy => by rw [map_sub, map_smul, hx, hy]
  have h₃ : ∀ {x y z : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R}
      {x' y' z' : Canon.Skein.TangleModule F R} (k : R), e x = x' → e y = y' → e z = z' →
      e (x - ((r ^ 4 : Rˣ) : R) • y - k • z) = x' - (r : R) ^ 4 • y' - k • z' :=
    fun k hx hy hz => by rw [map_sub, map_smul, h₂ _ hx hy, hz, Units.val_pow_eq_pow_val]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, (⟨T, T', h, rfl⟩ | ⟨ε, T, T', h, rfl⟩) | ⟨T₁, T₂, T₃, h, rfl⟩, rfl⟩
    · obtain ⟨β, α, hc, i, i'⟩ := exists_isCapExtension_of_isTrivialArcUnion o h
      exact .inl (.inl ⟨β, α, hc, h₂ _ (hmk i') (hmk i)⟩)
    · obtain ⟨β, α, hc, -, i'⟩ := exists_isCapExtension_of_isTrivialArcUnion o h
      exact .inl (.inr ⟨ε, β, α, hc, hmk i'⟩)
    · obtain ⟨α, α', β, hc, i₁, i₂, i₃⟩ := exists_isBoundaryTriple_of_isStateExchange o h
      exact .inr ⟨α, α', β, hc, h₃ _ (hmk i₁) (hmk i₂) (hmk i₃)⟩
  · rintro _ ((⟨β, α, h, rfl⟩ | ⟨ε, β, α, h, rfl⟩) | ⟨α, α', β, h, rfl⟩)
    · obtain ⟨T, T', hc, i, i'⟩ := exists_isTrivialArcUnion o h
      exact ⟨_, .inl (.inl ⟨T, T', hc, rfl⟩), h₂ _ (hmk i') (hmk i)⟩
    · obtain ⟨T, T', hc, -, i'⟩ := exists_isTrivialArcUnion o h
      exact ⟨_, .inl (.inr ⟨ε, T, T', hc, rfl⟩), hmk i'⟩
    · obtain ⟨T₁, T₂, T₃, hc, i₁, i₂, i₃⟩ := exists_isStateExchange_of_isBoundaryTriple o h
      exact ⟨_, .inr ⟨T₁, T₂, T₃, hc, rfl⟩, h₃ _ (hmk i₁) (hmk i₂) (hmk i₃)⟩

omit [T2Space F] in
/-- The relators of the stated skein module are the Kauffman relators and the boundary relators. -/
theorem statedSkeinRelators_eq (R : Type*) [CommRing R] (r : Rˣ) : statedSkeinRelators o R r =
    tangleSkeinRelators o ((𝓡∂ 2).boundary F) ℤˣ R (r ^ 2) ∪ Published5.boundaryRelators o R r := by
  rw [statedSkeinRelators, Published5.boundaryRelators, union_assoc, union_assoc, union_assoc]
  congr 3
  ext x
  constructor
  · rintro ⟨T, T', h | h, rfl⟩
    exacts [⟨1, T, T', h, rfl⟩, ⟨-1, T, T', h, rfl⟩]
  · rintro ⟨ε, T, T', h, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨T, T', .inl h, rfl⟩, ⟨T, T', .inr h, rfl⟩]

/-- **The two stated skein algebras have the same relations.** -/
theorem hasSameRelations {R : Type*} [CommRing R] (r : Rˣ) : HasSameRelations o r := by
  rw [HasSameRelations, statedSkeinSubmodule, Submodule.map_span, statedSkeinRelators_eq]
  congr 1
  have he : ∀ x, tangleModuleEquiv o R (Finsupp.single x 1) =
      MonoidAlgebra.single (tangleClassEquiv o x) 1 := fun x =>
    MonoidAlgebra.domCongr_single (R := R) (tangleClassEquiv o) x (1 : R)
  exact (image_union _ _ _).trans (congrArg₂ _ (image_tangleSkeinRelators o R (r ^ 2) _ he)
    (image_boundaryRelators o R r _ he))

end Links5
