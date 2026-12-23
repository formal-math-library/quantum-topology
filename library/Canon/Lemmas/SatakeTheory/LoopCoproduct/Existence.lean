/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseConstant
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseImage

/-!
# Inverse images of classes exist and are unique

A class on a closed subset `Z` has exactly one inverse image, along a smooth map `f`, on each closed
subset of `f⁻¹(Z)`. The products of loops and lattices bounded by `N` go to the affine Grassmannian
along the projections and the multiplication of loops.

## Main results

* `SatakeTheory.existsUnique_isInverseImage`
* `SatakeTheory.graphAct_mem_grassmannianPart`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake DerivedCategory
  TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

/-- The holonomic complexes on a closed subset are among those on a larger one. -/
theorem holonomicOn_mono {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {Z W : Closeds X.left} (h : W ≤ Z) : holonomicOn X W ≤ holonomicOn X Z := fun _ hK =>
  ⟨hK.1, supportOutside_mono (R := differentialOperatorSheaf X) (Set.compl_subset_compl.2 h) hK.2⟩

section InverseImage

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z} {f : Y ⟶ X} [Smooth f.left] {a : ℕ}
  {K L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
  {t : (singleFunctor _ 0).obj (structureModule Y) ⟶ K} {x : closedCohomology X hZ a}

/-- Inverse images restrict to smaller closed subsets. -/
theorem IsInverseImage.comp_map
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule Y)) K (a : ℤ)}
    (h : IsInverseImage f x t y) (r : K ⟶ L) :
    IsInverseImage f x (t ≫ r) (y ≫ r⟦(a : ℤ)⟧' ) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨s ≫ r, by simp, by simp⟩

/-- **Inverse images exist and are unique.** -/
theorem existsUnique_isInverseImage [IsAlgClosed k] [Smooth Y.hom] (hY : smoothSeparated k Y)
    (hX : smoothSeparated k X) {W : Closeds Y.left} (ht : IsConstantComplex W t)
    (h : ∀ p ∈ W, f.left p ∈ Z) (x : closedCohomology X hZ a) : ∃! y, IsInverseImage f x t y := by
  obtain ⟨r, hr, hr'⟩ := ((isConstantComplex_toConstantComplex X hZ).inverseImage hY hX f).2 K
    (holonomicOn_mono h _ ht.1) t
  refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [hr' s hs]

end InverseImage

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {N b c : ℕ}

/-- The lattices bounded by `N` lie in the part of each level `n ≥ N`. -/
theorem levelLocus_subset_grassmannianPart (h : N ≤ b) :
    (levelLocus ρ N b : Set (ρ.latticeAmbient b k).left) ⊆ grassmannianPart ρ b :=
  closure_mono fun _ ⟨g, hg, hx⟩ => ⟨g, ⟨isBounded_mono ρ h hg, Set.mem_univ _⟩, hx⟩

/-- **Products of loops and lattices lie in the affine Grassmannian.** -/
theorem graphAct_mem_grassmannianPart (h : N ≤ b) {p : (torsorProduct ρ b c).left}
    (hp : p ∈ loopProduct ρ N b c) : (graphAct ρ b c).left.base p ∈ grassmannianPart ρ c := by
  have hbc : b ≤ c := by
    by_contra hbc
    have h₁ := hp.1
    rw [graphLocus, dif_neg hbc] at h₁
    exact h₁
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hbc
  refine closure_mono ?_ (graphAct_mem_closure ρ b M h ((coe_graphLocus ρ b M).subset hp.1) hp.2.2)
  exact fun _ ⟨g, hg, hx⟩ => ⟨g, ⟨isBounded_mono ρ (by omega) hg, Set.mem_univ _⟩, hx⟩

end SatakeTheory

end
