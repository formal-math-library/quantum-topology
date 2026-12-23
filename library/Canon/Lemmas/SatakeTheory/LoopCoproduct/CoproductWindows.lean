/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LatticeLevelZero
import Canon.Lemmas.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws
import Canon.Lemmas.SatakeTheory.LoopCoproduct.CoproductAlong
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyPart

/-!
# The coproduct for the multiplication of loops, on windows

A lattice is the graph of a map from the window of level zero. So the coproduct for the
multiplication of loops can be read on the products of two windows of graphs.

## Main results

* `SatakeTheory.hasCoproductOn_windowPart_iff`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake DerivedCategory
  TopologicalSpace
open scoped DirectSum TensorProduct

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

section General

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X X' Q R : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsProper X.hom] [Smooth X'.hom]
  [IsProper X'.hom] [Smooth Q.hom] [Smooth R.hom] {S : Set X.left} {hS : IsClosed S}
  {S' : Set X'.left} {hS' : IsClosed S'} {π : R ⟶ X} {π' : R ⟶ X'} {m : R ⟶ X}
  [Smooth m.left] [Smooth π.left] [Smooth π'.left] {y : ∀ a, closedCohomology X hS a} {r : ℕ}
  {p q : Fin r → ℕ}
  {x : ∀ i, closedCohomology X hS (p i)} {x' : ∀ i, closedCohomology X' hS' (q i)}
  {Z : Closeds R.left}

variable (π π' m y x x' Z) in
/-- On the closed subset `Z`, `m^* y = ∑ π^* xᵢ ∪ π'^* xᵢ'`. -/
def HasCoproductOn : Prop :=
  ∃ (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf R)))
    (t : (singleFunctor _ 0).obj (structureModule R) ⟶ K),
    IsConstantComplex Z t ∧ IsCoproductAlong π π' m y x x' t

omit [Smooth R.hom] [IsAlgClosed k] in
theorem HasCoproductOn.congr (h : HasCoproductOn π π' m y x x' Z) {m₁ π₁ : R ⟶ X} {π₁' : R ⟶ X'}
    [Smooth m₁.left] [Smooth π₁.left] [Smooth π₁'.left] {Z₁ : Closeds R.left} (hm : m = m₁)
    (hπ : π = π₁) (hπ' : π' = π₁') (hZ : Z = Z₁) : HasCoproductOn π₁ π₁' m₁ y x x' Z₁ := by
  subst hm hπ hπ' hZ
  exact h

/-- The identity has inverse images. -/
theorem HasCoproductOn.inverseImage (h : HasCoproductOn π π' m y x x' Z) (hQ : smoothSeparated k Q)
    (hR : smoothSeparated k R) (φ : Q ⟶ R) [Smooth φ.left] [Smooth (φ ≫ m).left]
    [Smooth (φ ≫ π).left] [Smooth (φ ≫ π').left] :
    HasCoproductOn (φ ≫ π) (φ ≫ π') (φ ≫ m) y x x' (Z.preimage φ.left.continuous) := by
  obtain ⟨K, t, ht, h⟩ := h
  exact ⟨_, _, ht.inverseImage hQ hR φ, h.inverseImage φ⟩

end General

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_prod smooth_graphAct smooth_graphAmbient
  smooth_graphLattice smooth_prod_fst smooth_prod_snd smooth_comp_left smooth_graphComp
  isIso_graphLattice_zero

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

theorem levelLocus_mono {L L' : ℕ} (h : L ≤ L') (b : ℕ) : levelLocus ρ L b ≤ levelLocus ρ L' b :=
  closure_mono (Set.image_mono fun _ hg => isBounded_mono ρ h hg)

theorem windowPart_mono {L L' : ℕ} (h : L ≤ L') (N b : ℕ) :
    windowPart ρ L N b ≤ windowPart ρ L' N b :=
  fun _ hx => ⟨hx.1, levelLocus_mono ρ h _ hx.2.1, levelLocus_mono ρ h _ hx.2.2⟩

variable (k) in
/-- The pairs of graphs of loops that can be multiplied, as a smooth space. -/
abbrev loopFactorSpace (N b : ℕ) : SmoothSpace k :=
  (windowSpace ρ b (N + b)).prod (windowSpace ρ 0 b)

/-- The pairs of graphs of loops that can be multiplied. -/
abbrev loopFactors (N b : ℕ) : Over (Spec (CommRingCat.of k)) :=
  (loopFactorSpace k ρ N b).toOver

section Levels

variable [IsAlgClosed k] {L N b : ℕ} {p : (loopFactors ρ N b).left} (hp : p ∈ windowPart ρ L N b)
  (hb : L ≤ b)

include hp hb

/-- Products of loops and lattices lie in the affine Grassmannian. -/
theorem graphComp_mem_grassmannianPart :
    (graphComp ρ 0 b (N + b) ≫ graphLattice ρ 0 (N + b)).left p ∈ grassmannianPart ρ (N + b) := by
  have h := graphAct_mem_grassmannianPart ρ hb hp
  rw [graphComp_lattice]
  exact h

/-- The lattices of loops lie in the affine Grassmannian. -/
theorem fst_mem_grassmannianPart :
    (prod.fst ≫ graphLattice ρ b (N + b) : loopFactors ρ N b ⟶ _).left p ∈
      grassmannianPart ρ (N + b) := by
  have h := levelLocus_subset_grassmannianPart ρ (hb.trans (Nat.le_add_left b N)) hp.2.1
  have e : prod.map (𝟙 _) (graphLattice ρ 0 b) ≫ prod.fst ≫ graphLattice ρ b (N + b) =
      prod.fst ≫ graphLattice ρ b (N + b) := by simp
  rw [← e]
  exact h

/-- The second lattice lies in the affine Grassmannian. -/
theorem snd_mem_grassmannianPart :
    (prod.snd ≫ graphLattice ρ 0 b : loopFactors ρ N b ⟶ _).left p ∈ grassmannianPart ρ b := by
  have h := levelLocus_subset_grassmannianPart ρ hb hp.2.2
  have e : prod.map (𝟙 _) (graphLattice ρ 0 b) ≫ prod.snd =
      (prod.snd ≫ graphLattice ρ 0 b : loopFactors ρ N b ⟶ _) := by simp
  rw [← e]
  exact h

end Levels

variable [IsAlgClosed k] [CharZero k] (L N b : ℕ) {r : ℕ} {p q : Fin r → ℕ}
  {y : ∀ a, closedCohomology (ρ.latticeAmbient (N + b) k) (isClosed_grassmannianPart ρ (N + b)) a}
  {x : ∀ i, closedCohomology (ρ.latticeAmbient (N + b) k)
    (isClosed_grassmannianPart ρ (N + b)) (p i)}
  {x' : ∀ i, closedCohomology (ρ.latticeAmbient b k) (isClosed_grassmannianPart ρ b) (q i)}

/-- **The identity for the multiplication of loops, on windows.** -/
theorem hasCoproductOn_windowPart_iff :
    HasCoproductOn (prod.fst ≫ graphLattice ρ b (N + b)) prod.snd (graphAct ρ b (N + b)) y x x'
        (loopProduct ρ L b (N + b)) ↔
      HasCoproductOn (R := loopFactors ρ N b) (prod.fst ≫ graphLattice ρ b (N + b))
        (prod.snd ≫ graphLattice ρ 0 b) (graphComp ρ 0 b (N + b) ≫ graphLattice ρ 0 (N + b)) y x x'
        (windowPart ρ L N b) := by
  let φ : loopFactors ρ N b ⟶ torsorProduct ρ b (N + b) := prod.map (𝟙 _) (graphLattice ρ 0 b)
  let ψ : torsorProduct ρ b (N + b) ⟶ _ := prod.map (𝟙 _) (inv (graphLattice ρ 0 b))
  have hψ : ψ ≫ φ = 𝟙 _ := by simp [φ, ψ, prod.map_map]
  have : IsIso φ := inferInstanceAs (IsIso (prod.map _ _))
  have : IsIso ψ := inferInstanceAs (IsIso (prod.map _ _))
  have : IsIso φ.left := inferInstanceAs (IsIso ((Over.forget _).map φ))
  have : IsIso ψ.left := inferInstanceAs (IsIso ((Over.forget _).map ψ))
  have hQ := smoothSeparated_prod (smoothSeparated_graphAmbient ρ b (N + b))
    (smoothSeparated_graphAmbient ρ 0 b)
  have hR := smoothSeparated_prod (smoothSeparated_graphAmbient ρ b (N + b))
    (smoothSeparated_latticeAmbient ρ b)
  constructor
  · exact fun h => (h.inverseImage hQ hR φ).congr (graphComp_lattice ρ 0 b _).symm (by simp [φ])
      (by simp [φ]) rfl
  · intro h
    refine (h.inverseImage hR hQ ψ).congr ?_ (by simp [ψ]) (by simp [ψ]) ?_
    · rw [graphComp_lattice, ← Category.assoc, hψ, Category.id_comp]
    · refine SetLike.ext fun z => ?_
      have hz : φ.left (ψ.left z) = z :=
        congrArg (fun f : torsorProduct ρ b (N + b) ⟶ _ => f.left z) hψ
      exact (congrArg (· ∈ loopProduct ρ L b (N + b)) hz).to_iff

end SatakeTheory

end
