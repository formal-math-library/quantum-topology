/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairSliceFacts
import Canon.Lemmas.LanglandsSatake.Fibre.WeightLineReadings
import Canon.Lemmas.SatakeTheory.LoopCoproduct.TorsorPairs

/-!
# The slices of the family of pairs

The slice of the family of pairs at a point of the line is a closed immersion with a smooth
retraction. The constant complexes on the pairs of loops and lattices of given parts restrict to it.

## Main results

* `SatakeTheory.LoopCoproduct.bijective_star_map_pairSliceMap`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake
  Abelian
open scoped Polynomial
open Polynomial (X C)
open AlgebraicGeometry (JetAlgebra)

noncomputable section

namespace SatakeTheory.LoopCoproduct

attribute [local instance] SheafOfModules.hasExt smooth_line smooth_coordinates

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (b c : ℕ) (s : k)

/-- The pairs of windows. -/
abbrev windowPairs : SmoothVariety k :=
  prodVariety (graphVariety ρ b c) (graphVariety ρ 0 b)

/-- The pairs of windows over the line. -/
abbrev familyPairs : SmoothVariety k :=
  prodVariety (prodVariety (graphVariety ρ b c) (parameterVariety k k[X])) (graphVariety ρ 0 b)

/-- The slice of the pairs at `s`. -/
def pairSliceMap : windowPairs ρ b c ⟶ familyPairs ρ b c :=
  ObjectProperty.homMk (pairSlice ρ b c (Polynomial.aeval s))

/-- The retraction of the pairs onto the slice. -/
def pairRetractionMap : familyPairs ρ b c ⟶ windowPairs ρ b c :=
  ObjectProperty.homMk (pairRetraction ρ b c (X : k[X]) (Polynomial.aeval s))

instance isClosedImmersion_pairSliceMap :
    IsClosedImmersion (toSchemeHom (pairSliceMap ρ b c s)) :=
  isClosedImmersion_pairSlice ρ b c _

/-- The retraction is the identity on the slice. -/
theorem pairSliceMap_comp : pairSliceMap ρ b c s ≫ pairRetractionMap ρ b c s = 𝟙 _ := by
  refine ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans ?_)
  rw [rationalSlice_sliceRetraction _ _ (familyShiftIso_snd ρ b c X), Category.id_comp]
  exact prod.map_id_id

instance smoothOfRelativeDimension_pairRetractionMap :
    SmoothOfRelativeDimension 1 (pairRetractionMap ρ b c s).hom.left := by
  obtain ⟨U, hp, -, -⟩ := exists_pairSliceIso ρ b c (X : k[X]) (Polynomial.aeval s)
  have h := smoothOfRelativeDimension_fst_line (W₀ := graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)
    (windowPairs ρ b c) rfl
  have : IsIso U.hom.left := inferInstanceAs (IsIso ((Over.forget _).map U.hom))
  have h₂ : SmoothOfRelativeDimension (0 + 1) (U.hom.left ≫
    (prod.fst : (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) ⨯ baseOver k k[X] ⟶ _).left) :=
      inferInstance
  rw [zero_add, ← Over.comp_left, hp] at h₂
  exact h₂

/-- The slice keeps the first graph. -/
theorem pairSlice_fst_fst {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] k) :
    pairSlice ρ b c φ ≫ prod.fst ≫ prod.fst = prod.fst := by
  rw [pairSlice, prod.map_fst_assoc, rationalSlice, prod.lift_fst, Category.comp_id]

/-- The slice lies over its point of the parameters. -/
theorem pairSlice_fst_snd {R : Type u} [CommRing R] [Algebra k R] (φ : R →ₐ[k] k) :
    pairSlice ρ b c φ ≫ prod.fst ≫ prod.snd = toBaseOver _ ≫ baseMap k φ := by
  rw [pairSlice, prod.map_fst_assoc, rationalSlice, prod.lift_snd, ← Category.assoc,
    comp_toBaseOver]

section Restriction

variable [IsAlgClosed k] [CharZero k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))] (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

/-- The complement of the pairs of a part of the torsor and a closed subset. -/
abbrev pairsOpen (V₁ : (ambientVariety ρ N).obj.left.Opens)
    (V₂ : (graphVariety ρ 0 a).obj.left.Opens) : (familyPairs ρ a (N + a)).obj.left.Opens :=
  toSchemeHom (prodVarietyFst (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
    (graphVariety ρ 0 a)) ⁻¹ᵁ torsorPartOpen ρ a hf hfa V₁ ⊔
  toSchemeHom (prodVarietySnd (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
    (graphVariety ρ 0 a)) ⁻¹ᵁ V₂

variable (V₁ : (ambientVariety ρ N).obj.left.Opens) (V₂ : (graphVariety ρ 0 a).obj.left.Opens)

include hG F in
/-- The constant complexes restrict to the slice. -/
theorem bijective_star_map_pairSliceMap {B : Hol.{w} (point (k := k))}
    {K : Hol.{w} (familyPairs ρ a (N + a))} {t : (I.operations.star (toPoint _)).obj B ⟶ K}
    (ht : IsClosedPart I.operations (pairsOpen ρ a hf hfa V₁ V₂) t)
    (B' : Hol.{w} (point (k := k))) :
    Function.Bijective fun f : (I.operations.star (toPoint _)).obj B' ⟶ K =>
      (I.operations.star (pairSliceMap ρ a (N + a) s)).map f := by
  let φ : k[X] →ₐ[k] k := Polynomial.aeval s
  have h := comp_toBaseOver (toPoint (windowPairs ρ a (N + a))).hom
  exact bijective_star_map_torsorPairs I hG ρ F a hf hfa V₁ V₂
    (s := ObjectProperty.homMk (toBaseOver point.obj ≫ baseMap k φ)) _
    (ObjectProperty.hom_ext _ (pairSlice_fst_fst ρ a (N + a) φ))
    (ObjectProperty.hom_ext _ ((pairSlice_fst_snd ρ a (N + a) φ).trans
      ((congrArg (· ≫ baseMap k φ) h.symm).trans (Category.assoc _ _ _))))
    (ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))) ht B'

end Restriction

end SatakeTheory.LoopCoproduct

end
