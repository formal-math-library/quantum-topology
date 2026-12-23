import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialCrystalExists
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExponentialProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SectionCoefficients

/-!
# Coefficients of products with a line from the base

Let a sheaf come, at a smooth point over an affine scheme, from an invertible sheaf on the affine
scheme.  The coefficients at the point of products with this sheaf are products with the invertible
sheaf.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_tensorRight_colourCoefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.MainEquivalence

section Adjoint

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {Λ Λ' : C} (h : Λ' ⊗ Λ ≅ 𝟙_ C) (h' : Λ ⊗ Λ' ≅ 𝟙_ C)

include h h'

/-- Products with an object and with its inverse are adjoint. -/
theorem nonempty_tensorRight_adjunction : Nonempty (tensorRight Λ' ⊣ tensorRight Λ) := by
  let e {X Y : C} (h : X ⊗ Y ≅ 𝟙_ C) : tensorRight X ⋙ tensorRight Y ≅ 𝟭 C :=
    (tensorRightTensor X Y).symm ≪≫ (tensoringRight C).mapIso h ≪≫ rightUnitorNatIso C
  exact ⟨(CategoryTheory.Equivalence.mk (tensorRight Λ') (tensorRight Λ) (e h).symm
    (e h')).toAdjunction⟩

/-- **The projection formula** for a right adjoint of a monoidal functor and an invertible
object. -/
theorem nonempty_tensorRight_comp_rightAdjoint_iso {B : C ⥤ D} [B.Monoidal] {T : D ⥤ C}
    (adj : B ⊣ T) : Nonempty (tensorRight (B.obj Λ) ⋙ T ≅ T ⋙ tensorRight Λ) := by
  obtain ⟨a⟩ := nonempty_tensorRight_adjunction h h'
  let i {X Y : C} (h : X ⊗ Y ≅ 𝟙_ C) : B.obj X ⊗ B.obj Y ≅ 𝟙_ D :=
    Monoidal.μIso B X Y ≪≫ B.mapIso h ≪≫ (Monoidal.εIso B).symm
  obtain ⟨a'⟩ := nonempty_tensorRight_adjunction (i h) (i h')
  let j : tensorRight Λ' ⋙ B ≅ B ⋙ tensorRight (B.obj Λ') :=
    NatIso.ofComponents (fun X => (Monoidal.μIso B X Λ').symm) fun f => by simp
  exact ⟨(adj.comp a').rightAdjointUniq ((a.comp adj).ofNatIsoLeft j)⟩

end Adjoint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

/-- Sheaves on an affine scheme are complexes over the operators. -/
instance isEquivalence_colourComplex_basePoint : (colourComplex (basePoint S)).IsEquivalence :=
  isEquivalence_colourComplex (nonempty_unique_hom S)

variable {Y : ClassicalPrestack k} (c : Y.obj) [Algebra.Smooth k (Y.p.obj c)]
  {b : (affineBase (Y.p.obj c)).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory} (ψ : Y.p.obj c)

/-- **The projection formula for coefficients**: a line that comes from the base at a point passes
through the coefficient there. -/
theorem nonempty_tensorRight_colourCoefficient_iso {Λ Λ' : sheafColours (affineBase S).deRham}
    (h : Λ ⊗ Λ' ≅ 𝟙_ _) {K : sheafColours Y.deRham}
    (i : (colourPullback (deRhamMap (pointsTo c))).obj K ≅
      (colourPullback (deRhamMap b)).obj Λ) :
    Nonempty (tensorRight K ⋙ colourCoefficient c (affineMap b) ψ ⋙
        (colourComplex (basePoint S)).inv ≅
      (colourCoefficient c (affineMap b) ψ ⋙ (colourComplex (basePoint S)).inv) ⋙
        tensorRight Λ) := by
  obtain ⟨e, he⟩ := LanglandsStatement.exists_isExponentialCrystal k
  let P := colourPullback (deRhamMap (pointsTo c))
  let E := (colourComplex (basePoint S)).asEquivalence
  obtain ⟨m, hm⟩ := exists_hom_basePoint b (basePoint (Y.p.obj c))
  obtain ⟨T, ⟨adj⟩, ⟨t⟩⟩ := exists_rightAdjoint_of_universal (e := b) (x := basePoint (Y.p.obj c))
    (y := basePoint S) (nonempty_unique_hom _) (nonempty_unique_hom S) m (affineMap b)
    (hφ := hm)
  obtain ⟨p⟩ := nonempty_pointsTo_colourComplex_iso (𝟙 c)
    (β := BasedFunctor.id (affineBase (Y.p.obj c)).toBasedCategory) (Y.p.map_id c).symm
  obtain ⟨x⟩ := nonempty_tensorLeft_functionMap_iso he ψ
  obtain ⟨q⟩ := nonempty_tensorRight_comp_rightAdjoint_iso ((β_ _ _) ≪≫ h) h adj
  let X := CoarseFunctor.Joint.lineColour (functionMap ψ) e
  let Q := P ⋙ tensorLeft X ⋙ T
  let C := colourComplex (basePoint (Y.p.obj c))
  let I := CoarseFunctor.Joint.directImage (affineMap b).hom
  let p' : colourComplex c ≅ P ⋙ C := p.symm
  let r₀ : colourCoefficient c (affineMap b) ψ ≅ Q ⋙ colourComplex (basePoint S) :=
    isoWhiskerRight p' (CoarseFunctor.Joint.exponentialTwist ψ ⋙ I) ≪≫
      isoWhiskerLeft P (isoWhiskerRight x.symm I ≪≫ isoWhiskerLeft (tensorLeft X) t.symm)
  let r : colourCoefficient c (affineMap b) ψ ⋙ (colourComplex (basePoint S)).inv ≅ Q :=
    isoWhiskerRight r₀ E.inverse ≪≫ isoWhiskerLeft Q E.unitIso.symm
  let s₁ : tensorRight K ⋙ P ≅ P ⋙ tensorRight ((colourPullback (deRhamMap b)).obj Λ) :=
    NatIso.ofComponents (fun F => (Monoidal.μIso P F K).symm ≪≫ whiskerLeftIso _ i) fun f => by
      simp [whisker_exchange]
  let s₂ (W : sheafColours (affineBase (Y.p.obj c)).deRham) :
      tensorRight W ⋙ tensorLeft X ≅ tensorLeft X ⋙ tensorRight W :=
    NatIso.ofComponents (fun F => (α_ X F W).symm) fun f => by simp
  let s : tensorRight K ⋙ Q ≅ Q ⋙ tensorRight Λ :=
    isoWhiskerRight s₁ (tensorLeft X ⋙ T) ≪≫ isoWhiskerLeft P (isoWhiskerRight (s₂ _) T ≪≫
      isoWhiskerLeft (tensorLeft X) q)
  exact ⟨isoWhiskerLeft (tensorRight K) r ≪≫ s ≪≫ isoWhiskerRight r.symm (tensorRight Λ)⟩

end SatakeTheory.MainEquivalence

end
