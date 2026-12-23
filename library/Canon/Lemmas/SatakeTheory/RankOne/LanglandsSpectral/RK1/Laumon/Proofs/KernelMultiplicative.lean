import Canon.Lemmas.ClassicalLanglands.Mukai.SchemeCategory
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.Proofs.PointPairs

/-!
# The line class of a multiplicative class on the de Rham prestack of an abelian variety

A class on the stack of `W` times `A_dR` restricts to the stack of `A × W` along the map that
restricts points to reduced quotients.  If it is multiplicative along the addition of `A_dR`, the
line class of the restriction is multiplicative along the addition of `A`.

See more: Laumon, *Transformation de Fourier généralisée*, Theorem 3.2.1.

## Main results

* `LanglandsSpectral.RankOne.exists_isReduction`
* `LanglandsSpectral.RankOne.along_mul_of_pullbackClass_prodDeRhamMap_mul`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack LanglandsStatement
open scoped MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]
    {F : Over (AlgebraicGeometry.Spec (CommRingCat.of k)) ⥤ Prestack k}
  {θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _}
  (hθ : ∀ Y, IsUniversalMapTo IsDerivedStack (θ.app Y))

include hθ

/-- A map that restricts points to reduced quotients exists for every scheme. -/
theorem exists_isReduction (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    ∃ g : F.obj X ⟶ LanglandsStatement.schemeDeRham X, IsReduction θ g := by
  obtain ⟨s, hs⟩ := exists_isToDeRham (F.obj X)
  obtain ⟨φ, -, hφ⟩ := exists_deRham_schemeDeRham (θ.app X)
    (isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hθ X)) hs
  exact ⟨s ≫ φ, hφ⟩

/-- A multiplicative class restricts to a multiplicative class, in schemes of any kind. -/
theorem pullbackClass_reductionPair_mul {A W : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [GrpObj A]
    {κ : SheafClasses (Prestack.prod (F.obj W) (LanglandsStatement.schemeDeRham A))}
    (hμ : pullbackClass (prodDeRhamMap (F.obj W) μ[A]) κ =
      pullbackClass (prodDeRhamMap (F.obj W) (fst A A)) κ *
        pullbackClass (prodDeRhamMap (F.obj W) (snd A A)) κ)
    {g : F.obj A ⟶ LanglandsStatement.schemeDeRham A} (hg : IsReduction θ g) :
    pullbackClass (F.map (μ[A] ▷ W)) (pullbackClass (reductionPair W g) κ) =
      pullbackClass (F.map (fst A A ▷ W)) (pullbackClass (reductionPair W g) κ) *
        pullbackClass (F.map (snd A A ▷ W)) (pullbackClass (reductionPair W g) κ) := by
  obtain ⟨g', hg'⟩ := exists_isReduction hθ (A ⊗ A)
  rw [pullbackClass_reductionPair_natural hθ _ hg hg',
    pullbackClass_reductionPair_natural hθ _ hg hg',
    pullbackClass_reductionPair_natural hθ _ hg hg', hμ, map_mul]

/-- **Multiplicativity descends to the line classes of schemes.** -/
theorem along_mul_of_pullbackClass_prodDeRhamMap_mul
    {ψ : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass →* SheafClasses (F.obj X.obj)}
    (hψi : ∀ X, Function.Injective (ψ X))
    (hψn : ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
      ψ Y (Scheme.LineClass.along f.hom a) = pullbackClass (F.map f.hom) (ψ X a))
    {A W : (qcsSchemes k).FullSubcategory} [GrpObj A.obj]
    {κ : SheafClasses (Prestack.prod (F.obj W.obj) (LanglandsStatement.schemeDeRham A.obj))}
    (hμ : pullbackClass (prodDeRhamMap (F.obj W.obj) μ[A.obj]) κ =
      pullbackClass (prodDeRhamMap (F.obj W.obj) (fst A.obj A.obj)) κ *
        pullbackClass (prodDeRhamMap (F.obj W.obj) (snd A.obj A.obj)) κ)
    {g : F.obj A.obj ⟶ LanglandsStatement.schemeDeRham A.obj} (hg : IsReduction θ g)
    {a : (A ⊗ W).obj.left.LineClass}
    (ha : ψ (A ⊗ W) a = pullbackClass (reductionPair W.obj g) κ) :
    Scheme.LineClass.along (μ[A.obj] ▷ W.obj) a =
      Scheme.LineClass.along (fst A.obj A.obj ▷ W.obj) a *
        Scheme.LineClass.along (snd A.obj A.obj ▷ W.obj) a := by
  let P : (qcsSchemes k).FullSubcategory := (A ⊗ A) ⊗ W
  have key : ∀ (f : P ⟶ A ⊗ W), ψ P (Scheme.LineClass.along f.hom a) =
      pullbackClass (F.map f.hom) (pullbackClass (reductionPair W.obj g) κ) := fun f =>
    (hψn (A ⊗ W) P f a).trans (congrArg _ ha)
  apply hψi P
  refine ((key (ObjectProperty.homMk (μ[A.obj] ▷ W.obj))).trans ?_).trans (map_mul _ _ _).symm
  refine (pullbackClass_reductionPair_mul hθ hμ hg).trans ?_
  exact congrArg₂ (· * ·) (key (ObjectProperty.homMk (fst A.obj A.obj ▷ W.obj))).symm
    (key (ObjectProperty.homMk (snd A.obj A.obj ▷ W.obj))).symm

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
