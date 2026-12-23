import Canon.Lemmas.InfinityCat.ModuleCategory.CommonTransformation
import Canon.Lemmas.InfinityCat.Straightening.Point
import Canon.Lemmas.Supplements.AlgebrasUnder.SquareSides

/-!
# The diagram of a map between ends is unique

A diagram of infinity-categories on `K × Δ¹` classifies a coCartesian fibration, and a map leads
between the ends of this fibration.  Two diagrams with the same start and the same map between
their ends are equivalent relative to the start.

## Main results

* `InfinityCat.areEquivalentRel_of_isMapOfEnds`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open FurtherTheory InfinityCat.Straightening InfinityCat.LeftStraighten.Family

noncomputable section

namespace InfinityCat

/-- **The diagram with a given map between the ends is unique** up to an equivalence relative to
its start. -/
theorem areEquivalentRel_of_isMapOfEnds {K C : SSet.{u}} [Quasicategory K] {q : C ⟶ K}
    (hq : IsCoCartesianFibration q)
    {χ₁ χ₂ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
    {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (h₁ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ₁)
    (h₂ : p = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ₂)
    {f : catElements p ⟶ C} (hf₁ : IsMapOfEnds (catElements.proj χ₁) (firstPart h₁) q f)
    (hf₂ : IsMapOfEnds (catElements.proj χ₂) (firstPart h₂) q f) :
    AreEquivalentRel (stdSimplex.isTerminalObj₀.from CatInfty.{u}) (Subcomplex.range ι₀)
      ((uliftTensorIso K ⦋1⦌).hom ≫ χ₁) ((uliftTensorIso K ⦋1⦌).hom ≫ χ₂) := by
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u + 1} 0
  have hC := isCoCartesianFibration_toPoint CatInfty.{u}
  obtain ⟨p₁, T₁, T₂, hT₁, hT₂, hp₁, hp₂, hT, hi₁, hi₂⟩ :=
    exists_commonTransformation hq h₁ h₂ hf₁ hf₂
  let s := (uliftTensorIso K ⦋1⦌).hom ▷ Δ[1] ≫ (uliftTensorIso (K ⊗ Δ[1]) ⦋1⦌).hom
  have key {χ : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}}
      {T : SSet.uliftFunctor.{u + 1, u}.obj ((K ⊗ Δ[1]) ⊗ Δ[1]) ⟶ CatInfty.{u}}
      (hT : SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ T = χ)
      (hp : SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ T =
        SSet.uliftFunctor.{u + 1, u}.map (fst _ _) ≫ p₁)
      (hi : ∀ k : K _⦋0⦌, IsInvertibleEdge (Edge.mk'
        (T.app _ ⟨SSet.yonedaEquiv (lift (SSet.const (ι₁.app _ k)) (𝟙 Δ[1]))⟩))) :
      AreEquivalentRel (stdSimplex.isTerminalObj₀.from CatInfty.{u}) (Subcomplex.range ι₀)
        ((uliftTensorIso K ⦋1⦌).hom ≫ χ) ((uliftTensorIso K ⦋1⦌).hom ≫
          SSet.uliftFunctor.{u + 1, u}.map (ι₀ ▷ Δ[1]) ≫ T) := by
    have e₀ : ι₀ ≫ s = (uliftTensorIso K ⦋1⦌).hom ≫ SSet.uliftFunctor.{u + 1, u}.map ι₀ := rfl
    have e₁ : ι₁ ≫ s = (uliftTensorIso K ⦋1⦌).hom ≫ SSet.uliftFunctor.{u + 1, u}.map ι₁ := rfl
    have e₂ : ι₀ ▷ Δ[1] ≫ s =
      (uliftTensorIso K ⦋1⦌).hom ≫ SSet.uliftFunctor.{u + 1, u}.map (ι₀ ▷ Δ[1]) := rfl
    have e₃ : (uliftTensorIso K ⦋1⦌).hom ≫ SSet.uliftFunctor.{u + 1, u}.map (fst _ _) = fst _ _ :=
      rfl
    have h := areEquivalentRel_of_square hC (R := s ≫ T) (b := stdSimplex.isTerminalObj₀.from _)
      (b' := p₁) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [reassoc_of% e₁, hp, reassoc_of% e₃]) fun ⟨k⟩ => by
        refine isCoCartesianEdge_of_isInvertibleEdge hC.1 (Edge.mk' _)
          ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_of_edge_eq ?_ (hi k)))
        rw [SSet.yonedaEquiv_comp]
        rfl
    rwa [reassoc_of% e₀, hT, reassoc_of% e₂] at h
  exact (key hT₁ hp₁ hi₁).of_common_end hC (hT ▸ key hT₂ hp₂ hi₂)

end InfinityCat
