import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.NilpotentCrystals
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.SimpleValues
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.FibreCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.ValueActions

/-!
# Representations preserve nilpotent crystals

## Main results

* `SatakeTheory.MainEquivalence.isNilpotent_of_atConstant`
* `SatakeTheory.MainEquivalence.IsNilpotentCrystal.action`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat SSet
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor LanglandsSpectral LanglandsTheory
  SatakeTheory.Tori
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {M : HoHalfTwisted L} {O : RepresentationSheaf X η} (hO : HasNilpotentValues η b O)

include hO

/-- **The values of a representation at a nilpotent crystal** are nilpotent at all points. -/
theorem isNilpotent_of_atConstant {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]
    {α : K →ₐ[k] End ((onGerbe L).obj M)}
    (hα : ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → IsNilpotent ξ)
    {β : K →ₐ[k] End ((onGerbeProd L (pointsStack X (Labels.{u} 0))).obj
      ((StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)).obj M))}
    (hβ : ∀ a, ∃ f : M ⟶ M, (onGerbe L).map f = α a ∧ (onGerbeProd L _).map
      ((StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)).map f) = β a) (x : CurvePoint X)
    {γ : K →ₐ[k] End ((onGerbe L).obj ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwisted L) (atConstant L x)).obj
        ((StableHomotopy.map _ _ (lift (SSet.const O.1) (𝟙 _) ≫ b)).obj M)))}
    (hγ : ∀ a, ∃ f, (onGerbeProd L _).map f = β a ∧ (onGerbe L).map ((StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwisted L)
        (atConstant L x)).map f) = γ a)
    ⦃z : (squareRootGerbe L).obj⦄ {ξ : Covector z} (hξ : IsCovectorOf γ ξ) : IsNilpotent ξ := by
  have h := fun ⦃x⦄ (ζ : Covector x) (hζ : IsCovectorOf β ζ) => hO hα hβ ζ hζ
  obtain ⟨ζ, hζ, h₁⟩ := exists_isCovectorOf_of_atConstant
    (fun x ζ hζ => (h ζ hζ).imp fun _ h => h.2) x hγ hξ
  obtain ⟨ξ', hξ', h₂⟩ := h ζ hζ
  have h₃ : ξ = ξ' := by
    obtain ⟨f, hf⟩ := ξ
    obtain ⟨f', hf'⟩ := ξ'
    congr
    funext w g
    exact LinearMap.ext fun D => (h₁ ((withConstant x (squareRootGerbe L)).map g) D).symm.trans
      (h₂ ((withConstant x (squareRootGerbe L)).map g) D)
  exact h₃ ▸ hξ'

variable [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

include hH

/-- An algebra acts on the value of a representation, with nilpotent covectors. -/
theorem exists_action_representationActions (hb : IsColourValue hS hG' b) {K : Type u} [CommRing K]
    [IsNoetherianRing K] [Algebra k K] {α : K →ₐ[k] End ((onGerbe L).obj M)}
    (hα : ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → IsNilpotent ξ)
    (x : CurvePoint X) :
    ∃ γ : K →ₐ[k] End ((onGerbe L).obj ((representationActions η b x O).obj M)),
      ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf γ ξ → IsNilpotent ξ := by
  obtain ⟨β, hβ⟩ := exists_valueAction hH hb O.1 α
  obtain ⟨γ, hγ⟩ := exists_atConstantAction x β
  have h : representationActions η b x O = StableHomotopy.map _ _
      (lift (SSet.const O.1) (𝟙 _) ≫ b) ⋙ StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwisted L) (atConstant L x) := StableHomotopy.map_comp _ _
  rw [h]
  exact ⟨γ, fun z ξ hξ => isNilpotent_of_atConstant hO hα hβ x hγ hξ⟩

/-- **Representations preserve nilpotent crystals.** -/
theorem IsNilpotentCrystal.action (hb : IsColourValue hS hG' b) (hM : IsNilpotentCrystal M)
    (x : CurvePoint X) : IsNilpotentCrystal ((representationActions η b x O).obj M) := by
  obtain ⟨K, _, _, _, α, hα⟩ := hM
  obtain ⟨γ, hγ⟩ := exists_action_representationActions hO hH hb hα x
  exact ⟨K, inferInstance, inferInstance, inferInstance, γ, hγ⟩

end SatakeTheory.MainEquivalence

end
