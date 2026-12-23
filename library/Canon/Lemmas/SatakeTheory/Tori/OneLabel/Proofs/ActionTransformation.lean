import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.LastTuple
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorFamilies
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionFamily

/-!
# The universal transformation of an action of a colour

Let a Hecke colour with one label act on a family of half-twisted crystals on bundles with a root
and a tuple of points.  On the chains of the action the products of the D-module of the colour with
the pullbacks of the crystals from the first bundle are a family, and there is a transformation from
it to the pullbacks of the values from the last bundle, which is universal at every crystal.

## Main results

* `SatakeTheory.Tori.exists_actionTransformation`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open LanglandsSpectral hiding localOperations localAlgebras
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (underlyingPullback)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace InfinityCat

/-- **Families naturally equivalent to images under a left adjoint** receive transformations that
are universal at every object. -/
theorem IsUnitTransformation.exists_universal {C D K : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {F : C ⟶ D} {G : D ⟶ C} {u : C ⊗ Δ[1] ⟶ C} (hu : IsUnitTransformation F G u)
    {P : K ⟶ C} {N : K ⟶ D} (h : AreNaturallyEquivalent (P ≫ F) N) :
    ∃ (η : K ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ η = P) (h₁ : ι₁ ≫ η = N ≫ G),
      ∀ v, IsUniversalArrow G (d := N.app _ v) (MapEdge.component η h₀ h₁ v) := by
  obtain ⟨u₀, u₁, hu⟩ := hu
  obtain ⟨b, b₀, b₁, hb⟩ := h
  have a₀ : ι₀ ≫ P ▷ Δ[1] ≫ u = P := by rw [ι₀_comp_assoc, u₀, Category.comp_id]
  have a₁ : ι₁ ≫ P ▷ Δ[1] ≫ u = (P ≫ F) ≫ G := by rw [ι₁_comp_assoc, u₁, Category.assoc]
  have c₀ : ι₀ ≫ b ≫ G = (P ≫ F) ≫ G := by rw [← Category.assoc, b₀]
  have c₁ : ι₁ ≫ b ≫ G = N ≫ G := by rw [← Category.assoc, b₁]
  obtain ⟨η, h₀, h₁, hη⟩ := MapEdge.exists_cls_eq (MapEdge.cls _ a₀ a₁ ≫ MapEdge.cls _ c₀ c₁)
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (MapEdge.cls_comp_cls_iff _ _ η a₀ a₁ c₀ c₁ h₀ h₁).1 hη.symm
  refine ⟨η, h₀, h₁, fun v => ?_⟩
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := c₀) (b₁ := c₁)
    (c₀ := h₀) (c₁ := h₁) σ₂ σ₀ σ₁ v
  obtain ⟨e, he, hu⟩ := hu (P.app _ v)
  obtain rfl : e = MapEdge.component _ a₀ a₁ v :=
    Edge.ext (he.trans (HoCat.component_whiskerRight u P v).symm)
  exact hu.of_isInvertibleEdge (MapEdge.component b b₀ b₁ v)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hb v)) s

end InfinityCat

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- **The universal transformation of an action of a colour** on a family of crystals. -/
theorem exists_actionTransformation (hH : HopfAlgebra.IsReductive k H)
    {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject 0).points) :
      SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩) {K : SSet.{u + 1}}
    {M N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}
    (h : IsAction χ hχ e (SSet.const c₀ : K ⟶ _) (M ≫ crystalsToFibre hG s)
      (N ≫ crystalsToFibre hG s)) :
    ∃ (P : K ⟶ (Prestack.QCoh (actionFibre L e).deRham : SSet.{u + 1}))
      (η : K ⊗ Δ[1] ⟶ (Prestack.QCoh (actionFibre L e).deRham : SSet.{u + 1})) (h₀ : ι₀ ≫ η = P)
      (h₁ : ι₁ ≫ η = (N ≫ (halfTwistedProd L _).ι) ≫
        underlyingPullback (deRhamMap (lastTuple L e))),
      (∃ x pr t, IsPointwiseTensorOf (Prestack.qcohProj (actionFibre L e).deRham)
        ![SSet.const (chainSheaf hG hv₀ (e := e)), (M ≫ (halfTwistedProd L _).ι) ≫
          underlyingPullback (deRhamMap (firstTuple L e))] x pr P t) ∧
      ∀ v : K _⦋0⦌, IsUniversalArrow (underlyingPullback (deRhamMap (lastTuple L e)))
        (d := (N ≫ (halfTwistedProd L _).ι).app _ v) (MapEdge.component η h₀ h₁ v) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨C, rfl⟩ : ∃ C : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject 0).points) : SSet.{u + 1}) _⦋0⦌,
      (toFullFibre _ _).app _ C = c₀ := exists_toFullFibre_eq c₀
  obtain ⟨a, g, haC, haM, hg, hcol⟩ := exists_isColoured_crystals hG hA hL
    (SSet.const C : K ⟶ _) M
  have hcar := h.carries hG hL hA
    ((congrArg (fun c => IsColoured χ hχ c _ g) (SSet.const_comp _ _)).mp hcol)
  obtain ⟨hV, hQ, hf, ⟨l, ⟨adj⟩⟩, -⟩ := hasLinearLeftAdjoint_pullback
    (CoarseFunctor.isUniversallyLeftAdjointable_endTuple hH (L := L) (h := colourAction 0 e))
  obtain ⟨x, pr, P, t, ht⟩ := exists_isPointwiseTensorOf
    (Prestack.qcohProj (actionFibre L e).deRham)
    ![SSet.const (chainSheaf hG hv₀ (e := e)), (M ≫ (halfTwistedProd L _).ι) ≫
      underlyingPullback (deRhamMap (firstTuple L e))]
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ := exists_family_of_action hG hv₀ (haC.trans (SSet.const_comp _ _))
    hc₀ haM ht (isSheafPush_of_adjunction hf adj)
  obtain ⟨N₁, hN₁, hcar₁⟩ := exists_carries_of_family hG hA hF (hF₀.trans hg.symm) hF₁ hFu
  obtain ⟨hQ₁, -, R, hR, -⟩ := isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s
  have h₁ : AreNaturallyEquivalent N₁ N := by
    have h₂ : ∀ V : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}),
        AreNaturallyEquivalent V ((V ≫ crystalsToFibre hG s) ≫ R) := fun V => by
      simpa only [Category.assoc, Category.comp_id] using hR.comp_left V
    exact (h₂ N₁).trans (((hcar₁.unique hA hcar).comp_right R).trans (h₂ N).symm)
  have := Prestack.quasicategory_qcoh (actionFibre L e).deRham
  have := Prestack.quasicategory_qcoh (rootedTuples L s).deRham
  obtain ⟨η, h₀, h₁, hη⟩ := IsUnitTransformation.exists_universal
    (G := underlyingPullback (deRhamMap (lastTuple L e))) adj.isUnitTransformation
    (P := P) (hN₁ ▸ h₁.comp_right (halfTwistedProd L _).ι)
  exact ⟨P, η, h₀, h₁, ⟨x, pr, t, ht⟩, hη⟩

end SatakeTheory.Tori

end
