import Canon.Lemmas.SatakeTheory.GivenTransport.SpaceTransformation
import Canon.Lemmas.SatakeTheory.HeckeAssembly.FamilyClasses
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TransformUniversal

/-!
# The transformation of a Hecke functor as a transformation of sections

Sheaves on a prestack are sections along its dg points.  The transformation that records the values
of the Hecke functors is a universal transformation of sections along the dg points of the gerbe on
the Hecke stack.

## Main results

* `SatakeTheory.isUniversalTransformation_of_isHeckeTransform`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry SSet InfinityCat

noncomputable section

namespace SatakeTheory

/-- A composite of a transformation over an edge with one in the fibre over its end lies over the
edge. -/
theorem isCompositeTransformation_over {E K : SSet.{u}} {D : Type u} [Category.{0} D]
    {q : E ⟶ nerve D} {s t : (nerve D) _⦋0⦌} {f : Edge s t} {a c : K ⊗ Δ[1] ⟶ E}
    {b : K ⊗ Δ[1] ⟶ (fibre q t : SSet.{u})}
    (h : InfinityCat.IsCompositeTransformation a (b ≫ (fibre q t).ι) c)
    (ha : a ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge) :
    c ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge := by
  obtain ⟨ρ, h₂, h₀, h₁⟩ := h
  have hρ : ρ ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm ((nerve D).σ 1 f.edge) := by
    refine Monadicity.nerve_prism_hom_ext ?_ ?_
    · rw [← Category.assoc, h₂, ha, prism_face]
      exact congrArg (fun y => snd _ Δ[1] ≫ SSet.yonedaEquiv.symm y)
        (δ_comp_σ_succ_apply (S := nerve D) (1 : Fin 2) f.edge).symm
    · rw [← Category.assoc, h₀, comp_fibre_ι_comp, prism_face]
      exact congrArg (fun y => snd _ Δ[1] ≫ SSet.yonedaEquiv.symm y)
        ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by simp) f.edge).trans
          (congrArg _ f.tgt_eq)).symm
  rw [← h₁, Category.assoc, hρ, prism_face]
  exact congrArg (fun y => snd _ Δ[1] ≫ SSet.yonedaEquiv.symm y) (δ_comp_σ_self_apply 1 f.edge)

variable {k : Type u} [Field k] [CharZero k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] {L : StackLine (bunStack X G)}
  {H : ClassicalPrestack k} {ρ : StackLine H}
  {r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory} {T : ClassicalPrestack k}
  {g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
  {φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι))}
  {K : SSet.{u + 1}} {M : K ⟶ halfTwisted ρ} {F N : K ⟶ halfTwistedProd L T}
  {x : K ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})}
  {pr : Fin 2 → (K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1}))}
  {u : K ⊗ Δ[1] ⟶ (Prestack.QCohTensor (heckeGerbe L ρ r g).deRham : SSet.{u + 1})}

/-- **The transformation of a Hecke functor is a universal transformation** of sections along the
dg points of the gerbe on the Hecke stack. -/
theorem isUniversalTransformation_of_isHeckeTransform
    (h : IsHeckeTransform L ρ r g φ M F N x pr u)
    (hU : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ))) :
    IsUniversalTransformation (p := moduleFamilyProj k)
      (k := Prestack.dgPoints.algebra (heckeGerbe L ρ r g).deRham)
      (y := Prestack.dgPoints.algebra ((squareRootGerbe L).prod T).deRham)
      (fun i => heckeFactors L ρ r g M F i ≫ (Prestack.QCoh (heckeGerbe L ρ r g).deRham).ι)
      ((N ≫ (halfTwistedProd L T).ι) ≫ (Prestack.QCoh ((squareRootGerbe L).prod T).deRham).ι)
      (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
      (Prestack.dgPointsMap_algebra _) x pr u := by
  have hE := isUniversalOver_component_of_isHeckeTransform h hU
  obtain ⟨hC, hB, l, adj, P, t, γ, η, ht, hγ₀, hγ₁, hγ, hη, hu⟩ := h
  have hu' := hu
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := hu'
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := hη
  have η₁ : ι₁ ≫ η = N ≫ heckePullback L ρ r g φ := by
    rw [← τ₁, (prism_side_corners τ).2.2, τ₀, ← Category.assoc, hγ₁]
  have u₀ : ι₀ ≫ u = x := by rw [← σ₁, (prism_side_corners σ).1, σ₂, ht.2.1.ι₀_eq]
  have u₁ : ι₁ ≫ u = ((N ≫ (halfTwistedProd L T).ι) ≫
      (Prestack.QCoh ((squareRootGerbe L).prod T).deRham).ι) ≫ sectionsPullback (moduleFamilyProj k)
        (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
        (Prestack.dgPointsMap_algebra _) := by
    rw [← σ₁, (prism_side_corners σ).2.2, σ₀, reassoc_of% η₁,
      LanglandsTheory.sectionsPullback_dgPointsMap]
    have e₁ : heckePullback L ρ r g φ ≫ (heckeTwisted L ρ r g).ι = (halfTwistedProd L T).ι ≫
      ClassicalPrestack.dmodPullback (heckeGerbeTarget L ρ r g φ) := Subcomplex.lift_ι _ _
    have e₂ := underlyingMap_ι (Prestack.pullback (ClassicalPrestack.deRhamMap
      (heckeGerbeTarget L ρ r g φ))) (Prestack.pullback_proj _)
    rw [reassoc_of% e₁]
    exact (N ≫= (_ ≫= e₂)).trans ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  refine ⟨ht.1.ι₀_proj, ht.1.ι₁_proj, ht.1.isCoCartesian, u₀, u₁, ?_, fun v => ?_⟩
  · exact isCompositeTransformation_over (b := η ≫ (heckeTwisted L ρ r g).ι) hu ht.2.1.over
  · obtain ⟨e, he, -, hu⟩ := hE v
    have key : ∀ R (hR : R = sectionsPullback (moduleFamilyProj k)
        (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
        (Prestack.dgPointsMap_algebra _)) (e : SSet.Edge (x.app _ v) (R.app _ (N.app _ v).1.1)),
        e.edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u) →
        IsUniversalOver (sectionsIndex (moduleFamilyProj k) _)
          (sectionsIndex (moduleFamilyProj k) _)
          (Truncated.mapHomotopyCategory ((truncation 2).map R)) (FinPtd.fold.{u + 1} 2) (𝟙 _)
          (y := Truncated.HomotopyCategory.mk (N.app _ v).1.1)
          (Truncated.HomotopyCategory.homMk e.toTruncated) →
        IsUniversalOver (sectionsIndex (moduleFamilyProj k) _)
          (sectionsIndex (moduleFamilyProj k) _)
          (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap
            (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
            (Prestack.dgPointsMap_algebra _)) (FinPtd.fold.{u + 1} 2) (𝟙 _)
          (y := Truncated.HomotopyCategory.mk (N.app _ v).1.1)
          (Truncated.HomotopyCategory.homMk (MapEdge.component u u₀ u₁ v).toTruncated) := by
      rintro _ rfl e he h
      rwa [show MapEdge.component u u₀ u₁ v = e from SSet.Edge.ext he.symm]
    exact key _ (LanglandsTheory.sectionsPullback_dgPointsMap _).symm e he
      (hu (𝟙 _) fun i => ⟨i, rfl⟩)

end SatakeTheory

end
