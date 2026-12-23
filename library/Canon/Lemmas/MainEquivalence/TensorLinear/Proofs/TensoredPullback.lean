import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TensorTransformation
import Canon.Lemmas.MainEquivalence.TensorLinear.ModuleTensor
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.TensorColimits
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.TensorSigns

/-!
# Pullback and tensor product with a sheaf, as a map of families

Let a space of chains map to another one, over the operations of Hecke actions.  Pullback of sheaves
along this map, followed by the tensor product with a sheaf on the modules, is a map of families
over the operators.  It preserves small colimits, and negation at the loops that the sheaf does not
see.

## Main results

* `SatakeTheory.MainEquivalence.exists_tensoredPullback`
-/

universe u

open CategoryTheory Limits SSet Simplicial CartesianMonoidalCategory MonoidalCategory InfinityCat
  Opposite LanglandsStatement LanglandsTheory LanglandsTheory.FamilyTransform LanglandsSpectral
  DerivedGeometry
open DerivedGeometry.Prestack (QCoh dgPoints sectionMap)
open MainEquivalence (HasEdgeValues)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {V W₀ W : SSet.{u + 1}}
  {ω₀ : W₀ ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{u + 1})} {β₀ : W₀ ⟶ DGAlgebra k}
  {ω : W ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{u + 1})} {β : W ⟶ DGAlgebra k}
  (g : W ⟶ W₀) (hω : g ≫ ω₀ = ω) (hβ : g ≫ β₀ = β) {c : W ⟶ V} {δ : V ⟶ DGAlgebra k}
  (hδ : c ≫ δ = β) {ε : V ⟶ moduleFamily k}
  (hε : ε ≫ moduleFamilyProj k = lift δ (SSet.const (NFin.pt 1)))
  (hεc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (ε.app (op ⦋1⦌) e))

/-- The modules of a sheaf are its values. -/
theorem sectionMap_eq_evaluation {Y : Prestack k}
    (y : (QCoh Y : SSet.{u + 1}) _⦋0⦌) : sectionMap Y y = lift (𝟙 _) (SSet.const y) ≫
      sectionsEvaluation (moduleFamilyProj k) (dgPoints.algebra Y) := by
  rw [Prestack.sectionMap_eq, sectionsEvaluation, MonoidalClosed.uncurry_natural_left,
    lift_whiskerLeft_assoc, SSet.const_comp]
  rfl

include hδ hε hεc in
/-- **Pullback and tensor product with a sheaf at the module**, as a map of families of sheaves over
the operators of Hecke actions: it is the pullback on colours and `F ↦ g^*F ⊗ ε` on modules without
labels, and it keeps universal edges if the pullback does. -/
theorem exists_tensoredPullback :
    ∃ (t : correspondenceFamily ω₀ β₀ (moduleFamilyProj k) ⟶
        correspondenceFamily ω β (moduleFamilyProj k))
      (ht : t ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) =
        correspondenceFamily.proj ω₀ β₀ (moduleFamilyProj k)),
      -- the colours
      (∀ {O₁ : Type (u + 1)} [Category.{0} O₁] {π₁ : O₁ ⥤ FinPtd.{u + 1}}
        {Ψ : HeckeActionOperad.{u + 1} ⥤ O₁} {W₁ : SSet.{u + 1}} {ω₁ : W₁ ⟶ nerve (Operation π₁)}
        {β₁ : W₁ ⟶ DGAlgebra k} (ι : PositionEmbedding Ψ HeckeActionOperad.toFinPtd.{u + 1} π₁)
        (_ : ∀ X i, ι.toFun X i ≠ modulePosition X)
        (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₁ ⟶ W)
        (hω' : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
        (hβ' : α ≫ β = pullback.snd _ _ ≫ β₁),
        t ≫ correspondenceFamily.keep ι (moduleFamilyProj k) α hω' hβ' =
          correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ ≫
            correspondenceFamily.keep ι (moduleFamilyProj k) α hω' hβ') ∧
      -- the modules without labels
      (InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)) → ∀ {Y : Prestack k}
        {r : Fin (HeckeActionOperad.toFinPtd.obj (HeckeActionOperad.moduleObject.{u + 1} 0)).card}
        (hr : ∀ s, s = r) {j : pullback (SSet.const (nerveEquiv.symm (Operation.identity
          (HeckeActionOperad.moduleObject.{u + 1} 0) r)) : Δ[0] ⟶ nerve (Operation _)) ω ⟶
            dgPoints Y}
        (hj : j ≫ dgPoints.algebra Y = pullback.snd _ _ ≫ β) {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
        (_ : AreNaturallyEquivalentOver (moduleFamilyProj k) (pullback.snd _ _ ≫ c ≫ ε)
          (j ≫ sectionMap Y y))
        {X : SSet.{u + 1}} {F : X ⟶ fibre (correspondenceFamily.proj ω₀ β₀ (moduleFamilyProj k))
          (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))} {Q T : X ⟶ QCoh Y}
        (_ : AreNaturallyEquivalent (F ≫ InfinityCat.fibreMap
            (correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ)
            (correspondenceFamily.pullback_proj (moduleFamilyProj k) g hω hβ) _)
          (Q ≫ correspondenceFamily.sectionsToFibre hr ω β _ (dgPoints.algebra Y) j hj))
        (_ : IsTensorWith y Q T), AreNaturallyEquivalent (F ≫ InfinityCat.fibreMap t ht _)
          (T ≫ correspondenceFamily.sectionsToFibre hr ω β _ (dgPoints.algebra Y) j hj)) ∧
      -- the universal edges
      (leftFibrations (lift ω β) →
        ∀ {e : (correspondenceFamily ω₀ β₀ (moduleFamilyProj k) : SSet.{u + 1}) _⦋1⦌}
        (_ : ∀ c : Fin (HeckeActionOperad.toFinPtd.obj (e.1.obj 1)).card,
          ∃ h : PartTransport ω β (pushHom c), have := quasicategory_dgAlgebra k
            have := quasicategory_tensor_NFin (DGAlgebra k)
            Hecke.KeepsProjection (isCoCartesianFamily_moduleFamilyProj k) h.target h.target_base)
        (_ : IsUniversalEdge ω β (moduleFamilyProj k)
          ((correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ).app _ e)),
        IsUniversalEdge ω β (moduleFamilyProj k) (t.app _ e)) ∧
      -- the colimits
      (InnerFibration (correspondenceFamily.proj ω₀ β₀ (moduleFamilyProj k)) →
        InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)) →
          ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap t ht s)) ∧
      -- the signs at loops
      ∀ {N : Set (W _⦋1⦌)}, (∀ e ∈ N, c.app _ e = V.σ 0 (c.app _ (W.δ 1 e))) → ∀ x,
        HasEdgeValues Prestack.IsNegationEdge N
            ((correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ).app _ x) →
          HasEdgeValues Prestack.IsNegationEdge N (t.app _ x) := by
  have := quasicategory_dgAlgebra k
  have hp := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨t, ht, hcol, hmod, huniv, τ, K₀, hK, htK, hK₀⟩ := exists_moduleTensor hp
    (UnitPower.section_comp_proj k) UnitPower.isCoCartesianEdge_section (ω := ω) hδ hε hεc
  have hG := correspondenceFamily.pullback_proj (moduleFamilyProj k) g hω hβ
  refine ⟨correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ ≫ t,
    by rw [Category.assoc, ht, hG], fun ι hι α hω' hβ' => ?_,
    fun hF Y r hr j hj y hy X F Q T hQ hT => ?_, fun hW _ hP he => huniv hW hP he,
    fun hF₀ hF s => ?_, fun hN x hx => ?_⟩
  · rw [Category.assoc, hcol ι hι]
  · have := Prestack.quasicategory_qcoh Y
    have := hF
    have := quasicategory_fibre (correspondenceFamily.proj ω β (moduleFamilyProj k))
      (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))
    obtain ⟨T₀, hT₀⟩ := InfinityCat.Operators.exists_tensorProduct (Prestack.qcohMonoidal hp Y)
    obtain ⟨x, pr, v, h⟩ := exists_isPointwiseTensorOf_pair hT₀ (P := 𝟙 _) (Q := SSet.const y)
      (areNaturallyEquivalent_refl _)
    let S : (QCoh Y : SSet.{u + 1}) ⟶ _ := correspondenceFamily.sectionsToFibre hr ω β
      (moduleFamilyProj k) (dgPoints.algebra Y) j hj
    let N : (QCoh Y : SSet.{u + 1}) ⟶ QCoh Y := lift (𝟙 _) (SSet.const y) ≫ T₀
    have h₁ : AreNaturallyEquivalent (S ≫ InfinityCat.fibreMap t ht _) (N ≫ S) :=
      hmod hF hr hj (y := y) (sectionMap_eq_evaluation y ▸ hy) h
    have h₂ : AreNaturallyEquivalent T (Q ≫ N) := by
      rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]
      exact hT.areNaturallyEquivalent_lift (Prestack.qcohMonoidal hp Y).isSymmetricMonoidal hT₀
    have h₃ := hQ.comp_right (InfinityCat.fibreMap t ht _)
    have h₄ := h₂.symm.comp_right S
    rw [Category.assoc] at h₄
    exact ((congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (Category.assoc _ _ _)).mp
      h₃).trans ((h₁.comp_left Q).trans h₄)
  · have e : InfinityCat.fibreMap (correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ ≫ t)
        (by rw [Category.assoc, ht, hG]) s = InfinityCat.fibreMap _ hG s ≫
          InfinityCat.fibreMap t ht s := by
      refine (cancel_mono (fibre _ s).ι).1 ((Straightening.fibreMap_ι _ _ _).trans ?_)
      rw [Category.assoc, Straightening.fibreMap_ι, Straightening.fibreMap_ι_assoc]
    subst htK
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_fibreMap_pullback g hω hβ s)
      (preservesSmallColimits_fibreMap_tensorSection τ hF hp hK s)
  · subst htK
    exact hasEdgeValues_tensorSection τ hp.1 hK (hK₀ hN _) hx

end SatakeTheory.MainEquivalence
