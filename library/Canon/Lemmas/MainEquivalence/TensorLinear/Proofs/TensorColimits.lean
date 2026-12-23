import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.MainEquivalence.TensorLinear.FibreTensor
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackColimits
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ModuleFamily
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.UnaryColimits
import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.TensorColimits

/-!
# Tensoring with a kernel preserves colimits

Sheaves of modules on the spaces over the operations form a family over the operators.  Tensoring
with a section of this family preserves small colimits over every tuple, since at each position it
is a tensor product with one sheaf.

## Main results

* `SatakeTheory.MainEquivalence.preservesSmallColimits_fibreMap_tensorSection`
-/

universe u

open CategoryTheory Limits SSet Simplicial CartesianMonoidalCategory MonoidalCategory InfinityCat
  Opposite LanglandsSpectral LanglandsTheory LanglandsTheory.FamilyTransform DerivedGeometry
open LanglandsTheory.Sections (positionPoints)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} (τ : PointwiseTensor (moduleFamilyProj k))

/-- **The tensor product with a section over a tuple preserves small colimits.** -/
theorem preservesSmallColimits_of_familyPair_const {σ₀ : ComposableArrows O 0}
    {c : (vertexSections ω β (moduleFamilyProj k) σ₀) _⦋0⦌}
    {u : vertexSections ω β (moduleFamilyProj k) σ₀ ⟶ vertexSections ω β (moduleFamilyProj k) σ₀}
    (hu : familyPair (𝟙 _) (SSet.const c) ≫ τ.map =
      partPoints ω (constantChain σ₀ 0) ◁ u ≫ vertexFamily ω β (moduleFamilyProj k) σ₀) :
    SSet.PreservesSmallColimits.{u} u := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFamily_moduleFamilyProj k
  have hm := isModuleFamily_moduleFamilyProj k
  have := MarkedPair.quasicategory_sectionsOver hp.1.1 (vertexBase ω β σ₀)
  let a := fun r => (pullback.snd _ _ ≫ β : positionPoints ω σ₀ r ⟶ DGAlgebra k)
  choose S hS using fun r => exists_comp_positionSections (p := moduleFamilyProj k)
    (valueAt ω β (moduleFamilyProj k) σ₀ r)
  have hN : ∀ r, ∃ N, SSet.PreservesSmallColimits.{u} N ∧ ∃ x pr v, IsPointwiseTensorOf
      (coCartesianSectionsProj (moduleFamilyProj k) (a r ▷ NFin.{u + 1}))
        ![S r, SSet.const ((S r).app _ c)] x pr N v := by
    intro r
    have := hp.isSymmetricMonoidal_sections (a r)
    obtain ⟨x, pr, N, v, h⟩ := exists_isPointwiseTensorOf
      (coCartesianSectionsProj (moduleFamilyProj k) (a r ▷ NFin.{u + 1}))
        ![S r, SSet.const ((S r).app _ c)]
    refine ⟨N, preservesSmallColimits_of_isPointwiseTensorOf
      (fun J hJ => hm.isCompatibleWithColimitsOfShape_sheaves (a r) hJ) h 0 ?_ ?_, x, pr, v, h⟩
    · have he := isEquivalence_positionSections (p := moduleFamilyProj k)
        (𝟙 (positionPoints ω σ₀ r)) (Category.id_comp (a r)) hp.1.1
          (MarkedPair.descends_id hp.1.1 _)
      have := he.1
      have := he.2.1
      refine preservesSmallColimits_of_comp_isEquivalence he ?_
      exact (congrArg (SSet.PreservesSmallColimits.{u} ·) (hS r)).mpr
        (preservesSmallColimits_restriction_vertexBase ω β σ₀ _ rfl)
    · intro j hj
      obtain rfl := Fin.eq_one_of_ne_zero j hj
      exact ⟨_, areNaturallyEquivalent_refl _⟩
  choose N hNc x pr v hNt using hN
  obtain ⟨b, hb, hbN⟩ := exists_comp_valueAt hp.1.1 (fun r => 𝟙 (positionPoints ω σ₀ r))
    (fun r => Category.id_comp (a r)) (fun r => MarkedPair.descends_id hp.1.1 _) N hNc
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (equivalent_of_valueAt fun r => ?_)).2 hb
  rw [hbN]
  refine equivalent_valueAt_of_isPointwiseTensorOf (Category.id_comp (a r)) hp τ hu ?_ ?_ (hNt r)
  · exact (Category.id_comp _).trans (hS r).symm
  · rw [← SSet.const_comp, Category.assoc, hS]

/-- **Tensoring with a kernel preserves small colimits** over every tuple. -/
theorem preservesSmallColimits_fibreMap_tensorSection
    (hF : InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k)))
    (hp : IsCoCartesianFamily (moduleFamilyProj k))
    {K₀ : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k)}
    (hK : K₀ ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _) (s : (nerve O) _⦋0⦌) :
    have := quasicategory_dgAlgebra k
    SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap
      (tensorSection ω β τ hp.1 K₀ hK) (tensorSection_proj ω β τ hp.1 K₀ hK) s) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let σ₀ : ComposableArrows O 0 := s
  have := quasicategory_fibre (correspondenceFamily.proj ω β (moduleFamilyProj k)) s
  have := MarkedPair.quasicategory_sectionsOver hp.1.1 (vertexBase ω β σ₀)
  have he := LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β (moduleFamilyProj k) σ₀ hp.1
  obtain ⟨-, -, G, -, hG⟩ := id he
  obtain ⟨x, hx⟩ : ∃ x : (fibre (correspondenceFamily.proj ω β (moduleFamilyProj k)) s) _⦋0⦌,
      (fibre _ _).ι.app _ x = K₀.app _ s := by
    refine ⟨SSet.yonedaEquiv (Subcomplex.lift (SSet.const (K₀.app _ s)) (range_le_fibre _ _ _ ?_)),
      ?_⟩
    · rw [SSet.const_comp, ← NatTrans.comp_app_apply, hK]
      rfl
    · rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, ← SSet.yonedaEquiv_symm_zero,
        Equiv.apply_symm_apply]
  obtain ⟨u, hu⟩ := exists_familyPair_map τ hp.1 (𝟙 _) (SSet.const (G.app _ x))
  have h := equivalent_toFibre_tensorSection hp τ hu hF hK (κ := SSet.const x)
    ((SSet.const_comp _ _).trans (congrArg SSet.const hx)) ?_
  · refine preservesSmallColimits_of_isEquivalence_comp he
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h).2
        (PresentableObj.preservesSmallColimits_comp
          (preservesSmallColimits_of_familyPair_const τ hu) he.preservesSmallColimits))
  · have h := (hG.comp_left (SSet.const x :
      (vertexSections ω β (moduleFamilyProj k) σ₀ : SSet.{u + 1}) ⟶ _)).symm
    rwa [Category.comp_id, ← Category.assoc, SSet.const_comp] at h

end SatakeTheory.MainEquivalence
