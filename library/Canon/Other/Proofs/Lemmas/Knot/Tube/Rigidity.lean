import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.OfRigidity
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.OrientedTubeRestrict
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# A tame Seifert tube is carried onto a smooth one

A topological Seifert-framed tube and a smooth one about the same knot have homeomorphic exteriors,
parameter to parameter on the boundary, once the smooth tube is reversed if need be: the first
becomes smooth by a motion, which keeps the classes of meridian and longitude, and exteriors are
peripherally rigid.

## Main results

* `Canon.IsTube.exists_exteriorHomeomorph_smooth`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

open SolidTorus Chartwise

/-- Two smooth tubes whose meridians and longitudes correspond under an isomorphism of the groups
of the complements have exteriors homeomorphic along the parametrised tori. -/
private theorem exists_exteriorHomeomorph_of_isSmoothTube {σ σ' : SolidTorus → SphereThree}
    (hs : IsSmoothTube σ) (hs' : IsSmoothTube σ') (hσ : IsTube σ) (hσ' : IsTube σ')
    (φ : FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1) ≃*
      FundamentalGroup ↥(tubeCore σ')ᶜ (hσ'.torusToCompl 1))
    (hμ : φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 1 0)) =
      FundamentalGroup.mapOfEq hσ'.torusToCompl rfl (torusBaseClass 1 0))
    (hℓ : φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 0 1)) =
      FundamentalGroup.mapOfEq hσ'.torusToCompl rfl (torusBaseClass 0 1)) :
    ∃ e : knotExterior σ ≃ₜ knotExterior σ',
      ∀ t, e (hσ.isTubeFamily.boundaryTorus () t) = hσ'.isTubeFamily.boundaryTorus () t := by
  obtain ⟨_, k, Θ, ε, -, -, -, -, hk, -, hkb, hΘ⟩ := hs.exists_exteriorSide hσ
  obtain ⟨O', k', Θ', ε', hO', hOb', hsub', hr', hk', -, hkb', hΘ'⟩ := hs'.exists_exteriorSide hσ'
  exact exists_exteriorHomeomorph_of_mulEquiv hσ hσ' hk hkb
    (isPeripherallyRigid_of_discsRetreat (standardOrientation 3) hO' hOb' hk' hkb' hsub' hr')
    Θ ε hΘ Θ' ε' hΘ' φ 1
    (by rw [hμ, one_mul, inv_one, mul_one]) (by rw [hℓ, one_mul, inv_one, mul_one])

/-- An oriented tube restricts to a smooth tube. -/
private theorem IsOrientedTube.isSmoothTube_closedUnitTube {K : Set SphereThree}
    {T : Circle × ℂ → SphereThree} (hT : IsOrientedTube (ManifoldOrientation.sphere 3) K T) :
    IsSmoothTube (closedUnitTube T) :=
  ⟨T, hT.isOpenEmbedding, hT.isLocalDiffeomorph.contMDiff,
    fun p => ((hT.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).injective,
    fun _ => rfl⟩

/-- An oriented tube and its reversal about one core: the classes of the boundary torus of the
reversed tube are the inverses of those of the tube. -/
private theorem IsOrientedTube.exists_mulEquiv_reversed {K : Set SphereThree}
    {T : Circle × ℂ → SphereThree} (hTo : IsOrientedTube (ManifoldOrientation.sphere 3) K T)
    (hT' : IsTube (closedUnitTube T)) :
    IsSmoothTube (closedUnitTube (T ∘ tubeReversal)) ∧
      ∃ (hR : IsTube (closedUnitTube (T ∘ tubeReversal)))
        (eF : FundamentalGroup ↥(tubeCore (closedUnitTube T))ᶜ (hT'.torusToCompl (1, 1)) ≃*
          FundamentalGroup ↥(tubeCore (closedUnitTube (T ∘ tubeReversal)))ᶜ (hR.torusToCompl 1)),
        ∀ a b : ℤ, eF ((FundamentalGroup.mapOfEq hT'.torusToCompl rfl (torusBaseClass a b))⁻¹) =
          FundamentalGroup.mapOfEq hR.torusToCompl rfl (torusBaseClass a b) := by
  have hR := hTo.comp_tubeReversal
  have hR' : IsTube (closedUnitTube (T ∘ tubeReversal)) :=
    ⟨_, hR.isOpenEmbedding, fun _ => rfl⟩
  have hcore : tubeCore (closedUnitTube T) = tubeCore (closedUnitTube (T ∘ tubeReversal)) := by
    refine Set.ext fun x => ⟨?_, ?_⟩ <;> rintro ⟨z, rfl⟩ <;>
      exact ⟨z⁻¹, by simp [closedUnitTube, core, tubeReversal_apply]⟩
  let F : ↥(tubeCore (closedUnitTube T))ᶜ ≃ₜ ↥(tubeCore (closedUnitTube (T ∘ tubeReversal)))ᶜ :=
    Homeomorph.setCongr (by rw [hcore])
  let g : Torus ≃ₜ Torus := (Homeomorph.inv Circle).prodCongr (Homeomorph.inv Circle)
  have hgT : ∀ t, closedUnitTube (T ∘ tubeReversal) (boundaryMap t) =
      closedUnitTube T (boundaryMap (g t)) := fun t => by
    refine congrArg T (Prod.ext rfl ?_)
    exact (Circle.coe_inv_eq_conj t.2).symm
  have hF : F (hT'.torusToCompl (1, 1)) = hR'.torusToCompl 1 := Subtype.ext (by
    show T _ = T (tubeReversal _)
    simp [boundaryMap, tubeReversal_apply])
  obtain ⟨eF, heF⟩ := exists_mulEquiv_mapOfEq F hF
  have hcls : ∀ a b : ℤ, eF ((FundamentalGroup.mapOfEq hT'.torusToCompl rfl
      (torusBaseClass a b))⁻¹) =
      FundamentalGroup.mapOfEq hR'.torusToCompl rfl (torusBaseClass a b) := fun a b => by
    have hm : FundamentalGroup.mapOfEq (torusMatrixMap (-1) 0 0 (-1))
        (torusMatrixMap_one (-1) 0 0 (-1)) (torusBaseClass (-a) (-b)) = torusBaseClass a b := by
      rw [mapOfEq_torusMatrixMap]
      simp
    rw [← map_inv, ← torusBaseClass_neg, heF, mapOfEq_comp _ _ rfl hF hF, ← hm,
      mapOfEq_comp hR'.torusToCompl _ (torusMatrixMap_one (-1) 0 0 (-1)) rfl
        (congrArg hR'.torusToCompl (torusMatrixMap_one (-1) 0 0 (-1)))]
    refine mapOfEq_congr (ContinuousMap.ext fun t => Subtype.ext ?_) _ _ _
    refine ((hgT (torusMatrixMap (-1) 0 0 (-1) t)).trans ?_).symm
    simp [g, torusMatrixMap, torusCharacter, IsTube.torusToCompl, F, Homeomorph.setCongr]
  exact ⟨hR.isSmoothTube_closedUnitTube, hR', eF, hcls⟩

/-- A topological Seifert-framed tube and a smooth one about one knot: the exterior of the first
is carried onto that of the second or of its reversal, parameter to parameter on the boundary. -/
theorem IsTube.exists_exteriorHomeomorph_smooth {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτo : IsOrientationPreservingTube τ) (hτS : IsSeifertFramed τ) {K : Set SphereThree}
    (hτK : tubeCore τ = K) {T : Circle × ℂ → SphereThree}
    (hT : IsSeifertFramedTube (ManifoldOrientation.sphere 3) K T) :
    ∃ R : Circle × ℂ → SphereThree, (R = T ∨ R = T ∘ tubeReversal) ∧
      ∃ (hR : IsTube (closedUnitTube R)) (e : knotExterior τ ≃ₜ knotExterior (closedUnitTube R)),
        ∀ t, e (hτ.isTubeFamily.boundaryTorus () t) = hR.isTubeFamily.boundaryTorus () t := by
  obtain ⟨hTo, -⟩ := id hT
  obtain ⟨hTS, hTK⟩ := hT.isSeifertFramed_restrict
  have hT' : IsTube (closedUnitTube T) := ⟨T, hTo.isOpenEmbedding, fun _ => rfl⟩
  obtain ⟨ρ, hρ, hρs, -, -, ⟨H, hHo, hHb⟩, e₁, he₁⟩ := hτ.exists_smooth hτo
  let E : knotExterior τ ≃ₜ knotExterior ρ := H.subtype fun x => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff, ← hHo, H.injective.mem_set_image]
  have hE : ∀ t, E (hτ.isTubeFamily.boundaryTorus () t) = hρ.isTubeFamily.boundaryTorus () t :=
    fun t => Subtype.ext (hHb t)
  obtain ⟨e₀, s, hs, hμ, hℓ⟩ := exists_mulEquiv_peripheral hτ hT' hτo
    hTo.isOrientationPreservingTube_restrict hτS hTS (hTK.trans hτK.symm)
  have hμc : ∀ {σ : SolidTorus → SphereThree} (hσ : IsTube σ),
      FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 1 0) = hσ.meridianClass :=
    fun hσ => mapOfEq_torusBaseClass _ hσ.meridianLoop 1 0
      (fun z => by simp [IsTube.meridianLoop, torusCurve]) rfl
  have hℓc : ∀ {σ : SolidTorus → SphereThree} (hσ : IsTube σ),
      FundamentalGroup.mapOfEq hσ.torusToCompl rfl (torusBaseClass 0 1) = hσ.longitudeClass :=
    fun hσ => mapOfEq_torusBaseClass _ hσ.longitudeLoop 0 1
      (fun z => by simp [IsTube.longitudeLoop, torusCurve]) rfl
  rcases hs with rfl | rfl
  · rw [zpow_one] at hμ hℓ
    obtain ⟨e, he⟩ := exists_exteriorHomeomorph_of_isSmoothTube hρs
      hTo.isSmoothTube_closedUnitTube hρ hT' (e₁.symm.trans e₀)
      (by rw [MulEquiv.trans_apply, ← he₁, MulEquiv.symm_apply_apply, hμc, hμc]; exact hμ)
      (by rw [MulEquiv.trans_apply, ← he₁, MulEquiv.symm_apply_apply, hℓc, hℓc]; exact hℓ)
    exact ⟨T, Or.inl rfl, hT', E.trans e, fun t => by rw [Homeomorph.trans_apply, hE, he]⟩
  obtain ⟨hRs, hR, eF, hcls⟩ := hTo.exists_mulEquiv_reversed hT'
  rw [zpow_neg_one, map_inv] at hμ hℓ
  obtain ⟨e, he⟩ := exists_exteriorHomeomorph_of_isSmoothTube hρs
    hRs hρ hR ((e₁.symm.trans e₀).trans eF)
    (by rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← he₁, MulEquiv.symm_apply_apply,
        ← hcls, hμc, hμc, ← hμ, inv_inv])
    (by rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← he₁, MulEquiv.symm_apply_apply,
        ← hcls, hℓc, hℓc, ← hℓ, inv_inv])
  exact ⟨_, Or.inr rfl, hR, E.trans e, fun t => by rw [Homeomorph.trans_apply, hE, he]⟩

end Canon

end
