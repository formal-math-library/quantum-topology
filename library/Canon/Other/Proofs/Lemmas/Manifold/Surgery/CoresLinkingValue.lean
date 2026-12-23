import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoresLinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianLiftRelations

/-!
# Values of a class and linking vectors

A homomorphism that gives the classes of cycles off the new cores their linking vectors modulo the
linking matrix determines the value of every class with lifts on the meridians: it is the
combination of the lifts with the linking vector as coefficients.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.apply_eq_of_coresLinking`
-/

noncomputable section

open Set Topology Matrix
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {a : Fin F.numComponents → ℂ}
  {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- A class with lifts `a` on the meridians takes on a homology class with linking vector `l`,
modulo the linking matrix, the value `∑ l j • a j`. -/
theorem IsMeridianLift.apply_eq_of_coresLinking [PathConnectedSpace M]
    (ha : F.IsMeridianLift ψ c a) (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {f : singularHomology 1 M →+
      (Fin F.numComponents → ℤ) ⧸ F.linkingMatrix.mulVecLin.range.toAddSubgroup}
    (hf : ∀ z : singularCycles ↥(tubeCores σ)ᶜ 0,
      f (singularHomologyMap 1 (coresInclusion σ) (cycleClass _ 0 z)) =
        QuotientAddGroup.mk fun i => evalChain (g.coresLinkingCocycle i) z.1)
    {y : singularHomology 1 M} {l : Fin F.numComponents → ℤ} (hl : f y = QuotientAddGroup.mk l) :
    c y = ∑ j, l j • (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  set w₀ := F.toLink.farPoint
  obtain ⟨φ, hφ, -, hφγ⟩ := exists_homologyPresentation hτ g w₀
  obtain ⟨b, hb⟩ := (EulerSpider.bijective_hurewiczHom (x := g.exteriorMap w₀)).surjective y
  obtain ⟨v, rfl⟩ := hφ b
  obtain ⟨u, hu⟩ := F.toLink.bijective_abelianAngles_farPoint.surjective v
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective u.toMul
  obtain rfl : abelianizedClass γ = u := congrArg Additive.ofMul hγ
  rw [Link.abelianAngles_abelianizedClass] at hu
  subst hu
  rw [hφγ] at hb
  obtain ⟨z, hz⟩ := cycleClass_surjective
    (singularHomologyMap 1
      (g.exteriorHomeomorph : C(↥(F.toLink.sphereImage)ᶜ, ↥(tubeCores σ)ᶜ))
      (hurewiczHom w₀ (abelianizedClass γ)))
  have hv : (fun i => evalChain (g.coresLinkingCocycle i) z.1) =
      (F.toLink.angleHom w₀ γ).toAdd := by
    funext i
    rw [← g.coresLinkingEquiv_cycleClass i z, hz]
    show F.toLink.linkingEquiv (singularHomologyMap 1 _ (singularHomologyMap 1 _ _)) i = _
    rw [← singularHomologyMap_comp, Homeomorph.symm_comp_toContinuousMap, singularHomologyMap_id]
    show F.toLink.abelianAngles w₀
      ((Hurewicz.hurewiczIso w₀).toLinearEquiv.symm (hurewiczHom w₀ _)) i = _
    rw [show hurewiczHom w₀ (abelianizedClass γ) =
        (Hurewicz.hurewiczIso w₀).toLinearEquiv (abelianizedClass γ) from by
      rw [hurewiczHom_eq_toHomology]; rfl, LinearEquiv.symm_apply_apply]
    rfl
  have hy : singularHomologyMap 1 (coresInclusion σ) (cycleClass _ 0 z) = y := by
    rw [hz, ← singularHomologyMap_comp, ← hb,
      show (coresInclusion σ).comp
          (g.exteriorHomeomorph : C(↥(F.toLink.sphereImage)ᶜ, ↥(tubeCores σ)ᶜ)) =
        g.exteriorMap from ContinuousMap.ext fun q => g.coe_exteriorHomeomorph q]
    induction γ using Quotient.inductionOn with
    | h p => exact singularHomologyMap_loopCycleClass g.exteriorMap p
  have hR : QuotientAddGroup.mk ((F.toLink.angleHom w₀ γ).toAdd) =
      (QuotientAddGroup.mk l : (Fin F.numComponents → ℤ) ⧸
        F.linkingMatrix.mulVecLin.range.toAddSubgroup) := by rw [← hv, ← hf, hy, hl]
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.1 hR
  choose m hm using ha.exists_linkingMatrix_sum_eq hτ g
  have key : ∀ i, ∑ j, F.linkingMatrix j i • (QuotientAddGroup.mk (a j) :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 := fun i => by
    simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m i, ?_⟩
    rw [zsmul_eq_mul, mul_comm, ← hm i]
    exact Finset.sum_congr rfl fun j _ => by rw [zsmul_eq_mul, F.isSymm_linkingMatrix.apply i j]
  have hlv : ∀ j, l j = (F.toLink.angleHom w₀ γ).toAdd j + ∑ i, n i * F.linkingMatrix j i := by
    intro j
    have := congrFun hn j
    simp only [mulVecLin_apply, mulVec, dotProduct, Pi.add_apply, Pi.neg_apply] at this
    rw [Finset.sum_congr rfl fun i _ => mul_comm (n i) (F.linkingMatrix j i), this]
    ring
  rw [← hb, ha.apply_exteriorMap hτ g w₀ γ]
  symm
  calc ∑ j, l j • (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      = ∑ j, (F.toLink.angleHom w₀ γ).toAdd j • (QuotientAddGroup.mk (a j) : ℂ ⧸ _) +
          ∑ i, ∑ j, (n i * F.linkingMatrix j i) •
            (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
        rw [Finset.sum_comm (γ := Fin F.numComponents), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ =>
          (congrArg (· • QuotientAddGroup.mk (a j)) (hlv j)).trans
            ((add_zsmul _ _ _).trans (congrArg _
              (map_sum ((zmultiplesHom _) (QuotientAddGroup.mk (a j))) _ _)))
    _ = _ := by
      refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _)
      rw [← zsmul_zero (n i), ← key i, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_zsmul _ _ _

end Canon.SpatialFramedLink

end
