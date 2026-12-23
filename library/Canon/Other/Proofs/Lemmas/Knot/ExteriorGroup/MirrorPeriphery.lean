import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SeifertTube
import Mathlib.Topology.Homotopy.Equiv

/-!
# The periphery of a mirror image

The reflection of the sphere carries the group of a knot to that of the mirror image, the
longitude of a tube to that of the mirrored tube and the meridian to the inverse of its meridian.

## Main result

* `Canon.IsTube.exists_mirror_mulEquiv`
-/

noncomputable section

namespace Canon

/-- The groups of a tube and of its mirror image. -/
theorem IsTube.exists_mirror_mulEquiv {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    let hτ' := isTube_mirrorTube hτ
    ∃ e : FundamentalGroup ↥(tubeCore (mirrorTube τ))ᶜ (hτ'.torusToCompl (1, 1)) ≃*
        FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)),
      e hτ'.meridianClass = hτ.meridianClass⁻¹ ∧ e hτ'.longitudeClass = hτ.longitudeClass := by
  intro hτ'
  let φ : ↥(tubeCore τ)ᶜ ≃ₜ ↥(tubeCore (mirrorTube τ))ᶜ :=
    (sphereFlip.image _).trans
      (Homeomorph.setCongr (by rw [Set.image_compl_eq sphereFlip.bijective, tubeCore_mirrorTube]))
  let g : C(↥(tubeCore τ)ᶜ, ↥(tubeCore (mirrorTube τ))ᶜ) := ⟨φ, φ.continuous⟩
  have hg : ∀ p : Torus, g (hτ.torusToCompl p) = hτ'.torusToCompl (p.1, p.2⁻¹) := fun p => by
    refine Subtype.ext (congrArg sphereFlip (congrArg τ (Prod.ext rfl (Subtype.ext ?_))))
    show (p.2 : ℂ) = starRingEnd ℂ ((p.2⁻¹ : Circle) : ℂ)
    rw [← Circle.coe_inv_eq_conj, inv_inv]
  have hy : g (hτ.torusToCompl (1, 1)) = hτ'.torusToCompl (1, 1) := by
    rw [hg]
    simp
  have hbij : Function.Bijective (FundamentalGroup.mapOfEq g hy) :=
    bijective_mapOfEq g hy ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      φ.toHomotopyEquiv).fullyFaithfulFunctor.map_bijective _ _)
  -- the base point of the tori, at the points of the tubes
  have h0 : hτ.torusToCompl 1 = hτ.torusToCompl (1, 1) := rfl
  have h0' : hτ'.torusToCompl 1 = hτ'.torusToCompl (1, 1) := rfl
  -- a straight loop goes to the one with the meridian part reversed
  have hloop : ∀ p q : ℤ, FundamentalGroup.mapOfEq g hy
      (FundamentalGroup.mapOfEq hτ.torusToCompl h0 (torusBaseClass p q)) =
        FundamentalGroup.mapOfEq hτ'.torusToCompl h0' (torusBaseClass (-p) q) := fun p q => by
    have hy1 : (g.comp hτ.torusToCompl) 1 = hτ'.torusToCompl (1, 1) := (congrArg g h0).trans hy
    rw [mapOfEq_comp g hτ.torusToCompl h0 hy hy1, torusBaseClass, torusBaseClass,
      mapOfEq_comp _ (torusCurve p q) _ hy1 (by simpa [torusCurve] using hy),
      mapOfEq_comp hτ'.torusToCompl (torusCurve (-p) q) _ h0' (by simp [torusCurve])]
    refine mapOfEq_congr (ContinuousMap.ext fun z => ?_) _ _ _
    simp only [ContinuousMap.comp_apply, hg]
    simp [torusCurve]
  have hm : hτ.meridianClass =
      FundamentalGroup.mapOfEq hτ.torusToCompl h0 (torusBaseClass 1 0) :=
    (mapOfEq_torusBaseClass _ hτ.meridianLoop 1 0 (fun z => by
      simp [IsTube.meridianLoop, torusCurve]) rfl).symm
  have hl : hτ.longitudeClass =
      FundamentalGroup.mapOfEq hτ.torusToCompl h0 (torusBaseClass 0 1) :=
    (mapOfEq_torusBaseClass _ hτ.longitudeLoop 0 1 (fun z => by
      simp [IsTube.longitudeLoop, torusCurve]) rfl).symm
  have hm' : hτ'.meridianClass =
      FundamentalGroup.mapOfEq hτ'.torusToCompl h0' (torusBaseClass 1 0) :=
    (mapOfEq_torusBaseClass _ hτ'.meridianLoop 1 0 (fun z => by
      simp [IsTube.meridianLoop, torusCurve]) rfl).symm
  have hl' : hτ'.longitudeClass =
      FundamentalGroup.mapOfEq hτ'.torusToCompl h0' (torusBaseClass 0 1) :=
    (mapOfEq_torusBaseClass _ hτ'.longitudeLoop 0 1 (fun z => by
      simp [IsTube.longitudeLoop, torusCurve]) rfl).symm
  refine ⟨(MulEquiv.ofBijective _ hbij).symm, ?_, ?_⟩ <;> rw [MulEquiv.symm_apply_eq]
  · show _ = FundamentalGroup.mapOfEq g hy hτ.meridianClass⁻¹
    rw [map_inv, hm, hloop, hm', ← map_inv, ← torusBaseClass_neg, neg_neg, neg_zero]
  · show _ = FundamentalGroup.mapOfEq g hy hτ.longitudeClass
    rw [hl, hloop, hl', neg_zero]

end Canon

end
