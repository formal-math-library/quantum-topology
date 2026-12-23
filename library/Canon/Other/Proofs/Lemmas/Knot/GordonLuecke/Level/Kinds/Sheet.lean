import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Kinds
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Pairs
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SheetDisc

/-!
# Level discs from discs of a sheet in a dual level

At a regular pair the height of the knot is regular on an immersed sheet in the trace of the dual
level. A side disc of such a sheet with its frontier on the knot, on one side of a level there,
gives a level disc in that trace with the same ends.

## Main results

* `Canon.GordonLuecke.SurgeryPair.fderiv_height_comp_ne_zero`
* `Canon.GordonLuecke.SurgeryPair.exists_levelDisc_of_sheet`
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition

variable {S : SurgeryPair} {a b : ℝ}

/-- At a regular pair the height is regular on an immersed sheet in the dual level. -/
theorem fderiv_height_comp_ne_zero (hR : S.IsRegularPair (a, b)) {g : ℂ → SphereThree} {U : Set ℂ}
    (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g U)
    (hgd : ∀ w ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g w)) {z : ℂ} (hz : z ∈ U)
    (hmaps : ∀ᶠ w in 𝓝 z, g w ∉ coreCircle S.tube ∧ (S.map (g w)).1 3 = b)
    (hza : (g z).1 3 = a) : fderiv ℝ (fun w => (g w).1 3) z ≠ 0 := by
  intro h0
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨hzc, hzb⟩ := hmaps.self_of_nhds
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights (g z)
  set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g z
  have hgz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) g z :=
    (hg.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights (g z) :=
    (contMDiffOn_heights.contMDiffAt ((show IsOpen (coreCircle S.tube)ᶜ from
      S.coreCircle_tube ▸ S.isReciprocalGluing.isOpen_compl).mem_nhds hzc)).mdifferentiableAt
        (by simp)
  have hgd' : DifferentiableAt ℝ (fun w => (g w).1 3) z :=
    (((EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contMDiff.comp
      contMDiff_coe_sphere).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        |>.comp z hgz).differentiableAt
  -- on the sheet the pair of heights moves only with the first
  have hev : S.heights ∘ g =ᶠ[𝓝 z] fun w => ((g w).1 3, b) :=
    hmaps.mono fun w hw => Prod.ext rfl hw.2
  have hzero : ∀ v, L (A v) = 0 := fun v => by
    have h := (hgd'.hasFDerivAt.prodMk (hasFDerivAt_const b z)).congr_of_eventuallyEq hev
    have h' : HasFDerivAt (S.heights ∘ g) (L.comp A) z :=
      (hL.hasMFDerivAt.comp z hgz.hasMFDerivAt).hasFDerivAt
    have e := DFunLike.congr_fun (h'.unique h) v
    exact e.trans (Prod.ext (DFunLike.congr_fun h0 v) rfl)
  -- so a plane is in the kernel of a map onto the plane
  have hle : LinearMap.range (A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ≤
      LinearMap.ker (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ) := by
    rintro _ ⟨v, rfl⟩
    exact hzero v
  have h1 := Submodule.finrank_mono hle
  have h2 := (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (show Surjective (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ) from
    hR (g z) hzc (Prod.ext hza hzb)), finrank_top, finrank_prod,
    finrank_self, finrank_euclideanSpace_fin] at h2
  rw [LinearMap.finrank_range_of_inj (show Injective (A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) from
    hgd z hz), Complex.finrank_real_complex] at h1
  omega

/-- A disc of the sheet on one side of a level gives a level disc in the trace of the dual level,
with the same ends. -/
theorem exists_levelDisc_of_sheet (hK : ∀ t, height S.knot t = a → deriv (height S.knot) t ≠ 0)
    (hR : S.IsRegularPair (a, b)) {σ : ℝ} (hσ : σ ≠ 0) {Ω : Set ℂ} (hΩ : IsClosed Ω)
    {g : ℂ → SphereThree}
    (himm : ∃ U, IsOpen U ∧ Ω ⊆ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ g U ∧
      ∀ w ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g w))
    (hmaps : MapsTo g (interior Ω) {x | x ∉ coreCircle S.tube ∧ (S.map x).1 3 = b})
    (hgi : InjOn g (interior Ω)) (hfr : MapsTo g (frontier Ω) S.knot.1.sphereImage) {P : ℂ → ℂ}
    (hP : IsLowDisc Ω (fun z => σ * ((g z).1 3 - a)) P) :
    ∃ D : LevelDisc S.knot a, (∀ z ∈ halfCircle, 0 < z.im → σ * ((D.thick (z, 0)).1 3 - a) < 0) ∧
      D.disc ⊆ S.knot.1.sphereImage ∪ {x | (S.map x).1 3 = b} ∧
      D.ends = {g (upperRim P 0), g (upperRim P 1)} := by
  obtain ⟨U, hU, hΩU, hg, hgd⟩ := himm
  obtain ⟨D, hD, hsub, he⟩ := ThinPosition.exists_levelDisc_of_sheet hK hσ hΩ
    ⟨U, hU, hΩU, hg, hgd⟩ hmaps
    (disjoint_left.2 fun x hx hxK => hx.1 (S.coreCircle_tube ▸ hxK)) hgi hfr
    (fun z hz hza => fderiv_height_comp_ne_zero hR hU hg hgd (hΩU (interior_subset hz))
      (mem_of_superset (isOpen_interior.mem_nhds hz) fun w hw => hmaps hw) hza) hP
  exact ⟨D, hD, fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hsub hx
    exact (hP.image_subset hz).symm.imp (fun h => hfr h) fun h => (hmaps h).2, he⟩

end Canon.GordonLuecke.SurgeryPair

end
