/-
The direction of the line along rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Flat.SameOrbits
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Nearby.PositiveIndex
import Canon.Lemmas.EmbeddedContact.Nearby.RigidWeight
import Canon.Lemmas.EmbeddedContact.Regular.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ActionInequality
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeFlow

/-!
# The direction of the line

A holomorphic curve in the product of the line with a contact three-manifold that is tangent to the
direction of the line everywhere is a cylinder over a closed orbit. The curve of a rigid current is
none, because cylinders have index zero.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.tamingDensity_eq_zero_of_curveDeriv`: the energy at
  points where the curve is tangent to the direction of the line.
* `SeibergWitten.VortexSurface.IsFlatPath.isReebOrbit_iff`: the short closed orbits of flat data.
* `SeibergWitten.VortexPosition.exists_forall_curveDeriv_ne`: the curve of a rigid current.
-/

open EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold Manifold3 Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {u : Parametrisation M}

/-- A holomorphic curve has no energy where the direction of the line is tangent to it. -/
theorem Parametrisation.IsTamedCurve.tamingDensity_eq_zero_of_curveDeriv (hu : u.IsTamedCurve α X)
    {c : u.Domain} {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ c).target ∩ (chartAt ℂ c).symm ⁻¹' u.interior)
    {a : ℂ} (ha : curveDeriv u ((chartAt ℂ c).symm ζ) a = (1, 0)) :
    tamingDensity α 0 1 (u.map ∘ (chartAt ℂ c).symm) ζ = 0 := by
  obtain ⟨h1, h2, -, h4, hs, hh, -⟩ := id hu
  have hc : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ c).symm ζ _ :=
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ c) hζ.1).hasMFDerivAt
  let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ c).symm ζ
  have hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c).symm ζ (D.restrictScalars ℝ) :=
    ⟨hc.1, hc.2.restrictScalars ℝ⟩
  have h5 (v : ℂ) : curveDeriv (planeMap ∅ (u.map ∘ (chartAt ℂ c).symm)) ζ v =
      curveDeriv u ((chartAt ℂ c).symm ζ) (D v) :=
    (pairDeriv_comp ((hs.contMDiffAt (u.isOpen_interior.mem_nhds hζ.2)).mdifferentiableAt (by simp))
      hD.mdifferentiableAt v).trans
        (congrArg (pairDeriv u.map _) (DFunLike.congr_fun hD.mfderiv v))
  have hD1 (v : ℂ) : D v = v * D 1 := by
    simpa using D.map_smul v 1
  by_contra h
  by_cases h0 : D 1 = 0
  · refine curveDeriv_ne_zero_of_tamingDensity h (ContinuousLinearMap.ext fun v => ?_)
    rw [h5, hD1, h0, mul_zero, map_zero]
    rfl
  · obtain ⟨w, hw⟩ : ∃ w, D w = a := ⟨a / D 1, by rw [hD1, div_mul_cancel₀ _ h0]⟩
    obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
      L = curveDeriv (planeMap ∅ (u.map ∘ (chartAt ℂ c).symm)) ζ := ⟨_, rfl⟩
    have h6 : L w = (1, 0) := by rw [hL, h5, hw, ha]
    have h7 : w.re • L 1 + w.im • L Complex.I = (1, 0) := by
      rw [← h6, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [Complex.re_add_im]
    refine h ?_
    have h8 : ¬ LinearIndependent ℝ ![(L 1).2, (L Complex.I).2] := fun h8 => by
      obtain ⟨h9, h10⟩ := LinearIndependent.pair_iff.1 h8 w.re w.im (congrArg Prod.snd h7)
      simpa [h9, h10] using congrArg Prod.fst h7
    rw [tamingDensity, ← hL, tamingForm, Pi.zero_apply, zero_mul, zero_add, Pi.one_apply, one_mul]
    exact (Manifold.extDeriv (𝓡 3) α _).toAlternatingMap.map_linearDependent _ h8

end EmbeddedContact

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ}
  {L : ℝ} {ι : Type*} {T : ι → LinearTube (P.frame 0)}

/-- **The short closed orbits** of the two contact forms of flat data are the same. -/
theorem IsFlatPath.isReebOrbit_iff (hα : IsContactForm o α) (hP : IsFlatPath P o α α' v L T)
    {γ : ℝ → Y} {τ : ℝ} (hτ : τ < L) : IsReebOrbit α' γ τ ↔ IsReebOrbit α γ τ := by
  have hα' := hP.isReebFrame.isContactForm
  have h1 (i : ι) := (LinearTube.isReebOrbit hP.isReebFrame (hP.isFlatBelow.field_eq i)).2.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := Reeb.isMIntegralCurve_field hα' h.2.1
    have h3 : Reeb.field hα' = fun y => ∑ k, v y k • P.frame 0 k y :=
      funext fun y => (Reeb.eq_field hα' (hP.isReebFrame.isReebVector y)).symm
    obtain ⟨i, t, h3⟩ := hP.isFlatBelow.exists_eq γ (h3 ▸ h2) τ ⟨h.1, hτ⟩
      (by simpa using h.2.2.1 0)
    refine ⟨h.1, ?_, h.2.2⟩
    rw [reebTrajectory_eq hα' h.2.1 (isReebTrajectory_comp_add (h1 i) t) (t := 0) (by simpa)]
    exact isReebTrajectory_comp_add (hP.isReebOrbit i).2.1 t
  · obtain ⟨i, h2⟩ := hP.exists_orbit_eq γ τ h hτ
    obtain ⟨⟨t, z⟩, rfl, h3⟩ : γ 0 ∈ (T i).orbit := h2 ▸ mem_range_self 0
    refine ⟨h.1, ?_, h.2.2⟩
    rw [reebTrajectory_eq hα h.2.1 (isReebTrajectory_comp_add (hP.isReebOrbit i).2.1 t) (t := 0)
      (by simpa using h3.symm)]
    exact isReebTrajectory_comp_add (h1 i) t

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexPosition

open VortexSurface (IsFlatPath leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Y) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ : ℝ} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}

/-- **The curve of a rigid current** is not tangent everywhere to the direction of the line. -/
theorem exists_forall_curveDeriv_ne (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hJ : IsRegularStructure α J)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (k : Fin R.card) :
    ∃ z ∈ (R.current k).graphCurve.interior, ∀ a,
      curveDeriv (R.current k).graphCurve z a ≠ (1, 0) := by
  by_contra! h
  have hα' := hP.isReebFrame.isContactForm
  have hX := isTamedStructure_leftMul hP.isReebFrame
  obtain ⟨C, hC, h1⟩ := (R.current k).isTamedCurve.exists_image_eq_prod hα' hX fun c ζ hζ =>
    let ⟨a, ha⟩ := h _ hζ.2
    (R.current k).isTamedCurve.tamingDensity_eq_zero_of_curveDeriv hζ ha
  have h2 : Finsupp.single (R.current k).graphCurve.image 1 + cylinderCurrent (R.current k).rest =
      cylinderCurrent (.single C 1 + (R.current k).rest) := by
    rw [cylinderCurrent, cylinderCurrent, Finsupp.mapDomain_add, Finsupp.mapDomain_single, h1]
  have h3 := (R.current k).hasTamedIndex
  rw [h2] at h3
  refine h3.ne_one hα hn hJ.isCompatibleStructure (P.isLocalFrameOn 0) hJ.one_le hα' hX
    (fun γ τ hτ => hP.isReebOrbit_iff hα (hτ.trans hL)) (fun D hD => ?_) rfl
  have h4 : D ∈ reebOrbits α' := by
    by_cases h5 : D = C
    · exact h5 ▸ hC
    · refine (R.current k).isOrbitSet_rest hα' D (Finsupp.mem_support_iff.2 fun h6 => ?_)
      simp [h6, Ne.symm h5] at hD
  refine exists_isReebOrbit_lt hα h3.isOrbitSet.1 (R.upper k).2 (Finsupp.mem_support_iff.2
    ((Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hD)).trans_le ?_).ne')
  rw [← cylinderCurrent_apply]
  exact (h3.isTamedCurrent.apply_prod_le hα' hX h4).1

end SeibergWitten.VortexPosition
