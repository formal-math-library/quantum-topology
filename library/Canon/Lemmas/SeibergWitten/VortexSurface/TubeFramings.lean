/-
The framings of orientation data in tubes about closed orbits.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.TurnedBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitGraph

/-!
# Framings in the tubes

Orientation data frame the operators of the ends at the covers of the closed orbits. These operators
are written in a frame of the contact planes, from a starting point of the orbit on. In a tube about
the orbit the planes have another frame, and the time begins elsewhere. We write the framings in
these terms.

## Main results

* `SeibergWitten.VortexSurface.exists_tubeFramings`
* `SeibergWitten.VortexSurface.turnedBorder_eq_turnBorder`: back to the frame of the data.
-/

open Complex EmbeddedContact EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Function
open Manifold Manifold3 Set SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Flow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {φ : ℝ → M → M} {x : M}

/-- The operator of an end from a later point of the orbit on. -/
theorem asymptoticPotential_flow (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hφ : IsReebFlow α φ)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (h1 : ∀ t, Manifold.extDeriv (𝓡 3) α (φ t x) ![ψ (φ t x), J (φ t x) (ψ (φ t x))] = 1)
    {c : ℝ} (hc : c ≠ 0) (s t : ℝ) :
    asymptoticPotential α J ψ φ (φ s x) c t = asymptoticPotential α J ψ φ x c (t + s / c) := by
  have hF := isFrameOn_trajectory hψα h1
  have hd := (contDiff_framedFlow hα hJ hφ hψ h1).differentiable (by simp)
  have hi {y : M} (hy : ∀ t, φ t y ∈ range fun t => φ t x) (r : ℝ) :
      (framedFlow α J ψ φ y r).IsInvertible := by
    have h2 := injective_framedFlow hα hJ hφ hF hy r
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h2)
      (LinearMap.range_eq_top.2 (LinearMap.surjective_of_injective h2)), rfl⟩
  have hx (t : ℝ) : φ t x ∈ range fun t => φ t x := ⟨t, rfl⟩
  have hG (r : ℝ) : framedFlow α J ψ φ (φ s x) r =
      (framedFlow α J ψ φ x (r + s)).comp (framedFlow α J ψ φ x s).inverse := by
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := (hi hx s).bijective.2 z
    rw [ContinuousLinearMap.comp_apply, (hi hx s).inverse_apply_self,
      framedFlow_add hα hJ hφ hF hx]
  have hc' : c * (t + s / c) = c * t + s := by field_simp
  have h2 : HasDerivAt (fun t' => framedFlow α J ψ φ x (c * t'))
      (c • deriv (framedFlow α J ψ φ x) (c * t + s)) (t + s / c) := by
    rw [← hc']
    exact (hd _).hasDerivAt.scomp _ (by simpa using (hasDerivAt_id (t + s / c)).const_mul c)
  have h3 : HasDerivAt (fun t' => framedFlow α J ψ φ (φ s x) (c * t'))
      ((c • deriv (framedFlow α J ψ φ x) (c * t + s)).comp (framedFlow α J ψ φ x s).inverse) t := by
    simp only [hG]
    refine (((hd _).hasDerivAt.scomp t (?_ : HasDerivAt (fun t' => c * t' + s) c t)).clm_comp
      (hasDerivAt_const t _)).congr_deriv (by simp)
    simpa using ((hasDerivAt_id t).const_mul c).add_const s
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨w, rfl⟩ := (hi hx (c * t + s)).bijective.2 z
  have h4 : framedFlow α J ψ φ x (c * t + s) w =
      framedFlow α J ψ φ (φ s x) (c * t) (framedFlow α J ψ φ x s w) :=
    framedFlow_add hα hJ hφ hF hx _ _ _
  have h5 := (hi (y := φ s x) (fun t => by rw [← flow_add hα hφ]; exact hx _)
    (c * t)).inverse_apply_self (framedFlow α J ψ φ x s w)
  rw [asymptoticPotential, asymptoticPotential, h2.deriv, h3.deriv, hc']
  simp only [neg_apply, ContinuousLinearMap.comp_apply, (hi hx (c * t + s)).inverse_apply_self]
  rw [h4, h5, (hi hx s).inverse_apply_self]

end Flow

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}

/-- A framing in a tube, and then in a frame that turns with respect to the one of the orientation
data. -/
theorem turnedBorder_eq_turnBorder {b : ℝ → ℂ} (hb : ∀ t, ‖b t‖ = 1) {c : ℝ} (hc : c ≠ 0) (k : ℤ)
    (x θ : ℝ) (g : SingularInstanton.Border CylinderField CylinderField) :
    turnedBorder (θ / c) (fun t => b (c * t + θ) * exp (2 * Real.pi * k * t * I))
      (turnedBorder (-(x / c)) (fun t => conj (b (c * t))) g) = turnBorder k ((θ - x) / c) g := by
  rw [turnedBorder_turnedBorder, turnBorder_eq]
  refine congrArg₂ (fun θ u => turnedBorder θ u g) (by ring) (funext fun t => ?_)
  have h1 : c * (t + θ / c) = c * t + θ := by field_simp
  rw [h1, ← mul_assoc, conj_mul', hb]
  simp

/-- **The framings of the ends in the tubes.** -/
theorem exists_tubeFramings (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) (i : ι) :
    ∃ (x : ℝ) (b : ℝ → ℂ), ContDiff ℝ ∞ b ∧ Periodic b (T i).period ∧ (∀ t, ‖b t‖ = 1) ∧
      d.start (T i).orbit = some (T i (x, 0)) ∧ d.period (T i).orbit = (T i).period ∧
      (∀ t, modelDeriv (T i) (t, 0) (0, b t) = d.frame (T i).orbit (T i (t, 0))) ∧
      ∀ m, IsEndCover α (T i).orbit m →
        let c := m * (T i).period
        let A := framedLoop c 0 1 fun t => R.flow i (0, t)
        let g := turnedBorder (-(x / c)) (fun t => conj (b (c * t))) (d.framing (T i).orbit m)
        (∀ φ, IsReebFlow α φ → asymptoticPotential α J (d.frame (T i).orbit) φ (T i (x, 0)) c =
          framedLoop c x (fun t => b (c * t + x)) fun t => R.flow i (0, t)) ∧
        g.IsFraming (cylinderOperator (switchedPotential A fun t => complexPart (A t)))
          cylinderFields cylinderFields cylinderForms ∧ Even g.m ∧
        (∀ j, ∃ D : ℝ, ∀ s t, D < |s| → g.ψ j s t = 0) ∧
        (¬ IsHyperbolicOrbit α (T i).orbit → IsCanonicalFraming A g) := by
  obtain ⟨ρ, H, hH, hB⟩ := R.exists_flow_zero i
  obtain ⟨φ₀, hφ₀, -⟩ := id hn
  have hτ := (T i).period_pos
  have hr : (T i).orbit = range fun t => T i (t, 0) := Subset.antisymm
    (by rintro _ ⟨⟨t, _⟩, rfl, rfl⟩; exact ⟨t, rfl⟩) (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl, rfl⟩)
  have hC : (T i).orbit ∈ reebOrbits α := ⟨_, _, hP.isReebOrbit i, hr.symm⟩
  obtain ⟨γ, hγ, hγC, hγ0⟩ := d.isReebOrbit _ hC
  obtain ⟨hT, x, hx⟩ := exists_shift hα (hP.isReebOrbit i) hγ (hγC.trans hr)
  obtain ⟨hψ, hψα, hψ1⟩ := d.isFrame _ hC
  obtain ⟨b, hb, hbp, hbψ⟩ := hH.exists_axisField hα hψ hψα
  have hJT (t : ℝ) (h : ℂ) : J (T i (t, 0)) (modelDeriv (T i) (t, 0) (0, h)) =
      modelDeriv (T i) (t, 0) (0, I * h) := by
    refine Eq.trans ?_ (congrArg Prod.snd (complexStructure_modelDeriv hP R i t 0 0 h))
    exact (zero_add _).symm.trans (congrArg (· + _) (zero_smul ℝ _).symm)
  have hm (t : ℝ) : T i (t, 0) ∈ (T i).orbit := ⟨_, rfl, rfl⟩
  have hb1 (t : ℝ) : ‖b t‖ = 1 := by
    have h2 := hH.extDeriv_apply (hH.norm_axis_lt t) (hα.1.differentiableWithinAt _) (0, b t)
      (0, I * b t)
    have h3 : (1 : ℝ) = ⟪I * b t, I * b t⟫ := by
      rw [← hψ1 _ (hm t), ← hbψ]
      exact (congrArg (fun w => Manifold.extDeriv (𝓡 3) α (T i (t, 0))
        ![modelDeriv (T i) (t, 0) (0, b t), w]) (hJT t (b t))).trans (h2.trans (by simp))
    rw [real_inner_self_eq_norm_sq, norm_mul, norm_I, one_mul] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3.symm
  have hx0 : γ 0 = T i (x, 0) := by rw [hx, zero_add]
  have hflow {φ : ℝ → Y → Y} (hφ : IsReebFlow α φ) (t : ℝ) : φ t (T i (0, 0)) = T i (t, 0) :=
    hH.flow_apply hα hφ t
  have hA {φ : ℝ → Y → Y} (hφ : IsReebFlow α φ) {c : ℝ} (hc : c ≠ 0) :
      asymptoticPotential α J (d.frame (T i).orbit) φ (T i (x, 0)) c =
        framedLoop c x (fun t => b (c * t + x)) fun t => R.flow i (0, t) := by
    funext t
    have h1 (t : ℝ) := hψ1 _ (hflow hφ t ▸ hm t)
    have h2 := isFrameOn_trajectory hψα h1
    simp only [hflow hφ] at h2
    have h3 (t : ℝ) : c * (t + x / c) = c * t + x := by field_simp
    rw [← hflow hφ, asymptoticPotential_flow hα hJ hφ hψ hψα h1 hc,
      asymptoticPotential_eq_framedLoop hα hJ hH hτ hJT hb hbψ hb1 h2 hφ]
    refine ContinuousLinearMap.ext fun z => ?_
    rw [framedLoop_apply, framedLoop_apply, ← deriv_comp_add_const, hB]
    simp only [h3, add_zero]
  refine ⟨x, b, hb, hbp, hb1, hγ0.trans (congrArg some hx0), hT, hbψ, fun m hm => ?_⟩
  intro c A g
  have hc : 0 < c := mul_pos (Nat.cast_pos.2 hm.1) hτ
  have hu : ContDiff ℝ ∞ fun t => conj (b (c * t)) :=
    conjCLE.contDiff.comp (hb.comp (contDiff_const.mul contDiff_id))
  have hp : Periodic (fun t => conj (b (c * t))) 1 := fun t => by
    have h2 : b (c * t + c) = b (c * t) := hbp.nat_mul m (c * t)
    exact congrArg conj ((congrArg b (mul_add_one c t)).trans h2)
  have h1 (t : ℝ) : ‖conj (b (c * t))‖ = 1 := by simp [hb1]
  have hA' : framedLoop 1 (-(x / c)) (fun t => conj (b (c * t)))
      (framedLoop c x (fun t => b (c * t + x)) fun t => R.flow i (0, t)) = A := by
    have h2 : Differentiable ℝ fun t => b (c * t + x) :=
      (hb.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).differentiable (by simp)
    rw [framedLoop_framedLoop c _ x (hu.differentiable (by simp)) h2 fun t => hb1 _]
    refine congrArg₂ (fun θ u => framedLoop c θ u fun t => R.flow i (0, t)) ?_ (funext fun t => ?_)
    · field_simp
      ring
    · have h3 : c * (t + -(x / c)) + x = c * t := by
        field_simp
        ring
      rw [h3, mul_conj', hb1]
      simp
  obtain ⟨h2, h3, h4⟩ := d.isFraming _ hC m hm φ₀ hφ₀ _ (hγ0.trans (congrArg some hx0))
  rw [endOperator, hT, hA hφ₀ hc.ne'] at h2
  refine ⟨fun φ hφ => hA hφ hc.ne', ?_, h3, fun j => ?_, fun hh => ?_⟩
  · have h5 := isFraming_turnedBorder hu hp h1 (-(x / c)) h2
    rwa [← funext (complexPart_framedLoop 1 _ _ _), hA'] at h5
  · obtain ⟨D, hD⟩ := h4 j
    exact ⟨D, fun s t hs => (congrArg (_ * ·) (hD s _ hs)).trans (mul_zero _)⟩
  · have h5 := d.isCanonical _ hC hh m hm.1 φ₀ hφ₀ _ (hγ0.trans (congrArg some hx0))
    rw [hT, hA hφ₀ hc.ne'] at h5
    have h6 := h5.turnedBorder hu hp h1 h2 (-(x / c))
    rwa [hA'] at h6

end SeibergWitten.VortexSurface
