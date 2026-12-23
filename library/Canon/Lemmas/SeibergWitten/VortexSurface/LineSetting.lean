/-
The ends of flow lines between the monopoles of a contact form.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LinePath
import Canon.Lemmas.SeibergWitten.LargeField.NearOrbits
import Canon.Lemmas.SeibergWitten.VortexLine.ModelOrbits
import Canon.Lemmas.SeibergWitten.VortexSurface.NearEnergies

/-!
# The ends of flow lines

For the flat data of a contact form and a large perturbation, the zeros of pairs near the monopole
of a generator lie near its orbits, with their multiplicities, and the integral of the contact form
over the curvature is bounded. So flow lines between these monopoles are solutions of bounded energy
whose zeros are near the orbits at the ends.

## Main results

* `SeibergWitten.VortexSurface.IsVortexFamily.exists_forall_isNearOrbits`: the ends.
* `SeibergWitten.VortexSurface.IsVortexFamily.eventually_isPath`: flow lines.
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube (P.frame 0)} {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- **Pairs that tend to the monopole** of a generator have their zeros near its orbits in the end,
and the curvature is bounded in the mean. -/
theorem IsVortexFamily.exists_forall_isNearOrbits (hP : IsFlatPath P o α α' v L₁ T)
    (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k) (m : GeneratorBelow α Γ L) :
    ∃ Λ : ℝ, ∀ δ : ℝ, 0 < δ → (∀ i, δ < (T i).radius) → ∀ᶠ r in atTop, ∀ γ ∈ gaugeGroup Y,
      ∀ (l : Filter ℝ) (y : ℝ → MonopoleFloer.Field Y), (∀ t, IsSmoothField (y t)) →
        TendsToField (P.datum r).frame l y
          (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field γ (x r m)) → ∀ᶠ s in l,
            IsNearOrbits T (fun i => m.1.1 (T i).orbit) δ (alphaPath (P.isLocalFrameOn 0)
              (P.datum 0).field v (fun t => ((y t).1, (√r)⁻¹ • (y t).2)) s) ∧
            |∫ q, (fun k => α' q fun _ => P.frame 0 k q) ⬝ᵥ starCurvature (P.isLocalFrameOn 0)
              (P.datum 0).field (y s).1 q ∂frameVolume (P.frame 0)| ≤ Λ := by
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  have := Fintype.ofFinite ι
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, n y k • e k y
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y) :=
    (P.datum 0).contMDiff_field
  have hu0 : ∀ y, u y ≠ 0 := (P.datum 0).field_ne_zero
  have hn := contMDiff_direction he u hu hu0
  have hR : IsReebFrame o he α' v := hP.isReebFrame
  have hvs : IsStableField he v := ⟨hR.contMDiff, hR.dotProduct_self, hR.codifferential_eq_zero⟩
  have hper (r : ℝ) : perturbation v 0 r = (P.datum r).perturbation := by
    funext x
    exact Prod.ext (funext fun y => funext fun k => sub_zero _) rfl
  have hsq {r : ℝ} (hr : 0 ≤ r) : 2 * (1 / 2) * √r ^ 2 = r := by
    rw [Real.sq_sqrt hr]
    ring
  obtain ⟨W, hW, -⟩ := id hc
  obtain ⟨D, C, hD⟩ := hx.exists_isApproximate m
  obtain ⟨C₁, hC₁, h1⟩ := hP.toIsReebPath.exists_abs_reebEnergy_sub_le (c := c)
  set l₀ : Y → Fin 3 → ℝ := fun q k => α' q fun _ => e k q
  set I₀ := ∫ q, l₀ q ⬝ᵥ starCurvature he u 0 q ∂frameVolume e
  refine ⟨4 * Real.pi * (|c| + |EmbeddedContact.action α m.1.1| + 2) + |I₀|, fun δ hδ hδT => ?_⟩
  obtain ⟨δ₁, ρ₁, hδ₁, h2⟩ := D.exists_isNearOrbits (by norm_num) hx.isRadialVortex hu hu0 hvs
    hP.isAdapted hP.isFlatBelow.disjoint hδ hδT
  obtain ⟨ρ₂, h3⟩ := D.exists_forall_isNear (by norm_num) hx.isRadialVortex hu hu0 hvs
    (b := 0) contMDiff_const (contMDiff_pi_space.2 hR.contMDiff_apply) hR.dotProduct_eq_one hW
    hP.isAdapted hP.isFlatBelow.disjoint C hδ₁
  filter_upwards [hD, Real.tendsto_sqrt_atTop.eventually_ge_atTop ρ₁,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop ρ₂, eventually_gt_atTop 0,
    hx.eventually_isMonopole m, (hx.tendsto_reebEnergy m).eventually
      (Metric.ball_mem_nhds _ one_pos)] with r h4 h5 h6 h7 h8 h9 γ hγ l y hy hl
  have hr : 0 < √r := Real.sqrt_pos.2 h7
  set w := gaugeField he u γ (x r m) with hw
  have hws : IsSmoothField w := isSmoothField_gaugeField hn hγ h8.1.smooth
  have h10 := (h3 _ h6 (x r m) (by rw [hsq h7.le, hper]; exact h8.1) h4).1
  filter_upwards [hl.1 [] C₁⁻¹ (inv_pos.2 hC₁), hl.2 [] (√r / 16) (by positivity)] with s h11 h12
  constructor
  · refine h2 _ h5 _ h10 γ hγ ((y s).1, (√r)⁻¹ • (y s).2)
      ⟨(hy s).1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hy s).2⟩ fun q => ?_
    rw [hsq h7.le]
    change ‖(√r)⁻¹ • (y s).2 q - (√r)⁻¹ • w.2 q‖ ≤ 1 / 16
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    exact (h12 q).le.trans_eq (by ring)
  · have h13 := h1 (y s) w (hy s) hws C₁⁻¹ fun q => (h11 q).le
    have h14 : reebEnergy P α' c w = reebEnergy P α' c (x r m) :=
      hP.toIsReebPath.reebEnergy_gaugeField h8.1.smooth hγ r
    have h15 : |reebEnergy P α' c (x r m) - EmbeddedContact.action α m.1.1| < 1 := h9
    change |reebEnergy P α' c (y s) - reebEnergy P α' c w| ≤ C₁ * C₁⁻¹ at h13
    rw [mul_inv_cancel₀ hC₁.ne', h14] at h13
    have hF {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
        Integrable (fun q => l₀ q ⬝ᵥ starCurvature he u a q) (frameVolume e) :=
      integrable_frameVolume he ((contMDiff_pi_space.2 hR.contMDiff_apply).continuous.dotProduct
        (continuous_pi fun k => ((isSmoothFunctionFamily_starCurvature (he := he) hn
          (LargeField.isSmoothFunctionFamily_const ha) k).contMDiff 0).continuous))
    have h16 : reebEnergy P α' c (y s) =
        (4 * Real.pi)⁻¹ * (I₀ - ∫ q, l₀ q ⬝ᵥ starCurvature he u (y s).1 q ∂frameVolume e) + c := by
      borelize Y
      have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : Y → Fin 3 → ℝ) := contMDiff_const
      rw [← integral_sub (hF h0) (hF (hy s).1)]
      simp only [← dotProduct_sub]
      rfl
    set I := ∫ q, l₀ q ⬝ᵥ starCurvature he u (y s).1 q ∂frameVolume e
    change |I| ≤ _
    have hπ := Real.pi_pos
    have h17 : I = I₀ - 4 * Real.pi * (reebEnergy P α' c (y s) - c) := by
      rw [h16]
      field_simp
      ring
    have h18 : |reebEnergy P α' c (y s) - c| ≤ |c| + |EmbeddedContact.action α m.1.1| + 2 := by
      have := abs_le.1 h13
      have := abs_lt.1 h15
      have := neg_abs_le c
      have := le_abs_self c
      have := neg_abs_le (EmbeddedContact.action α m.1.1)
      have := le_abs_self (EmbeddedContact.action α m.1.1)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [h17, add_comm]
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_mul, abs_of_pos (by positivity)]
    gcongr

omit [Finite ι] in
/-- **Flow lines between the monopoles** are bounded solutions, and their energy is bounded by the
drop of the functional. -/
theorem IsVortexFamily.eventually_isPath (hP : IsFlatPath P o α α' v L₁ T)
    (hx : IsVortexFamily P α' v c T g x k) (m p : GeneratorBelow α Γ L) : ∀ᶠ r in atTop,
      ∀ (f : ℤ) (y : ℝ → MonopoleFloer.Field Y), IsLineBetween P r (x r m) (x r p) f y →
        let z (t : ℝ) : MonopoleFloer.Field Y := ((y t).1, (√r)⁻¹ • (y t).2)
        IsPath (P.isLocalFrameOn 0) (P.datum 0).field v 0 r z ∧
        (∃ B, ∀ t q, ‖(z t).2 q‖ ≤ B ∧ gradientNorm (P.isLocalFrameOn 0) (P.datum 0).field
          (fun t => (z t).1) (fun t => (z t).2) t q ≤ B) ∧
        ∀ D : ℝ, (∀ t, (P.datum r).functional (x r m) ≤ (P.datum r).functional (y t) + D) →
          ∀ s, ∫ t in s..(s + 1), ∫ q, (‖imQ fun k => deriv (fun s => (z s).1 q k) t‖ ^ 2 +
            r * ‖deriv (fun s => (z s).2 q) t‖ ^ 2) ∂frameVolume (P.frame 0) ≤ 4 * D := by
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  borelize Y
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, n y k • e k y
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y) :=
    (P.datum 0).contMDiff_field
  have hu0 : ∀ y, u y ≠ 0 := (P.datum 0).field_ne_zero
  have hn := contMDiff_direction he u hu hu0
  have hper (r : ℝ) : (P.datum r).perturbation = perturbation v 0 r := by
    funext x
    exact Prod.ext (funext fun y => funext fun k => (sub_zero _).symm) rfl
  filter_upwards [eventually_gt_atTop 0, hx.eventually_isMonopole m, hx.eventually_isMonopole p]
    with r hr h1 h2 f y ⟨γ, hγ, hy, _⟩ z
  have hr' : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  have hp := isSmoothField_gaugeField hn hγ h2.1.smooth
  have hz : IsPath he u v 0 r z := isPath_of_timeDeriv_eq hr hy.smooth fun t => by
    rw [← hper]
    exact hy.flow t
  have hzy : (fun t => ((z t).1, √r • (z t).2)) = y := funext fun t => by
    simp only [z, smul_inv_smul₀ hr']
  have hl {l : Filter ℝ} {w : MonopoleFloer.Field Y} (hw : IsSmoothField w)
      (h : TendsToField e l y w) : TendsToField e l z (w.1, (√r)⁻¹ • w.2) :=
    ⟨h.1, tendsSmoothly_smul he (fun t => (isSmoothField_slice hy.smooth t).2) hw.2
      tendsto_const_nhds h.2⟩
  have hs {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) :
      IsSmoothField ((w.1, (√r)⁻¹ • w.2) : MonopoleFloer.Field Y) :=
    ⟨hw.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hw.2⟩
  refine ⟨hz, hz.exists_norm_le hn (hs h1.1.smooth) (hs hp) (hl h1.1.smooth hy.tendsto_atBot)
    (hl hp hy.tendsto_atTop), fun D hD s => ?_⟩
  refine (hz.integral_le_of_tendsToField (D := P.datum r) (hper r) hr.le h1.1.smooth hp
    (hzy ▸ hy.tendsto_atBot) (hzy ▸ hy.tendsto_atTop) (by linarith : s ≤ s + 1)).trans ?_
  have h3 := (P.datum r).tendsto_functional (isSmoothField_slice hy.smooth) hp
    ((tendsToField_iff he (isSmoothField_slice hy.smooth) hp).1 hy.tendsto_atTop)
  have h4 := ge_of_tendsto' (h3.add_const D) hD
  linarith

end SeibergWitten.VortexSurface
