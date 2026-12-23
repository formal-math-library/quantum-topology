/-
Flow lines near approximate trajectories between generators.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.GaugeIndex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.GaugedLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Dimension
import Canon.Lemmas.SeibergWitten.VortexSurface.ApproximateLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.FamilyVortices
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.VortexFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexTrajectory

/-!
# Flow lines between generators

The data of a flat contact form with a large perturbation have a monopole for each generator of
embedded contact homology of bounded action. Near an approximate trajectory with the vortices of two
generators at its ends there is a regular flow line between their monopoles.

## Main result

* `SeibergWitten.VortexSurface.IsVortexFamily.exists_isLineBetween`
-/

open Complex EmbeddedContact EmbeddedContact.Flat Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

/-- **The flow along a flow line without obstructions** that moves is positive. -/
private theorem _root_.FurtherProofs.MonopoleKnot.SliceDatum.flow_pos_of_isFlowLine
    {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hx : FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field D.perturbation x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x))
    (hy : FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field D.perturbation y ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame y))
    (h0 : ∀ k, IsObstruction D.isLocalFrameOn D.field D.perturbation z k → k = 0)
    (h : ∃ t, z t ≠ z 0) : 0 < D.flow x y :=
  hz.boundedFlow_pos D.contMDiff_field D.field_ne_zero D.isTame hx hy h0 h
    (SliceDatum.isZeroPart_zeroPart hx.1.smooth)
    (SliceDatum.isZeroPart_zeroPart hy.1.smooth)

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {L L₁ c : ℝ} {ι : Type*} {T : ι → LinearTube (P.frame 0)}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} [ConnectedSpace Y] [Fintype ι]
  {g : ℕ → ℂ → ℝ} {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y}
  {k : GeneratorBelow α Γ L → ℤ}

/-- **Flow lines near approximate trajectories** between the vortices of two generators. -/
theorem IsVortexFamily.exists_isLineBetween [MeasurableSpace Y] [BorelSpace Y]
    (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
    (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ (τ : ℝ) (p m : GeneratorBelow α Γ L) (A φ : ℝ → ℝ → Y → ℍ[ℝ])
      (n : ℝ → ℝ → Y → Fin 3 → ℝ), p ≠ m → 0 < τ → N * τ ≤ 1 →
      let he := P.isLocalFrameOn 0
      let u := (P.datum 0).field
      (∀ᶠ ρ in atTop, IsApproximateLine he u (fun _ => v) (n ρ) τ ρ (fun _ y => ρ ^ 2 • v y) (A ρ)
        (φ ρ)) →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ ρ in atTop, ∀ q ∈ ({(-1, fun i => m.1.1 (T i).orbit),
        (1, fun i => p.1.1 (T i).orbit)} : Set (ℝ × (ι → ℕ))), HasVortices T g q.2 δ ρ fun y =>
          ρ⁻¹ • alphaPart (v y) (direction he u y) (φ ρ (q.1 * ρ ^ τ) y)) →
      ∀ᶠ ρ in atTop, ∃ (z : ℝ → MonopoleFloer.Field Y) (V : ℝ → Y → SpinorPair) (f : ℤ),
        IsNearbyLine he u (fun _ => v) (n ρ) (N * τ) ρ (fun _ _ => 1) (fun _ y => ρ ^ 2 • v y)
          (A ρ) (φ ρ) V z ∧
        0 < f ∧ IsLineBetween P (ρ ^ 2) (x (ρ ^ 2) m) (x (ρ ^ 2) p) f z ∧
        IsRegularWithin (P.datum (ρ ^ 2)).isLocalFrameOn (P.datum (ρ ^ 2)).field
          (P.datum (ρ ^ 2)).perturbation univ fun t => blowUp (P.datum (ρ ^ 2)).frame (z t) := by
  borelize Y
  obtain ⟨ε, hε, h₆⟩ := hx.exists_gaugeField_eq hα hn hP hL hc
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, n y k • e k y
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y) :=
    (P.datum 0).contMDiff_field
  have hu0 : ∀ y, u y ≠ 0 := (P.datum 0).field_ne_zero
  have hR : IsReebFrame o he α' v := hP.isReebFrame
  have hvs : IsStableField he v := ⟨hR.contMDiff, hR.dotProduct_self, hR.codifferential_eq_zero⟩
  have hper (r : ℝ) : perturbation v 0 r = (P.datum r).perturbation := by
    funext x
    exact Prod.ext (funext fun y => funext fun k => sub_zero _) rfl
  have hq (r : ℝ) : IsTame he u (perturbation v 0 r) := by
    rw [hper]
    exact h₅ r
  have hTo (i : ι) (t : ℝ) : Manifold3.IsReebVector α (T i (t, 0)) (e 0 (T i (t, 0))) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => T i (t, 0)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (e 0 (T i (t, 0)))) :=
      LinearTube.hasMFDerivAt_solution (w := fun _ => 0)
        ((hasDerivAt_const t 0).congr_deriv (by simp [flow])) (by simpa using (T i).radius_pos)
    exact Eq.mp (congrArg (Manifold3.IsReebVector α (T i (t, 0))) ((DFunLike.congr_fun h1.mfderiv
      (1 : ℝ)).trans (one_smul ℝ (e 0 (T i (t, 0)))))) ((hP.isReebOrbit i).2.1.2 t)
  obtain ⟨W, hW, hcW⟩ := hc
  have := finite_generatorBelow (Γ := Γ) (L := L) hα hn
  let μ (m : GeneratorBelow α Γ L) (i : ι) : ℕ := m.1.1 (T i).orbit
  obtain ⟨N₀, hN₀⟩ := (finite_range fun a : GeneratorBelow α Γ L × ι => μ a.1 a.2).bddAbove
  have hN₀ (m : GeneratorBelow α Γ L) (i : ι) : μ m i ≤ N₀ := hN₀ (mem_range_self (m, i))
  obtain ⟨N, hN, h₇⟩ := exists_isFlowLine_of_isUniformlyOnto hu hu0 (κ := 1 / 2) (by norm_num) hvs
    (b := 0) contMDiff_const hq (contMDiff_pi_space.2 hR.contMDiff_apply) hR.dotProduct_eq_one hW
    hP.isAdapted hP.isFlatBelow.disjoint g N₀
  refine ⟨N, hN, fun τ p m A φ n' hpm hτ hNτ => ?_⟩
  intro he₀ u₀ hA hv
  have hact (q : GeneratorBelow α Γ L) :
      EmbeddedContact.action α q.1.1 = ∑ i, μ q i * (T i).period :=
    action_eq_sum_period hα hP.isFlatBelow.disjoint hTo fun C hC =>
      (hP.exists_orbit_eq_of_mem hα q.1.2.1.1 (q.2.trans hL) hC).imp fun i h => h.symm
  -- the monopoles at the ends have nearly the actions of the generators
  obtain ⟨η, hη, hηε, hηL⟩ : ∃ η > 0, η ≤ ε ∧ ∀ q ∈ ({p, m} : Set (GeneratorBelow α Γ L)),
      EmbeddedContact.action α q.1.1 + η ≤ L := by
    refine ⟨min ε (min (L - EmbeddedContact.action α p.1.1) (L - EmbeddedContact.action α m.1.1)),
      lt_min hε (lt_min (sub_pos.2 p.2) (sub_pos.2 m.2)), min_le_left _ _, ?_⟩
    rintro q (rfl | rfl)
    · linarith [(min_le_right ε _).trans (min_le_left (L - EmbeddedContact.action α q.1.1)
        (L - EmbeddedContact.action α m.1.1))]
    · linarith [(min_le_right ε _).trans (min_le_right (L - EmbeddedContact.action α p.1.1)
        (L - EmbeddedContact.action α q.1.1))]
  obtain ⟨δ, ρ₀, hδ, h₈⟩ := h₇ τ η hτ hNτ hη
  have h₉ := tendsto_pow_atTop (α := ℝ) two_ne_zero
  filter_upwards [hA, hv δ hδ, eventually_ge_atTop ρ₀, eventually_gt_atTop 0, h₉.eventually h₆,
    h₉.eventually (hx.eventually_isMonopole m), h₉.eventually (hx.eventually_isMonopole p),
    h₉.eventually hx.eventually_existsUnique] with ρ hA hv h0 h1 h₆ hm hp h₁₀
  have hκ : 2 * (1 / 2) * ρ ^ 2 = ρ ^ 2 := by ring
  have hsq : √(ρ ^ 2) = ρ := Real.sqrt_sq h1.le
  have hf : (fun (_ : ℝ) y => (2 * (1 / 2) * ρ ^ 2) • v y - (0 : Y → Fin 3 → ℝ) y) =
      fun _ y => ρ ^ 2 • v y := by
    funext t y
    rw [hκ, Pi.zero_apply, sub_zero]
  have h₈ := h₈ ρ (n' ρ) (fun _ _ => 1) (A ρ) (φ ρ) (μ m) (μ p) h0 hA.contMDiff_form
    hA.contMDiff_spinor (fun s hs t ht y =>
      ⟨(hA.eq_end s hs t ht y).1, rfl, (hA.eq_end s hs t ht y).2⟩) hA.isUniformlyOnto
  rw [hf, hκ, hsq, hper] at h₈
  obtain ⟨V, γ, x', y', z, hγ, hV, hz, hk, hends⟩ :=
    h₈ hA.norm_le hA.windowMean_le (fun i => ⟨hN₀ m i, hN₀ p i⟩) hv
  have hqt := h₅ (ρ ^ 2)
  have hn₀ := contMDiff_direction he u hu hu0
  have hen {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : reebEnergy P α' c x =
      energy he u (fun y k => α' y fun _ => e k y) W x := by
    rw [reebEnergy, ← hcW]
    exact energy_add_energy_zero hu hu0 hvs (contMDiff_pi_space.2 hR.contMDiff_apply) hW hx
  -- the ends are gauge transforms of the given monopoles
  have hx' := hends (x', μ m) (mem_insert _ _)
  have hy' := hends (y', μ p) (mem_insert_of_mem _ rfl)
  have hLx : reebEnergy P α' c x' ≤ L := by
    rw [hen hx'.1.smooth]
    linarith [(abs_le.1 hx'.2.2.1).2, hact m, hηL m (mem_insert_of_mem _ rfl)]
  have hLy : reebEnergy P α' c y' ≤ L := by
    rw [hen hy'.1.smooth]
    linarith [(abs_le.1 hy'.2.2.1).2, hact p, hηL p (mem_insert _ _)]
  rw [hsq] at h₆
  obtain ⟨h, hh, hhx⟩ := h₆ m x' hx'.1 hLx (hx'.2.2.2.mono hηε).hasVortexNorm
  obtain ⟨h', hh', hhy⟩ := h₆ p y' hy'.1 hLy (hy'.2.2.2.mono hηε).hasVortexNorm
  have hh₁ := inv_mem_gaugeGroup hh
  have hg := mul_mem_gaugeGroup (mul_mem_gaugeGroup hh' hγ) hh₁
  have hxm := gaugeField_inv_gaugeField (he := he) hu0 hh (x (ρ ^ 2) m)
  have hxp : gaugeField he u (fun y => (h y)⁻¹) (gaugeField he u γ y') =
      gaugeField he u (fun y => h' y * γ y * (h y)⁻¹) (x (ρ ^ 2) p) := by
    rw [← hhy]
    exact (congrArg _ (gaugeField_gaugeField hu0 hγ hh' _)).trans
      (gaugeField_gaugeField hu0 hh₁ (mul_mem_gaugeGroup hh' hγ) _)
  have hmg {y : MonopoleFloer.Field Y}
      (hy : FurtherProofs.MonopoleKnot.IsMonopole he u (P.datum (ρ ^ 2)).perturbation y ∧
        MonopoleFloer.IsNondegenerate he u (P.datum (ρ ^ 2)).perturbation (blowUp e y)) {g : Y → ℂ}
      (hg : g ∈ gaugeGroup Y) :
      FurtherProofs.MonopoleKnot.IsMonopole he u (P.datum (ρ ^ 2)).perturbation
          (gaugeField he u g y) ∧ MonopoleFloer.IsNondegenerate he u (P.datum (ρ ^ 2)).perturbation
            (blowUp e (gaugeField he u g y)) :=
    ⟨hy.1.gaugeField hqt hu0 hn₀ hg, by
      rw [blowUp_gaugeField hu0 hg]
      exact hy.2.gauge hu hu0 hqt hg⟩
  have hy₁ := hmg ⟨hy'.1, hy'.2.1⟩ hγ
  have hz' := hz.gaugeField hu hu0 hqt hx'.1.smooth hy₁.1.smooth hh₁
  have hreg := (isRegularLine_of_forall_isObstruction hu hu0 hqt ⟨hx'.1, hx'.2.1⟩ hy₁ hz
    hk).gaugeField hn₀ hu0 hqt hh₁ hx'.1.smooth hy₁.1.smooth hz.smooth
  rw [hxp, show gaugeField he u (fun y => (h y)⁻¹) x' = x (ρ ^ 2) m from hhx ▸ hxm] at hz' hreg
  have hxm' : FurtherProofs.MonopoleKnot.IsMonopole he u (P.datum (ρ ^ 2)).perturbation
      (x (ρ ^ 2) m) ∧ MonopoleFloer.IsNondegenerate he u (P.datum (ρ ^ 2)).perturbation
        (blowUp e (x (ρ ^ 2) m)) := ⟨hm.1, hm.2.1⟩
  have hxp' := hmg ⟨hp.1, hp.2.1⟩ hg
  have hk₀ (k : ℝ → MonopoleFloer.Field Y) := hreg.eq_zero_of_isObstruction (k := k) hu hu0 hqt
    hxm'.1.smooth hxp'.1.smooth (isSmoothField_slice hz'.smooth)
  refine ⟨_, V, _, hV.gaugeField hu0 hh₁,
    SliceDatum.flow_pos_of_isFlowLine (D := P.datum (ρ ^ 2)) hz' hxm' hxp' hk₀ ?_,
    ⟨_, hg, hz', rfl⟩, (isRegularWithin_univ_iff hu hu0 hqt hz' hxm'.1 hxp'.1).2 hreg⟩
  by_contra! hc
  have h₁₁ := ((congrArg (fun z => TendsToField e atTop z (x (ρ ^ 2) m)) (funext fun t =>
    (hc (-t)).trans (hc t).symm)).mp (hz'.tendsto_atBot.comp tendsto_neg_atTop_atBot)).eq
      hz'.tendsto_atTop
  exact hpm ((h₁₀ x' hx'.1 hLx).unique ⟨h, hh, hhx⟩ ⟨_, mul_mem_gaugeGroup hg hh,
    (gaugeField_gaugeField hu0 hh hg _).symm.trans ((congrArg _ h₁₁.symm).trans hhx)⟩).symm

end SeibergWitten.VortexSurface
