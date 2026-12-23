/-
The monopoles of the flat data of a contact form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexDegree
import Canon.Lemmas.SeibergWitten.VortexLine.Generators
import Canon.Lemmas.SeibergWitten.VortexLine.LinearFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.Proofs.OrbitSets
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# The monopoles of the generators

For the flat data of a contact form and a large perturbation the monopoles of bounded energy belong
to the generators of embedded contact homology of bounded action.

## Main result

* `SeibergWitten.VortexSurface.IsFlatPath.exists_isVortexFamily`
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- The energy of a pair is that of the connection zero and the integral of the curvature. -/
theorem _root_.SeibergWitten.VortexLine.energy_add_energy_zero [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v l W : Y → Fin 3 → ℝ}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    energy he u l (starCurvature he u 0) x + energy he u l W 0 = energy he u l W x := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hF {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      Continuous (starCurvature he u x.1) := continuous_pi fun k =>
    ((isSmoothFunctionFamily_starCurvature (he := he) (a := fun _ => x.1) hn
      (hx.1.comp contMDiff_snd) k).contMDiff 0).continuous
  have hdiv (y : Y) :
      ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0 := by
    simpa only [FrameHodge.codifferential, neg_eq_zero] using hv.codifferential_eq_zero y
  obtain ⟨W', hW', h1⟩ := exists_vacuumCurvature (he := he) hn hn1 hv.smooth hv.dotProduct_self hdiv
  obtain rfl : W = W' := funext fun y => by
    obtain ⟨U, hU, hy, x, hx⟩ := exists_isVacuum (he := he) hn hn1 hv.smooth hv.dotProduct_self
      hdiv y
    rw [← hW U hU x hx y hy, h1 U hU x hx y hy]
  have h0 := hF (x := 0) ⟨contMDiff_const, contMDiff_const⟩
  have h2 := integral_add (μ := frameVolume e)
    (f := fun y => l y ⬝ᵥ (starCurvature he u 0 y - starCurvature he u x.1 y))
    (g := fun y => l y ⬝ᵥ (W y - starCurvature he u 0 y))
    (integrable_frameVolume he (hl.continuous.dotProduct (h0.sub (hF hx))))
    (integrable_frameVolume he (hl.continuous.dotProduct (hW'.continuous.sub h0)))
  rw [energy, energy, energy, ← mul_add]
  refine congrArg _ (h2.symm.trans (integral_congr_ae (.of_forall fun y => ?_)))
  simp only
  rw [← dotProduct_add, add_comm, sub_add_sub_cancel]

variable [ConnectedSpace Y] {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v : Y → Fin 3 → ℝ} {L L' c : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {s₀ t : Manifold.VectorFieldClass (𝓡 3) Y}
  {ι : Type*} [Finite ι] {T : ι → LinearTube (P.frame 0)}

/-- **The monopoles of the generators**: if the tubes are thin, the monopoles of energy at most `L`
of the flat data of a contact form belong to the generators of action less than `L`. -/
theorem IsFlatPath.exists_isVortexFamily (hα : Manifold3.IsContactForm o α)
    (hP : IsFlatPath P o α α' v L' T) (hc : IsZeroEnergy P α' v c) (hL : L < L')
    (hΓ : ∀ m : EmbeddedContact.Generator α Γ, EmbeddedContact.action α m.1 ≠ L)
    (hs₀ : Manifold3.IsContactSpinClass o α s₀) (ht : SmoothEulerStructure.IsTranslate Γ s₀ t)
    (hPt : (P.datum 0).IsOver o t (.refl (𝓡 3) Y ∞)) :
    ∃ (r : ℝ) (h0 : 0 < r) (hr : ∀ i, r ≤ (T i).radius) (g : ℕ → ℂ → ℝ)
      (x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y) (k : GeneratorBelow α Γ L → ℤ),
      IsVortexFamily P α' v c (fun i => (T i).shrink h0 (hr i)) g x k := by
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  have := Fintype.ofFinite ι
  borelize Y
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
  -- a number slightly greater than `L`
  obtain ⟨E, hLE, hEL, hE⟩ : ∃ E, L < E ∧ E < L' ∧ ∀ m : ι → ℕ, ∑ i, m i * (T i).period ≤ E →
      ∑ i, m i * (T i).period ≤ L := by
    have h1 : ∀ᶠ E in 𝓝[>] L, ∀ m ∈ {m : ι → ℕ | ∑ i, m i * (T i).period ≤ L'},
        ∑ i, m i * (T i).period ≤ E → ∑ i, m i * (T i).period ≤ L :=
      (eventually_all_finite (finite_setOf_sum_le (fun i => (T i).period_pos) L')).2 fun m _ => by
        obtain h | h := le_or_gt (∑ i, m i * (T i).period) L
        · exact .of_forall fun _ _ => h
        · filter_upwards [Ioo_mem_nhdsGT h] with E hE hm using absurd hm hE.2.not_ge
    obtain ⟨E, h2, hE⟩ := (h1.and (Ioo_mem_nhdsGT hL)).exists
    exact ⟨E, hE.1, hE.2, fun m hm => h2 m (hm.trans hE.2.le) hm⟩
  have hb0 (y : Y) : FrameHodge.codifferential he (fun _ _ => 0) y = 0 := by
    simp only [FrameHodge.codifferential, FrameHodge.frameDeriv_constant, mul_zero, add_zero,
      Finset.sum_const_zero, neg_zero]
  obtain ⟨W, hW, hc⟩ := hc
  choose g hg using fun d => exists_isVortex_radial (κ := 1 / 2) (by norm_num) d
  have hg' (d : ℕ) : IsRadialVortex (1 / 2) d (g d) := ⟨(hg d).1, (hg d).2.1, (hg d).2.2⟩
  obtain ⟨r, h0, hr, D, C, δ, w, -, hw, hall⟩ := exists_generators (E := E) (W := W)
    (l := fun y k => α' y fun _ => e k y) (by norm_num) hg' hu hu0 hvs (b := 0) contMDiff_const
    hb0 hq
    (contMDiff_pi_space.2 hR.contMDiff_apply) hR.dotProduct_eq_one
    (fun y k => hR.frameCurl_eq k y) hW hP.isAdapted hP.isFlatBelow hEL fun m h =>
      (hE m h.le).not_gt (h ▸ hLE)
  -- the generators
  obtain ⟨u', hu', hut, huu⟩ := hPt.exists_field
  obtain rfl : u' = u := by
    funext y
    have h1 : u' y = mfderiv (𝓡 3) (𝓡 3) (id : Y → Y) y (u y) := huu y
    rwa [mfderiv_id] at h1
  obtain ⟨⟨hmaps, hinj, hsurj⟩, hact⟩ := bijOn_generator (he := he) (v := v) (L := E) hα
    hP.isFlatBelow.disjoint hTo
    (fun γ τ hγ hτ => (hP.exists_orbit_eq γ τ hγ (hτ.trans hEL)).imp fun i h => h.symm)
    hP.isHyperbolicOrbit_iff
    hR.contMDiff hR.dotProduct_self hP.isFlatBelow.field_eq hP.apply_pos hs₀ ht hu' hut hu
    fun i => ⟨(T i).radius, (T i).radius_pos, (hP.isAdapted i).direction_eq⟩
  let μ (m : GeneratorBelow α Γ L) (i : ι) : ℕ := m.1.1 (T i).orbit
  have hμ (m : GeneratorBelow α Γ L) : IsOrbitMultiplicity he u v T E (μ m) :=
    hmaps (m.2.trans hLE)
  -- the degrees
  choose Φ hΦ0 hΦ using fun i => (T i).exists_linearFlow
  have hk (m : GeneratorBelow α Γ L) : ∃ k : ℤ, ∀ᶠ r in atTop,
      (P.datum r).HasDegree (w (μ m) (√r)) k := by
    obtain ⟨k, hk⟩ := SpinorFlow.exists_flow_one (P.datum 0) (o := o) hR.orientation
      (c₀ := (fun y => (0 : ℝ) • v y, 0)) rfl (D _ (hμ m)).contMDiff_field
      (D _ (hμ m)).field_ne_zero (D _ (hμ m)).contMDiff_turn (D _ (hμ m)).normSq_turn
      (D _ (hμ m)).imQ_direction (hP.isFlatBelow.shrink h0 hr).disjoint (by norm_num)
      (D _ (hμ m)).isVortexSet hΦ0 hΦ fun i k hk z hz =>
        hP.isFlatBelow.eq_zero_of_apply_eq (hΦ0 i) (hΦ i) (Finset.mem_Icc.1 hk).1 hz
    obtain ⟨ρ₀, hρ₀⟩ := hk (C (μ m))
    refine ⟨k, ?_⟩
    filter_upwards [Real.tendsto_sqrt_atTop.eventually (hw (μ m) (hμ m)).1,
      Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop ρ₀)] with r h1 h2
    refine (hρ₀ _ h2 _ h1.2.2).mono fun t ht => ?_
    rw [← ht]
    exact congrArg₂ (FarTopology.InstantonClosed.boundedFlow _ _)
      (SliceDatum.zeroPart_eq_of_const (D := P.datum 0) rfl (h₅ r) h1.1.smooth)
      (SliceDatum.zeroPart_eq_of_const (D := P.datum 0) rfl (P.datum 0).unperturbed.isTame
        ⟨contMDiff_const, contMDiff_const⟩)
  choose k hk using hk
  have hen {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) : reebEnergy P α' c x =
      energy he u (fun y k => α' y fun _ => e k y) W x := by
    rw [reebEnergy, ← hc]
    exact energy_add_energy_zero hu hu0 hvs (contMDiff_pi_space.2 hR.contMDiff_apply) hW hx
  have hsq {r : ℝ} (hr : 0 ≤ r) : 2 * (1 / 2) * √r ^ 2 = r := by
    rw [Real.sq_sqrt hr]
    ring
  refine ⟨r, h0, hr, g, fun r m => w (μ m) (√r), k, hg', fun m => ?_, fun m => ?_, fun m => ?_, ?_⟩
  · filter_upwards [Real.tendsto_sqrt_atTop.eventually (hw (μ m) (hμ m)).1, hk m,
      eventually_ge_atTop 0] with r h1 h2 h3
    rw [hsq h3, hper] at h1
    exact ⟨h1.1, h1.2.1, h2⟩
  · exact ⟨D (μ m) (hμ m), C (μ m), (Real.tendsto_sqrt_atTop.eventually
      (hw (μ m) (hμ m)).1).mono fun r h => h.2.2⟩
  · refine Tendsto.congr' ?_ ((hact m.1 (m.2.trans hLE)) ▸
      (hw (μ m) (hμ m)).2.comp Real.tendsto_sqrt_atTop)
    filter_upwards [Real.tendsto_sqrt_atTop.eventually (hw (μ m) (hμ m)).1] with r h1
    exact (hen h1.1.smooth).symm
  · filter_upwards [Real.tendsto_sqrt_atTop.eventually hall, eventually_ge_atTop 0]
      with r h1 h2 y hy hyL
    rw [hsq h2, hper] at h1
    obtain ⟨m, ⟨hm, hmy⟩, hu⟩ := (h1 y hy ((hen hy.smooth).symm.trans_le (hyL.trans hLE.le))).1
    obtain ⟨q, hq, rfl⟩ := hsurj hm
    have hqL : EmbeddedContact.action α q.1 < L := lt_of_le_of_ne
      ((hact q hq).trans_le (hE _ ((hact q hq).symm.trans_le (le_of_lt hq)))) (hΓ q)
    exact ⟨⟨q, hqL⟩, hmy, fun m hm =>
      Subtype.ext (hinj (m.2.trans hLE) hq (hu (μ m) ⟨hμ m, hm⟩))⟩

end SeibergWitten.VortexSurface
