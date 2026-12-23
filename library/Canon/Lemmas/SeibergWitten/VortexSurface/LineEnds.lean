/-
Flow lines that end at the monopoles of a contact form begin there.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Generators
import Canon.Lemmas.SeibergWitten.LargeField.BoundedPath
import Canon.Lemmas.SeibergWitten.LargeField.EndEnergies
import Canon.Lemmas.SeibergWitten.LargeField.LinePath
import Canon.Lemmas.SeibergWitten.VortexSurface.EnergyRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatOrbits
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSetting

/-!
# The lower ends of flow lines

For the flat data of a contact form and a large perturbation, let a trajectory of the functional
tend to the monopole of a generator at plus infinity, and let the functional drop by at most a
multiple of the perturbation. Then the energy of its connection at early times is at most the action
of the generator, up to a small number. So the trajectory tends to a gauge transform of the monopole
of a generator at minus infinity.

## Main results

* `SeibergWitten.VortexSurface.IsFlatPath.eventually_reebEnergy_le`: the energy at early times.
* `SeibergWitten.VortexSurface.IsFlatPath.eventually_exists_tendsToField`: the lower end.
-/

open EmbeddedContact EmbeddedContact.Flat Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {L L₁ c : ℝ} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)}

/-- The action of an orbit set of flat data whose action is less than `L₁`. -/
theorem IsFlatPath.action_eq_sum_period (hα : Manifold3.IsContactForm o α)
    (hP : IsFlatPath P o α α' v L₁ T) {q : Set Y →₀ ℕ} (hq : Manifold3.IsOrbitSet α q)
    (hqL : EmbeddedContact.action α q < L₁) :
    EmbeddedContact.action α q = ∑ i, q (T i).orbit * (T i).period := by
  conv_lhs => rw [eq_sum_single (T := T) (q := q) hP.isFlatBelow.disjoint fun C hC => by
    obtain ⟨γ, τ, hγ, rfl⟩ := hq C hC
    exact (hP.exists_orbit_eq γ τ hγ (sInf_period_eq hα hγ ▸
      (sInf_period_le_action hC).trans_lt hqL)).imp fun i h => h.symm]
  rw [action_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (T i).range_core, action_single hα (hP.isReebOrbit i)]

/-- **The functional along a trajectory** is at least that of its limit. -/
theorem _root_.FurtherProofs.MonopoleKnot.SliceDatum.functional_le_apply_of_tendsToField
    {D : SliceDatum} {y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hy : IsSmoothField y) (hz : IsSmoothFamily z)
    (h : ∀ t, timeDeriv 1 z t = -gradient D.isLocalFrameOn D.field D.perturbation (z t))
    (hl : TendsToField D.frame atTop z y) (t : ℝ) : D.functional y ≤ D.functional (z t) := by
  have hs := isSmoothField_slice hz
  refine le_of_tendsto (D.tendsto_functional hs hy ((tendsToField_iff D.isLocalFrameOn hs hy).1 hl))
    ?_
  filter_upwards [eventually_ge_atTop t] with s ht
  exact SliceDatum.functional_le_of_isFlowOn ht ⟨hz, fun s _ => h s⟩

variable [ConnectedSpace Y] {g : ℕ → ℂ → ℝ}
  {x : ℝ → GeneratorBelow α Γ L → MonopoleFloer.Field Y} {k : GeneratorBelow α Γ L → ℤ}

/-- **The energy at early times** of a flow line that ends at the monopole of a generator is at most
the action of the generator, up to a small number. -/
theorem IsFlatPath.eventually_reebEnergy_le (hα : Manifold3.IsContactForm o α)
    (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁) (hc : IsZeroEnergy P α' v c)
    (hx : IsVortexFamily P α' v c T g x k) (m : GeneratorBelow α Γ L) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ y : ℝ → MonopoleFloer.Field Y, IsSmoothFamily y →
      (∀ t, timeDeriv 1 y t = -gradient (P.datum r).isLocalFrameOn (P.datum r).field
        (P.datum r).perturbation (y t)) →
      (∀ t, (P.datum r).functional (y t) ≤ (P.datum r).functional (x r m) + D * r) →
      TendsToField (P.datum r).frame atTop y (x r m) →
        ∀ᶠ t in atBot, reebEnergy P α' c (y t) ≤ EmbeddedContact.action α m.1.1 + ε := by
  borelize Y
  by_contra h
  obtain ⟨r, hr, h⟩ := exists_seq_forall_of_frequently ((not_eventually.1 h).and_eventually
    ((hx.eventually_isMonopole m).and (eventually_ge_atTop 1)))
  push Not at h
  choose h hmon hr1 using h
  choose y hy hflow hD hlim hno using h
  have hL1 := hP.action_eq_sum_period hα m.1.2.1.1 (m.2.trans hL)
  obtain ⟨Λ, hΛ⟩ := hx.exists_forall_isNearOrbits hP hc m
  obtain ⟨e, he, n, h₁, h₂, h₃, h₄, h₅, rfl⟩ := hP.toIsReebPath.exists_eq
  let P : DataPath Y := ⟨fun _ => e, fun _ => he, h₁, n, h₂, h₃, fun t y => t • v y, h₄, h₅⟩
  let u (y : Y) : TangentSpace (𝓡 3) y := ∑ k, n y k • e k y
  have hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y) :=
    (P.datum 0).contMDiff_field
  have hu0 : ∀ y, u y ≠ 0 := (P.datum 0).field_ne_zero
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  have hR : IsReebFrame o he α' v := hP.isReebFrame
  have hper (r : ℝ) : perturbation v 0 r = (P.datum r).perturbation := by
    funext x
    exact Prod.ext (funext fun y => funext fun k => sub_zero _) rfl
  have hr0 (j : ℕ) : 0 < r j := one_pos.trans_le (hr1 j)
  -- the flow lines are solutions of finite energy
  let z (j : ℕ) (t : ℝ) : MonopoleFloer.Field Y := ((y j t).1, (√(r j))⁻¹ • (y j t).2)
  have hz (j : ℕ) : IsPath he u v 0 (r j) (z j) := isPath_of_timeDeriv_eq (hr0 j) (hy j) fun t => by
    rw [hper]
    exact hflow j t
  have hfun (j : ℕ) (a b : ℝ) : 4 * ((P.datum (r j)).functional (y j a) -
      (P.datum (r j)).functional (y j b)) ≤ 4 * D * r j := by
    have h1 := SliceDatum.functional_le_apply_of_tendsToField (D := P.datum (r j))
      (hmon j).1.smooth (hy j) (hflow j) (hlim j) b
    linarith [hD j a]
  have hE (j : ℕ) (a b : ℝ) (hab : a ≤ b) : ∫ t in a..b, ∫ y,
      (‖imQ fun k => deriv (fun s => (z j s).1 y k) t‖ ^ 2 +
        r j * ‖deriv (fun s => (z j s).2 y) t‖ ^ 2) ∂frameVolume e ≤ 4 * D * r j := by
    have h1 (t : ℝ) : ((z j t).1, √(r j) • (z j t).2) = y j t :=
      Prod.ext rfl (smul_inv_smul₀ (Real.sqrt_ne_zero'.2 (hr0 j)) _)
    exact (((hz j).integral_le_functional_sub (D := P.datum (r j)) (hper (r j)).symm (hr0 j).le
      hab).trans_eq (congrArg₂ (fun p q => 4 * ((P.datum (r j)).functional p -
        (P.datum (r j)).functional q)) (h1 a) (h1 b))).trans (hfun j a b)
  have hB (j : ℕ) : ∃ B, ∀ t p, ‖(z j t).2 p‖ ≤ B ∧
      gradientNorm he u (fun t => (z j t).1) (fun t => (z j t).2) t p ≤ B := by
    obtain ⟨B, hB⟩ := exists_norm_le_of_integral_le (he := he) hn hu hu0 (h₅ (r j)) (z := y j)
      ⟨hy j, fun t _ => hflow j t⟩ fun t =>
        (SliceDatum.integral_fieldNorm_sq_le (D := P.datum (r j)) (by linarith)
          ⟨hy j, fun t _ => hflow j t⟩).trans (hfun j _ _)
    refine ⟨|(√(r j))⁻¹| * B, fun t p => ⟨(norm_smul (√(r j))⁻¹ ((y j t).2 p)).trans_le
      (mul_le_mul_of_nonneg_left (hB t p).1 (abs_nonneg _)), ?_⟩⟩
    have h1 := gradientNorm_const_smul (he := he) (u := u) (a := fun t => (y j t).1)
      (f := fun t => (y j t).2) (hy j).2 (√(r j))⁻¹ t p
    exact h1.trans_le (mul_le_mul_of_nonneg_left (hB t p).2 (abs_nonneg _))
  choose τ hτ using fun j => exists_isWindingForm (he := he) hdir hn hR.contMDiff (hz j).smooth
  choose C hC hC' _ using fun j => (hτ j).exists_isDiscCount hdir hn hR.contMDiff hR.dotProduct_self
    (hz j).smooth
  have h0 (y : Y) : FrameHodge.codifferential he (fun k x => (0 : Y → Fin 3 → ℝ) x k) y = 0 := by
    simp [FrameHodge.codifferential, frameDeriv_fun_const]
  have hε' : 0 < ε / 3 := by positivity
  have h1 := eventually_integral_dotProduct_le hdir hn (b := 0) contMDiff_const h0 hr hz hB hE
    hτ (fun j => ⟨hC j, hC' j⟩) hP.isAdapted hP.isFlatBelow.disjoint hR
    (hP.isFlatBelow.isNondegenerateBelow hR) (hL1 ▸ m.2.trans hL)
    (p := fun i => m.1.1 (T i).orbit) (Λ := Λ) (fun δ hδ hδT => by
      filter_upwards [hr.eventually (hΛ δ hδ hδT)] with j hj
      exact hj (fun _ => 1) ⟨contMDiff_const, fun _ => norm_one⟩ atTop (y j)
        (isSmoothField_slice (hy j))
        ((gaugeField_one (he := he) (u := u) (x (r j) m)).symm ▸ hlim j)) hε'
  obtain ⟨K, hK, hK'⟩ := hP.toIsReebPath.exists_abs_reebEnergy_sub_le (c := c)
  obtain ⟨j, hj, hj'⟩ := (h1.and (hr.eventually ((hx.tendsto_reebEnergy m).eventually_le_const
    (lt_add_of_pos_right _ hε')))).exists
  refine hno j (hj.mono fun t ht => ?_)
  have hs := isSmoothField_slice (hy j)
  obtain ⟨t', h2, h3⟩ := (ht.and ((hlim j).1 [] (ε / 3 / K) (div_pos hε' hK))).exists
  have h4 := hK' (y j t') (x (r j) m) (hs t') (hmon j).1.smooth _ fun p => (h3 p).le
  rw [mul_div_cancel₀ _ hK.ne'] at h4
  have h5 : reebEnergy P α' c (y j t) ≤ reebEnergy P α' c (y j t') + ε / 3 := by
    rw [hP.toIsReebPath.reebEnergy_eq (hs t), hP.toIsReebPath.reebEnergy_eq (hs t'), sub_add]
    refine sub_le_sub_left (sub_le_iff_le_add.2 ?_) c
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add_right (mul_le_of_le_one_left hε'.le (inv_le_one_of_one_le₀ ?_)) _
    linarith [Real.pi_gt_three]
  have h6 : reebEnergy P α' c (x (r j) m) ≤ EmbeddedContact.action α m.1.1 + ε / 3 := hj'
  have h7 := (abs_le.1 h4).2
  linarith

/-- **Flow lines that end at the monopoles** begin there. -/
theorem IsFlatPath.eventually_exists_tendsToField (hα : Manifold3.IsContactForm o α)
    (hn : Manifold3.IsNondegenerateReeb α) (hP : IsFlatPath P o α α' v L₁ T) (hL : L < L₁)
    (hc : IsZeroEnergy P α' v c) (hx : IsVortexFamily P α' v c T g x k) (D : ℝ) : ∀ᶠ r in atTop,
    ∀ (m : GeneratorBelow α Γ L) (y : ℝ → MonopoleFloer.Field Y), IsSmoothFamily y →
      (∀ t, timeDeriv 1 y t = -gradient (P.datum r).isLocalFrameOn (P.datum r).field
        (P.datum r).perturbation (y t)) →
      (∀ t, (P.datum r).functional (y t) ≤ (P.datum r).functional (x r m) + D * r) →
      TendsToField (P.datum r).frame atTop y (x r m) →
        ∃ m', ∃ g ∈ gaugeGroup Y, TendsToField (P.datum r).frame atBot y
          (gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g (x r m')) := by
  have := finite_generatorBelow (Γ := Γ) (L := L) hα hn
  filter_upwards [hx.eventually_exists_tendsToField_atBot hP.toIsReebPath,
    eventually_all.2 hx.eventually_isMonopole, eventually_all.2 fun m =>
      hP.eventually_reebEnergy_le hα hL hc hx m D (sub_pos.2 m.2)] with r h1 h2 h3 m y hy hflow hD
        hlim
  obtain ⟨b, hb⟩ := eventually_atBot.1 (h3 m y hy hflow hD hlim)
  refine h1 y b (4 * (D * r)) hy (fun t ht => ⟨hflow t, (hb t ht).trans_eq (add_sub_cancel _ _)⟩)
    fun a ha => (SliceDatum.integral_fieldNorm_sq_le (D := P.datum r) ha
      ⟨hy, fun t _ => hflow t⟩).trans ?_
  have h4 := SliceDatum.functional_le_apply_of_tendsToField (D := P.datum r) (h2 m).1.smooth hy
    hflow hlim b
  linarith [hD a]

end SeibergWitten.VortexSurface
