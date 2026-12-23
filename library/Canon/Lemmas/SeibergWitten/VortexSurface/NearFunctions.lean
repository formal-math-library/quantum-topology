/-
Functions near a closed orbit, on the surfaces and carried into an end.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearIntegrals
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareIndex
import Canon.Lemmas.SeibergWitten.VortexSurface.EndFunctions
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionVectors
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitEnds

/-!
# Functions near a closed orbit, far out

Functions on the cylinder over a closed orbit give unknowns and equations for the linearised
equations of surfaces. They can be read on the product, or they are carried into an end at the
orbit. Far out this is nearly the same.

## Main result

* `SeibergWitten.VortexSurface.OrbitEnds.exists_isNear_tubeBorder`
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold3 MeasureTheory SeibergWitten.VortexLine
open Set
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] circleBorel borelSpace_circle

private theorem norm_sub_conj_mul {a b c : ℂ} (ha : ‖a‖ = 1) : ‖b - conj a * c‖ = ‖a * b - c‖ := by
  have h1 : a * conj a = 1 := by rw [mul_conj', ha, ofReal_one, one_pow]
  rw [← one_mul ‖b - _‖, ← ha, ← norm_mul, mul_sub, ← mul_assoc, h1, one_mul]

private theorem memLp_of_isCompact {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain]
    [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
    {X : v.Domain → ℂ} (hX : IsSurfaceField v σ l X) {f : v.Domain → ℂ}
    (hf : ContinuousOn f v.interior) {Q : Set v.Domain} (hQ : IsCompact Q) (hQv : Q ⊆ v.interior)
    (h0 : ∀ z ∈ v.interior, z ∉ Q → f z = 0) :
    MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume :=
  (hf.comp_continuous continuous_subtype_val fun z : surface v => z.2).memLp_of_hasCompactSupport
    (.intro ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun z hz =>
      ⟨⟨z, hQv hz⟩, rfl⟩).2 hQ) fun z hz => h0 z z.2 hz)

/-- Square integrable functions that differ by at most `ε`, in a part of an end. -/
private theorem exists_norm_squareVector_sub_le {M : Type u} {v : Parametrisation M}
    [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ}
    {l : v.Domain → ℤ} {X : v.Domain → ℂ} (hX : IsSurfaceField v σ l X) {p : v.Domain}
    (hp : p ∈ v.punctures) (D : ℝ) : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ ε ≥ 0, ∀ f f' : v.Domain → ℂ,
      MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume →
      MemLp (fun z : surface v => f' z) 2 (surfaceMetric hX).volume →
      (∀ z ∈ v.interior, ‖f' z - f z‖ ≤ ε ∧ (f' z ≠ f z → z ∈ (chartAt ℂ p).source ∧
        |(endCoordinate v p (σ p) z).re - (σ p : ℤ) * x| ≤ D)) →
      ‖squareVector hX f' - squareVector hX f‖ ≤ ε * C := by
  let b : ContDiffBump (0 : ℝ) := ⟨|D| + 1, |D| + 2, by positivity, by linarith⟩
  have hb (s : ℝ) (h : |D| + 2 < |s|) : b s = 0 :=
    b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact h.le)
  let C : ℝ := ∫ q, onCylinder (fun q => b q.1 ^ 2) q ∂circleMetric.cylinder.volume
  have hx : Tendsto (fun x : ℝ => (σ p : ℤ) * ((σ p : ℤ) * x)) atTop atTop :=
    tendsto_id.congr fun x => by
      rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul, id]
  refine ⟨√C + 1, by positivity, ?_⟩
  filter_upwards [(isNearVector_carry hp (l p) hx (F := fun s _ => (b s : ℂ))
      ⟨ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_fst), fun _ _ => rfl⟩ (D := |D| + 2)
      fun s t h => by rw [hb s h, ofReal_zero]).eventually_mem hx,
    eventually_integral_end hX hp (F := fun q => b q.1 ^ 2) (D := |D| + 2) (fun _ _ => rfl)
      fun s t h => by rw [hb s h, zero_pow two_ne_zero]] with x h1 h2 ε hε f f' hf hf' h
  set χ : v.Domain → ℂ := (chartAt ℂ p).source.indicator fun z =>
    conj (endTurn v p (σ p) (l p) z) * (b ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x) : ℂ)
  have hχ := memLp_of_mem_surfaceTests hX h1
  have h3 : ‖hχ.toLp _‖ ^ 2 = C := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine Eq.trans (integral_congr_ae (hχ.coeFn_toLp.mono fun z hz => ?_)) h2
    simp only [hz, real_inner_self_eq_norm_sq]
    by_cases hz' : (z : v.Domain) ∈ (chartAt ℂ p).source
    · simp only [χ, indicator_of_mem hz', norm_mul, RCLike.norm_conj, norm_endTurn, one_mul,
        norm_real, Real.norm_eq_abs, sq_abs]
    · simp only [χ, indicator_of_notMem hz', norm_zero, zero_pow two_ne_zero]
  rw [squareVector, squareVector, dif_pos hf, dif_pos hf']
  have h4 : ‖hf'.toLp _ - hf.toLp _‖ ≤ ε * ‖hχ.toLp _‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (hf'.toLp _) (hf.toLp _), hf.coeFn_toLp, hf'.coeFn_toLp,
      hχ.coeFn_toLp] with z e1 e2 e3 e4
    rw [e1, Pi.sub_apply, e2, e3, e4]
    obtain ⟨h5, h6⟩ := h z z.2
    rcases eq_or_ne (f' z) (f z) with h7 | h7
    · rw [h7, sub_self, norm_zero]
      positivity
    · obtain ⟨h8, h9⟩ := h6 h7
      have h10 : b ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x) = 1 :=
        b.one_of_mem_closedBall (mem_closedBall_zero_iff.2
          (h9.trans ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))))
      simp only [χ, indicator_of_mem h8, RCLike.norm_conj, norm_endTurn, h10, ofReal_one, mul_one]
      exact h5
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ hε)
  rw [← h3, Real.sqrt_sq (norm_nonneg _)]
  exact (lt_add_one _).le

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
  (hJ : IsCompatibleStructure α J) {n : ℕ}
  {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} (N : OrbitEnds G T)
  {p : (graphsCurve G).Domain}

/-- The end `p` in terms of its surface. -/
private theorem OrbitEnds.hasTubeEnd_snd (hp : p ∈ (graphsCurve G).punctures) :
    HasTubeEnd (G p.1) (T (N.orbit p)) (N.cover p * (T (N.orbit p)).period) (N.phase p) (N.height p)
      (N.twist p) p.2 :=
  N.hasTubeEnd p.1 p.2 (toSum_mem_punctures.1 hp)

/-- The punctured neighbourhoods of a point of a surface. -/
private theorem eventually_nhdsNE {k : Fin n} {p : (G k).curve.Domain}
    {Q : (graphsCurve G).Domain → Prop} (h : ∀ᶠ z in 𝓝[≠] p, Q ⟨k, z⟩) :
    ∀ᶠ z in 𝓝[≠] (⟨k, p⟩ : (graphsCurve G).Domain), Q z := by
  have h1 := nhdsNE_toSum (e := .refl (Fin n)) (u := fun k => (G k).curve) (k := k) p
  exact h1.symm ▸ eventually_map.2 h

include hP hα hn hJ

/-- Far out, the surfaces are near the orbit only at the end `p`. -/
private theorem OrbitEnds.eventually_mem
    (hpq : ∀ q ∈ (graphsCurve G).punctures, onSum (.refl _) (fun k => (G k).side) q =
      onSum (.refl _) (fun k => (G k).side) p → N.orbit q = N.orbit p → q = p)
    {U : Set (graphsCurve G).Domain} (hU : U ∈ 𝓝[≠] p) (r : ℝ) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    let y : (graphsCurve G).Domain → ℝ × Y := onSum (.refl _) fun k => (G k).map
    ∀ᶠ s : ℝ in atTop, ∀ z ∈ (graphsCurve G).interior, |(y z).1 - (σ p : ℤ) * s| ≤ r →
      (y z).2 ∈ (T (N.orbit p)).image (T (N.orbit p)).radius → z ∈ U := by
  intro σ y
  suffices h : ∀ᶠ x in (atTop : Filter ℝ) ×ˢ 𝓟 (graphsCurve G).interior,
      |(y x.2).1 - (σ p : ℤ) * x.1| ≤ r →
        (y x.2).2 ∈ (T (N.orbit p)).image (T (N.orbit p)).radius → x.2 ∈ U from
    eventually_prod_principal_iff.1 h
  refine mem_iff_ultrafilter.2 fun l hl => by_contra fun h => ?_
  have h1 := (Ultrafilter.eventually_not.2 h).mono fun x hx => by
    simpa only [Classical.not_imp] using hx
  have hs : Tendsto Prod.fst (l : Filter (ℝ × (graphsCurve G).Domain)) atTop :=
    tendsto_fst.mono_left hl
  have hz : ∀ᶠ x in (l : Filter (ℝ × (graphsCurve G).Domain)), x.2 ∈ (graphsCurve G).interior :=
    (tendsto_snd.mono_left hl).eventually (mem_principal_self _)
  have h2 : Tendsto (fun x : ℝ × (graphsCurve G).Domain => (σ p : ℤ) * (y x.2).1) l atTop := by
    refine tendsto_atTop_mono' _ (h1.mono fun x hx => ?_) (tendsto_atTop_add_const_right _ (-r) hs)
    have h3 := (abs_le.1 (abs_units_mul_sub (s := σ p) hx.1)).1
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul] at h3
    linarith
  obtain ⟨⟨k, (q : (G k).curve.Domain)⟩, -, hq⟩ :=
    isCompact_univ.ultrafilter_le_nhds' (l.map Prod.snd) univ_mem
  replace hq : Tendsto (fun x : ℝ × (graphsCurve G).Domain => x.2) l (𝓝 ⟨k, q⟩) := hq
  by_cases hqp : q ∈ (G k).curve.punctures
  · have hqp' : (⟨k, q⟩ : (graphsCurve G).Domain) ∈ (graphsCurve G).punctures :=
      toSum_mem_punctures.2 hqp
    have h3 : Tendsto (fun x : ℝ × (graphsCurve G).Domain => x.2) l (𝓝[≠] ⟨k, q⟩) :=
      tendsto_nhdsWithin_iff.2 ⟨hq, hz.mono fun x hx e => hx (e ▸ hqp')⟩
    have h4 := N.hasTubeEnd_snd hqp'
    have h5 : Tendsto (fun z => ((G k).side q : ℤ) * ((G k).map z).1) (𝓝[≠] q) atTop := by
      refine ((h4.tendsto_height.const_mul (((G k).side q : ℤ) : ℝ)).add_atTop
        ((tendsto_re_endCoordinate q ((G k).side q)).const_mul_atTop
          (mul_pos (Nat.cast_pos.2 (h4.contDiff_frame hP hα hn hJ).1)
            (T (N.orbit ⟨k, q⟩)).period_pos))).congr fun z => ?_
      ring
    have h6 : Tendsto (fun z : (graphsCurve G).Domain => ((G k).side q : ℤ) * (y z).1)
        (𝓝[≠] ⟨k, q⟩) atTop := fun s hs => eventually_nhdsNE (h5 hs)
    have h7 : (G k).side q = σ p := by
      by_contra h7
      obtain ⟨x, hx, hx'⟩ := ((h2.eventually_gt_atTop 0).and
        ((h6.comp h3).eventually_gt_atTop 0)).exists
      rw [Function.comp_apply, Int.units_ne_iff_eq_neg.1 h7, Units.val_neg, Int.cast_neg,
        neg_mul] at hx'
      exact lt_asymm hx (neg_pos.1 hx')
    have h8 : N.orbit ⟨k, q⟩ = N.orbit p := by
      by_contra h8
      obtain ⟨x, hx, hx'⟩ := (h1.and (h3.eventually (eventually_nhdsNE
        (Q := fun z => (y z).2 ∈ (T (N.orbit ⟨k, q⟩)).image (T (N.orbit ⟨k, q⟩)).radius)
        (h4.eventually_mem_image hP hα hn hJ)))).exists
      exact disjoint_left.1 (hP.isFlatBelow.disjoint h8) hx' hx.2.1
    obtain rfl := hpq _ hqp' h7 h8
    obtain ⟨x, hx, hx'⟩ := (h1.and (h3.eventually hU)).exists
    exact hx.2.2 hx'
  · have := (G k).t2Space
    have h3 : ContinuousAt (fun z : (graphsCurve G).Domain => (σ p : ℤ) * (y z).1) ⟨k, q⟩ :=
      isOpenEmbedding_toSum.continuousAt_iff.1 (continuousAt_const.mul
        ((G k).contMDiffOn_map.continuousOn.continuousAt
          ((surface (G k).curve).isOpen.mem_nhds hqp)).fst)
    exact not_tendsto_nhds_of_tendsto_atTop h2 _ (h3.tendsto.comp hq)

/-- The heights, unknowns and equations on the surfaces, at the end `p`. -/
private theorem OrbitEnds.eventually_norm_sub_le (hp : p ∈ (graphsCurve G).punctures)
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgp : ∀ s t, g (s, t + (T (N.orbit p)).period) = g (s, t))
    (hgc : ∃ r, ∀ s t, r ≤ |s| → g (s, t) = 0) {ε : ℝ} (hε : 0 < ε) :
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    let l : (graphsCurve G).Domain → ℤ := onSum (.refl _) fun k => (G k).turn
    let y : (graphsCurve G).Domain → ℝ × Y := onSum (.refl _) fun k => (G k).map
    let c := N.period p
    let ζ := endCoordinate (graphsCurve G) p (σ p)
    ∀ᶠ z in 𝓝[≠] p, |(y z).1 - (c * (ζ z).re + N.height p)| ≤ 1 ∧ ∀ b : ℝ,
      let f := conj (N.twist p (ζ z).im) * c *
        g (c * (ζ z).re + N.height p - b, c * (ζ z).im + N.phase p)
      let H (t : ℝ) := tubeFunction (T (N.orbit p)) g (t - b)
      ‖endTurn (graphsCurve G) p (σ p) (l p) z *
        onSum (.refl _) (fun k => graphUnknown (G k) H) z - f‖ ≤ ε ∧
        ‖onSum (.refl _) (fun k => graphEquation (G k) H) z - c * f‖ ≤ ε := by
  intro σ l y c ζ
  obtain ⟨k, (p : (G k).curve.Domain)⟩ := p
  have h := N.hasTubeEnd_snd hp
  refine eventually_nhdsNE ?_
  filter_upwards [h.eventually_norm_graphUnknown_sub_le hP hα hn hJ hg hgp hgc hε,
    h.tendsto_height.eventually (Metric.closedBall_mem_nhds _ one_pos)] with z h1 h2
  have h3 := endCoordinate_sumCurve (e := .refl (Fin n)) (u := fun k => (G k).curve) k p z
    ((G k).side p)
  have h4 := endTurn_sumCurve (e := .refl (Fin n)) (u := fun k => (G k).curve) k p z ((G k).side p)
    ((G k).turn p)
  rw [show ζ ⟨k, z⟩ = _ from h3,
    show endTurn (graphsCurve G) ⟨k, p⟩ (σ ⟨k, p⟩) (l ⟨k, p⟩) ⟨k, z⟩ = _ from h4]
  refine ⟨?_, h1⟩
  rw [← sub_sub]
  exact h2

/-- A function near the orbit as an unknown and as an equation. -/
private theorem OrbitEnds.eventually_norm_squareVector_sub_le
    (hp : p ∈ (graphsCurve G).punctures) (hc : N.cover p = 1)
    (hpq : ∀ q ∈ (graphsCurve G).punctures, onSum (.refl _) (fun k => (G k).side) q =
      onSum (.refl _) (fun k => (G k).side) p → N.orbit q = N.orbit p → q = p)
    {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F ∧ (∀ s t, F (s, t + 1) = F (s, t)) ∧
      ∃ D : ℝ, ∀ s t, D ≤ |s| → F (s, t) = 0) {ε : ℝ} (hε : 0 < ε) :
    let hX := isSurfaceField_graphs G
    let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
    let l : (graphsCurve G).Domain → ℤ := onSum (.refl _) fun k => (G k).turn
    let τ := (T (N.orbit p)).period
    let H (n : ℕ) (s t : ℝ) := tubeFunction (T (N.orbit p))
      (fun q => ((τ ^ n : ℝ) : ℂ)⁻¹ * F (q.1 / τ, q.2 / τ)) (t - (σ p : ℤ) * s)
    let g (s : ℝ) (z : (graphsCurve G).Domain) : ℂ :=
      let ζ := endCoordinate (graphsCurve G) p (σ p) z
      conj (N.twist p ζ.im) * F (ζ.re - (σ p : ℤ) * ((s - (σ p : ℤ) * N.height p) / N.period p),
        ζ.im + N.phase p / N.period p)
    ∀ᶠ s : ℝ in atTop,
      ‖squareVector hX (onSum (.refl _) fun k => graphUnknown (G k) (H 1 s)) -
        squareVector hX ((chartAt ℂ p).source.indicator fun z =>
          conj (endTurn (graphsCurve G) p (σ p) (l p) z) * g s z)‖ ≤ ε ∧
      ‖squareVector hX (onSum (.refl _) fun k => graphEquation (G k) (H 2 s)) -
        squareVector hX ((chartAt ℂ p).source.indicator (g s))‖ ≤ ε := by
  intro hX σ l τ H g
  obtain ⟨hF, hF1, D, hD⟩ := hF
  have hτ : 0 < τ := (T (N.orbit p)).period_pos
  have hcτ : N.period p = τ := by rw [OrbitEnds.period, hc, Nat.cast_one, one_mul]
  have hσ : ((σ p : ℤ) : ℝ) * (σ p : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  obtain ⟨-, hu, hu1, hu2⟩ := (N.hasTubeEnd_snd hp).contDiff_frame hP hα hn hJ
  let y : (graphsCurve G).Domain → ℝ × Y := onSum (.refl _) fun k => (G k).map
  let ζ := endCoordinate (graphsCurve G) p (σ p)
  let x (s : ℝ) := (s - (σ p : ℤ) * N.height p) / N.period p
  have hx : Tendsto x atTop atTop := by
    refine Tendsto.atTop_div_const (hcτ ▸ hτ) (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hxs (r s : ℝ) : (N.period p * r + N.height p - (σ p : ℤ) * s) / τ =
      r - (σ p : ℤ) * x s := by
    simp only [x, hcτ]
    field_simp
    linear_combination -N.height p * hσ
  let F' (n : ℕ) (q : ℝ × ℝ) : ℂ := ((τ ^ n : ℝ) : ℂ)⁻¹ * F (q.1 / τ, q.2 / τ)
  have hF' (n : ℕ) : ContDiff ℝ ∞ (F' n) := contDiff_const.mul
    (hF.comp ((contDiff_fst.div_const τ).prodMk (contDiff_snd.div_const τ)))
  have hFp (n : ℕ) (s t : ℝ) : F' n (s, t + τ) = F' n (s, t) := by
    simp only [F', add_div, div_self hτ.ne', hF1]
  have hF0 (n : ℕ) (s t : ℝ) (h : F' n (s, t) ≠ 0) : |s| < D * τ := by
    refine lt_of_not_ge fun h' => right_ne_zero_of_mul h (hD _ _ ?_)
    rw [abs_div, abs_of_pos hτ]
    exact (le_div_iff₀ hτ).2 h'
  have hFc (n : ℕ) : ∃ r, ∀ s t, r ≤ |s| → F' n (s, t) = 0 :=
    ⟨D * τ, fun s t h => not_not.1 fun h' => (hF0 n s t h').not_ge h⟩
  obtain ⟨C, hC, hCx⟩ := exists_norm_squareVector_sub_le hX hp (D + τ⁻¹)
  have hε' := div_pos hε hC
  let K (z : (graphsCurve G).Domain) : Prop := z ∈ (chartAt ℂ p).source ∧
    |(y z).1 - (N.period p * (ζ z).re + N.height p)| ≤ 1 ∧ ∀ s : ℝ,
      ‖onSum (.refl _) (fun k => graphUnknown (G k) (H 1 s)) z -
        conj (endTurn (graphsCurve G) p (σ p) (l p) z) * g s z‖ ≤ ε / C ∧
      ‖onSum (.refl _) (fun k => graphEquation (G k) (H 2 s)) z - g s z‖ ≤ ε / C
  have hK : ∀ᶠ z in 𝓝[≠] p, K z := by
    filter_upwards [N.eventually_norm_sub_le hP hα hn hJ hp (hF' 1) (hFp 1) (hFc 1) hε',
      N.eventually_norm_sub_le hP hα hn hJ hp (hF' 2) (hFp 2) (hFc 2) hε',
      nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with z h1 h2 h3
    refine ⟨h3, h1.1, fun s => ?_⟩
    have h4 : F ((N.period p * (ζ z).re + N.height p - (σ p : ℤ) * s) / τ,
        (N.period p * (ζ z).im + N.phase p) / τ) =
          F ((ζ z).re - (σ p : ℤ) * x s, (ζ z).im + N.phase p / N.period p) := by
      rw [hxs, hcτ, add_div, mul_div_cancel_left₀ _ hτ.ne']
    have h5 (n : ℕ) : conj (N.twist p (ζ z).im) * N.period p *
        F' n (N.period p * (ζ z).re + N.height p - (σ p : ℤ) * s,
          N.period p * (ζ z).im + N.phase p) = N.period p * ((τ ^ n : ℝ) : ℂ)⁻¹ * g s z := by
      rw [show F' n _ = _ from congrArg (_ * ·) h4, mul_comm (conj _), mul_assoc, mul_assoc,
        mul_left_comm (conj _)]
    have h0 : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ.ne'
    have h6 : (N.period p : ℂ) * ((τ ^ 1 : ℝ) : ℂ)⁻¹ = 1 := by
      rw [hcτ, pow_one, mul_inv_cancel₀ h0]
    have h7 : (N.period p : ℂ) * (N.period p * ((τ ^ 2 : ℝ) : ℂ)⁻¹) = 1 := by
      rw [hcτ, ← mul_assoc, ← sq, ofReal_pow, mul_inv_cancel₀ (pow_ne_zero 2 h0)]
    constructor
    · have h8 := (h1.2 ((σ p : ℤ) * s)).1
      rw [h5, h6, one_mul] at h8
      exact (norm_sub_conj_mul (norm_endTurn _ _)).trans_le h8
    · have h8 := (h2.2 ((σ p : ℤ) * s)).2
      rw [h5, ← mul_assoc, h7, one_mul] at h8
      exact h8
  obtain ⟨R, hR⟩ := exists_forall_mem_source (σ p) hK
  have hv := hP.isReebFrame.contMDiff
  have hv1 := hP.isReebFrame.dotProduct_self
  have hg : IsPeriodicField fun a b => conj (N.twist p b) * F (a, b + N.phase p / N.period p) :=
    ⟨(conjCLE.contDiff.comp (hu.comp contDiff_snd)).mul (hF.comp (by fun_prop)), fun a b => by
      rw [hu1, add_right_comm, hF1]⟩
  have hg0 (a b : ℝ) (h : D < |a|) :
      conj (N.twist p b) * F (a, b + N.phase p / N.period p) = 0 := by
    rw [hD _ _ h.le, mul_zero]
  have hσx : Tendsto (fun s => (σ p : ℤ) * ((σ p : ℤ) * x s)) atTop atTop :=
    hx.congr fun s => by rw [← mul_assoc, hσ, one_mul]
  filter_upwards [N.eventually_mem hP hα hn hJ hpq hK (D * τ), hx.eventually hCx,
    hx.eventually_gt_atTop (R + D), (isNearVector_carry hp (l p) hσx hg hg0).eventually_mem hσx,
    (isNearVector_carry hp 0 hσx hg hg0).eventually_mem hσx] with s h1 h2 h3 hm hm'
  simp only [endTurn, Int.cast_zero, mul_zero, zero_mul, exp_zero, map_one, one_mul] at hm'
  have h4 (z : (graphsCurve G).Domain) (hz : z ∈ (graphsCurve G).interior) :
      (K z ∧ |(ζ z).re - (σ p : ℤ) * x s| ≤ D + τ⁻¹) ∨
        (∀ n, H n s (y z).1 (y z).2 = 0) ∧ (z ∈ (chartAt ℂ p).source → g s z = 0) := by
    by_cases h5 : K z ∧ |(ζ z).re - (σ p : ℤ) * x s| ≤ D + τ⁻¹
    · exact .inl h5
    refine .inr ⟨fun n => by_contra fun h6 => h5 ?_, fun h6 => by_contra fun h7 => h5 ?_⟩
    · obtain ⟨h7, t, h8⟩ := exists_of_tubeFunction_ne_zero _ h6
      have h9 := (hF0 n _ _ h8).le
      have h10 := h1 z hz h9 h7
      refine ⟨h10, ?_⟩
      rw [← hxs, abs_div, abs_of_pos hτ, div_le_iff₀ hτ, add_mul, inv_mul_cancel₀ hτ.ne',
        add_comm _ (1 : ℝ)]
      exact (abs_sub_le _ (y z).1 _).trans (add_le_add ((abs_sub_comm _ _).trans_le h10.2.1) h9)
    · have h8 : |(ζ z).re - (σ p : ℤ) * x s| ≤ D :=
        le_of_not_ge fun h => right_ne_zero_of_mul h7 (hD _ _ h)
      have h9 := (abs_le.1 (abs_units_mul_sub (s := σ p) h8)).1
      rw [← mul_assoc, hσ, one_mul] at h9
      exact ⟨hR z h6 (by linarith), h8.trans (le_add_of_nonneg_right (inv_pos.2 hτ).le)⟩
  have hH (n : ℕ) : IsTestField univ (H n s) := by
    have h5 := isTestField_tubeFunction (P.isLocalFrameOn 0) (T (N.orbit p))
      (g := fun q => F' n (q.1 - (σ p : ℤ) * s, q.2)) ((hF' n).comp (by fun_prop))
      (fun s t => hFp n _ t) ⟨D * τ + |(σ p : ℤ) * s|, fun a t h => not_not.1 fun h' => ?_⟩
    · exact ⟨h5.1, h5.2.1, subset_univ _⟩
    · linarith [hF0 n _ _ h', abs_sub_abs_le_abs_sub a ((σ p : ℤ) * s)]
  obtain ⟨⟨Q, hQ, hQc, hQ0⟩, hf, -⟩ := exists_memLp_graphUnknown hv hv1 G (hH 1)
  obtain ⟨⟨Q', hQ', hQc', hQ0'⟩, -, hf', -⟩ := exists_memLp_graphUnknown hv hv1 G (hH 2)
  constructor
  · have h5 := h2 _ hε'.le _ _ (memLp_of_mem_surfaceTests hX hm)
      (memLp_of_isCompact hX hf hQc hQ fun z hz hzQ => (hQ0 z hz hzQ).1) fun z hz => ?_
    · rwa [div_mul_cancel₀ _ hC.ne'] at h5
    · obtain ⟨A, -, hA⟩ := exists_graphUnknown_eq (G z.1)
      rcases h4 z hz with ⟨⟨h6, -, h7⟩, h8⟩ | ⟨h6, h7⟩
      · rw [indicator_of_mem h6]
        exact ⟨(h7 s).1, fun _ => ⟨h6, h8⟩⟩
      · have h8 : onSum (.refl _) (fun k => graphUnknown (G k) (H 1 s)) z = 0 :=
          ((hA z.2 (toSum_mem_interior.1 hz)).1 _).trans ((congrArg _ (h6 1)).trans (map_zero _))
        rw [h8, indicator_apply_eq_zero.2 fun h => (congrArg _ (h7 h)).trans (mul_zero _), sub_zero,
          norm_zero]
        exact ⟨hε'.le, fun h => (h rfl).elim⟩
  · have h5 := h2 _ hε'.le _ _ (memLp_of_mem_surfaceTests hX hm')
      (memLp_of_isCompact hX hf' hQc' hQ' fun z hz hzQ => (hQ0' z hz hzQ).2) fun z hz => ?_
    · rwa [div_mul_cancel₀ _ hC.ne'] at h5
    · obtain ⟨A, -, hA⟩ := exists_graphEquation_eq (G z.1) hv hv1
      rcases h4 z hz with ⟨⟨h6, -, h7⟩, h8⟩ | ⟨h6, h7⟩
      · rw [indicator_of_mem h6]
        exact ⟨(h7 s).2, fun _ => ⟨h6, h8⟩⟩
      · have h8 : onSum (.refl _) (fun k => graphEquation (G k) (H 2 s)) z = 0 :=
          ((hA z.2 (toSum_mem_interior.1 hz)).1 _).trans ((congrArg _ (h6 2)).trans (map_zero _))
        rw [h8, indicator_apply_eq_zero.2 h7, sub_zero, norm_zero]
        exact ⟨hε'.le, fun h => (h rfl).elim⟩

/-- **Functions near a closed orbit** on the surfaces are near those that are carried into the end
at the orbit. -/
theorem OrbitEnds.exists_isNear_tubeBorder (hp : p ∈ (graphsCurve G).punctures)
    (hc : N.cover p = 1)
    (hpq : ∀ q ∈ (graphsCurve G).punctures, onSum (.refl _) (fun k => (G k).side) q =
      onSum (.refl _) (fun k => (G k).side) p → N.orbit q = N.orbit p → q = p)
    {f : ι → ValueBorder (ℝ × ℝ)} (hf : (f (N.orbit p)).IsTest) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ A,
      let σ : (graphsCurve G).Domain → ℤˣ := onSum (.refl _) fun k => (G k).side
      ((N.border p f).carry σ (onSum (.refl _) fun k => (G k).turn) p
        ((s - (σ p : ℤ) * N.height p) / N.period p)).IsNear (isSurfaceField_graphs G) ε
          (graphsSystem G 0 0 A ((tubeBorder (T (N.orbit p)) (f (N.orbit p))).move
            ((σ p : ℤ) * s))).border := by
  have h1 {F} (hF : F ∈ range (f (N.orbit p)).unknown ∪ range (f (N.orbit p)).equation) :=
    N.eventually_norm_squareVector_sub_le hP hα hn hJ hp hc hpq (hf F hF) hε
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_all.2 fun i => h1 (.inl ⟨i, rfl⟩),
    eventually_all.2 fun i => h1 (.inr ⟨i, rfl⟩)] with s h2 h3 A
  exact ⟨rfl, rfl, fun i => (h2 i).1, fun i => (h3 i).2⟩

end SeibergWitten.VortexSurface
