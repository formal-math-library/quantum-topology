/-
Winding numbers in the tube of an orbit from the degree in coordinates along a surface.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.AcrossDiscs
import Canon.Lemmas.EmbeddedContact.WeightedCurve.HolomorphicChange
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists
import Canon.Lemmas.SeibergWitten.MovingPath.FieldCoordinate
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChart
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatBox
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTube

/-!
# Winding numbers in the tube of an orbit

In the tube of a closed orbit we consider a holomorphic surface that is the graph of a function, and
paths of spinors whose zeros converge to it. Coordinates along the surface give the number of zeros
on a disc across the surface, as the integral of a two-form. As often the spinors wind round the
graph on small circles in the fibres of the tube.

## Main result

* `SeibergWitten.VortexPosition.eventually_exists_hasWinding_of_isAxisChart`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold MeasureTheory Metric
open FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (imQ_mul_orbitSpinor leftMul norm_orbitSpinor orbitSpinor)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hdir hn hT hν

/-- **Winding numbers in the tube** are the degrees in coordinates along the surface. -/
theorem eventually_exists_hasWinding_of_isAxisChart {K : ℝ} {Z : Set (ℝ × Y)} {Ψ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]}
    (hΨ : MovingPath.IsAxisChart he (fun _ _ => ![1, 0, 0]) K Z Ψ J)
    (hq : ContDiffOn ℝ ∞ q (ball 0 2)) (hq1 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
      imQ ![1, 0, 0] * q p = q p * imQ (direction he u (Ψ p).2)) {a : ℂ → ℂ} {c : ℂ}
    (ha : DifferentiableAt ℂ a c) (hac : ‖a c‖ < T.radius) (h0 : Ψ 0 = T.flatBox ν (c, a c))
    (hZ : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, a c), T.flatBox ν p ∈ Z ↔ p.2 = a p.1)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ᶠ n in atTop, MonopoleFloer.IsSmoothFamily (z n))
    (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ ball (0 : ℂ × ℂ) 2,
      ‖alphaPath he u (fun _ => ![1, 0, 0]) (z n) (Ψ p).1 (Ψ p).2‖ ^ 2 < 3 / 4 → ‖p.2‖ ≤ η) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∃ m : ℤ, ∫ x in ball 0 1,
      windingForm (MovingPath.fieldCoordinate he u (fun _ _ => 1) (z n) Ψ q)
        (lineConnection he u (fun t => (z n t).1) Ψ q) (0, x) ![(0, 1), (0, I)] = m ∧
      HasWinding (fun t => tubeSection he u T ν (z n)
        (c, a c + s * exp (2 * Real.pi * t * I))) 1 m := by
  obtain ⟨v, hv'⟩ : ∃ v : Y → Fin 3 → ℝ, v = fun _ => ![1, 0, 0] := ⟨_, rfl⟩
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v := hv' ▸ contMDiff_const
  have hv1 (y : Y) : v y ⬝ᵥ v y = 1 := by simp [hv']
  -- the change of coordinates
  have hB : IsBox (leftMul he v) (ball 0 2) Ψ J := hv' ▸ IsAxisChart.isBox hΨ
  have hF := LinearTube.isBox_flatBox (he := he) (v := v) hν (fun _ _ => by rw [hv']) c.im
  have hW : IsOpen {b : ℂ × ℂ | ‖b.2‖ < T.radius ∧ |b.1.im - c.im| < T.period / 2} :=
    (isOpen_lt continuous_snd.norm continuous_const).inter (isOpen_lt
      ((continuous_im.comp continuous_fst).sub continuous_const).abs continuous_const)
  obtain ⟨Θ, hΘ0, hΘ⟩ := hF.exists_change hW hB isOpen_ball (p := (c, a c))
    ⟨hac, by simpa using T.period_pos⟩ (mem_ball_self two_pos) h0.symm
  have hΘd : DifferentiableAt ℂ Θ (c, a c) := by
    obtain ⟨h1, -, -, -, -, h2⟩ := hΘ.self_of_nhds
    refine differentiableAt_of_map_I_smul (h1.differentiableAt (by simp)).hasFDerivAt fun x => ?_
    have h3 := h2 x
    rw [hΘ0] at h3
    exact h3.trans (hΨ.apply_eq 0 (by simp) _)
  set L := fderiv ℂ Θ (c, a c)
  have hLi : Function.Injective L := by
    have h1 := hΘ.self_of_nhds.2.2.2.2.1
    rw [hΘd.fderiv_restrictScalars ℝ] at h1
    exact h1
  -- the surface is the axis
  have hL1 : (L (1, deriv a c)).2 = 0 := by
    have h1 := (hasDerivAt_id c).prodMk ha.hasDerivAt
    have h2 := HasFDerivAt.comp_hasDerivAt (f := fun y => (y, a y)) c hΘd.hasFDerivAt.snd h1
    refine h2.unique ((hasDerivAt_const c (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [h1.continuousAt.eventually hΘ, h1.continuousAt.eventually hZ] with y hy hyZ
    exact (hΨ.mem_iff _ hy.2.1).1 (hy.2.2.1 ▸ hyZ.2 rfl)
  have hL0 : (L (0, 1)).2 ≠ 0 := fun h1 => by
    have h2 : L ((L (0, 1)).1 • (1, deriv a c) - (L (1, deriv a c)).1 • (0, 1)) = 0 := by
      rw [map_sub, map_smul, map_smul]
      exact Prod.ext (by simp [mul_comm]) (by simp [h1, hL1])
    have h3 : (L (0, 1)).1 = 0 := by
      simpa using congrArg Prod.fst (hLi (h2.trans (map_zero L).symm))
    simpa using congrArg Prod.snd (hLi ((Prod.ext h3 h1 : L (0, 1) = 0).trans (map_zero L).symm))
  -- the coordinates as a map of the whole space
  let χ : ContDiffBump (0 : ℂ × ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let P (p : ℂ × ℂ) : ℂ × ℂ := χ p • p
  have hP : ContDiff ℝ ∞ P := χ.contDiff.smul contDiff_id
  have hP2 (p : ℂ × ℂ) : P p ∈ ball (0 : ℂ × ℂ) 2 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hp : ‖p‖ < 2
    · exact (mul_le_of_le_one_left (norm_nonneg p) χ.le_one).trans_lt hp
    · rw [χ.zero_of_le_dist (by simpa using hp)]
      simp
  have hP1 (p : ℂ × ℂ) (hp : ‖p‖ ≤ 1) : P p = p := by
    simp [P, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp)]
  have hΨP : ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Ψ ∘ P) :=
    contMDiffOn_univ.1 (hΨ.contMDiffOn.comp hP.contMDiff.contMDiffOn fun p _ => hP2 p)
  have hout {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) {f : X → ℂ × ℂ}
      (hf : Continuous f) (h : ∀ y ∈ S, ‖f y‖ ≤ 1 ∧ (f y).2 ≠ 0) :
      ∀ᶠ n in atTop, ∀ y ∈ S, (Ψ ∘ P) (f y) ∉ smallSet he u v (z n) := by
    obtain ⟨η, hη, hη1⟩ := hS.exists_forall_le' (f := fun y => ‖(f y).2‖)
      (continuous_snd.comp hf).norm.continuousOn fun y hy => norm_pos_iff.2 (h y hy).2
    filter_upwards [hnear (η / 2) (half_pos hη)] with n hn y hy hyZ
    have h1 := hn (P (f y)) (hP2 _) (hv' ▸ hyZ)
    rw [hP1 _ (h y hy).1] at h1
    linarith [hη1 y hy]
  -- the numbers of zeros on discs
  have hd : ∀ᶠ n in atTop, ∃ d, IsDiscCount (smallSet he u v (z n)) d ∧ ∫ x in ball 0 1,
      windingForm (MovingPath.fieldCoordinate he u (fun _ _ => 1) (z n) Ψ q)
        (lineConnection he u (fun t => (z n t).1) Ψ q) (0, x) ![(0, 1), (0, I)] =
          d (fun x => (Ψ ∘ P) (0, x)) ∧ ∀ (D : ℂ → ℝ × Y) (s : ℝ),
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
        (∀ ζ, ‖ζ‖ = 1 → D ζ ∉ smallSet he u v (z n)) →
        (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ‖a c + s * ζ‖ < T.radius ∧ D ζ = T.flatBox ν (c, a c + s * ζ)) →
          HasWinding (fun t => tubeSection he u T ν (z n)
            (c, a c + s * exp (2 * Real.pi * t * I))) 1 (d D) := by
    filter_upwards [hz, hout (isCompact_sphere (0 : ℂ) 1) (f := fun x => (0, x))
      (by fun_prop) fun x hx => by
        have h1 := mem_sphere_zero_iff_norm.1 hx
        exact ⟨by simp [h1], norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)⟩] with n hz h1
    obtain ⟨τ, hτ⟩ := exists_isWindingForm (he := he) (u := u) hdir hn hv hz
    obtain ⟨d, hd, hdτ, hd1⟩ := hτ.exists_isDiscCount hdir hn hv hv1 hz
    refine ⟨d, hd, ?_, fun D s hD hDZ hD1 => ?_⟩
    · have h2 := hdτ.eq_integral (fun x => (Ψ ∘ P) (0, x))
        (hΨP.comp (contDiff_const.prodMk contDiff_id).contMDiff)
        fun x hx => h1 x (mem_sphere_zero_iff_norm.2 hx)
      refine (h2.trans (setIntegral_congr_fun measurableSet_ball fun x hx => ?_)).symm
      have hx1 := mem_ball_zero_iff.1 hx
      have hx2 : (0, x) ∈ ball (0 : ℂ × ℂ) 2 := by simpa using hx1.trans one_lt_two
      have h3 : HasFDerivAt (𝕜 := ℝ) (fun x : ℂ => ((0 : ℂ), x)) _ x :=
        (hasFDerivAt_const 0 x).prodMk (hasFDerivAt_id x)
      have h4 := discDensity_comp (τ := τ) (Φ := Ψ) (Ψ := fun x => (0, x)) (z := x)
        ((hΨ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hx2)).of_le (by simp))
        h3.differentiableAt
      rw [hτ Ψ q (ball 0 2) isOpen_ball hΨ.contMDiffOn hq (hv' ▸ hq1) _ hx2, h3.fderiv] at h4
      change discDensity τ (fun x => (Ψ ∘ P) (0, x)) x = _
      refine (discDensity_congr ?_).trans (h4.trans ?_)
      · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        rw [Function.comp_apply, hP1 _ (by simpa using (mem_ball_zero_iff.1 hy).le)]
      · rw [windingForm_congr (w' := MovingPath.fieldCoordinate he u (fun _ _ => 1) (z n) Ψ q)
          ?_ .rfl]
        · rfl
        · filter_upwards [isOpen_ball.mem_nhds hx2] with p hp
          rw [MovingPath.fieldCoordinate_eq (v := fun _ => v) hn (hv1 _) (hv' ▸ (hq1 p hp).2)]
          simp
          rfl
    · have h2 := hd1 D (orbitSpinor 1) hD hDZ fun ζ hζ => ?_
      · have h3 (t : ℝ) : ‖exp (2 * Real.pi * t * I)‖ ≤ 1 := by
          exact_mod_cast (norm_exp_ofReal_mul_I (2 * Real.pi * t)).le
        simp only [(hD1 _ (h3 _)).2] at h2
        rw [hv'] at h2
        exact h2
      · obtain ⟨h3, h4⟩ := hD1 ζ hζ
        have h5 := (LinearTube.norm_exp_mul_snd ν (c, a c + s * ζ)).trans_lt h3
        rw [h4, LinearTube.flatBox, hT.direction_eq (_, _) h5, hv']
        exact alphaPart_ne_zero_of_near (by simp) (by simp) (by simp) (by simp [norm_orbitSpinor])
          (imQ_mul_orbitSpinor 1) (by simp) (by simp)
  obtain ⟨d, hd⟩ := hd.choice
  -- the disc in the tube
  let G (x : ℂ) : ℂ × ℂ := Θ (c, a c + x)
  have hG : HasDerivAt G (L (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun x => (c, a c + x)) 0 (by simpa using hΘd.hasFDerivAt)
      ((hasDerivAt_const _ c).prodMk ((hasDerivAt_id (0 : ℂ)).const_add (a c)))
  have hG0 : G 0 = 0 := by simp [G, hΘ0]
  have hw := normSq_pos.2 hL0
  rw [normSq_apply] at hw
  have h1 := eventually_eq_sign_mul (c := fun n G => d n fun x => (Ψ ∘ P) (G x)) one_pos
    (fun H hH h2 => ?_) (fun G hG h2 => ?_) (hG.hasFDerivAt.restrictScalars ℝ) (by simp [hG0])
    (by simp [hG0]) (by simpa using hw.ne')
  · have h2 : ContinuousAt (fun x : ℂ => (c, a c + x)) 0 := by fun_prop
    have h3 : Tendsto (fun x : ℂ => (c, a c + x)) (𝓝 0) (𝓝 (c, a c)) := by simpa using h2.tendsto
    have h4 : ∀ᶠ x : ℂ in 𝓝 0, ‖G x‖ < 1 ∧ ‖a c + x‖ < T.radius :=
      (hG.continuousAt.norm.eventually_lt_const (by simp [hG0])).and
        ((continuous_snd.tendsto _).comp h3 |>.norm.eventually_lt_const hac)
    obtain ⟨η, hη, hη1⟩ := Metric.eventually_nhds_iff_ball.1
      (((h3.eventually hΘ).and (h3.eventually hZ)).and h4)
    obtain ⟨g, hg, hg2, hg1⟩ := exists_contDiff_eventuallyEq_id
      (isOpen_ball (x := (0 : ℂ)) (ε := 2)) (closedBall_subset_ball one_lt_two)
    have hg1' (x : ℂ) (hx : ‖x‖ ≤ 1) : g x = x := (hg1 x hx).self_of_nhds
    filter_upwards [h1, Ioo_mem_nhdsGT (half_pos hη)] with s h5 hs
    have h6 (x : ℂ) := hη1 (s * g x) (mem_ball_zero_iff.2 (by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1.le]
      nlinarith [mem_ball_zero_iff.1 (hg2 x), hs.1, hs.2, norm_nonneg (g x)]))
    have h7 : ContDiff ℝ ∞ fun x => G (s * g x) := contDiff_iff_contDiffAt.2 fun x =>
      ContDiffAt.comp x (h6 x).1.1.1 (contDiff_const.prodMk
        (contDiff_const.add (contDiff_const.mul hg))).contDiffAt
    have h8 (x : ℂ) (hx : x ∈ sphere (0 : ℂ) 1) : (G (s * g x)).2 ≠ 0 := fun h8 => by
      rw [mem_sphere_zero_iff_norm] at hx
      obtain ⟨⟨⟨-, h9, h10, -⟩, h11⟩, -⟩ := h6 x
      have h12 := h11.1 (h10 ▸ (hΨ.mem_iff _ h9).2 h8)
      simp [hg1' x hx.le, hs.1.ne', norm_ne_zero_iff.1 (hx ▸ one_ne_zero)] at h12
    filter_upwards [hd, h5 _ h7 fun x hx => by rw [hg1' x hx.le],
      hout (isCompact_sphere (0 : ℂ) 1) h7.continuous fun x hx => ⟨(h6 x).2.1.le, h8 x hx⟩]
      with n hd h9 h10
    have h11 := hd.2.2 (fun x => (Ψ ∘ P) (G (s * g x))) s (hΨP.comp h7.contMDiff)
      (fun x hx => h10 x (mem_sphere_zero_iff_norm.2 hx)) fun x hx => by
        obtain ⟨⟨⟨-, -, h11, -⟩, -⟩, h12, h13⟩ := h6 x
        rw [hg1' x hx] at h11 h12 h13 ⊢
        exact ⟨h13, by rw [Function.comp_apply, hP1 _ h12.le, ← h11]⟩
    rw [h9, sign_pos (by simpa using hw)] at h11
    exact ⟨_, hd.2.1, by simpa only [ofReal_one, one_mul, SignType.coe_one] using h11⟩
  · filter_upwards [hd, hout (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)) hH.continuous
      fun y hy => h2 y.1 hy.1 y.2 (mem_sphere_zero_iff_norm.1 hy.2)] with n hd h3
    exact hd.1.eq_of_homotopy (fun y => (Ψ ∘ P) (H y)) (hΨP.comp hH.contMDiff)
      fun t ht z hz => h3 (t, z) ⟨ht, mem_sphere_zero_iff_norm.2 hz⟩
  · filter_upwards [hd, hout (isCompact_sphere (0 : ℂ) 1) hG.continuous
      fun y hy => h2 y (mem_sphere_zero_iff_norm.1 hy)] with n hd h3
    exact hd.1.eq_neg (fun y => (Ψ ∘ P) (G y)) (hΨP.comp hG.contMDiff)
      fun z hz => h3 z (mem_sphere_zero_iff_norm.2 hz)

end SeibergWitten.VortexPosition
