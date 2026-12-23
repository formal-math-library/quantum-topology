/-
Solutions of the Seiberg-Witten equations near elliptic orbits are holomorphic up to small errors.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatLine
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeBeta
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeCurvature

/-!
# Solutions in flat tubes

In the flat coordinates of a tube the first part of a solution of the Seiberg-Witten equations is a
section of a line bundle that is holomorphic up to an exponentially small error.

## Main results

* `SeibergWitten.VortexPosition.isFlatSection`: solutions of the expected size in the tube.
* `SeibergWitten.VortexPosition.exists_isFlatSection`: solutions whose zeros have bounded mass.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Manifold Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (orbitSpinor)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexPosition

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {T : LinearTube e} (hT : T.IsAdapted he u v b) {ν : ℝ}

include hn hv1 hT in
/-- Points of the tube near a point in flat coordinates. -/
theorem le_norm_sq_alphaPath_of_flatBox {z : ℝ → MonopoleFloer.Field Y} {d ε : ℝ}
    (hdT : d + ε < T.radius) {c : ℂ} (hc : ∀ c' ∈ ball c ε, ∀ x : ℂ, d / 2 - ε ≤ ‖x‖ →
      ‖x‖ ≤ d + ε → 3 / 4 ≤ ‖lineCoordinate he u v z (T.flatBox ν) (fun _ => orbitSpinor 1)
        (c', x)‖ ^ 2) {x : ℂ} (hx : d / 2 ≤ ‖x‖) (hxd : ‖x‖ ≤ d) {s : ℝ} (hs : |s - c.re| < ε / 2)
    {q : ℝ × ℂ} (hq : q ∈ ball (c.im, exp (ν * c.im * I) * x) (ε / 2)) :
    3 / 4 ≤ ‖alphaPath he u v z s (T q)‖ ^ 2 := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hq
  have h1 : ‖exp (-(ν * q.1 * I)) * q.2‖ = ‖q.2‖ := by
    rw [norm_mul, ← ofReal_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
  have h2 := LinearTube.norm_exp_mul_snd ν (c, x)
  have h3 := abs_lt.1 ((abs_norm_sub_norm_le q.2 (exp (ν * c.im * I) * x)).trans_lt
    ((dist_eq_norm _ _).symm.trans_lt hq.2))
  dsimp only at h2
  have hε : 0 < ε := by linarith [abs_nonneg (s - c.re)]
  have h4 := hc ⟨s, q.1⟩ ?_ (exp (-(ν * q.1 * I)) * q.2) (by linarith) (by linarith)
  · have h5 : T.flatBox ν (⟨s, q.1⟩, exp (-(ν * q.1 * I)) * q.2) = (s, T q) := by
      simp [LinearTube.flatBox, ← mul_assoc, ← exp_add]
    rwa [norm_lineCoordinate_flatBox hn hv1 hT z (by simp only [h1]; linarith), h5] at h4
  · rw [mem_ball, dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h5 := hq.1
    rw [Real.dist_eq] at h5
    simp only [sub_re, sub_im]
    linarith

variable [CompactSpace Y] [T2Space Y] (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hdir hn hv hv1 hT hν in
/-- A solution of the expected size in a flat tube is holomorphic up to exponentially small
errors. -/
theorem isFlatSection {K K₁ K₂ K₃ d r : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hK : 5 + (2 * K₁ + 384 * (16 * K₁) * K₁ ^ 4) + K₂ + 16 * K₃ ≤ K) (hr : K ≤ r)
    (hdT : d ≤ T.radius) {z : ℝ → MonopoleFloer.Field Y}
    (hz : ∀ s (p : ℝ × ℂ), ‖p.2‖ < d →
      IsPathAt he u v b r z s (T p) ∧ ‖(z s).2 (T p)‖ ^ 2 ≤ 2 ∧
      ‖betaPath he u v z s (T p)‖ + gradientNorm he u (fun t => (z t).1) (betaPath he u v z) s
        (T p) ≤ K₁ * Real.exp (-(√r / K₁)) ∧
      ‖imQ (antiSelfDual he u (fun t => (z t).1) s (T p))‖ ≤
        r * (1 - ‖alphaPath he u v z s (T p)‖ ^ 2) + K₂) {D : Set ℂ} {m : ℕ}
    (hD : ∀ c ∈ D, (∀ x : ℂ, d / 2 ≤ ‖x‖ → ‖x‖ < d →
        3 / 4 ≤ ‖lineCoordinate he u v z (T.flatBox ν) (fun _ => orbitSpinor 1) (c, x)‖ ^ 2 ∧
        gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) (T.flatBox ν (c, x)).1
          (T.flatBox ν (c, x)).2 ≤ K₃) ∧
      HasWinding (fun t => lineCoordinate he u v z (T.flatBox ν) (fun _ => orbitSpinor 1)
        (c, 3 / 4 * d * exp (2 * Real.pi * t * I))) 1 m) :
    IsFlatSection K r (Real.exp (-(√r / K))) d m D
      (lineCoordinate he u v z (T.flatBox ν) fun _ => orbitSpinor 1)
      (lineConnection he u (fun t => (z t).1) (T.flatBox ν) fun _ => orbitSpinor 1) := by
  obtain ⟨k1, k2⟩ : 2 * K₁ + 384 * (16 * K₁) * K₁ ^ 4 ≤ K ∧ 5 + K₂ ≤ K := by
    have e1 : 0 ≤ 384 * (16 * K₁) * K₁ ^ 4 := by positivity
    constructor <;> linarith
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hη := mul_exp_le_exp (C := 16 * K₁) (by positivity) hK₁ k1 hr
  set η := Real.exp (-(√r / K))
  set w := lineCoordinate he u v z (T.flatBox ν) fun _ => orbitSpinor 1
  set A := lineConnection he u (fun t => (z t).1) (T.flatBox ν) fun _ => orbitSpinor 1
  have hV : IsOpen {c : ℂ × ℂ | ‖c.2‖ < T.radius} := isOpen_lt continuous_snd.norm continuous_const
  have hU (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) : ‖p.2‖ < d := mem_ball_zero_iff.1 hp.2
  have hUV (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) : ‖p.2‖ < T.radius := (hU p hp).trans_le hdT
  have hp' (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) := hz (T.flatBox ν p).1
    (p.1.im, exp (ν * p.1.im * I) * p.2) ((LinearTube.norm_exp_mul_snd ν p).trans_lt (hU p hp))
  have hα (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) :
      ‖alphaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2‖ ≤ 2 := by
    have e1 := (hp' p hp).2.1
    rw [norm_sq_spinor_eq hn hv1] at e1
    change ‖alphaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2‖ ^ 2 + _ ≤ _ at e1
    nlinarith [norm_nonneg (alphaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2),
      sq_nonneg ‖betaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2‖]
  have hF (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) :
      (∀ x y, |connectionCurvature A p x y| ≤ K * r * ‖x‖ * ‖y‖) ∧
      (∀ x, connectionCurvature A p x (I • x) ≤ K * ‖x‖ ^ 2) ∧
      ∀ x y, |connectionCurvature A p (I • x) (I • y) - connectionCurvature A p x y| ≤
        η * ‖x‖ * ‖y‖ := by
    have hpV := hUV p hp
    have hq := (LinearTube.norm_exp_mul_snd ν p).trans_lt hpV
    obtain ⟨q1, q2, q3, q4⟩ := hp' p hp
    change IsPathAt he u v b r z (T.flatBox ν p).1 (T.flatBox ν p).2 at q1
    change ‖(z (T.flatBox ν p).1).2 (T.flatBox ν p).2‖ ^ 2 ≤ 2 at q2
    change ‖betaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2‖ + _ ≤ _ at q3
    change ‖imQ (antiSelfDual he u (fun t => (z t).1) (T.flatBox ν p).1 (T.flatBox ν p).2)‖ ≤
      r * (1 - ‖alphaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2‖ ^ 2) + K₂ at q4
    obtain ⟨P, hP, p1, p2, p3⟩ := selfDual_le hn hv1 hr0.le q1 (hT.perturbation_eq _ hq)
    have e1 (x y : ℂ × ℂ) := LinearTube.connectionCurvature_flatBox hν hpV hT hdir hn
      (a := fun t => (z t).1) q1.smooth.1 x y
    rw [← hP] at e1
    have e3 (x y : ℂ × ℂ) : |connectionCurvature A p x y -
        (⟪P, boxQuaternion he (T.flatBox ν) p y * star (boxQuaternion he (T.flatBox ν) p x)⟫ +
          ⟪imQ (antiSelfDual he u (fun t => (z t).1) (T.flatBox ν p).1 (T.flatBox ν p).2),
            star (boxQuaternion he (T.flatBox ν) p x) * boxQuaternion he (T.flatBox ν) p y⟫) / 4| ≤
        0 * ‖x‖ * ‖y‖ := by
      rw [e1]
      simp
    have e4 := LinearTube.norm_boxQuaternion_flatBox_le (he := he) hν hpV
    have e5 (x : ℂ × ℂ) :
        boxQuaternion he (T.flatBox ν) p ((I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) x) =
          imQ (v (T.flatBox ν p).2) * boxQuaternion he (T.flatBox ν) p x :=
      (LinearTube.boxQuaternion_flatBox_I_smul hν hpV x).trans
        (congrArg (imQ · * _) (hT.field_eq _ hq).symm)
    have e6 (x : ℂ × ℂ) : ‖(I • ContinuousLinearMap.id ℝ (ℂ × ℂ)) x‖ ≤ 2 * ‖x‖ := by
      change ‖I • x‖ ≤ _
      rw [norm_smul, norm_I]
      linarith [norm_nonneg x]
    refine ⟨fun x y => (abs_form_le e3 e4 x y).trans ?_,
      fun x => (form_le (hv1 _) e3 e4 le_rfl e5 e6 hK₂ ?_ x).trans ?_,
      fun x y => (abs_form_sub_le (hv1 _) e3 e4 le_rfl e5 e6 (p2.trans ?_) x y).trans
        (?_ : (8 * K₁ * r * Real.exp (-(√r / K₁)) * 2 ^ 2 / 4 + 5 * 0) * ‖x‖ * ‖y‖ ≤ _)⟩
    · have f1 : r * (‖(z (T.flatBox ν p).1).2 (T.flatBox ν p).2‖ ^ 2 + 1) ≤ r * (2 + 1) := by gcongr
      have f2 : r * (1 - ‖alphaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2‖ ^ 2) ≤ r * 1 := by
        gcongr
        linarith [sq_nonneg ‖alphaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2‖]
      have f3 : K₂ ≤ K₂ * r := le_mul_of_one_le_right hK₂ hr1
      have f4 : (5 + K₂) * r ≤ K * r := by gcongr
      gcongr
      linarith
    · exact (add_le_add p3 q4).trans_eq (by ring)
    · gcongr
      linarith
    · have f1 : ‖betaPath he u v z (T.flatBox ν p).1 (T.flatBox ν p).2‖ ≤
          K₁ * Real.exp (-(√r / K₁)) :=
        (le_add_of_nonneg_right (gradientNorm_nonneg _ _)).trans q3
      calc _ ≤ 4 * r * (2 * (K₁ * Real.exp (-(√r / K₁)))) := by gcongr; exact hα _ hp
        _ = _ := by ring
    · gcongr
      have f1 : 0 ≤ K₁ * r * Real.exp (-(√r / K₁)) := by positivity
      linarith
  have hwA (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) :=
    norm_covariantDeriv_flatBox_le hdir hn hv hv1 hT hν (hUV p hp) (hp' p hp).1
  exact {
    contDiffOn := fun p hp => (contDiffOn_lineCoordinate hdir (T.contMDiffOn_flatBox ν)
      contDiffOn_const hv (hp' p hp).1.smooth).mono hUV p hp
    contDiffOn_form := fun p hp => (contDiffOn_lineConnection (a := fun t => (z t).1) hdir hV
      (T.contMDiffOn_flatBox ν) contDiffOn_const (hp' p hp).1.smooth.1).mono hUV p hp
    norm_le := fun p hp => (norm_lineCoordinate_flatBox hn hv1 hT z (hUV p hp)).trans_le (hα p hp)
    norm_sub_le := fun p hp x => by
      refine (hwA p hp x).2.trans ?_
      gcongr
      have e1 : 16 * K₁ * 1 * Real.exp (-(√r / K₁)) ≤ 16 * K₁ * r * Real.exp (-(√r / K₁)) := by
        gcongr
      have e2 := (le_add_of_nonneg_left (norm_nonneg _)).trans (hp' p hp).2.2.1
      change gradientNorm he u _ _ (T.flatBox ν p).1 (T.flatBox ν p).2 ≤ _ at e2
      linarith
    abs_curvature_le := fun p hp => (hF p hp).1
    curvature_le := fun p hp => (hF p hp).2.1
    abs_curvature_sub_le := fun p hp => (hF p hp).2.2
    le_norm_sq := fun p hp hpd => ((hD p.1 hp.1).1 p.2 hpd (hU p hp)).1
    norm_covariantDeriv_le := fun p hp hpd x => by
      refine (hwA p hp x).1.trans ?_
      gcongr
      have e1 : 0 ≤ 384 * (16 * K₁) * K₁ ^ 4 := by positivity
      linarith [((hD p.1 hp.1).1 p.2 hpd (hU p hp)).2]
    hasWinding := fun c hc => (hD c hc).2 }

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {T : LinearTube e} (hT : T.IsAdapted he u v b) {ν : ℝ}
  [CompactSpace Y] [T2Space Y] (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)
  [MeasurableSpace Y] [BorelSpace Y]

include hdir hn hv hv1 hb hT hν in
/-- **Solutions in flat tubes** are holomorphic up to exponentially small errors. -/
theorem exists_isFlatSection (E : ℝ) {d ε : ℝ} (hε : 0 < ε) (hdT : d + ε < T.radius) :
    ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z, IsThickPath he u v b E r z →
      let w := lineCoordinate he u v z (T.flatBox ν) fun _ => orbitSpinor 1
      let A := lineConnection he u (fun t => (z t).1) (T.flatBox ν) fun _ => orbitSpinor 1
      ∀ (D : Set ℂ) (m : ℕ), (∀ c ∈ D, (∀ c' ∈ ball c ε, ∀ x : ℂ, d / 2 - ε ≤ ‖x‖ → ‖x‖ ≤ d + ε →
          3 / 4 ≤ ‖w (c', x)‖ ^ 2) ∧
        HasWinding (fun t => w (c, 3 / 4 * d * exp (2 * Real.pi * t * I))) 1 m) →
      IsFlatSection K r (Real.exp (-(√r / K))) d m D w A := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_tube_betaPath_le hdir hn hv hv1 hb hT hν E (d := d) (by linarith)
  obtain ⟨K₂, hK₂, h2⟩ :=
    exists_tube_norm_antiSelfDual_le hdir hn hv hv1 hb hT hν E (d := d) (by linarith)
  obtain ⟨K₃, hK₃, h3⟩ := exists_gradientNorm_alphaPath_le hdir hn hv hv1 hb E
  obtain ⟨K₄, hK₄, h4⟩ :=
    exists_tube_one_sub_le hdir hn hv hv1 hb T (d := d) (half_pos hε) (by linarith)
  have h5 : 0 ≤ 384 * (16 * K₁) * K₁ ^ 4 := by positivity
  have h6 : 0 ≤ 16 * (1 + K₃ * (K₄ + K₃)) := by positivity
  refine ⟨5 + (2 * K₁ + 384 * (16 * K₁) * K₁ ^ 4) + K₂ + 16 * (1 + K₃ * (K₄ + K₃)) + K₁ + K₃ + K₄,
    by linarith, fun r hr z hz => ?_⟩
  intro w A D m hD
  obtain ⟨B, hB⟩ := hz.exists_le
  refine isFlatSection (K₃ := 1 + K₃ * (K₄ + K₃)) hdir hn hv hv1 hT hν hK₁ hK₂.le (by positivity)
    (by linarith) hr
    (by linarith) (fun s p hp => ⟨hz.isPathAt _ _, (h3 r (by linarith) z hz _ _).1,
      h1 r (by linarith) z hz s p hp.le, h2 r (by linarith) z hz s p hp.le⟩)
    fun c hc => ⟨fun x hx hxd => ⟨(hD c hc).1 c (mem_ball_self hε) x (by linarith) (by linarith),
      ?_⟩, (hD c hc).2⟩
  have e1 := h4 r (by linarith) z B hz.toIsPath (fun t y => (hB t y).1) (T.flatBox ν (c, x)).1
    (c.im, exp (ν * c.im * I) * x) ((LinearTube.norm_exp_mul_snd ν (c, x)).trans_le hxd.le)
    fun s' q hs' hq => by
      linarith [le_norm_sq_alphaPath_of_flatBox hn hv1 hT hdT (hD c hc).1 hx hxd.le hs' hq]
  have e2 := (h3 r (by linarith) z hz (T.flatBox ν (c, x)).1 (T.flatBox ν (c, x)).2).2
  have e3 : r * (1 - ‖alphaPath he u v z (T.flatBox ν (c, x)).1 (T.flatBox ν (c, x)).2‖ ^ 2) ≤
      K₄ := by
    rwa [le_div_iff₀ (by linarith), mul_comm] at e1
  have e4 := e2.trans (mul_le_mul_of_nonneg_left (add_le_add_left e3 K₃) hK₃.le)
  nlinarith [sq_nonneg (gradientNorm he u (fun t => (z t).1) (alphaPath he u v z)
    (T.flatBox ν (c, x)).1 (T.flatBox ν (c, x)).2 - 1)]

end SeibergWitten.VortexPosition
