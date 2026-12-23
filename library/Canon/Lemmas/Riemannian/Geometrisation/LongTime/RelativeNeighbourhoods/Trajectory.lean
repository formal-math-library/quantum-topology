/-
Distances between trajectories of bounded curvature.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallDistortion
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.CapAvoidance
import Canon.Lemmas.Riemannian.HamiltonIvey.Consequences
import Canon.Lemmas.Riemannian.Surgery.Existence.SpatialControl
import Canon.Lemmas.Riemannian.Surgery.Existence.SurgerySpacing
import Canon.Lemmas.Riemannian.Surgery.Existence.Trajectory
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatio

/-!
# Distances between two trajectories

Let the scalar curvature be at most `Q` near one trajectory and satisfy `|dR|² ≤ C R³` above `Q` in
a window about it, and let a second trajectory have `R ≤ Q` and end at distance less than `d` from
the first.  By pinching the Ricci tensor is then at most a multiple of `Q` near both trajectories,
so backwards in time their distance grows at most at the rate `K √Q`, across surgeries too.  No
bound along the second trajectory beyond that of its own curvature is needed, and only the first is
asked to avoid the caps: at a surgery the other pays `O(h)`, and surgeries are `1 / (326 Θ)` apart.

* `Riemannian.HamiltonIvey.IsPinched.ricciTensor_le_of_scal_le`: the bound of the Ricci tensor.
* `Riemannian.Surgery.mem_ball_of_window`: one stage.
* `Riemannian.Surgery.History.exists_forallBack_of_ball`: along a history.

Route: distance distortion with the radius `1 / ((2 √C + 2) √Q)`, the bound of the curvature near
the second point from the gradient bound inside the window (Perelman I.8.3).
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]

/-- **The Ricci tensor of a pinched metric from above.** Where `R ≤ 4 Q` and `1 ≤ Q (1 + t)`, a
metric pinched at time `t` has `Ric ≤ 3 (48 + 6 e⁴) Q`. -/
theorem HamiltonIvey.IsPinched.ricciTensor_le_of_scal_le
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {t Q : ℝ} (h : HamiltonIvey.IsPinched g t) (ht : 0 ≤ t) (hQ : 1 ≤ Q * (1 + t)) {z : M}
    (hR : Global.scal g z ≤ 4 * Q) (v : TangentSpace (𝓡 3) z) :
    ricciTensor g z v v ≤ 3 * (48 + 6 * Real.exp 4) * Q * g.inner z v v := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have hQ' : (1 + t)⁻¹ ≤ Q := by
    rw [inv_le_iff_one_le_mul₀ h1]
    exact hQ
  have hlo : -3 / (1 + t) ≤ Global.scal g z := (h z).1
  have h3 : -3 / (1 + t) = -3 * (1 + t)⁻¹ := div_eq_mul_inv _ _
  have habs : |Global.scal g z| ≤ 4 * Q :=
    abs_le.2 ⟨by linarith [inv_pos.2 h1], hR⟩
  have hn : curvatureNorm g z ≤ (48 + 6 * Real.exp 4) * Q := by
    refine (h.curvatureNorm_le ht z).trans ?_
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hQ' (Real.exp_pos 4).le]
  rw [Global.curvatureNorm_eq_sqrt_derivSq_zero] at hn
  have h' := ricciTensor_le_mul_of_derivSq_le g (le_refl (Global.derivSq g 0 z)) v
  have hv : 0 ≤ g.inner z v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos z v hv).le
  push_cast at h'
  refine h'.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hv
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (by norm_num)

namespace Surgery

/-- The rate at which distances between trajectories with `R ≤ Q` grow backwards, over `√Q`. -/
def trajectoryRate (C : ℝ) : ℝ :=
  4 * (3 / 2 * (48 + 6 * Real.exp 4) / (2 * √C + 2) + (2 * √C + 2))

theorem trajectoryRate_pos (C : ℝ) : 0 < trajectoryRate C := by
  rw [trajectoryRate]
  positivity

/-- **One stage.** Along a pinched flow let `R ≤ Q` within `1 / √Q` of `o` and let `|dR|² ≤ C R³`
hold above `Q` in the window of radius `ρ` about `o` after the initial time. If `R ≤ Q` along `y`
and `y` ends at distance less than `d` from `o`, it starts at distance less than
`d + K √Q (T - a)`, as long as this stays `1 / √Q` away from `ρ`. -/
theorem mem_ball_of_window [T2Space M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {a T : ℝ} (hg : IsRicciFlowOn g (Icc a T)) (ha : 0 ≤ a) (haT : a < T)
    (hpin : ∀ u ∈ Icc a T, HamiltonIvey.IsPinched (g u) u) {C Q d ρ : ℝ} (hC : 0 ≤ C) (hQ : 0 < Q)
    (hQ1 : 1 ≤ Q * (1 + a)) {o y : M}
    (hnear : ∀ u ∈ Icc a T, ∀ z ∈ ball (g u) o (1 / √Q), Global.scal (g u) z ≤ Q)
    (hgrad : ∀ u ∈ Ioc a T, ∀ z ∈ ball (g u) o ρ, Q ≤ Global.scal (g u) z →
      Global.gradInner (g u) (Global.scal (g u)) (Global.scal (g u)) z ≤
        C * Global.scal (g u) z ^ 3)
    (hyQ : ∀ u ∈ Icc a T, Global.scal (g u) y ≤ Q) (hy : y ∈ ball (g T) o d)
    (hd : d + trajectoryRate C * √Q * (T - a) + 1 / √Q ≤ ρ) :
    y ∈ ball (g a) o (d + trajectoryRate C * √Q * (T - a)) := by
  set M₀ := 3 / 2 * (48 + 6 * Real.exp 4) with hM₀
  have hsQ : 0 < √Q := Real.sqrt_pos.2 hQ
  set c₀ := 2 * √C + 2 with hc₀
  have hc₀2 : 2 ≤ c₀ := by rw [hc₀]; linarith [Real.sqrt_nonneg C]
  have hc₀pos : 0 < c₀ := two_pos.trans_le hc₀2
  set r := (c₀ * √Q)⁻¹ with hr_def
  have hr : 0 < r := by positivity
  have hrate : 2 * ((3 : ℕ) - 1 : ℝ) * (M₀ * Q * r + r⁻¹) = trajectoryRate C * √Q := by
    rw [trajectoryRate, hr_def, inv_inv, ← hM₀, ← hc₀]
    have hsq : √Q * √Q = Q := Real.mul_self_sqrt hQ.le
    have e : M₀ * Q * (c₀ * √Q)⁻¹ = M₀ / c₀ * √Q := by
      field_simp
      linear_combination (-M₀) * hsq
    rw [e]
    push_cast
    ring
  have h2r : 2 * r ≤ 1 / √Q := by
    rw [hr_def, one_div, mul_inv, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by
      rw [← div_eq_mul_inv, div_le_one hc₀pos]; exact hc₀2)
  have hsmall : √C * (2 * r) * √Q ≤ 1 := by
    rw [show √C * (2 * r) * √Q = 2 * √C / c₀ by rw [hr_def]; field_simp, div_le_one hc₀pos]
    linarith
  -- a little room
  have hd0 : 0 < d := ENNReal.ofReal_pos.1 (pos_of_gt hy)
  let e : ℝ → M → M → ℝ≥0∞ := fun u p q =>
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨(g u).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) p q
  obtain ⟨d', hyd', hd'⟩ : ∃ d', e T o y < ENNReal.ofReal d' ∧ d' < d := by
    obtain ⟨w, hw, hwd⟩ := exists_between (show e T o y < ENNReal.ofReal d from hy)
    exact ⟨w.toReal, by rwa [ENNReal.ofReal_toReal hwd.ne_top],
      ((ENNReal.toReal_lt_toReal hwd.ne_top ENNReal.ofReal_ne_top).2 hwd).trans_eq
        (ENNReal.toReal_ofReal hd0.le)⟩
  set L := trajectoryRate C * √Q with hL
  have hL0 : 0 ≤ L := (mul_pos (trajectoryRate_pos C) hsQ).le
  set D := d' + L * (T - a)
  have hafter : ∀ a' ∈ Ioo a T, e a' o y ≤ ENNReal.ofReal D := fun a' ha' => by
    have hsub : Icc a' T ⊆ Icc a T := Icc_subset_Icc_left ha'.1.le
    have hLle : L * (T - a') ≤ L * (T - a) := mul_le_mul_of_nonneg_left (by linarith [ha'.1]) hL0
    have hRic : ∀ u ∈ Icc a' T, y ∈ ball (g u) o (ρ - r - r) → ∀ z,
        e u o z ≤ ENNReal.ofReal r ∨ e u y z ≤ ENNReal.ofReal r → ∀ v,
        ricciTensor (g u) z v v ≤ ((3 : ℕ) - 1 : ℝ) * (M₀ * Q) * (g u).inner z v v := by
      intro u hu hyu z hz v
      have huI := hsub hu
      have hu0 : 0 ≤ u := ha.trans huI.1
      rw [show ((3 : ℕ) - 1 : ℝ) * (M₀ * Q) = 3 * (48 + 6 * Real.exp 4) * Q by
        rw [hM₀]; push_cast; ring]
      refine (hpin u huI).ricciTensor_le_of_scal_le hu0 (hQ1.trans (mul_le_mul_of_nonneg_left
        (by linarith [huI.1]) hQ.le)) ?_ v
      have h2 : ENNReal.ofReal r < ENNReal.ofReal (2 * r) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      rcases hz with hz | hz
      · have hzb : z ∈ ball (g u) o (2 * r) := hz.trans_lt h2
        have := hnear u huI z (Surgery.ball_subset_ball h2r hzb)
        linarith
      · refine le_four_mul_of_gradInner_le_on_ball
          ((Global.contMDiff_scal (g := g u)).of_le (by simp)) hC hQ (fun w hw hQw =>
            hgrad u ⟨ha'.1.trans_le hu.1, hu.2⟩ w ?_ hQw) (hyQ u huI) (hz.trans_lt h2) hsmall
        let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
          ⟨(g u).toRiemannianMetric⟩
        have hρ : 0 < ρ - r - r := ENNReal.ofReal_pos.1 (pos_of_gt hyu)
        calc Manifold.riemannianEDist (𝓡 3) o w
            ≤ Manifold.riemannianEDist (𝓡 3) o y + Manifold.riemannianEDist (𝓡 3) y w :=
              Manifold.riemannianEDist_triangle
          _ < ENNReal.ofReal (ρ - r - r) + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hyu hw
          _ = ENNReal.ofReal ρ := by
              rw [← ENNReal.ofReal_add hρ.le (by linarith)]
              ring_nf
    have h := IsRicciFlowOn.mem_ball_add (n := 3) (by norm_num)
      (hg.mono hsub ordConnected_Icc (nontrivial_of_lt (left_mem_Icc.2 ha'.2.le)
        (right_mem_Icc.2 ha'.2.le) ha'.2)) ha'.2.le (C := M₀ * Q) (r := r) (d := d') (ρ := ρ - r)
      (by positivity) hr (by rw [hrate]; linarith) hyd' hRic
    rw [hrate] at h
    refine (le_of_lt h).trans (ENNReal.ofReal_le_ofReal ?_)
    show d' + L * (T - a') ≤ D
    linarith
  obtain ⟨B, hB⟩ := hg.exists_derivSq_zero_le
  have hlim : e a o y ≤ ENNReal.ofReal D := by
    have ht : Tendsto (fun a' => ENNReal.ofReal (Real.exp ((3 : ℕ) * √B * |a - a'|) * max D 0))
        (𝓝[>] a) (𝓝 (ENNReal.ofReal (max D 0))) := by
      have hc : Continuous fun a' : ℝ =>
          ENNReal.ofReal (Real.exp ((3 : ℕ) * √B * |a - a'|) * max D 0) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
    have hD0 : 0 ≤ D := by
      have : 0 < d' := ENNReal.ofReal_pos.1 (pos_of_gt hyd')
      have := mul_nonneg hL0 (sub_nonneg.2 haT.le)
      show 0 ≤ d' + L * (T - a)
      linarith
    rw [max_eq_left hD0] at ht
    refine ge_of_tendsto ht (eventually_of_mem (Ioo_mem_nhdsGT haT) fun a' ha' => ?_)
    refine (hg.riemannianEDist_le_exp_mul hB ⟨ha'.1.le, ha'.2.le⟩ (left_mem_Icc.2 haT.le) o y).trans
      ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' le_rfl (hafter a' ha')
  refine hlim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_)
  · linarith [mul_nonneg hL0 (sub_nonneg.2 haT.le)]
  · show d' + L * (T - a) < d + L * (T - a)
    linarith

universe u

/-- **Distances between trajectories.** For small surgery quality let, in a history, the trajectory
of `o` back to the time `s` avoid the caps and have `R ≤ Q₀` within `1 / √Q₀`, let `|dR|² ≤ C R³`
hold above `Q ≥ Q₀` in the window of radius `ρ` about it, and let the trajectory of `y` exist back
to `s` with `R ≤ Q`. If `y` ends at distance less than `d` from `o`, every property that holds
within `d + K √Q (finish - s) + M h (326 Θ (finish - s) + 2)` of the trajectory of `o` holds along
that of `y`: besides the distortion, each surgery costs at most `M h`, and nothing where the
trajectory of `y` avoids the caps too. -/
theorem History.exists_forallBack_of_ball :
    ∃ δ₀ > (0 : ℝ), ∃ Mc ≥ (0 : ℝ), ∀ C ≥ (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ P : SurgeryParams, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h → Real.exp 4 ≤ P.Θ →
      ∀ {S : Stage.{u}} (H : History S), H.IsBubblingOff P →
      ∀ {Q₀ Q d ρ s : ℝ} {o y : S.space.carrier}, 0 < Q₀ → Q₀ ≤ Q → 0 ≤ s → 1 ≤ Q * (1 + s) →
        s ≤ S.finish →
        H.ForallBack (fun A u x => (∀ z ∈ ball (A.metric u) x (1 / √Q₀),
            Global.scal (A.metric u) z ≤ Q₀) ∧ AvoidsCaps P A u x ∧
          (A.start < u → ∀ z ∈ ball (A.metric u) x ρ, Q ≤ Global.scal (A.metric u) z →
            Global.gradInner (A.metric u) (Global.scal (A.metric u)) (Global.scal (A.metric u)) z ≤
              C * Global.scal (A.metric u) z ^ 3)) s o →
        H.ScalLEBack s (fun _ => Q) y → y ∈ ball (S.metric S.finish) o d →
        ∀ m : ℝ, (m = Mc * P.h ∨ m = 0 ∧ H.ForallBack (AvoidsCaps P) s y) →
        d + K * √Q * (S.finish - s) + m * (326 * P.Θ * (S.finish - s) + 2) + 1 / √Q ≤ ρ →
        ∀ q : ∀ A : Stage.{u}, ℝ → A.space.carrier → Prop,
          H.ForallBack (fun A u x => ∀ z ∈ ball (A.metric u) x
            (d + K * √Q * (S.finish - s) + m * (326 * P.Θ * (S.finish - s) + 2)),
            q A u z) s o →
          H.ForallBack q s y := by
  obtain ⟨δ₁, hδ₁, Mc, hMc, hadd⟩ := exists_mem_ball_old_add.{u}
  obtain ⟨δ₂, hδ₂, hfree⟩ := exists_mem_ball_old.{u}
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Mc, hMc, fun C hC => ⟨trajectoryRate C, trajectoryRate_pos C,
    fun P hδ hδle hh hΘ S H hH Q₀ Q d ρ s o y hQ₀ hle hs hQ1 hsS hwin hy hyd m hm hd q hq => ?_⟩⟩
  simp only [le_min_iff] at hδle
  set L := trajectoryRate C
  have hL : 0 < L := trajectoryRate_pos C
  have hQ : 0 < Q := hQ₀.trans_le hle
  have hΘ0 : 0 < P.Θ := (Real.exp_pos 4).trans_le hΘ
  have hMh : 0 ≤ m := by
    rcases hm with rfl | ⟨rfl, -⟩
    exacts [mul_nonneg hMc hh.le, le_rfl]
  -- one stage
  have key : ∀ {A : Stage.{u}}, A.IsValid P → ∀ {d a : ℝ} {o y : A.space.carrier}, s ≤ a →
      A.start ≤ a →
      (∀ u ∈ Icc a A.finish, (∀ z ∈ ball (A.metric u) o (1 / √Q₀),
          Global.scal (A.metric u) z ≤ Q₀) ∧ AvoidsCaps P A u o ∧
        (A.start < u → ∀ z ∈ ball (A.metric u) o ρ, Q ≤ Global.scal (A.metric u) z →
          Global.gradInner (A.metric u) (Global.scal (A.metric u)) (Global.scal (A.metric u)) z ≤
            C * Global.scal (A.metric u) z ^ 3)) →
      (∀ u ∈ Icc a A.finish, Global.scal (A.metric u) y ≤ Q) →
      y ∈ ball (A.metric A.finish) o d → d + L * √Q * (A.finish - a) + 1 / √Q ≤ ρ →
      ∀ u ∈ Icc a A.finish, y ∈ ball (A.metric u) o (d + L * √Q * (A.finish - u)) := by
    intro A hA d a o y hsa hAa hwin hyQ hy hd u hu
    rcases hu.2.eq_or_lt with h | h
    · subst h
      simpa using hy
    have hLle : L * √Q * (A.finish - u) ≤ L * √Q * (A.finish - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hu.1]) (by positivity)
    have hrad : 1 / √Q ≤ 1 / √Q₀ :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hQ₀) (Real.sqrt_le_sqrt hle)
    have hsub : Icc u A.finish ⊆ Icc a A.finish := Icc_subset_Icc_left hu.1
    exact mem_ball_of_window (A.flow.mono (hsub.trans (Icc_subset_Icc_left hAa)) ordConnected_Icc
        (nontrivial_of_lt (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h))
      (hs.trans (hsa.trans hu.1)) h
      (fun w hw => hA.pinched w ⟨hAa.trans (hsub hw).1, (hsub hw).2⟩) hC hQ
      (hQ1.trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hQ.le))
      (fun w hw z hz => ((hwin w (hsub hw)).1 z (ball_subset_ball hrad hz)).trans hle)
      (fun w hw => (hwin w (hsub (Ioc_subset_Icc_self hw))).2.2
        (hAa.trans_lt (hu.1.trans_lt hw.1)))
      (fun w hw => hyQ w (hsub hw)) hy (by linarith)
  -- at most one surgery more than the spacing allows; two at the end
  suffices main : ∀ {A : Stage.{u}} (H : History A), H.IsBubblingOff P →
      ∀ {d D k : ℝ} {o y : A.space.carrier}, s ≤ A.finish →
        (k = 2 ∨ k = 1 ∧ ∃ x, Global.scal (A.metric A.finish) x = P.Θ) →
        H.ForallBack (fun A u x => (∀ z ∈ ball (A.metric u) x (1 / √Q₀),
            Global.scal (A.metric u) z ≤ Q₀) ∧ AvoidsCaps P A u x ∧
          (A.start < u → ∀ z ∈ ball (A.metric u) x ρ, Q ≤ Global.scal (A.metric u) z →
            Global.gradInner (A.metric u) (Global.scal (A.metric u)) (Global.scal (A.metric u)) z ≤
              C * Global.scal (A.metric u) z ^ 3)) s o →
        H.ScalLEBack s (fun _ => Q) y → (m = Mc * P.h ∨ m = 0 ∧ H.ForallBack (AvoidsCaps P) s y) →
        y ∈ ball (A.metric A.finish) o d →
        d + L * √Q * (A.finish - s) + m * (326 * P.Θ * (A.finish - s) + k) ≤ D →
        D + 1 / √Q ≤ ρ → H.ForallBack (fun A u x => ∀ z ∈ ball (A.metric u) x D, q A u z) s o →
        H.ForallBack q s y from
    main H hH hsS (.inl rfl) hwin hy hm hyd le_rfl hd hq
  intro A H
  clear hH hsS hwin hy hyd hd hq hm
  induction H with
  | start S =>
    intro hH d D k o y hsS hk hwin hy hm hyd hD hρ hq
    obtain ⟨hst, hyQ⟩ := hy
    have he : max s S.start = s := max_eq_left hst
    have hk0 : 0 ≤ m * (326 * P.Θ * (S.finish - s) + k) :=
      mul_nonneg hMh (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hsS))
        (by rcases hk with rfl | ⟨rfl, -⟩ <;> norm_num))
    intro t ht
    have hts : L * √Q * (S.finish - t) ≤ L * √Q * (S.finish - s) :=
      mul_le_mul_of_nonneg_left (by linarith [(he ▸ ht).1]) (by positivity)
    exact hq t ht y (Surgery.ball_subset_ball (by linarith) (key hH.2.1 le_rfl hst
      (fun u hu => hwin u (he.symm ▸ hu)) hyQ hyd (by linarith) t (he ▸ ht)))
  | @surgery A H B old ih =>
    intro hH d D k o y hsS hk hwin hy hm hyd hD hρ hq
    obtain ⟨hHA, hsurg, hBv⟩ := hH
    set a := max s B.start
    have hBlt : B.start < B.finish := by
      obtain ⟨t, ht, t', ht', hlt⟩ := B.flow.nontrivial.exists_lt
      exact (ht.1.trans_lt hlt).trans_le ht'.2
    have hk0 : 0 ≤ m * (326 * P.Θ * (B.finish - s) + k) :=
      mul_nonneg hMh (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hsS))
        (by rcases hk with rfl | ⟨rfl, -⟩ <;> norm_num))
    have hmono : ∀ t, s ≤ t → L * √Q * (B.finish - t) ≤ L * √Q * (B.finish - s) := fun t ht =>
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hball := key hBv (le_max_left _ _) (le_max_right _ _) hwin.1 hy.1 hyd
      (by linarith [hmono a (le_max_left _ _)])
    refine ⟨fun t ht => hq.1 t ht y (Surgery.ball_subset_ball
      (by linarith [hmono t ((le_max_left _ _).trans ht.1)]) (hball t ht)), fun hsB hymem => ?_⟩
    have ha : a = B.start := max_eq_right hsB.le
    have hBI : B.start ∈ Icc a B.finish := ⟨ha.le, hBlt.le⟩
    have hyB := (hy.2.resolve_left hsB.not_ge).2
    obtain ⟨ho', hold', hm'⟩ : o ∈ old.source ∧ old y ∈ ball (A.metric A.finish) (old o)
        (d + L * √Q * (B.finish - B.start) + m) ∧
        (m = Mc * P.h ∨ m = 0 ∧ H.ForallBack (AvoidsCaps P) s (old y)) := by
      rcases hm with rfl | ⟨rfl, hyA⟩
      · obtain ⟨h1, h2⟩ := hadd hδ hδle.1 hh hsurg (hwin.1 B.start hBI).2.1 hymem
          (hball B.start hBI)
        exact ⟨h1, h2, .inl rfl⟩
      · obtain ⟨h1, -, h2⟩ := hfree hδ hδle.2 hh hsurg (hwin.1 B.start hBI).2.1 (hyA.1 B.start hBI)
          (hball B.start hBI)
        exact ⟨h1, by rwa [add_zero], .inr ⟨rfl, hyA.2 hsB hymem⟩⟩
    have hspace : 2 ≤ 326 * P.Θ * (B.finish - B.start) + k := by
      rcases hk with rfl | ⟨rfl, htop⟩
      · linarith [mul_nonneg (by positivity : 0 ≤ 326 * P.Θ) (sub_nonneg.2 hBlt.le)]
      · have h := one_le_mul_sub_mul_threshold hBv.start_nonneg B.flow hBv.pinched hΘ hBv.scal_le
          hsurg.scal_le_half htop
        linarith
    have hcost : m * (326 * P.Θ * (A.finish - s) + 1) + m ≤
        m * (326 * P.Θ * (B.finish - s) + k) := by
      rw [← hsurg.time_eq]
      have := mul_le_mul_of_nonneg_left hspace hMh
      linarith
    have hsum : L * √Q * (A.finish - s) + L * √Q * (B.finish - B.start) =
        L * √Q * (B.finish - s) := by
      rw [hsurg.time_eq]
      ring
    exact ih hHA (hsurg.time_eq ▸ hsB.le) (.inr ⟨rfl, hsurg.exists_scal_eq⟩) (hwin.2 hsB ho') hyB
      hm' hold' (by linarith) hρ (hq.2 hsB ho')

end Surgery

end Riemannian

end
