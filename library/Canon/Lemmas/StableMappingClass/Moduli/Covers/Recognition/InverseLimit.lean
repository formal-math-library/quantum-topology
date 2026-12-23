/-
Inverses of functions converging to a function with non-zero derivative.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.LocalCoordinate

/-!
# Inverting a uniform limit

When holomorphic functions `G a` converge uniformly on a disc to `G` with `G' c ≠ 0`, eventually
they are injective on a fixed smaller disc and take there every value which `G` takes near `c`,
at points converging to those of `G`.  So a point of a curve near `C` is recovered from its place
on `C` and the value of the cover.

## Main results

* `StableMappingClass.Moduli.exists_lift_of_tendstoUniformlyOn`
-/

open Set Metric Filter Topology

noncomputable section

namespace StableMappingClass.Moduli

/-- A function with non-zero derivative at a point is uniformly close, relative to the radius, to
its linear part on all small discs about it. -/
lemma eventually_norm_sub_linear_le {G : ℂ → ℂ} {c : ℂ} (hd : DifferentiableAt ℂ G c)
    (h : deriv G c ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ξ ∈ ball (0 : ℂ) ρ,
      ‖G (c + ξ) / deriv G c - (G c / deriv G c + ξ)‖ ≤ ρ / 64 := by
  have hpos : 0 < ‖deriv G c‖ := norm_pos_iff.2 h
  have ho := (hasDerivAt_iff_isLittleO.1 hd.hasDerivAt).def (c := ‖deriv G c‖ / 64) (by positivity)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 ho
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ ξ hξ
  rw [mem_ball_zero_iff] at hξ
  have h1 := hδb (show dist (c + ξ) c < δ by
    rw [dist_eq_norm, add_sub_cancel_left]; linarith [hρ.2])
  simp only [add_sub_cancel_left, smul_eq_mul] at h1
  rw [show G (c + ξ) / deriv G c - (G c / deriv G c + ξ) =
    (G (c + ξ) - G c - ξ * deriv G c) / deriv G c by field_simp; ring, norm_div,
    div_le_iff₀ hpos]
  nlinarith

/-- The right inverse of an injective holomorphic function on a closed disc, chosen in it, is
holomorphic where it lands in the open disc and the derivative does not vanish. -/
lemma differentiableAt_invFunOn {f : ℂ → ℂ} {b u : ℂ} {ρ : ℝ} (hf : DifferentiableOn ℂ f (ball b ρ))
    (hc : ContinuousOn f (closedBall b ρ)) (hinj : InjOn f (closedBall b ρ))
    (hu : u ∈ ball b ρ) (h0 : deriv f u ≠ 0) :
    DifferentiableAt ℂ (Function.invFunOn f (closedBall b ρ)) (f u) := by
  set g := Function.invFunOn f (closedBall b ρ)
  have hfd := hf.differentiableAt (isOpen_ball.mem_nhds hu)
  have himg : f '' closedBall b ρ ∈ 𝓝 (f u) := by
    have h1 : (𝓝 (f u)) ≤ map f (𝓝 u) := by
      refine ((hf.analyticAt (isOpen_ball.mem_nhds hu)).eventually_constant_or_nhds_le_map_nhds
        ).resolve_left fun hev => h0 ?_
      have hev' : f =ᶠ[𝓝 u] fun _ => f u := hev
      rw [hev'.deriv_eq, deriv_const]
    refine h1 ?_
    exact mem_map.2 (mem_of_superset (isOpen_ball.mem_nhds hu) fun x hx =>
      mem_image_of_mem f (ball_subset_closedBall hx))
  have hleft : ∀ x ∈ closedBall b ρ, g (f x) = x := fun x hx =>
    hinj.leftInvOn_invFunOn hx
  have hgc : ContinuousAt g (f u) := by
    have hcont : ContinuousOn g (f '' closedBall b ρ) := by
      refine continuousOn_iff_isClosed.2 fun s hs => ⟨f '' (s ∩ closedBall b ρ), ?_, ?_⟩
      · exact (((isCompact_closedBall b ρ).inter_left hs).image_of_continuousOn
          (hc.mono inter_subset_right)).isClosed
      · ext y
        constructor
        · rintro ⟨hy, x, hx, rfl⟩
          exact ⟨⟨x, ⟨by simpa [hleft x hx] using hy, hx⟩, rfl⟩, x, hx, rfl⟩
        · rintro ⟨⟨x, ⟨hxs, hx⟩, rfl⟩, hy⟩
          exact ⟨by simpa [hleft x hx] using hxs, hy⟩
    exact hcont.continuousAt himg
  have hd' : HasDerivAt f (deriv f u) (g (f u)) := by
    rw [hleft u (ball_subset_closedBall hu)]
    exact hfd.hasDerivAt
  refine (HasDerivAt.of_local_left_inverse hgc hd' h0 ?_).differentiableAt
  filter_upwards [himg] with y hy
  exact Function.invFunOn_eq hy

/-- **Lifting values along a uniform limit**: if `G a → G` uniformly on `ball c r` and
`G' c ≠ 0`, there is a radius `ρ` such that eventually `G a` is injective on `closedBall c ρ` and
every value of `G` on `ball c (ρ / 16)` is taken by `G a` in that closed disc at a point which
depends holomorphically on the point and tends to it uniformly. -/
theorem exists_lift_of_tendstoUniformlyOn {α : Type*} {l : Filter α} {G : ℂ → ℂ} {Ga : α → ℂ → ℂ}
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hG : DifferentiableOn ℂ G (ball c r)) (h0 : deriv G c ≠ 0)
    (hGa : ∀ᶠ a in l, DifferentiableOn ℂ (Ga a) (ball c r))
    (hlim : TendstoUniformlyOn Ga G l (ball c r)) :
    ∃ ρ > 0, 2 * ρ ≤ r ∧ InjOn G (closedBall c ρ) ∧ ∀ ε > (0 : ℝ), ∀ᶠ a in l,
      InjOn (Ga a) (closedBall c ρ) ∧ (∀ u ∈ closedBall c ρ, deriv (Ga a) u ≠ 0) ∧
      ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball c (ρ / 16)) ∧
        ∀ u ∈ ball c (ρ / 16), k u ∈ ball c ρ ∧ Ga a (k u) = G u ∧ ‖k u - u‖ ≤ ε := by
  set μ := deriv G c
  have hμ : 0 < ‖μ‖ := norm_pos_iff.2 h0
  obtain ⟨R, hRlin, hR0, hRr⟩ := ((eventually_norm_sub_linear_le
    (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))) h0).and
    (Ioo_mem_nhdsGT hr)).exists
  have hsubR : ball c R ⊆ ball c r := ball_subset_ball hRr.le
  -- the normalised functions
  have hnorm : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball c R) →
      (∀ ξ ∈ ball (0 : ℂ) R, ‖f (c + ξ) / μ - (G c / μ + ξ)‖ ≤ R / 16) →
      InjOn f (closedBall c (R / 2)) ∧ (∀ u ∈ closedBall c (R / 2), deriv f u ≠ 0) ∧
        (∀ v, ‖v - G c‖ < ‖μ‖ * (R / 8) → v ∈ f '' closedBall c (R / 2)) ∧
        ∀ u ∈ closedBall c (R / 2), ∀ u' ∈ closedBall c (R / 2),
          ‖μ‖ * (1 / 2) * ‖u - u'‖ ≤ ‖f u - f u'‖ := by
    intro f hf hb
    set F : ℂ → ℂ := fun ξ => f (c + ξ) / μ with hFdef
    have hmap : MapsTo (fun ξ : ℂ => c + ξ) (ball 0 R) (ball c R) := fun ξ hξ => by
      simpa [mem_ball, dist_eq_norm] using hξ
    have hFd : DifferentiableOn ℂ F (ball 0 R) :=
      (hf.comp ((differentiableOn_id).const_add c) hmap).div_const μ
    obtain ⟨hinj, hne, himg⟩ := injOn_of_norm_sub_id_le hR0 le_rfl hFd hb
    have hshift : ∀ u ∈ closedBall c (R / 2), u - c ∈ closedBall (0 : ℂ) (R / 2) ∧
        F (u - c) = f u / μ := fun u hu => by
      refine ⟨by simpa [mem_closedBall, dist_eq_norm] using hu, ?_⟩
      simp only [hFdef, add_sub_cancel]
    refine ⟨fun u hu u' hu' e => ?_, fun u hu e => ?_, fun v hv => ?_, fun u hu u' hu' => ?_⟩
    · have := hinj (hshift u hu).1 (hshift u' hu').1
        (by rw [(hshift u hu).2, (hshift u' hu').2, e])
      simpa using this
    · refine hne _ (hshift u hu).1 ?_
      have hu' : c + (u - c) ∈ ball c R := by
        rw [add_sub_cancel]
        exact closedBall_subset_ball (by linarith) hu
      rw [hFdef, deriv_div_const, deriv_comp_const_add, add_sub_cancel, e, zero_div]
    · obtain ⟨ξ, hξ, hξv⟩ := himg (show v / μ ∈ ball (G c / μ) (R / 8) by
        rw [mem_ball, dist_eq_norm, ← sub_div, norm_div, div_lt_iff₀ hμ]
        linarith)
      refine ⟨c + ξ, by simpa [mem_closedBall, dist_eq_norm] using hξ, ?_⟩
      exact (div_left_inj' h0).1 hξv
    · have hgd : DifferentiableOn ℂ (fun ξ => F ξ - (G c / μ + ξ)) (ball 0 R) :=
        hFd.sub (differentiableOn_id.const_add _)
      have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
      have h := Convex.norm_image_sub_le_of_norm_deriv_le (C := 1 / 8)
        (fun z hz => hgd.differentiableAt (isOpen_ball.mem_nhds (hsub hz)))
        (fun z hz => (norm_deriv_le_div_sub (by linarith) hgd hb hz).trans
          (le_of_eq (by field_simp; ring)))
        (convex_closedBall _ _) (hshift u' hu').1 (hshift u hu).1
      simp only [(hshift u hu).2, (hshift u' hu').2, sub_sub_sub_cancel_right] at h
      rw [show f u / μ - (G c / μ + (u - c)) - (f u' / μ - (G c / μ + (u' - c))) =
        (f u - f u') / μ - (u - u') by ring] at h
      have h2 := norm_sub_norm_le (u - u') ((f u - f u') / μ)
      rw [norm_sub_rev ((f u - f u') / μ)] at h
      rw [norm_div] at h2
      calc ‖μ‖ * (1 / 2) * ‖u - u'‖ ≤ ‖μ‖ * (‖f u - f u'‖ / ‖μ‖) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (u - u')]) hμ.le
        _ = ‖f u - f u'‖ := by field_simp
  have hGnorm := hnorm G (hG.mono hsubR) fun ξ hξ => (hRlin ξ hξ).trans (by linarith)
  refine ⟨R / 2, by linarith, by linarith, hGnorm.1, fun ε hε => ?_⟩
  have hd : 0 < min (‖μ‖ * (R / 128)) (‖μ‖ * (1 / 2) * ε) := by positivity
  filter_upwards [hGa, Metric.tendstoUniformlyOn_iff.1 hlim _ hd] with a hda hua
  have hcl : ∀ x ∈ ball c r, ‖Ga a x - G x‖ < min (‖μ‖ * (R / 128)) (‖μ‖ * (1 / 2) * ε) :=
    fun x hx => by rw [← dist_eq_norm, dist_comm]; exact hua x hx
  have hGanorm := hnorm (Ga a) (hda.mono hsubR) fun ξ hξ => by
    have hx : c + ξ ∈ ball c r := hsubR (by simpa [mem_ball, dist_eq_norm] using hξ)
    have h1 : ‖(Ga a (c + ξ) - G (c + ξ)) / μ‖ ≤ R / 128 := by
      rw [norm_div, div_le_iff₀ hμ]
      linarith [(hcl _ hx).le, min_le_left (‖μ‖ * (R / 128)) (‖μ‖ * (1 / 2) * ε)]
    rw [show Ga a (c + ξ) / μ - (G c / μ + ξ) = (Ga a (c + ξ) - G (c + ξ)) / μ +
      (G (c + ξ) / μ - (G c / μ + ξ)) by ring]
    exact (norm_add_le _ _).trans (by linarith [hRlin ξ hξ])
  obtain ⟨hinj, hne, hsurj, hlip⟩ := hGanorm
  refine ⟨hinj, hne, fun u => Function.invFunOn (Ga a) (closedBall c (R / 2)) (G u), ?_⟩
  have key : ∀ u ∈ ball c (R / 2 / 16),
      G u ∈ Ga a '' closedBall c (R / 2) ∧
      Function.invFunOn (Ga a) (closedBall c (R / 2)) (G u) ∈ ball c (R / 2) ∧
      ‖Function.invFunOn (Ga a) (closedBall c (R / 2)) (G u) - u‖ ≤ ε := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu
    have hu' : u - c ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (by linarith)
    have hlin := hRlin _ hu'
    rw [add_sub_cancel] at hlin
    have hval : ‖G u - G c‖ < ‖μ‖ * (R / 8) := by
      have h1 : ‖(G u - G c) / μ‖ < R / 8 := by
        rw [show (G u - G c) / μ = (G u / μ - (G c / μ + (u - c))) + (u - c) by ring]
        exact (norm_add_le _ _).trans_lt (by linarith)
      rwa [norm_div, div_lt_iff₀ hμ, mul_comm] at h1
    have hmem := hsurj (G u) hval
    have hk := Function.invFunOn_mem hmem
    have huc : u ∈ closedBall c (R / 2) := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have h := hlip _ hk _ huc
    rw [Function.invFunOn_eq hmem] at h
    have hG' : ‖G u - Ga a u‖ ≤ min (‖μ‖ * (R / 128)) (‖μ‖ * (1 / 2) * ε) := by
      rw [norm_sub_rev]
      exact (hcl u (hsubR (closedBall_subset_ball (by linarith) huc))).le
    refine ⟨hmem, mem_ball_iff_norm.2 ?_, ?_⟩
    · set k := Function.invFunOn (Ga a) (closedBall c (R / 2)) (G u)
      have hk' : ‖k - u‖ ≤ R / 64 := by
        refine le_of_mul_le_mul_left ?_ (mul_pos hμ one_half_pos)
        linarith [min_le_left (‖μ‖ * (R / 128)) (‖μ‖ * (1 / 2) * ε)]
      linarith [norm_sub_le_norm_sub_add_norm_sub k u c]
    · refine le_of_mul_le_mul_left ?_ (mul_pos hμ one_half_pos)
      linarith [min_le_right (‖μ‖ * (R / 128)) (‖μ‖ * (1 / 2) * ε)]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨hmem, hball, -⟩ := key u hu
    have h := differentiableAt_invFunOn (hda.mono ((ball_subset_ball (by linarith)).trans hsubR))
      (hda.continuousOn.mono ((closedBall_subset_ball (by linarith)).trans hsubR)) hinj hball
      (hne _ (ball_subset_closedBall hball))
    rw [Function.invFunOn_eq hmem] at h
    exact (h.comp u (hG.differentiableAt (isOpen_ball.mem_nhds
      (hsubR (ball_subset_ball (by linarith) hu))))).differentiableWithinAt
  · obtain ⟨hmem, hball, hclose⟩ := key u hu
    exact ⟨hball, Function.invFunOn_eq hmem, hclose⟩

end StableMappingClass.Moduli
