/-
A simply connected Riemann surface that is not compact is a domain of the plane.
-/
import Canon.Lemmas.Kleinian.Univalent.Growth
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.BoundedLimit
import Canon.Lemmas.Surface.PlaneDiscs

/-!
# Simply connected Riemann surfaces as plane domains

Conformal discs exhaust a simply connected Riemann surface that is not compact.  Their coordinates,
normalised to vanish with derivative one at a point, are bounded on each disc by Koebe's theorem, so
they converge along an ultrafilter to an injective holomorphic function on the surface.

## Main results

* `StatementNotions.OpenModuli.exists_univalent_limit`: limits of univalent functions.
* `StatementNotions.OpenModuli.exists_injective_mdifferentiable`: the injective function.
-/

open Set Metric Topology Function Filter Complex
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- **Univalent functions converge along an ultrafilter.**  Holomorphic injections of the unit disc
that vanish at a point, with one derivative `d ≠ 0` there, have an injection as limit. -/
theorem exists_univalent_limit {α : Type*} (u : Ultrafilter α) {G : α → ℂ → ℂ} {w₀ d : ℂ}
    (hw₀ : w₀ ∈ ball (0 : ℂ) 1) (hd : d ≠ 0)
    (h : ∀ᶠ a in (u : Filter α), DifferentiableOn ℂ (G a) (ball 0 1) ∧ InjOn (G a) (ball 0 1) ∧
      G a w₀ = 0 ∧ deriv (G a) w₀ = d) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 1) ∧ InjOn H (ball 0 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, Tendsto (fun a => G a w) u (𝓝 (H w)) := by
  classical
  -- all functions may be taken to be of this kind
  wlog h' : ∀ a, DifferentiableOn ℂ (G a) (ball 0 1) ∧ InjOn (G a) (ball 0 1) ∧
      G a w₀ = 0 ∧ deriv (G a) w₀ = d generalizing G
  · let P : α → Prop := fun a => DifferentiableOn ℂ (G a) (ball 0 1) ∧ InjOn (G a) (ball 0 1) ∧
      G a w₀ = 0 ∧ deriv (G a) w₀ = d
    have hP : ∀ a, DifferentiableOn ℂ (if P a then G a else fun z => d * (z - w₀)) (ball 0 1) ∧
        InjOn (if P a then G a else fun z => d * (z - w₀)) (ball 0 1) ∧
        (if P a then G a else fun z => d * (z - w₀)) w₀ = 0 ∧
        deriv (if P a then G a else fun z => d * (z - w₀)) w₀ = d := fun a => by
      by_cases ha : P a
      · simpa only [if_pos ha] using ha
      · simp only [if_neg ha]
        refine ⟨by fun_prop, fun x _ y _ hxy => ?_, by simp, ?_⟩
        · exact sub_left_injective (mul_left_cancel₀ hd hxy)
        · simp
    obtain ⟨H, hH, hi, hl⟩ := this (G := fun a => if P a then G a else fun z => d * (z - w₀))
      (Eventually.of_forall hP) hP
    refine ⟨H, hH, hi, fun w hw => (hl w hw).congr' ?_⟩
    filter_upwards [h] with a ha
    rw [if_pos ha]
  -- bounds on smaller discs
  have hbound : ∀ r < 1, ‖w₀‖ ≤ r → ∃ M, ∀ a, ∀ z ∈ closedBall (0 : ℂ) r, ‖G a z‖ ≤ M := by
    intro r hr hwr
    obtain ⟨C, hC, hle⟩ := Kleinian.Univalent.exists_forall_le hr
    refine ⟨C * (C * ‖d‖) * 1 + C * (C * ‖d‖) * 1, fun a z hz => ?_⟩
    obtain ⟨hGd, hGi, h0, hder⟩ := h' a
    have key : ∀ y ∈ closedBall (0 : ℂ) r, ‖G a y - G a 0‖ ≤ C * (C * ‖d‖) * 1 := fun y hy => by
      have h1 := (hle _ hGd hGi w₀ (mem_closedBall_zero_iff.2 hwr)).2.1
      have h2 := (hle _ hGd hGi y hy).2.2
      rw [hder] at h1
      refine h2.trans ?_
      have h3 : ‖y‖ ≤ 1 := (mem_closedBall_zero_iff.1 hy).trans hr.le
      gcongr
    calc ‖G a z‖ = ‖(G a z - G a 0) - (G a w₀ - G a 0)‖ := by rw [h0]; ring_nf
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (key z hz)
        (key w₀ (mem_closedBall_zero_iff.2 hwr)))
  have hpt : ∀ w, ∃ y, w ∈ ball (0 : ℂ) 1 → Tendsto (fun a => G a w) (u : Filter α) (𝓝 y) := by
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · obtain ⟨M, hM⟩ := hbound (max ‖w‖ ‖w₀‖)
        (max_lt (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hw₀)) (le_max_right _ _)
      obtain ⟨y, -, hy⟩ := isCompact_iff_ultrafilter_le_nhds.1 (isCompact_closedBall (0 : ℂ) M)
        (u.map fun a => G a w) (le_principal_iff.2 (h.mono fun a _ =>
          mem_closedBall_zero_iff.2 (hM a w (mem_closedBall_zero_iff.2 (le_max_left _ _)))))
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose H hH using hpt
  have hunif : TendstoLocallyUniformlyOn G H (u : Filter α) (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK hKc
    obtain ⟨ρ, hρ, hKρ⟩ := exists_lt_subset_ball hKc.isClosed hK
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hρ (mem_ball_zero_iff.1 hw₀))
    obtain ⟨M, hM⟩ := hbound r hr1 ((le_max_right _ _).trans hr.le)
    obtain ⟨F, -, hF⟩ := StableMappingClass.Moduli.exists_limit_of_bounded u (G := G) (c := 0)
      (R := r) (M := M) (Eventually.of_forall fun a => ⟨(h' a).1.mono (ball_subset_ball hr1.le),
        fun w hw => hM a w (ball_subset_closedBall hw)⟩)
    have h1 := hF ρ ((le_max_left _ _).trans_lt hr) (fun _ => id)
      (fun V hV => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV)
    refine (h1.mono (hKρ.trans ball_subset_closedBall)).congr_right fun w hw => ?_
    exact tendsto_nhds_unique (h1.tendsto_at (ball_subset_closedBall (hKρ hw))) (hH w (hK hw))
  have hHd : DifferentiableOn ℂ H (ball 0 1) :=
    hunif.differentiableOn (Eventually.of_forall fun a => (h' a).1) isOpen_ball
  refine ⟨H, hHd, Port.injOn_of_tendstoLocallyUniformlyOn isOpen_ball
    (convex_ball _ _).isPreconnected (fun a => (h' a).1) (fun a => (h' a).2.1) hunif hw₀ ?_, hH⟩
  have h2 := (hunif.deriv (Eventually.of_forall fun a => (h' a).1) isOpen_ball).tendsto_at hw₀
  have h3 : Tendsto (fun a => (deriv ∘ G) a w₀) (u : Filter α) (𝓝 d) :=
    tendsto_const_nhds.congr fun a => (h' a).2.2.2.symm
  rwa [tendsto_nhds_unique h2 h3]

variable {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E]

/-- **A simply connected Riemann surface that is not compact is a domain of the plane.**  Conformal
discs exhaust it; their coordinates, normalised at one point, converge along an ultrafilter. -/
theorem exists_injective_mdifferentiable [SimplyConnectedSpace E] [SecondCountableTopology E]
    [NoncompactSpace E] : ∃ g : E → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ Injective g := by
  have : LocallyCompactSpace E := ChartedSpace.locallyCompactSpace ℂ E
  let K := CompactExhaustion.choice E
  obtain ⟨x₀⟩ : Nonempty E := inferInstance
  choose e hK ht hc hd hd' using fun n =>
    Surface.exists_conformalDisc ((K.isCompact n).union (isCompact_singleton (x := x₀)))
  have hx : ∀ n, x₀ ∈ (e n).source := fun n => hK n (Or.inr rfl)
  have hsub : ∀ m, ∀ᶠ n in atTop, (e m).source ⊆ (e n).source := fun m => by
    obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact (hc m)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact subset_closure.trans (hN.trans ((K.subset hn).trans (subset_union_left.trans (hK n))))
  have hT : ∀ m n, DifferentiableOn ℂ (e n ∘ (e m).symm) ((e m).symm ≫ₕ e n).source ∧
      InjOn (e n ∘ (e m).symm) ((e m).symm ≫ₕ e n).source := fun m n =>
    ⟨mdifferentiableOn_iff_differentiableOn.1
      ((hd n).comp ((hd' m).mono fun w hw => hw.1) fun w hw => hw.2), ((e m).symm ≫ₕ e n).injOn⟩
  have hTm : ∀ m n, ∀ x ∈ (e m).source, x ∈ (e n).source → e m x ∈ ((e m).symm ≫ₕ e n).source :=
    fun m n x hm hn => ⟨(e m).map_source hm, by
      show (e m).symm (e m x) ∈ (e n).source
      rwa [(e m).left_inv hm]⟩
  have hT0 : ∀ m n, deriv (e n ∘ (e m).symm) (e m x₀) ≠ 0 := fun m n =>
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn ((e m).symm ≫ₕ e n).open_source (hT m n).1
      (hT m n).2 (hTm m n x₀ (hx m) (hx n))
  have hchain : ∀ m n, deriv (e n ∘ (e 0).symm) (e 0 x₀) =
      deriv (e n ∘ (e m).symm) (e m x₀) * deriv (e m ∘ (e 0).symm) (e 0 x₀) := fun m n => by
    have hev : (e n ∘ (e 0).symm) =ᶠ[𝓝 (e 0 x₀)] (e n ∘ (e m).symm) ∘ (e m ∘ (e 0).symm) := by
      filter_upwards [((e 0).symm ≫ₕ e m).open_source.mem_nhds (hTm 0 m x₀ (hx 0) (hx m))] with w hw
      exact congrArg (e n) ((e m).left_inv (x := (e 0).symm w) hw.2).symm
    have h0 : (e m ∘ (e 0).symm) (e 0 x₀) = e m x₀ := by rw [comp_apply, (e 0).left_inv (hx 0)]
    have h1 := ((hT m n).1.differentiableAt (((e m).symm ≫ₕ e n).open_source.mem_nhds
      (hTm m n x₀ (hx m) (hx n)))).hasDerivAt
    have h2 := ((hT 0 m).1.differentiableAt (((e 0).symm ≫ₕ e m).open_source.mem_nhds
      (hTm 0 m x₀ (hx 0) (hx m)))).hasDerivAt
    rw [← h0] at h1 ⊢
    exact hev.deriv_eq.trans (h1.comp _ h2).deriv
  set c : ℕ → ℂ := fun n => deriv (e n ∘ (e 0).symm) (e 0 x₀) with hcdef
  have hc0 : ∀ n, c n ≠ 0 := fun n => hT0 0 n
  let u : Ultrafilter ℕ := hyperfilter ℕ
  have hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hlim := fun m => exists_univalent_limit u
    (G := fun n w => (e n ((e m).symm w) - e n x₀) / c n) (w₀ := e m x₀) (d := (c m)⁻¹)
    (ht m ▸ (e m).map_source (hx m)) (inv_ne_zero (hc0 m)) <| by
      filter_upwards [hu (hsub m)] with n hn
      have hball : ((e m).symm ≫ₕ e n).source = ball 0 1 := by
        rw [← ht m]
        exact inter_eq_left.2 fun w hw => hn ((e m).map_target hw)
      have hTd := (hT m n).1
      rw [hball] at hTd
      refine ⟨(hTd.sub_const _).div_const _, fun w hw v hv hwv => ?_, ?_, ?_⟩
      · exact (hT m n).2 (hball ▸ hw) (hball ▸ hv)
          (sub_left_injective ((div_left_inj' (hc0 n)).1 hwv))
      · rw [(e m).left_inv (hx m), sub_self, zero_div]
      · have h1 := (((hT m n).1.differentiableAt (((e m).symm ≫ₕ e n).open_source.mem_nhds
          (hTm m n x₀ (hx m) (hx n)))).hasDerivAt.sub_const (e n x₀)).div_const (c n)
        refine h1.deriv.trans ?_
        rw [show c n = _ from hchain m n]
        exact div_mul_cancel_left₀ (hT0 m n) _
  choose H hHd hHi hHl using hlim
  have hex : ∀ x, ∃ m, x ∈ (e m).source := fun x =>
    (K.exists_mem x).imp fun m hm => hK m (Or.inl hm)
  have hval : ∀ m, ∀ x ∈ (e m).source,
      Tendsto (fun n => (e n x - e n x₀) / c n) u (𝓝 (H m (e m x))) := fun m x hxm => by
    have := hHl m (e m x) (ht m ▸ (e m).map_source hxm)
    rwa [(e m).left_inv hxm] at this
  choose k hk using hex
  have hg : ∀ m, ∀ x ∈ (e m).source, H (k x) (e (k x) x) = H m (e m x) := fun m x hxm =>
    tendsto_nhds_unique (hval _ x (hk x)) (hval m x hxm)
  refine ⟨fun x => H (k x) (e (k x) x), fun x => ?_, fun x y hxy => ?_⟩
  · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (H (k x) ∘ e (k x)) x :=
      (((hHd (k x)).differentiableAt (isOpen_ball.mem_nhds
        (ht (k x) ▸ (e (k x)).map_source (hk x)))).mdifferentiableAt).comp x
        ((hd (k x)).mdifferentiableAt ((e (k x)).open_source.mem_nhds (hk x)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(e (k x)).open_source.mem_nhds (hk x)] with y hy using hg (k x) y hy
  · obtain ⟨m, hxm, hym⟩ : ∃ m, x ∈ (e m).source ∧ y ∈ (e m).source := by
      obtain ⟨a, ha⟩ := K.exists_mem x
      obtain ⟨b, hb⟩ := K.exists_mem y
      exact ⟨max a b, hK _ (Or.inl (K.subset (le_max_left a b) ha)),
        hK _ (Or.inl (K.subset (le_max_right a b) hb))⟩
    simp only [hg m x hxm, hg m y hym] at hxy
    exact (e m).injOn hxm hym
      (hHi m (ht m ▸ (e m).map_source hxm) (ht m ▸ (e m).map_source hym) hxy)

end StatementNotions.OpenModuli

end
