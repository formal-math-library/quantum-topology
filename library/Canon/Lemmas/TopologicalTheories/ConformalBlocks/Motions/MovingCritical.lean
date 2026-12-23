/-
The simple critical points of a family of functions move smoothly.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Families.Basic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Discs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.OfFunction
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Parameter

/-!
# Moving critical points

If at one parameter a family of functions has poles of exactly its orders at the points and only
simple critical points, then at the nearby parameters the punctured discs about the points hold no
critical point, and each critical point moves smoothly and stays simple.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.exists_polar_reading`: near the
  points.
* `FarTopology.ConformalBlocks.PointedCurve.IsFunctionFamily.exists_critical_points`: the moving
  critical points.
-/

noncomputable section

open BordismB Filter Set Metric Asymptotics StableMappingClass.Moduli
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {c : P → PointedCurve S m} {U : Set P} {N : PointIndex S m → ℕ}
  {g : P → S.surface.carrier → ℂ} {p₀ : P}

/-- **Readings with poles of exact order**: the derivative in the coordinate does not vanish on
small punctured discs, at which the differential is bijective. -/
theorem IsFunctionFamily.exists_polar_reading (hc : IsSmoothFamily c) (hU : IsOpen U)
    (hp₀ : p₀ ∈ U) (hg : IsFunctionFamily c U N g) (i : PointIndex S m) (hN : N i ≠ 0)
    (hord : meromorphicOrderAt (g p₀ ∘ (c p₀).coordInv i) 0 = ((-(N i : ℤ) : ℤ) : WithTop ℤ)) :
    ∃ (W : Set P) (r : ℝ) (H K : P × ℂ → ℂ), IsOpen W ∧ p₀ ∈ W ∧ W ⊆ U ∧ 0 < r ∧
      ContDiffOn ℝ ∞ H (W ×ˢ ball 0 r) ∧
      (∀ p ∈ W, DifferentiableOn ℂ (fun s => H (p, s)) (ball 0 r)) ∧
      ContDiffOn ℝ ∞ K (W ×ˢ ball 0 r) ∧
      (∀ p ∈ W, DifferentiableOn ℂ (fun s => K (p, s)) (ball 0 r)) ∧
      (∀ a ∈ W ×ˢ ball (0 : ℂ) r, K a ≠ 0) ∧
      ∀ p ∈ W, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 →
        g p ((c p).coordInv i s) = H (p, s) / s ^ N i ∧
        deriv (fun u => H (p, u) / u ^ N i) s = K (p, s) / s ^ (N i + 1) ∧
        (c p).coordInv i s ∉ range (c p).point ∧
        Function.Bijective (coordinateDifferential (g p) ((c p).coordInv i s)) := by
  obtain ⟨r₁, hr₁, H, hH, hHd, hHe⟩ := hg.expansion i
  obtain ⟨V, hV, hpV, r₂, hr₂, hdisc⟩ := hc.exists_punctured_discs p₀
  set H' : P × ℂ → ℂ := fun a => iteratedDeriv 1 (fun u => H (a.1, u)) a.2
  have hH' : ContDiffOn ℝ ∞ H' (U ×ˢ ball 0 r₁) :=
    Beltrami.contDiffOn_iteratedDeriv_param hU isOpen_ball hH hHd 1
  set K : P × ℂ → ℂ := fun a => H' a * a.2 - (N i : ℂ) * H a
  have hK : ContDiffOn ℝ ∞ K (U ×ˢ ball 0 r₁) :=
    (hH'.mul contDiff_snd.contDiffOn).sub (contDiffOn_const.mul hH)
  -- the reading does not vanish at the point
  have hH0 : H (p₀, 0) ≠ 0 := by
    obtain ⟨h, hh, hh0, heq⟩ := (meromorphicOrderAt_eq_int_iff
      (meromorphicAt_of_meromorphicOrderAt_ne_zero (by
        rw [hord, ← WithTop.coe_zero]; exact fun h => hN (by simpa using WithTop.coe_inj.1 h)))).1
      hord
    refine fun h0 => hh0 ((?_ : h 0 = H (p₀, 0)).trans h0)
    refine tendsto_nhds_unique (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((((hHd p₀ hp₀).continuousOn.continuousAt (ball_mem_nhds 0 hr₁)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).congr' ?_)
    filter_upwards [heq, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr₁), self_mem_nhdsWithin]
      with s hs hsr (hs0 : s ≠ 0)
    rw [Function.comp_apply, hHe p₀ hp₀ s hsr hs0, sub_zero, zpow_neg, zpow_natCast,
      smul_eq_mul] at hs
    field_simp at hs
    exact hs
  have hK0 : K (p₀, 0) ≠ 0 := by
    simp only [K, mul_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hN) hH0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((hK.continuousOn.continuousAt
      ((hU.prod isOpen_ball).mem_nhds ⟨hp₀, mem_ball_self hr₁⟩)).preimage_mem_nhds
        (isOpen_ne.mem_nhds hK0))
    ((hU.inter hV).prod (isOpen_ball.inter isOpen_ball) |>.mem_nhds
      (⟨⟨hp₀, hpV⟩, mem_ball_self hr₁, mem_ball_self hr₂⟩ :
        (p₀, (0 : ℂ)) ∈ (U ∩ V) ×ˢ (ball 0 r₁ ∩ ball 0 r₂))))
  have hsub : ∀ p ∈ ball p₀ ε, ∀ s ∈ ball (0 : ℂ) ε,
      K (p, s) ≠ 0 ∧ p ∈ U ∧ p ∈ V ∧ s ∈ ball (0 : ℂ) r₁ ∧ s ∈ ball (0 : ℂ) r₂ := fun p hp s hs => by
    obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := hball (show (p, s) ∈ ball (p₀, (0 : ℂ)) ε by
      rw [mem_ball, Prod.dist_eq]; exact max_lt (mem_ball.1 hp) (mem_ball.1 hs))
    exact ⟨h1, h2, h3, h4, h5⟩
  have hWU : ball p₀ ε ⊆ U := fun p hp => (hsub p hp 0 (mem_ball_self hε)).2.1
  have hbU : ball p₀ ε ×ˢ ball (0 : ℂ) ε ⊆ U ×ˢ ball (0 : ℂ) r₁ := fun a ha =>
    ⟨hWU ha.1, (hsub a.1 ha.1 a.2 ha.2).2.2.2.1⟩
  refine ⟨ball p₀ ε, ε, H, K, isOpen_ball, mem_ball_self hε, hWU, hε, hH.mono hbU,
    fun p hp => (hHd p (hWU hp)).mono fun s hs => (hbU (mk_mem_prod hp hs)).2, hK.mono hbU,
    fun p hp => ?_, fun a ha => (hsub a.1 ha.1 a.2 ha.2).1, fun p hp s hs hs0 => ?_⟩
  · have hd : DifferentiableOn ℂ (fun s => H' (p, s)) (ball 0 r₁) := by
      simp only [H', iteratedDeriv_one]
      exact (hHd p (hWU hp)).deriv isOpen_ball
    exact ((hd.mul differentiableOn_id).sub ((hHd p (hWU hp)).const_mul _)).mono
      fun s hs => (hbU (mk_mem_prod hp hs)).2
  obtain ⟨hKs, hpU, hpV', hs₁, hs₂⟩ := hsub p hp s hs
  obtain ⟨hst, -, hnot⟩ := hdisc p hpV' i s hs₂
  have hd := ((hHd p hpU).differentiableAt (isOpen_ball.mem_nhds hs₁)).hasDerivAt
  have hderiv : HasDerivAt (fun u => H (p, u) / u ^ N i) (K (p, s) / s ^ (N i + 1)) s := by
    refine (hd.fun_div (hasDerivAt_pow (N i) s) (pow_ne_zero _ hs0)).congr_deriv ?_
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN
    simp only [K, H', iteratedDeriv_one, hn, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    field_simp
    push_cast
    ring
  refine ⟨hHe p hpU s hs₁ hs0, hderiv.deriv, hnot hs0,
    ((c p).complexStructure.eq_zero_or_bijective (hg.isHolomorphicOn p hpU _ (hnot hs0))
      ).resolve_left fun h0 => ?_⟩
  -- a critical point would be one of the reading
  have hev : (fun u => g p ((c p).coordInv i u)) =ᶠ[𝓝 s] fun u => H (p, u) / u ^ N i := by
    filter_upwards [isOpen_ball.mem_nhds hs₁, isOpen_ne.mem_nhds hs0] with u hu hu0
    exact hHe p hpU u hu hu0
  have hgm := (c p).complexStructure.mdifferentiableAt_real (hg.isHolomorphicOn p hpU _ (hnot hs0))
  have hci : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) ((c p).coordInv i) s :=
    ((hdisc p hpV' i s hs₂).2.1.comp s (f := fun u : ℂ => (p, u))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp_apply s (g := g p) (f := (c p).coordInv i) hgm hci (1 : ℂ)
  rw [show mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (g p) ((c p).coordInv i s) = 0 from h0] at h2
  rw [show (g p ∘ (c p).coordInv i) = fun u => g p ((c p).coordInv i u) from rfl,
    (hderiv.complexToReal_fderiv.congr_of_eventuallyEq hev).hasMFDerivAt.mfderiv] at h2
  change K (p, s) / s ^ (N i + 1) * 1 = 0 at h2
  exact div_ne_zero hKs (pow_ne_zero _ hs0) (by rwa [mul_one] at h2)

/-- **The critical points move smoothly.** -/
theorem IsFunctionFamily.exists_critical_points (hc : IsSmoothFamily c) (hU : IsOpen U)
    (hp₀ : p₀ ∈ U) (hg : IsFunctionFamily c U N g)
    (hpt : ∀ i, ∃ r > (0 : ℝ), ∀ᶠ p in 𝓝 p₀, ∀ s ∈ ball (0 : ℂ) r, s ≠ 0 →
      Function.Bijective (coordinateDifferential (g p) ((c p).coordInv i s)))
    {Z : Finset S.surface.carrier}
    (hZ : ∀ y, y ∈ Z ↔ y ∉ range (c p₀).point ∧
      ¬ Function.Bijective (coordinateDifferential (g p₀) y))
    (hsimple : ∀ y ∈ Z, deriv (deriv (g p₀ ∘ (chartAt ℂ (M := (c p₀).complexStructure.Curve) y).symm))
      (chartAt ℂ (M := (c p₀).complexStructure.Curve) y y) ≠ 0) :
    ∃ (V : Set P) (x : S.surface.carrier → P → S.surface.carrier)
      (e : S.surface.carrier → OpenPartialHomeomorph S.surface.carrier ℂ), IsOpen V ∧ p₀ ∈ V ∧
      V ⊆ U ∧
      (∀ y ∈ Z, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e y) (e y).source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e y).symm (e y).target ∧
        ContMDiffOn 𝓘(ℝ, P) (𝓡 2) ∞ (x y) V ∧ x y p₀ = y) ∧
      ∀ p ∈ V, InjOn (fun y => x y p) Z ∧
        (∀ y ∈ Z, x y p ∉ range (c p).point ∧ x y p ∈ (e y).source ∧
          ¬ Function.Bijective (coordinateDifferential (g p) (x y p)) ∧
          ((fun v => v - e y (x y p)) =O[𝓝 (e y (x y p))]
            fun v => fderiv ℝ (fun v => g p ((e y).symm v)) v 1)) ∧
        ∀ y' ∉ range (c p).point, ¬ Function.Bijective (coordinateDifferential (g p) y') →
          ∃ y ∈ Z, y' = x y p := by
  classical
  set C := (c p₀).complexStructure
  let := C.chartedSpace
  have : RiemannSurface S.surface.carrier := C.isRiemannSurface
  set Ω : Set (P × S.surface.carrier) := {q | q.1 ∈ U ∧ q.2 ∉ range (c q.1).point}
  have hΩ : IsOpen Ω := hc.isOpen_compl_points hU
  let e : S.surface.carrier → OpenPartialHomeomorph S.surface.carrier ℂ := fun y => chartAt ℂ y
  have he : ∀ y, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (e y) (e y).source := fun y =>
    C.contMDiffOn_chart _ (chart_mem_atlas ℂ y)
  have hes : ∀ y, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (e y).symm (e y).target := fun y =>
    contMDiffOn_symm_of_bijective (he y) fun y' hy' =>
      bijective_coordinateDifferential_of_preservesAt
        (C.preservesAt_chart _ (chart_mem_atlas ℂ y) y' hy')
  -- the readings in the charts
  let T : S.surface.carrier → Set (P × ℂ) := fun y =>
    (univ ×ˢ (e y).target) ∩ (fun a => (a.1, (e y).symm a.2)) ⁻¹' Ω
  have hj : ∀ y, ContMDiffOn 𝓘(ℝ, P × ℂ) (𝓘(ℝ, P).prod (𝓡 2)) ∞
      (fun a : P × ℂ => (a.1, (e y).symm a.2)) (univ ×ˢ (e y).target) := fun y =>
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hes y).comp contDiff_snd.contMDiff.contMDiffOn fun a ha => ha.2)
  have hT : ∀ y, IsOpen (T y) := fun y =>
    (hj y).continuousOn.isOpen_inter_preimage (isOpen_univ.prod (e y).open_target) hΩ
  let R : S.surface.carrier → P × ℂ → ℂ := fun y a => g a.1 ((e y).symm a.2)
  have hR : ∀ y, ContDiffOn ℝ ∞ (R y) (T y) := fun y =>
    contMDiffOn_iff_contDiffOn.1 (hg.contMDiffOn.comp ((hj y).mono inter_subset_left)
      fun a ha => ha.2)
  let ρ : S.surface.carrier → P × ℂ → ℂ := fun y a => fderiv ℝ (R y) a (0, 1)
  have hρ : ∀ y, ContDiffOn ℝ ∞ (ρ y) (T y) := fun y =>
    ((hR y).fderiv_of_isOpen (hT y) (m := ∞) le_rfl).clm_apply contDiffOn_const
  have hρeq : ∀ y, ∀ a ∈ T y, ρ y a = fderiv ℝ (fun v => g a.1 ((e y).symm v)) a.2 1 :=
    fun y a ha => by
      have h := (((hR y).contDiffAt ((hT y).mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
      have h1 := HasFDerivAt.comp a.2 (g := R y) h (hasFDerivAt_prodMk_right (𝕜 := ℝ) a.1 a.2)
      rw [show (fun v => g a.1 ((e y).symm v)) = R y ∘ fun v => (a.1, v) from rfl, h1.fderiv]
      rfl
  have hcrit : ∀ y, ∀ a ∈ T y, (ρ y a = 0 ↔
      ¬ Function.Bijective (coordinateDifferential (g a.1) ((e y).symm a.2))) := by
    intro y a ha
    have hgd := (c a.1).complexStructure.mdifferentiableAt_real
      (hg.isHolomorphicOn a.1 ha.2.1 _ ha.2.2)
    have hsd := ((hes y).contMDiffAt ((e y).open_target.mem_nhds ha.1.2)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hval : ρ y a = coordinateDifferential (g a.1) ((e y).symm a.2)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e y).symm a.2 (1 : ℂ)) := by
      rw [hρeq y a ha, ← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply a.2 (g := g a.1) (f := (e y).symm) hgd hsd (1 : ℂ)
    refine ⟨fun h0 hb => ?_, fun h => ?_⟩
    · have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (e y).symm a.2 (1 : ℂ) = 0 := hb.1 (by
        rw [map_zero, ← hval, h0])
      have hyS := (e y).map_target ha.1.2
      have hev : (e y ∘ (e y).symm) =ᶠ[𝓝 a.2] id := by
        filter_upwards [(e y).open_target.mem_nhds ha.1.2] with v hv
        exact (e y).right_inv hv
      have h2 := mfderiv_comp_apply a.2 (g := e y) (f := (e y).symm)
        (((he y).contMDiffAt ((e y).open_source.mem_nhds hyS)).mdifferentiableAt (by simp))
        hsd (1 : ℂ)
      rw [hev.mfderiv_eq, h1, map_zero, mfderiv_id] at h2
      exact one_ne_zero (α := ℂ) h2
    · rw [hval, ((c a.1).complexStructure.eq_zero_or_bijective
        (hg.isHolomorphicOn a.1 ha.2.1 _ ha.2.2)).resolve_right h]
      rfl
  have hTm : ∀ y ∉ range (c p₀).point, (p₀, e y y) ∈ T y := fun y hy =>
    ⟨⟨trivial, (e y).map_source (mem_chart_source ℂ y)⟩, by
      show (p₀, (e y).symm (e y y)) ∈ Ω
      rw [(e y).left_inv (mem_chart_source ℂ y)]; exact ⟨hp₀, hy⟩⟩
  -- each critical point moves
  have hmove : ∀ y : Z, ∃ (W : Set P) (δ : ℝ) (u : P → ℂ), IsOpen W ∧ p₀ ∈ W ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ u W ∧ u p₀ = e y y ∧ ∀ p ∈ W, u p ∈ ball (e y y) δ ∧ (p, u p) ∈ T y ∧
        ρ y (p, u p) = 0 ∧ (∀ v ∈ ball (e y y) δ, ρ y (p, v) = 0 → v = u p) ∧
        ((fun v => v - u p) =O[𝓝 (u p)] fun v => ρ y (p, v)) := by
    rintro ⟨y, hy⟩
    obtain ⟨hyn, hyc⟩ := (hZ y).1 hy
    have hyT := hTm y hyn
    refine exists_zero_family (hT y) (hρ y) hyT ((hcrit y _ hyT).2 ?_) ?_
    · rwa [show (e y).symm (p₀, e y y).2 = y from (e y).left_inv (mem_chart_source ℂ y)]
    have hf : ∀ᶠ v in 𝓝 (e y y), DifferentiableAt ℂ (g p₀ ∘ (e y).symm) v ∧ (p₀, v) ∈ T y := by
      filter_upwards [(Continuous.prodMk_right p₀).continuousAt.preimage_mem_nhds
        ((hT y).mem_nhds hyT)] with v hv
      exact ⟨mdifferentiableAt_iff_differentiableAt.1
        ((show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := S.surface.carrier) (g p₀) ((e y).symm v) from
          hg.isHolomorphicOn p₀ hp₀ _ hv.2.2).comp (I' := 𝓘(ℂ)) v
          (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (n := ω) y)
            ).contMDiffAt ((e y).open_target.mem_nhds hv.1.2)).mdifferentiableAt (by simp))), hv⟩
    have heq : (fun v => ρ y (p₀, v)) =ᶠ[𝓝 (e y y)] deriv (g p₀ ∘ (e y).symm) := by
      filter_upwards [hf] with v ⟨hv, hvT⟩
      rw [hρeq y _ hvT]
      show fderiv ℝ (g p₀ ∘ (e y).symm) v 1 = _
      rw [hv.hasDerivAt.complexToReal_fderiv.fderiv]
      simp
    obtain ⟨O, hOs, hO, hyO⟩ := _root_.mem_nhds_iff.1 hf
    have hd : DifferentiableAt ℂ (deriv (g p₀ ∘ (e y).symm)) (e y y) :=
      ((DifferentiableOn.deriv (fun v hv => (hOs hv).1.differentiableWithinAt) hO).differentiableAt
        (hO.mem_nhds hyO))
    have h1 := (((hρ y).contDiffAt ((hT y).mem_nhds hyT)).differentiableAt (by simp)
      ).hasFDerivAt.comp (e y y) (hasFDerivAt_prodMk_right p₀ (e y y))
    have h2 : HasFDerivAt (fun v => ρ y (p₀, v)) _ (e y y) :=
      hd.hasDerivAt.complexToReal_fderiv.congr_of_eventuallyEq heq
    have hlin : ∀ w : ℂ, fderiv ℝ (ρ y) (p₀, e y y) (0, w) =
        deriv (deriv (g p₀ ∘ (e y).symm)) (e y y) * w := fun w =>
      DFunLike.congr_fun (h1.unique h2) w
    refine ⟨fun a b h => ?_, fun b => ⟨b / deriv (deriv (g p₀ ∘ (e y).symm)) (e y y), ?_⟩⟩
    · exact mul_left_cancel₀ (hsimple y hy) ((hlin a).symm.trans (h.trans (hlin b)))
    · show fderiv ℝ (ρ y) (p₀, e y y) (0, _) = b
      rw [hlin]
      exact mul_div_cancel₀ _ (hsimple y hy)
  choose W δ u hW hpW hδ hu hu0 hup using hmove
  let x : S.surface.carrier → P → S.surface.carrier := fun y p =>
    if h : y ∈ Z then (e y).symm (u ⟨y, h⟩ p) else y
  have hx : ∀ y (h : y ∈ Z) p, x y p = (e y).symm (u ⟨y, h⟩ p) := fun y h p => dif_pos h
  have hxs : ∀ y (h : y ∈ Z), ContMDiffOn 𝓘(ℝ, P) (𝓡 2) ∞ (x y) (W ⟨y, h⟩) := fun y h =>
    ((hes y).comp (hu ⟨y, h⟩).contMDiffOn fun p hp => (hup ⟨y, h⟩ p hp).2.1.1.2).congr
      fun p _ => hx y h p
  have hx0 : ∀ y ∈ Z, x y p₀ = y := fun y h => by
    rw [hx y h, hu0]; exact (e y).left_inv (mem_chart_source ℂ y)
  -- no other critical point nearby
  have hloc : ∀ y : S.surface.carrier, ∀ᶠ q in 𝓝 (p₀, y), q.2 ∉ range (c q.1).point →
      ¬ Function.Bijective (coordinateDifferential (g q.1) q.2) → ∃ z ∈ Z, q.2 = x z q.1 := by
    intro y
    by_cases hy : y ∈ range (c p₀).point
    · obtain ⟨i, rfl⟩ := hy
      obtain ⟨O, hO, hdom, hsm⟩ := hc.2 p₀ i
      obtain ⟨r, hr, hev⟩ := hpt i
      obtain ⟨O', hO'O, hO'o, hmem⟩ := _root_.mem_nhds_iff.1 hO
      filter_upwards [hO'o.mem_nhds hmem, continuousAt_fst.preimage_mem_nhds hev,
        (hsm.contMDiffAt hO).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
          (show (c p₀).coord i ((c p₀).point i) ∈ ball (0 : ℂ) r by
            rw [show (c p₀).coord i ((c p₀).point i) = 0 from ((c p₀).insertion.2 i).2.2]
            exact mem_ball_self hr))] with q hq hqp hqr hqn hqb
      have hinv := (c q.1).coordInv_coord (hdom _ (hO'O hq))
      refine absurd ?_ hqb
      rw [← hinv]
      refine hqp _ hqr fun h0 => hqn ⟨i, ?_⟩
      rw [← hinv, h0, coordInv_zero]
    · have hys := mem_chart_source ℂ y
      have hcon : ContinuousAt (fun q : P × S.surface.carrier => (q.1, e y q.2)) (p₀, y) :=
        continuousAt_fst.prodMk (((e y).continuousAt hys).comp' continuousAt_snd)
      have hsrc : ∀ᶠ q : P × S.surface.carrier in 𝓝 (p₀, y), q.2 ∈ (e y).source :=
        continuousAt_snd.preimage_mem_nhds ((e y).open_source.mem_nhds hys)
      have hread : ∀ᶠ q : P × S.surface.carrier in 𝓝 (p₀, y), q.2 ∉ range (c q.1).point →
          ¬ Function.Bijective (coordinateDifferential (g q.1) q.2) → ρ y (q.1, e y q.2) = 0 := by
        filter_upwards [hcon.preimage_mem_nhds ((hT y).mem_nhds (hTm y hy)), hsrc]
          with q hq hqs _ hb
        refine (hcrit y _ hq).2 ?_
        rwa [show (e y).symm (q.1, e y q.2).2 = q.2 from (e y).left_inv hqs]
      by_cases hyZ : y ∈ Z
      · filter_upwards [hread, hsrc, continuousAt_fst.preimage_mem_nhds
          ((hW ⟨y, hyZ⟩).mem_nhds (hpW ⟨y, hyZ⟩)),
          hcon.preimage_mem_nhds (continuousAt_snd.preimage_mem_nhds
            (ball_mem_nhds (e y y) (hδ ⟨y, hyZ⟩)))] with q hq hqs hqW hqb hqn hqc
        refine ⟨y, hyZ, ?_⟩
        rw [hx y hyZ, ← (hup ⟨y, hyZ⟩ _ hqW).2.2.2.1 _ hqb (hq hqn hqc), (e y).left_inv hqs]
      · have hne : ρ y (p₀, e y y) ≠ 0 := fun h0 => hyZ ((hZ y).2 ⟨hy, by
          have h := (hcrit y _ (hTm y hy)).1 h0
          rwa [show (e y).symm (p₀, e y y).2 = y from (e y).left_inv hys] at h⟩)
        filter_upwards [hread, hcon.eventually
          (((hρ y).continuousOn.continuousAt ((hT y).mem_nhds (hTm y hy))).eventually_ne hne)]
          with q hq hq' hqn hqc
        exact absurd (hq hqn hqc) hq'
  simp only [nhds_prod_eq] at hloc
  choose pa hpa pb hpb hab using fun y => eventually_prod_iff.1 (hloc y)
  obtain ⟨A, hA⟩ := (isCompact_univ : IsCompact (univ : Set S.surface.carrier)).elim_nhds_subcover
    (fun y => {y' | pb y y'}) fun y _ => hpb y
  have hgood : ∀ᶠ p in 𝓝 p₀, p ∈ U ∧ (∀ y : Z, p ∈ W y) ∧ (∀ a ∈ A, pa a p) ∧
      InjOn (fun y => x y p) Z := by
    refine (hU.eventually_mem hp₀).and ((eventually_all.2 fun y => (hW y).eventually_mem (hpW y)
      ).and (((eventually_all_finset A).2 fun a _ => hpa a).and ?_))
    have hne : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ∀ᶠ p in 𝓝 p₀, x a p ≠ x b p := by
      intro a ha b hb hab
      have hca := ((hxs a ha).contMDiffAt ((hW _).mem_nhds (hpW _))).continuousAt
      have hcb := ((hxs b hb).contMDiffAt ((hW _).mem_nhds (hpW _))).continuousAt
      exact (hca.prodMk hcb).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (x a p₀, x b p₀) ∉ diagonal _ by rw [hx0 a ha, hx0 b hb]; exact hab))
    have hall : ∀ᶠ p in 𝓝 p₀, ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → x a p ≠ x b p :=
      (eventually_all_finset Z).2 fun a ha => (eventually_all_finset Z).2 fun b hb => by
        by_cases h : a = b
        · exact .of_forall fun p h' => absurd h h'
        · exact (hne a ha b hb h).mono fun p hp _ => hp
    exact hall.mono fun p hp a ha b hb h => by_contra fun hne' => hp a ha b hb hne' h
  obtain ⟨V, hVs, hV, hpV⟩ := _root_.mem_nhds_iff.1 hgood
  refine ⟨V, x, e, hV, hpV, fun p hp => (hVs hp).1, fun y hy => ⟨he y, hes y,
    (hxs y hy).mono fun p hp => (hVs hp).2.1 ⟨y, hy⟩, hx0 y hy⟩,
    fun p hp => ⟨(hVs hp).2.2.2, fun y hy => ?_, fun y' hy' hb => ?_⟩⟩
  · obtain ⟨-, huT, huz, -, hO⟩ := hup ⟨y, hy⟩ p ((hVs hp).2.1 ⟨y, hy⟩)
    rw [hx y hy]
    refine ⟨huT.2.2, (e y).map_target huT.1.2, (hcrit y _ huT).1 huz, ?_⟩
    rw [(e y).right_inv huT.1.2]
    refine hO.congr' EventuallyEq.rfl ?_
    filter_upwards [(Continuous.prodMk_right p).continuousAt.preimage_mem_nhds
      ((hT y).mem_nhds huT)] with v hv
    exact hρeq y _ hv
  · obtain ⟨a, ha, hy'a⟩ := mem_iUnion₂.1 (hA.2 (mem_univ y'))
    exact hab a ((hVs hp).2.2.1 a ha) hy'a hy' hb

end FarTopology.ConformalBlocks.PointedCurve

end
