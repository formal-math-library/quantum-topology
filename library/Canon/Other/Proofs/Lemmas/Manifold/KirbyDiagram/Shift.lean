import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBall

/-!
# Moving the section of a ball along the flow

The section of a ball of a flow may be moved along the orbits by any smooth time supported off the
exceptional directions: the ball is changed along the orbits deep inside, and it fills with the
later orbits of the new section what it filled with those of the old one.

## Main results

* `Canon.FlowHandle.IsFlowBall.exists_shift`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.FlowHandle

open SpinBall RokhlinTrace

/-- A ramp from `0` to `1` ending at `-2 / 5` with slope small against `G`. -/
theorem exists_ramp (G : ℝ) : ∃ (S : ℝ) (β : ℝ → ℝ), ContDiff ℝ ∞ β ∧ 0 < S ∧
    (∀ a ≤ -S, β a = 0) ∧ (∀ a, -(2 / 5) ≤ a → β a = 1) ∧ ∀ a, |G| * |deriv β a| < 1 := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ u, |deriv Real.smoothTransition u| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
    refine ⟨max C 0, fun u => ?_⟩
    rcases lt_or_ge u 0 with h | h
    · rw [((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [eventually_lt_nhds h] with v hv
        exact Real.smoothTransition.zero_of_nonpos hv.le)).deriv, abs_zero]
      exact le_max_right _ _
    rcases lt_or_ge 1 u with h' | h'
    · rw [((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds h'] with v hv
        exact Real.smoothTransition.one_of_one_le hv.le)).deriv, abs_zero]
      exact le_max_right _ _
    exact (hC u ⟨h, h'⟩).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set L := |G| * C + 1
  have hL : 0 < L := by positivity
  refine ⟨L + 1, fun a => Real.smoothTransition ((a + 2 / 5) / L + 1), ?_, by linarith,
    fun a ha => Real.smoothTransition.zero_of_nonpos ?_,
    fun a ha => Real.smoothTransition.one_of_one_le ?_, fun a => ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · have : (a + 2 / 5) / L ≤ -1 := by rw [div_le_iff₀ hL]; linarith
    linarith
  · have : 0 ≤ (a + 2 / 5) / L := div_nonneg (by linarith) hL.le
    linarith
  have hd : HasDerivAt (fun a => Real.smoothTransition ((a + 2 / 5) / L + 1))
      (deriv Real.smoothTransition ((a + 2 / 5) / L + 1) * L⁻¹) a := by
    refine (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      _).hasDerivAt).comp a ?_
    have h1 := (((hasDerivAt_id a).add_const (2 / 5 : ℝ)).div_const L).add_const (1 : ℝ)
    rwa [one_div] at h1
  rw [hd.deriv, abs_mul, abs_of_pos (inv_pos.2 hL), ← mul_assoc, ← div_eq_mul_inv, div_lt_one hL]
  calc |G| * |deriv Real.smoothTransition ((a + 2 / 5) / L + 1)| ≤ |G| * C :=
        mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    _ < L := lt_add_one _

theorem direction_smul {r : ℝ} (hr : 0 < r) (p : SphereThree) :
    Ball.direction (r • (p : EuclideanSpace ℝ (Fin 4))) = p := by
  refine Subtype.ext ?_
  rw [Ball.coe_direction (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere p)), norm_smul,
    norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']

theorem neg_two_fifths_le_log_inv_sqrt_two : -(2 / 5) ≤ Real.log (√2)⁻¹ := by
  rw [Real.log_inv, Real.log_sqrt two_pos.le]
  have h2 : Real.log 2 ≤ 4 / 5 := by
    rw [Real.log_le_iff_le_exp two_pos]
    nlinarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 / 5 by norm_num)]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {V : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {Z : Set SphereThree} {B : Set (EuclideanSpace ℝ (Fin 4))}
  {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M}

/-- The section of a ball of a flow may be moved by a smooth time supported off `Z`. -/
theorem IsFlowBall.exists_shift [T2Space M] (hφ : IsFlowOf φ V) (h : IsFlowBall φ Z B Ψ κ)
    (hneg : ∀ q ∉ Z, ∀ t < 0, φ t (κ q) ∈ Ψ '' B) {g : SphereThree → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (hgZ : Disjoint (tsupport g) Z) :
    ∃ Ψ', IsFlowBall φ Z B Ψ' (fun q => φ (g q) (κ q)) ∧
      (∀ {o₀ : ManifoldOrientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
        {o : ManifoldOrientation (𝓡 4) M}, (∀ x ∈ B, PreservesOrientationAt o₀ o Ψ x) →
        ∀ x ∈ B, PreservesOrientationAt o₀ o Ψ' x) ∧
      Ψ' '' B ∪ {x | ∃ q ∉ Z, ∃ t ≥ 0, φ t (φ (g q) (κ q)) = x} =
        Ψ '' B ∪ {x | ∃ q ∉ Z, ∃ t ≥ 0, φ t (κ q) = x} ∧
      ∀ q ∉ Z, ∀ t < 0, φ t (φ (g q) (κ q)) ∈ Ψ' '' B := by
  obtain ⟨G, hG⟩ := (isCompact_range hg.continuous).isBounded.exists_norm_le
  obtain ⟨S, β, hβ, hS, hβ0, hβ1, hβd⟩ := exists_ramp G
  have : Nonempty (ℝ × SphereThree) := ⟨(0, Ball.direction (1 • EuclideanSpace.single 0 1))⟩
  set O := orbitMap φ κ '' (univ ×ˢ Zᶜ) with hO
  set inv := invFunOn (orbitMap φ κ) (univ ×ˢ Zᶜ)
  classical
  set τ : M → ℝ := fun y => if y ∈ O then g (inv y).2 * β (inv y).1 else 0 with hτ
  set Ψ' : EuclideanSpace ℝ (Fin 4) → M := fun x => φ (τ (Ψ x)) (Ψ x) with hΨ'
  -- the new time along each orbit increases
  set new : SphereThree → ℝ → ℝ := fun q a => a + g q * β a with hnew
  have hnewd : ∀ q a, HasDerivAt (new q) (1 + g q * deriv β a) a := fun q a =>
    (hasDerivAt_id a).add (((hβ.differentiable (by simp)) a).hasDerivAt.const_mul (g q))
  have hpos : ∀ q a, 0 < 1 + g q * deriv β a := fun q a => by
    have h1 : |g q * deriv β a| < 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ((hG _ (mem_range_self q)).trans (le_abs_self G))
        (abs_nonneg _)).trans_lt (hβd a)
    linarith [(abs_lt.1 h1).1]
  have hmono : ∀ q, StrictMono (new q) := fun q =>
    strictMono_of_hasDerivAt_pos (fun a => hnewd q a) (hpos q)
  have hnew0 : ∀ q, new q 0 = g q := fun q => by simp [hnew, hβ1 0 (by norm_num)]
  have hadd : ∀ q t, φ t (φ (g q) (κ q)) = orbitMap φ κ (t + g q, q) := fun q t =>
    (hφ.map_add _ _ _).symm
  have hmemO : ∀ q ∉ Z, ∀ a, orbitMap φ κ (a, q) ∈ O := fun q hq a =>
    mem_image_of_mem _ ⟨mem_univ _, hq⟩
  have hinv : ∀ q ∉ Z, ∀ a, inv (orbitMap φ κ (a, q)) = (a, q) := fun q hq a =>
    h.injOn_orbit.leftInvOn_invFunOn ⟨mem_univ _, hq⟩
  have hτO : ∀ q ∉ Z, ∀ a, τ (orbitMap φ κ (a, q)) = g q * β a := fun q hq a => by
    simp only [hτ, if_pos (hmemO q hq a), hinv q hq a]
  have hon : ∀ x, ∀ q ∉ Z, ∀ a, Ψ x = orbitMap φ κ (a, q) →
      Ψ' x = orbitMap φ κ (new q a, q) := fun x q hq a e => by
    show φ (τ (Ψ x)) (Ψ x) = _
    rw [e, hτO q hq a]
    simp only [orbitMap, hnew, ← hφ.map_add, add_comm]
  have hoff : ∀ x, Ψ x ∉ O → Ψ' x = Ψ x := fun x hx => by
    simp only [hΨ', hτ, if_neg hx, hφ.map_zero]
  have hsplit : ∀ x ∈ B, Ψ x ∈ O → ∃ q ∉ Z, ∃ a < 0, Ψ x = orbitMap φ κ (a, q) := by
    rintro x hx ⟨⟨a, q⟩, ⟨-, hq⟩, e⟩
    exact ⟨q, hq, a, h.orbit_neg x hx q hq a e.symm, e.symm⟩
  have hnotO : ∀ x ∈ B, Ψ x ∉ O → ∀ q ∉ Z, ∀ t, Ψ' x ≠ orbitMap φ κ (t, q) :=
    fun x _ hxO q hq t e => hxO (by rw [← hoff x hxO, e]; exact hmemO q hq t)
  have hinj : InjOn Ψ' B := by
    intro x hx y hy e
    by_cases hxO : Ψ x ∈ O <;> by_cases hyO : Ψ y ∈ O
    · obtain ⟨q, hq, a, -, ex⟩ := hsplit x hx hxO
      obtain ⟨p, hp, b, -, ey⟩ := hsplit y hy hyO
      rw [hon x q hq a ex, hon y p hp b ey] at e
      obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (h.injOn_orbit (mk_mem_prod (mem_univ _) hq)
        (mk_mem_prod (mem_univ _) hp) e)
      exact h.injOn hx hy (by rw [ex, ey, (hmono _).injective h1])
    · obtain ⟨q, hq, a, -, ex⟩ := hsplit x hx hxO
      rw [hon x q hq a ex] at e
      exact absurd e.symm (hnotO y hy hyO q hq _)
    · obtain ⟨p, hp, b, -, ey⟩ := hsplit y hy hyO
      rw [hon y p hp b ey] at e
      exact absurd e (hnotO x hx hxO p hp _)
    · rw [hoff x hxO, hoff y hyO] at e
      exact h.injOn hx hy e
  have hneg' : ∀ q ∉ Z, ∀ t < 0, φ t (φ (g q) (κ q)) ∈ Ψ' '' B := by
    intro q hq t ht
    set a₀ := min (-S) (t + g q) - 1
    have ha₀ : new q a₀ = a₀ := by
      simp [hnew, hβ0 a₀ ((sub_le_self _ zero_le_one).trans (min_le_left _ _))]
    obtain ⟨a, ha, e⟩ := intermediate_value_Ioo (by
        have := min_le_left (-S) (t + g q); linarith : a₀ ≤ 0)
      (fun a _ => (hnewd q a).continuousAt.continuousWithinAt)
      (show t + g q ∈ Ioo (new q a₀) (new q 0) from ⟨by
        rw [ha₀]; have := min_le_right (-S) (t + g q); linarith, by rw [hnew0]; linarith⟩)
    obtain ⟨x, hx, ex⟩ := hneg q hq a ha.2
    exact ⟨x, hx, by rw [hadd, hon x q hq a ex, e]⟩
  have hunion : ∀ Φ : EuclideanSpace ℝ (Fin 4) → M, ∀ c : SphereThree → ℝ,
      (∀ x ∈ B, Ψ x ∈ O → Φ x ∈ O) → (∀ x ∈ B, Ψ x ∉ O → Φ x = Ψ x) →
      (∀ q ∉ Z, ∀ t < 0, orbitMap φ κ (t + c q, q) ∈ Φ '' B) →
      Φ '' B ∪ {x | ∃ q ∉ Z, ∃ t ≥ 0, orbitMap φ κ (t + c q, q) = x} = (Ψ '' B \ O) ∪ O := by
    intro Φ c hin hout hn
    refine Subset.antisymm ?_ ?_
    · rintro y (⟨x, hx, rfl⟩ | ⟨q, hq, t, -, rfl⟩)
      · by_cases hxO : Ψ x ∈ O
        · exact .inr (hin x hx hxO)
        · exact .inl ⟨⟨x, hx, (hout x hx hxO).symm⟩, by rwa [hout x hx hxO]⟩
      · exact .inr (hmemO q hq _)
    · rintro y (⟨⟨x, hx, rfl⟩, hxO⟩ | ⟨⟨a, q⟩, ⟨-, hq⟩, rfl⟩)
      · exact .inl ⟨x, hx, hout x hx hxO⟩
      · rcases lt_or_ge (a - c q) 0 with hlt | hge
        · have := hn q hq _ hlt
          rw [sub_add_cancel] at this
          exact .inl this
        · exact .inr ⟨q, hq, _, hge, by rw [sub_add_cancel]⟩
  have himage : Ψ' '' B ∪ {x | ∃ q ∉ Z, ∃ t ≥ 0, φ t (φ (g q) (κ q)) = x} =
      Ψ '' B ∪ {x | ∃ q ∉ Z, ∃ t ≥ 0, φ t (κ q) = x} := by
    have h1 := hunion Ψ' g (fun x hx hxO => by
      obtain ⟨q, hq, a, -, ex⟩ := hsplit x hx hxO
      rw [hon x q hq a ex]; exact hmemO q hq _) (fun x _ => hoff x)
      (fun q hq t ht => hadd q t ▸ hneg' q hq t ht)
    have h2 := hunion Ψ 0 (fun _ _ => id) (fun _ _ _ => rfl)
      (fun q hq t ht => by rw [Pi.zero_apply, add_zero]; exact hneg q hq t ht)
    simp only [Pi.zero_apply, add_zero, ← hadd] at h1 h2 ⊢
    exact h1.trans h2.symm
  -- where the time is used the orbits form a compact set
  set K := orbitMap φ κ '' (Icc (-S) 0 ×ˢ tsupport g) with hK
  have hsupp : ∀ q ∈ tsupport g, q ∉ Z := fun q hq => disjoint_left.1 hgZ hq
  have hKc : IsCompact K :=
      (isCompact_Icc.prod (isClosed_tsupport g).isCompact).image_of_continuousOn
    fun q hq => (h.isLocalDiffeomorphAt_orbit q.2 (hsupp _ hq.2) q.1).contMDiffAt.continuousAt
      |>.continuousWithinAt
  have hKO : K ⊆ O := image_mono fun q hq => ⟨mem_univ _, hsupp _ hq.2⟩
  have hfix : ∀ x ∈ B, Ψ x ∉ K → Ψ' x = Ψ x := by
    intro x hx hxK
    by_cases hxO : Ψ x ∈ O
    · obtain ⟨q, hq, a, ha, ex⟩ := hsplit x hx hxO
      have : g q * β a = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
        exact hxK ⟨(a, q), ⟨⟨le_of_not_ge fun hle => h2 (hβ0 a hle), ha.le⟩,
          subset_tsupport g h1⟩, ex.symm⟩
      rw [hon x q hq a ex, ex]
      show orbitMap φ κ (a + g q * β a, q) = _
      rw [this, add_zero]
    · exact hoff x hxO
  have hlocal : ∀ x ∈ B, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Ψ' x := by
    intro x hx
    by_cases hxK : Ψ x ∈ K
    · obtain ⟨q, hq, a, -, ex⟩ := hsplit x hx (hKO hxK)
      set U : Set (EuclideanSpace ℝ (Fin 4)) := {0}ᶜ ∩ Ball.direction ⁻¹' Zᶜ
      have hU : IsOpen U := Ball.contMDiffOn_direction.continuousOn.isOpen_inter_preimage
        isOpen_compl_singleton h.isClosed.isOpen_compl
      have hU0 : (0 : EuclideanSpace ℝ (Fin 4)) ∉ U := fun h0 => h0.1 rfl
      set y := Real.exp a • (q : EuclideanSpace ℝ (Fin 4)) with hy
      have hdy : Ball.direction y = q := direction_smul (Real.exp_pos a) q
      have hyU : y ∈ U := ⟨smul_ne_zero (Real.exp_pos a).ne' (ne_zero_of_mem_unit_sphere q),
        show Ball.direction y ∈ Zᶜ by rw [hdy]; exact hq⟩
      have hnorm : ‖y‖ = Real.exp a := by
        rw [hy, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos a).le]
      have hlog : ∀ᶠ s : ℝ in 𝓝 1,
          Real.log ‖s • y‖ = Real.log s + a ∧ Ball.direction (s • y) = q := by
        filter_upwards [eventually_gt_nhds one_pos] with s hs
        refine ⟨?_, by rw [hy, smul_smul]; exact direction_smul (by positivity) q⟩
        rw [norm_smul, hnorm, Real.norm_of_nonneg hs.le, Real.log_mul hs.ne'
          (Real.exp_pos a).ne', Real.log_exp]
      have hL : ContDiffOn ℝ ∞ (fun z => Real.log ‖z‖) U := fun z hz =>
        ((contDiffAt_norm ℝ hz.1).log (norm_ne_zero_iff.2 hz.1)).contDiffWithinAt
      have hder : HasDerivAt (fun s : ℝ => Real.log s + a) 1 1 := by
        simpa using (Real.hasDerivAt_log one_ne_zero).add_const a
      have hQ := h.isLocalDiffeomorphAt_radial hU hyU hU0 (hdy ▸ hq) hL
        (hder.congr_of_eventuallyEq (hlog.mono fun s hs => hs.1)) one_ne_zero
      obtain ⟨Φ, hyΦ, heΦ⟩ := hQ
      have hQy : φ (Real.log ‖y‖) (κ (Ball.direction y)) = Ψ x := by
        rw [hdy, hnorm, Real.log_exp]; exact ex.symm
      have heq : Ψ x = Φ y := hQy.symm.trans (heΦ hyΦ)
      have hxΦ : Ψ x ∈ Φ.target := heq ▸ Φ.map_source hyΦ
      have hinvy : Φ.symm (Ψ x) = y := by rw [heq]; exact Φ.left_inv hyΦ
      have hT : ContDiffOn ℝ ∞
          (fun z => Real.log ‖z‖ + g (Ball.direction z) * β (Real.log ‖z‖)) U := by
        refine hL.add (ContDiffOn.mul ?_ (hβ.comp_contDiffOn hL))
        exact contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn
          (Ball.contMDiffOn_direction.mono inter_subset_left))
      have hD : HasDerivAt
          (fun s : ℝ => Real.log ‖s • y‖ + g (Ball.direction (s • y)) * β (Real.log ‖s • y‖))
          (1 + g q * deriv β a) 1 := by
        have h1 := (hnewd q a).comp_of_eq 1 hder (by simp)
        rw [mul_one] at h1
        refine h1.congr_of_eventuallyEq (hlog.mono fun s hs => ?_)
        simp only [hs.1, hs.2, hnew, Function.comp_apply]
      have hR := h.isLocalDiffeomorphAt_radial hU hyU hU0 (hdy ▸ hq) hT hD (hpos q a).ne'
      have hΦs : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Φ.symm (Ψ x) :=
        ⟨Φ.symm, hxΦ, fun _ _ => rfl⟩
      refine (((h.isLocalDiffeomorphAt x hx).comp (K := 𝓡 4) (P := EuclideanSpace ℝ (Fin 4))
        (g := Φ.symm) (hg := hΦs)).comp (K := 𝓡 4) (P := M)
        (g := fun z => φ (Real.log ‖z‖ + g (Ball.direction z) * β (Real.log ‖z‖))
          (κ (Ball.direction z)))
        (hg := by rw [Function.comp_apply, hinvy]; exact hR)).congr_of_eventuallyEq ?_
      have hcont := (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt
      filter_upwards [hcont.preimage_mem_nhds (Φ.open_target.mem_nhds hxΦ),
        (hΦs.contMDiffAt.continuousAt.comp hcont).preimage_mem_nhds
          (hU.mem_nhds (by rw [Function.comp_apply, hinvy]; exact hyU))] with z hz hzU
      have hw : φ (Real.log ‖Φ.symm (Ψ z)‖) (κ (Ball.direction (Φ.symm (Ψ z)))) = Ψ z := by
        refine (heΦ (Φ.symm.map_source hz)).trans ?_
        exact Φ.right_inv hz
      simp only [Function.comp_apply]
      exact hon z _ hzU.2 _ hw.symm
    · refine (h.isLocalDiffeomorphAt x hx).congr_of_eventuallyEq ?_
      filter_upwards [h.isOpen.mem_nhds hx,
        (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.preimage_mem_nhds
          (hKc.isClosed.isOpen_compl.mem_nhds hxK)] with z hz hzK
      exact hfix z hz hzK
  refine ⟨Ψ', ?_, ?_, himage, hneg'⟩
  · exact
      { isClosed := h.isClosed
        isOpen := h.isOpen
        subset_ball := h.subset_ball
        smul_mem_iff := h.smul_mem_iff
        isLocalDiffeomorphAt := hlocal
        injOn := hinj
        collar := fun q hq r hr => by
          rw [hadd, hon _ q hq _ (h.collar q hq r hr)]
          show orbitMap φ κ (Real.log r + g q * β (Real.log r), q) = _
          rw [hβ1 _ (neg_two_fifths_le_log_inv_sqrt_two.trans
              (Real.log_le_log inv_sqrt_two_pos hr.1.le)),
            mul_one]
        isLocalDiffeomorphAt_orbit := fun q hq t => by
          let D : (ℝ × SphereThree) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯
              (ℝ × SphereThree) :=
            { toFun := fun z => (z.1 + g z.2, z.2)
              invFun := fun z => (z.1 - g z.2, z.2)
              left_inv := fun z => by simp
              right_inv := fun z => by simp
              contMDiff_toFun := (contMDiff_fst.add (hg.comp contMDiff_snd)).prodMk contMDiff_snd
              contMDiff_invFun :=
                (contMDiff_fst.sub (hg.comp contMDiff_snd)).prodMk contMDiff_snd }
          refine (((D.isLocalDiffeomorph (t, q))).comp (K := 𝓡 4) (P := M)
            (g := orbitMap φ κ) (hg := h.isLocalDiffeomorphAt_orbit q hq _)).congr_of_eventuallyEq
            (.of_forall fun z => ?_)
          exact hadd z.2 z.1
        injOn_orbit := fun z hz w hw e => by
          simp only [orbitMap, hadd] at e
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injOn_orbit (mk_mem_prod (mem_univ _) hz.2)
            (mk_mem_prod (mem_univ _) hw.2) e)
          simp only at h1 h2
          exact Prod.ext (by rw [h2] at h1; linarith) h2
        orbit_neg := fun x hx p hp t e => by
          rw [hadd] at e
          by_cases hxO : Ψ x ∈ O
          · obtain ⟨q, hq, a, ha, ex⟩ := hsplit x hx hxO
            rw [hon x q hq a ex] at e
            obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (h.injOn_orbit (mk_mem_prod (mem_univ _) hq)
              (mk_mem_prod (mem_univ _) hp) e)
            have := hmono q ha
            simp only at h1
            rw [hnew0] at this
            linarith
          · exact absurd e (hnotO x hx hxO p hp _) }
  intro o₀ o ho x hx
  by_cases hxK : Ψ x ∈ K
  swap
  · exact (ho x hx).congr (by
      filter_upwards [h.isOpen.mem_nhds hx,
        (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.preimage_mem_nhds
          (hKc.isClosed.isOpen_compl.mem_nhds hxK)] with z hz hzK
      exact hfix z hz hzK)
  -- along the orbit back to where nothing moves
  obtain ⟨q, hq, a, ha, ex⟩ := hsplit x hx (hKO hxK)
  have : Nonempty (EuclideanSpace ℝ (Fin 4)) := ⟨0⟩
  let P := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := Ψ) (U := B)
    (fun z : B => h.isLocalDiffeomorphAt z z.2) h.injOn h.isOpen
  set b := min a (-S) - 1
  set s := P.symm '' ((fun u => orbitMap φ κ (u, q)) '' Icc b a) with hs
  have hsub : ∀ u ∈ Icc b a, orbitMap φ κ (u, q) ∈ Ψ '' B := fun u hu =>
    hneg q hq u (hu.2.trans_lt ha)
  have hPs : ∀ z ∈ B, P.symm (Ψ z) = z := fun z hz => P.left_inv hz
  have hsB : s ⊆ B := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨z, hz, ez⟩ := hsub u hu
    simp only
    rw [← ez, hPs z hz]; exact hz
  have hcon : IsPreconnected s := by
    refine (isPreconnected_Icc.image _ fun u _ => ?_).image _
        (P.symm.contMDiffOn_toFun.continuousOn.mono
      (by rintro _ ⟨u, hu, rfl⟩; exact hsub u hu))
    exact (ContinuousAt.comp (f := fun u : ℝ => (u, q))
      (h.isLocalDiffeomorphAt_orbit q hq u).contMDiffAt.continuousAt
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  have hba : b ≤ a := (sub_le_self _ zero_le_one).trans (min_le_left _ _)
  have hxs : x ∈ s := ⟨Ψ x, ⟨a, ⟨hba, le_rfl⟩, ex.symm⟩, hPs x hx⟩
  obtain ⟨z, hz, ez⟩ := hsub b ⟨le_rfl, hba⟩
  have hzs : z ∈ s := ⟨Ψ z, ⟨b, ⟨le_rfl, hba⟩, ez.symm⟩, hPs z hz⟩
  have hzK : Ψ z ∉ K := by
    rintro ⟨⟨u, p⟩, ⟨hu, hp⟩, e⟩
    rw [ez] at e
    obtain ⟨h1, -⟩ := Prod.ext_iff.1 (h.injOn_orbit (mk_mem_prod (mem_univ _) (hsupp p hp))
      (mk_mem_prod (mem_univ _) hq) e)
    simp only at h1
    have := min_le_right a (-S)
    linarith [hu.1]
  refine PreservesOrientationAt.of_isPreconnected hcon
    (fun w hw => (hlocal w (hsB hw)).contMDiffAt.of_le (by simp))
    (fun w hw => bijective_differential (hlocal w (hsB hw)) (by simp)) hzs ?_ hxs
  exact (ho z hz).congr (by
    filter_upwards [h.isOpen.mem_nhds hz,
      (h.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt.preimage_mem_nhds
        (hKc.isClosed.isOpen_compl.mem_nhds hzK)] with w hw hwK
    exact hfix w hw hwK)

end Canon.FlowHandle

end
