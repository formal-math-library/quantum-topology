import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Lemmas.Topology.ContinuousLog
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# Simple closed curves on the torus

A simple closed curve on the torus represents either the trivial class or one that is no proper
power. Its lift to the plane is disjoint from a translate by the root of its class; in the
cylinder of the class this translate is a rotation, and a Jordan curve round the origin meets all
of its rotations.
-/

noncomputable section

open Metric Set Topology Function Bornology

namespace Canon

/-- A Jordan curve whose domain contains the origin meets its image under each rotation about
the origin. -/
theorem exists_mem_range_smul {γ : Circle → ℂ} (hγ : Continuous γ) {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩb : IsBounded Ω) (hΩc : IsConnected Ω) (hfr : frontier Ω = range γ) (h0 : (0 : ℂ) ∈ Ω)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∃ z ∈ range γ, ζ * z ∈ range γ := by
  by_contra! hd
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  obtain ⟨m, hm, hmax⟩ := hΩb.isCompact_closure.exists_isMaxOn ⟨0, subset_closure h0⟩
    continuous_norm.continuousOn
  -- no point of the open domain has largest modulus
  have hout : ∀ x ∈ Ω, ‖x‖ < ‖m‖ := by
    intro x hx
    refine lt_of_le_of_ne (hmax (subset_closure hx)) fun heq => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩo x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · have h1 : ((ε / 2 : ℝ) : ℂ) ∈ Ω := hball (by simp [abs_of_pos hε]; linarith)
      have h2 : ‖((ε / 2 : ℝ) : ℂ)‖ ≤ ‖m‖ := hmax (subset_closure h1)
      rw [norm_zero] at heq
      simp [← heq, abs_of_pos hε] at h2
      linarith
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 : ((1 + ε / (2 * ‖x‖) : ℝ) : ℂ) * x ∈ Ω := hball (by
        rw [mem_ball, dist_eq_norm,
          show ((1 + ε / (2 * ‖x‖) : ℝ) : ℂ) * x - x = ((ε / (2 * ‖x‖) : ℝ) : ℂ) * x by
            push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith)
      have h2 : ‖((1 + ε / (2 * ‖x‖) : ℝ) : ℂ) * x‖ ≤ ‖m‖ := hmax (subset_closure h1)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← heq, add_mul,
        one_mul] at h2
      have : 0 < ε / (2 * ‖x‖) * ‖x‖ := by positivity
      linarith
  have hmC : m ∈ range γ := by
    rw [← hfr, hΩo.frontier_eq]
    exact ⟨hm, fun h => lt_irrefl _ (hout m h)⟩
  let R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ζ hζ0
  have hR : ∀ z, R z = ζ * z := fun z => rfl
  -- the rotated curve is connected and misses the curve, so lies on one side of it
  have hin : ¬ R '' range γ ⊆ Ω := fun h =>
    (hout _ (h ⟨m, hmC, rfl⟩)).ne (by rw [hR, norm_mul, hζ, one_mul])
  have hin' : ¬ range γ ⊆ R '' Ω := fun h => by
    obtain ⟨y, hy, hym⟩ := h hmC
    exact (hout y hy).ne (by rw [← hym, hR, norm_mul, hζ, one_mul])
  have hside : R '' range γ ∩ closure Ω = ∅ := by
    by_contra hne
    obtain ⟨y, hyR, hyc⟩ := nonempty_iff_ne_empty.mpr hne
    have hyn : y ∉ frontier Ω := by
      rw [hfr]
      obtain ⟨z, hz, rfl⟩ := hyR
      exact hd z hz
    refine hin (IsPreconnected.subset_left_of_subset_union hΩo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_)
      ⟨y, hyR, by_contra fun h => hyn (hΩo.frontier_eq ▸ ⟨hyc, h⟩)⟩
      ((isPreconnected_range hγ).image R R.continuous.continuousOn))
    obtain ⟨z, hz, rfl⟩ := hw
    by_contra h
    rw [mem_union, mem_compl_iff, not_or, not_not] at h
    exact hd z hz (hfr ▸ hΩo.frontier_eq ▸ ⟨h.2, h.1⟩)
  have hside' : range γ ∩ closure (R '' Ω) = ∅ := by
    by_contra hne
    obtain ⟨y, hyC, hyc⟩ := nonempty_iff_ne_empty.mpr hne
    have hfR : frontier (R '' Ω) = R '' range γ := by rw [← R.image_frontier, hfr]
    have hRo : IsOpen (R '' Ω) := R.isOpenMap _ hΩo
    have hyn : y ∉ frontier (R '' Ω) := by
      rw [hfR]
      rintro ⟨z, hz, rfl⟩
      exact hd z hz hyC
    refine hin' (IsPreconnected.subset_left_of_subset_union hRo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun w hw => ?_)
      ⟨y, hyC, by_contra fun h => hyn (hRo.frontier_eq ▸ ⟨hyc, h⟩)⟩ (isPreconnected_range hγ))
    by_contra h
    rw [mem_union, mem_compl_iff, not_or, not_not] at h
    obtain ⟨z, hz, rfl⟩ : w ∈ R '' range γ := hfR ▸ hRo.frontier_eq ▸ ⟨h.2, h.1⟩
    exact hd z hz hw
  -- both domains contain the origin, so they coincide
  have h0' : (0 : ℂ) ∈ R '' Ω := ⟨0, h0, by rw [hR, mul_zero]⟩
  have hsub : ∀ {U V : Set ℂ}, IsPreconnected U → IsOpen V → (0 : ℂ) ∈ U → (0 : ℂ) ∈ V →
      frontier V ∩ U = ∅ → U ⊆ V := fun {U V} hU hV hU0 hV0 he =>
    IsPreconnected.subset_left_of_subset_union hV isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun w hw => by_contra fun h => by
        rw [mem_union, mem_compl_iff, not_or, not_not] at h
        exact eq_empty_iff_forall_notMem.mp he w ⟨hV.frontier_eq ▸ ⟨h.2, h.1⟩, hw⟩)
      ⟨0, hU0, hV0⟩ hU
  have heq : R '' Ω = Ω := by
    refine subset_antisymm (hsub (hΩc.isPreconnected.image R R.continuous.continuousOn) hΩo h0'
      h0 ?_) (hsub hΩc.isPreconnected (R.isOpenMap _ hΩo) h0 h0' ?_)
    · rw [hfr]
      exact eq_empty_of_subset_empty fun w hw =>
        eq_empty_iff_forall_notMem.mp hside' w ⟨hw.1, subset_closure hw.2⟩ |>.elim
    · rw [← R.image_frontier, hfr]
      exact eq_empty_of_subset_empty fun w hw =>
        eq_empty_iff_forall_notMem.mp hside w ⟨hw.1, subset_closure hw.2⟩ |>.elim
  have : R m ∈ range γ := by
    rw [← hfr, ← heq, ← R.image_frontier, hfr]
    exact ⟨m, hmC, rfl⟩
  exact hd m hmC this

/-- A curve in the plane with `L (t + 2π) = L t + n • w` that meets none of its translates by
multiples of `w`, other than those coming from its period, has `|n| ≤ 1`. -/
theorem natAbs_le_one_of_strand {L : ℝ → ℂ} (hL : Continuous L) {w : ℂ} (hw : w ≠ 0) {n : ℤ}
    (hper : ∀ t, L (t + 2 * Real.pi) = L t + n • w)
    (hinj : ∀ (s t : ℝ) (k : ℤ), L s - L t = k • w → ∃ m : ℤ, s = t + m * (2 * Real.pi)) :
    n.natAbs ≤ 1 := by
  by_contra hn
  have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr fun h => by simp [h] at hn
  have hperm : ∀ (m : ℤ) t, L (t + m * (2 * Real.pi)) = L t + (m * n : ℤ) • w := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro t
      rw [show t + ((i : ℤ) + 1 : ℤ) * (2 * Real.pi) = t + (i : ℤ) * (2 * Real.pi) + 2 * Real.pi
        by push_cast; ring, hper, ih, add_mul, one_mul, add_smul, add_assoc]
    | pred i ih =>
      intro t
      have h := hper (t + (-(i : ℤ) - 1 : ℤ) * (2 * Real.pi))
      rw [show t + (-(i : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi =
        t + (-(i : ℤ) : ℤ) * (2 * Real.pi) by push_cast; ring, ih] at h
      rw [← sub_eq_iff_eq_add.mpr h, sub_mul, one_mul, sub_smul, add_sub_assoc]
  -- the curve in the cylinder of `n • w`
  set ψ : ℝ → ℂ := fun t => 2 * Real.pi * Complex.I * L t / (n * w) with hψ
  have hψper : ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi * Complex.I := by
    intro t
    simp only [hψ, hper, zsmul_eq_mul]
    field_simp
  have hψc : Continuous ψ := by fun_prop
  have hexp : IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hfib : ∀ s t, Circle.exp s = Circle.exp t → Complex.exp (ψ s) = Complex.exp (ψ t) := by
    intro s t h
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.mp h
    have : ψ (t + m * (2 * Real.pi)) = ψ t + m * (2 * Real.pi * Complex.I) := by
      simp only [hψ, hperm, zsmul_eq_mul]
      push_cast
      field_simp
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set J : Circle → ℂ := fun u => Complex.exp (ψ (Function.surjInv Circle.exp_surjective u))
  have hJ : ∀ t, J (Circle.exp t) = Complex.exp (ψ t) := fun t =>
    hfib _ _ (Function.surjInv_eq Circle.exp_surjective _)
  have hJc : Continuous J := hexp.continuous_iff.mpr
    ((Complex.continuous_exp.comp hψc).congr fun t => (hJ t).symm)
  have hcyl : ∀ s t (j : ℤ), Complex.exp (ψ s) =
      Complex.exp (2 * Real.pi * Complex.I * j / n) * Complex.exp (ψ t) →
        ∃ m : ℤ, s = t + m * (2 * Real.pi) ∧ ∃ k : ℤ, m * n = j + k * n := by
    intro s t j h
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k, hk⟩ := h
    have hst : L s - L t = (j + k * n : ℤ) • w := by
      simp only [hψ] at hk
      have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp at hk
      rw [zsmul_eq_mul]
      push_cast
      linear_combination hk
    obtain ⟨m, rfl⟩ := hinj s t _ hst
    refine ⟨m, rfl, k, ?_⟩
    rw [hperm, add_sub_cancel_left, zsmul_eq_mul, zsmul_eq_mul] at hst
    exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ hw hst)
  have hJi : Injective J := by
    intro u v h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    rw [hJ, hJ] at h
    obtain ⟨m, rfl, -⟩ := hcyl s t 0 (by simpa using h)
    exact Circle.exp_eq_exp.mpr ⟨m, rfl⟩
  obtain ⟨F, hFc, hFi, hFS, hΩo, hΩb, -, hfr⟩ := exists_jordan_disc hJc hJi
  have hJ0 : ∀ u, J u ≠ 0 := fun u => Complex.exp_ne_zero _
  by_cases h0 : (0 : ℂ) ∈ F '' ball 0 1
  · -- the curve goes round the origin, so it meets its rotation
    obtain ⟨z, ⟨u, rfl⟩, v, hv⟩ := exists_mem_range_smul hJc hΩo hΩb
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩ |>.image F
        (hFc.mono ball_subset_closedBall)) hfr h0
      (ζ := Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) / n))
      (by rw [Complex.norm_exp]; simp [Complex.div_intCast_re])
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [hJ, hJ] at hv
    obtain ⟨m, -, k, hk⟩ := hcyl s t 1 hv
    have : n ∣ 1 := ⟨m - k, by linear_combination -hk⟩
    exact hn (Int.isUnit_iff_natAbs_eq.mp (isUnit_of_dvd_one this)).le
  · -- otherwise the curve has a logarithm, but its logarithm is not periodic
    have hB : ∀ z ∈ closedBall (0 : ℂ) 1, F z ≠ 0 := by
      intro z hz hz0
      rcases (mem_closedBall.mp hz).eq_or_lt with h | h
      · obtain ⟨u, hu⟩ : F z ∈ range J := hFS ▸ ⟨z, mem_sphere.mpr h, rfl⟩
        exact hJ0 u (hu.trans hz0)
      · exact h0 ⟨z, mem_ball.mpr h, hz0⟩
    have hcv : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      hcv.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) := hcv.locallyPathConnectedSpace
    have hFc' : Continuous fun z : closedBall (0 : ℂ) 1 => F z :=
      continuousOn_iff_continuous_domRestrict.mp hFc
    obtain ⟨θ, hθc, hθ⟩ := exists_continuous_log hFc' fun z => hB z z.2
    have hemb : IsEmbedding fun z : closedBall (0 : ℂ) 1 => F z :=
      (hFc'.isClosedEmbedding fun a b h => Subtype.ext (hFi a.2 b.2 h)).isEmbedding
    have hpt : ∀ u, ∃ z : closedBall (0 : ℂ) 1, F z = J u := fun u => by
      obtain ⟨z, hz, hzu⟩ := hFS.symm ▸ mem_range_self (f := J) u
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, hzu⟩
    choose g hg using hpt
    have hgc : Continuous g := hemb.isInducing.continuous_iff.mpr (hJc.congr fun u => (hg u).symm)
    have hdiff : ∀ t, ∃ k : ℤ, θ (g (Circle.exp t)) = ψ t + k * (2 * Real.pi * Complex.I) :=
      fun t => Complex.exp_eq_exp_iff_exists_int.mp (by rw [hθ, hg, hJ])
    choose k hk using hdiff
    have hkc : Continuous fun t => (k t : ℝ) := by
      have : Continuous fun t => ((θ (g (Circle.exp t)) - ψ t).im / (2 * Real.pi)) := by fun_prop
      exact this.congr fun t => by simp [hk]
    have hkconst : IsLocallyConstant k :=
      IsLocallyConstant.iff_continuous _ |>.mpr
        (Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuous_iff.mpr hkc)
    have h1 := hk 0
    have h2 := hk (2 * Real.pi)
    rw [Circle.exp_two_pi, ← Circle.exp_zero, h1,
      hkconst.apply_eq_of_preconnectedSpace (2 * Real.pi) 0,
      show ψ (2 * Real.pi) = ψ 0 + 2 * Real.pi * Complex.I by simpa using hψper 0] at h2
    have : (2 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination -h2
    simp [Real.pi_ne_zero] at this

/-- A simple closed curve on the torus of non-trivial class is no proper power. -/
theorem curveClass_torus_primitive (c : C(Circle, Torus)) (hc : Injective c)
    (h1 : curveClass c ≠ 1) (b : FundamentalGroup Torus (c 1)) (n : ℤ) (hb : b ^ n = curveClass c) :
    n = 1 ∨ n = -1 := by
  -- the degree of a coordinate
  let rot : Bool → C(Torus, Circle) := fun i =>
    if i then ⟨fun z => z.1 * (c 1).1⁻¹, by fun_prop⟩ else ⟨fun z => z.2 * (c 1).2⁻¹, by fun_prop⟩
  have hrot : ∀ i, rot i (c 1) = 1 := fun i => by cases i <;> simp [rot]
  let deg : Bool → FundamentalGroup Torus (c 1) →* Multiplicative ℤ := fun i =>
    Circle.degreeEquiv.toMonoidHom.comp (FundamentalGroup.mapOfEq (rot i) (hrot i))
  have hexists : ∀ i, ∃ M : C(ℝ, ℝ), ∀ t, Circle.exp (M t) = rot i (c (Circle.exp t)) := fun i => by
    obtain ⟨M, ⟨-, hM⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨fun t => rot i (c (Circle.exp t)), by fun_prop⟩ (0 : ℝ) (0 : ℝ) (by simp [hrot])
    exact ⟨M, congrFun hM⟩
  choose M hM using hexists
  have hstep : ∀ i, ∃ d : ℤ, ∀ t, M i (t + 2 * Real.pi) = M i t + d * (2 * Real.pi) := by
    intro i
    have h : ∀ t, ∃ k : ℤ, M i (t + 2 * Real.pi) = M i t + k * (2 * Real.pi) := fun t =>
      Circle.exp_eq_exp.mp (by rw [hM, hM, Circle.exp_add_two_pi])
    choose k hk using h
    have hkc : Continuous fun t => (k t : ℝ) := by
      have : Continuous fun t => (M i (t + 2 * Real.pi) - M i t) / (2 * Real.pi) := by fun_prop
      exact this.congr fun t => by rw [hk]; field_simp; ring
    have hkconst : IsLocallyConstant k :=
      IsLocallyConstant.iff_continuous _ |>.mpr
        (Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuous_iff.mpr hkc)
    exact ⟨k 0, fun t => by rw [hk, hkconst.apply_eq_of_preconnectedSpace t 0]⟩
  choose d hd using hstep
  have hdeg : ∀ i, deg i (curveClass c) = Multiplicative.ofAdd (d i) := by
    intro i
    show Circle.degreeEquiv (FundamentalGroup.mapOfEq (rot i) (hrot i) (curveClass c)) = _
    rw [FundamentalGroup.mapOfEq_apply]
    refine Circle.degreeEquiv_of_lift
      (p := ((circlePath.map c.continuous).map (rot i).continuous).cast (hrot i).symm (hrot i).symm)
      ⟨fun s => M i (2 * Real.pi * s), by fun_prop⟩ (fun s => ?_) ?_
    · exact hM i _
    · have := hd i 0
      simp only [zero_add] at this
      simp [this]
      ring
  set L : ℝ → ℂ := fun t => M true t + M false t * Complex.I with hLdef
  have hLc : Continuous L := by fun_prop
  -- the curve of zero degree is null-homotopic
  have hd0 : d true ≠ 0 ∨ d false ≠ 0 := by
    by_contra! h
    refine h1 ?_
    have hfib : ∀ s t, Circle.exp s = Circle.exp t → L s = L t := by
      intro s t hst
      obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.mp hst
      have hp : Function.Periodic L (2 * Real.pi) := fun u => by
        simp [hLdef, hd, h.1, h.2]
      exact hp.int_mul m t
    let g : C(Circle, ℂ) := ⟨fun u => L (Function.surjInv Circle.exp_surjective u),
      (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr
        (hLc.congr fun t => (hfib _ _ (Function.surjInv_eq Circle.exp_surjective _)).symm)⟩
    let p : C(ℂ, Torus) :=
      ⟨fun z => (Circle.exp z.re * (c 1).1, Circle.exp z.im * (c 1).2), by fun_prop⟩
    have hcp : c = p.comp g := by
      ext u : 1
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      have hgt : g (Circle.exp t) = L t :=
        hfib _ _ (Function.surjInv_eq Circle.exp_surjective _)
      simp only [ContinuousMap.comp_apply, hgt]
      simp [p, hLdef, hM, rot]
    have : ∀ c' : C(Circle, Torus), c' = p.comp g → curveClass c' = 1 := by
      rintro _ rfl
      rw [curveClass, fundamentalGroup_map_comp]
      have : Subsingleton (FundamentalGroup ℂ (g 1)) :=
        inferInstanceAs (Subsingleton (Path.Homotopic.Quotient (g 1) (g 1)))
      exact (congrArg _ (Subsingleton.elim (FundamentalGroup.map g 1 _) 1)).trans
        (map_one (FundamentalGroup.map p (g 1)))
    exact this c hcp
  -- both degrees are divisible by the exponent
  have hdn : ∀ i, d i = n * Multiplicative.toAdd (deg i b) := fun i => by
    have := congrArg Multiplicative.toAdd (hdeg i)
    rw [← hb, map_zpow, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at this
    exact this.symm
  set w : ℂ := 2 * Real.pi * (((Multiplicative.toAdd (deg true b) : ℤ) : ℂ) +
    ((Multiplicative.toAdd (deg false b) : ℤ) : ℂ) * Complex.I) with hw
  have hw0 : w ≠ 0 := by
    intro h
    simp [hw, Complex.ext_iff, Real.pi_ne_zero] at h
    rcases hd0 with h' | h' <;> simp [hdn, h.1, h.2] at h'
  have hn : n ≠ 0 := fun h => by
    rw [h, zpow_zero] at hb
    exact h1 hb.symm
  have hle := natAbs_le_one_of_strand hLc hw0 (n := n)
    (fun t => by simp [hLdef, hw, hd, hdn]; ring)
    (fun s t k hk => by
      simp only [hLdef, hw, zsmul_eq_mul, Complex.ext_iff] at hk
      simp at hk
      have hs : c (Circle.exp s) = c (Circle.exp t) := by
        have e1 : rot true (c (Circle.exp s)) = rot true (c (Circle.exp t)) := by
          rw [← hM, ← hM, Circle.exp_eq_exp]
          exact ⟨k * Multiplicative.toAdd (deg true b), by push_cast; linarith [hk.1]⟩
        have e2 : rot false (c (Circle.exp s)) = rot false (c (Circle.exp t)) := by
          rw [← hM, ← hM, Circle.exp_eq_exp]
          exact ⟨k * Multiplicative.toAdd (deg false b), by push_cast; linarith [hk.2]⟩
        simp [rot] at e1 e2
        exact Prod.ext e1 e2
      exact Circle.exp_eq_exp.mp (hc hs))
  omega

end Canon

end
