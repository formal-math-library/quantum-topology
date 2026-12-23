/-
The rigid reducible trajectories over a circle of flat connections have opposite signs.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Translates
import Canon.Lemmas.MonopoleFloer.Decoupling.OppositeForms
import Canon.Lemmas.MonopoleFloer.Reducible.CosineForms
import Canon.Lemmas.MonopoleFloer.Reducible.MovingForms
import Canon.Lemmas.MonopoleFloer.Signs.OfficialKernels
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KernelBases

/-!
# Opposite signs

Over a circle of flat connections two rigid reducible trajectories go from one stable class to
another one, one on each side of the circle.  The operators over the cylinder along them, with one
condition on the one-forms, have the same sign.  The velocity of one trajectory is positive for this
condition, and the velocity of the other one is negative.  So the trajectories have opposite signs.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isSignOf_eq_neg`: **the signs are opposite**.
-/

open scoped Manifold ContDiff Quaternion Real BoundedContinuousFunction Topology
  RealInnerProductSpace
open Set Filter Manifold Manifold.FrameHodge MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

/-- **The sign of an operator whose kernel is a line**, from a condition which does not vanish on
this line. -/
private theorem InstantonKnot.HasKernelSign.eq_sign_mul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} {L : E →L[ℝ] F} {ψ : Fin 0 → F} {v : E} {s : ℤ}
    (h : HasKernelSign σ L ψ ![v] s) (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) (hf : L.IsFredholm)
    (hv : L v = 0) {ℓ : E →L[ℝ] Fin 1 → ℝ} (h0 : ℓ v 0 ≠ 0) :
    (withForms L ℓ).IsInvertible ∧ s = SignType.sign (ℓ v 0) * σ (withForms L ℓ) := by
  have hv' : ∀ j, L (![v] j) = 0 := Fin.forall_fin_one.2 hv
  obtain ⟨ℓ', hi, -, -⟩ := h.exists_withForms
  have hi' : (withForms L ℓ).IsInvertible := by
    refine isInvertible_withForms (Z := Unit) (L := fun _ => L) (ℓ := fun _ => ℓ) continuous_const
      (fun _ => hf) (z₀ := ()) (n := 0) hi (corner_withForms L ℓ') (fun _ x hx hx' => ?_) ()
    obtain ⟨B, hB⟩ := h.exists_matrix hv' (v := ![x]) (Fin.forall_fin_one.2 hx)
    have h1 : x = B 0 0 • v := by simpa using hB 0
    have h2 : B 0 0 * ℓ v 0 = 0 := by
      have h2 := congrFun hx' 0
      rwa [h1, map_smul] at h2
    rw [h1, (mul_eq_zero.1 h2).resolve_right h0, zero_smul]
  refine ⟨hi', ?_⟩
  obtain rfl : ψ = ![] := Subsingleton.elim _ _
  rcases h0.lt_or_gt with h1 | h1
  · have hσ' : Orients {L} σ :=
      ⟨fun h h' => hσ.mul_eq_sign (mem_of_eq_of_mem h hL) (mem_of_eq_of_mem h' hL)⟩
    have h𝒟 : IsOperatorClass {L} := isOperatorClass_of_isFredholm (fun h h' => by
      rw [mem_singleton_iff.1 h, mem_singleton_iff.1 h', sub_self]
      exact zero_mem _) (mem_singleton L) hf
    rw [sign_neg h1, (HasKernelSign.of_neg hσ' h𝒟 (mem_singleton L) hi' hv h1).eq hσ hL hv' h]
    simp
  · rw [sign_pos h1, (HasKernelSign.of_withForms (σ := σ) (w := ![v]) hi' (by simpa using h1)).eq
      hσ hL hv' h]
    simp

namespace MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {a b : D.BlownUpClass} {P : Set (ℝ → BlownUp D.Slice)}
  {γ : ℝ → BlownUp D.Slice}

/-- All members of a class of rigid trajectories are rigid. -/
private theorem of_mem_rigidReducibleTrajectories
    (hP : P ∈ rigidReducibleTrajectories _ _ _ a b) (hγ : γ ∈ P) :
    IsTrajectory _ _ _ a b γ ∧ (∀ t, (γ t).radius = 0) ∧
      HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ 1 ∧
      ¬ IsConstantModuloGauge D.isLocalFrameOn D.field γ ∧
      P = unparametrisedOrbit D.isLocalFrameOn D.field γ := by
  have hu0 := D.field_ne_zero
  obtain ⟨γ₀, h1, h2, h3, h4, rfl⟩ := hP
  have h5 := unparametrisedOrbit_eq hu0 hγ
  obtain ⟨s, g, hg, rfl⟩ := hγ
  have h6 := h1.comp_add_const s
  have h7 := h6.gauge D.contMDiff_field hu0 D.isTame hg
  refine ⟨h7, fun t => h3 (t + s), ?_, fun h8 => h2 fun t => ?_, h5.symm⟩
  · exact (h4.comp_add_const (T := boundaryVariations) (fun _ hv s t => hv (t + s)) s).gauge
      D.contMDiff_field hu0 D.isTame hg h6 fun _ _ hv => hv
  · obtain ⟨-, c, -, h9⟩ := exists_eq_const h7 h8
    have key (t : ℝ) : γ₀ t =
        c.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => (g y)⁻¹ := by
      rw [← congrFun h9 (t - s), sub_add_cancel, gauge_inv_gauge hu0 hg]
    exact ⟨fun _ => 1, const_mem_gaugeGroup norm_one, by rw [key, key 0, BlownUp.gauge_one]⟩

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {h : D.Slice → Fin 3 → ℝ} (hh : IsCosineAt D.isLocalFrameOn D.perturbation h)

include hD hh

/-- A member of a class of rigid trajectories whose forms go half round the circle, from time minus
infinity on. -/
private theorem exists_form_eq (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hP : P ∈ rigidReducibleTrajectories _ _ _ a b) (hγ : γ ∈ P) {c c' : BlownUp D.Slice}
    (h₀ : TendsToPoint D.frame atBot γ c) (h₁ : TendsToPoint D.frame atTop γ c') :
    ∃ δ ∈ P, TendsToPoint D.frame atBot δ c ∧ TendsToPoint D.frame atTop δ c' ∧
      ∃ (m : ℤ) (ς : ℝ), torusCoordinates D.frame ![h] c.form 0 = m ∧ ς * ς = 1 ∧
        ∀ t, (δ t).form = c.form + (ς * halfTurn D.frame h t) • coordinateForm D.frame h := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨h1, h2, h3, h4, rfl⟩ := of_mem_rigidReducibleTrajectories hP hγ
  obtain ⟨A, m, τ, ς, -, hm, hς, h5⟩ := h1.exists_form_eq hu hu0 hq h2 hf hh
    (h3.exists_form_ne hu hu0 hq h1 h2 hD.1 h4)
  have key {l : Filter ℝ} (hl : Tendsto (fun t => t + -τ) l l) {c : BlownUp D.Slice}
      (h : TendsToPoint D.frame l γ c) : TendsToPoint D.frame l (fun t => γ (t + -τ)) c :=
    ⟨fun w ε hε => hl.eventually (h.1 w ε hε), h.2.1.comp hl,
      fun w ε hε => hl.eventually (h.2.2 w ε hε)⟩
  have h6 : A = c.form := by
    refine funext fun y => tendsto_nhds_unique (f := fun t => (γ (t + -τ)).form y) (l := atBot) ?_
      (tendsto_of_tendsSmoothly (key (tendsto_atBot_add_const_right _ _ tendsto_id) h₀).1 y)
    have h7 := (((tendsto_halfTurn_atBot hh.formLengthSq_pos).const_mul ς).smul_const
      (coordinateForm D.frame h y)).const_add (A y)
    simp only [mul_zero, zero_smul, add_zero] at h7
    refine h7.congr fun t => ?_
    rw [h5, neg_add_cancel_right]
    rfl
  subst h6
  refine ⟨fun t => γ (t + -τ), ⟨-τ, mem_gaugeOrbit_self hu0 _⟩,
    key (tendsto_atBot_add_const_right _ _ tendsto_id) h₀,
    key (tendsto_atTop_add_const_right _ _ tendsto_id) h₁, m, ς, hm, hς, fun t => ?_⟩
  rw [h5, neg_add_cancel_right]

section

variable {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ' : HasCompactSupport χ) {A : D.Slice → Fin 3 → ℝ}
  {ς : ℝ} (hA : ∀ t, (γ t).form = A + (ς * halfTurn D.frame h t) • coordinateForm D.frame h)

include hχ hχ' hA

/-- The product of the velocity with a one-form on a part of the cylinder. -/
private theorem inner_velocity (hγ : IsTrajectory _ _ _ a b γ) :
    ⟪D.pathLp fun t => (0, (χ t • h, 0)), D.pathLp (velocity γ)⟫ =
      -(ς / 2) * ∫ t, χ t * deriv (halfTurn D.frame h) t := by
  obtain ⟨c, hc, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h₁⟩ := hγ.2.2.2.2
  have hL := hh.formLengthSq_pos
  have h1 := velocity_mem_decayingPaths D.contMDiff_field D.field_ne_zero D.isTame hγ
    (hD.1 _ hc.1) (hD.1 _ hc'.1) h₀ h₁
  have h2 : (fun t => (0, (χ t • h, 0)) : ExtendedPath D.Slice) ∈ decayingPaths D.Slice := by
    have h2 := smul_mem_decayingPaths (v := fun _ => (0, (h, 0))) hχ hχ' contMDiff_const
      ⟨(contMDiff_and_signature_eq_zero hh.mem_harmonicForms).1.comp contMDiff_snd, contMDiff_const⟩
    simpa using h2
  rw [inner_pathLp h2 h1 fun _ => rfl, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h3 (y : D.Slice) (k : Fin 3) : (velocity γ t).2.1 y k =
      ς * deriv (halfTurn D.frame h) t * (-2 / formLengthSq D.frame h * h y k) := by
    have h3 : deriv (fun s => (γ s).form y k) t =
        deriv (fun s => A y k + ς * halfTurn D.frame h s * coordinateForm D.frame h y k) t := by
      simp only [hA]
      rfl
    refine h3.trans ?_
    rw [deriv_const_add, deriv_mul_const_field, deriv_const_mul_field]
    rfl
  have h4 (y : D.Slice) : ⟪(0 : ℍ[ℝ]), (velocity γ t).2.2 y⟫ +
      1 / 4 * ∑ k, (χ t • h) y k * (velocity γ t).2.1 y k =
        -(ς / 2 * (χ t * deriv (halfTurn D.frame h) t) / formLengthSq D.frame h) *
          ∑ k, h y k ^ 2 := by
    simp only [inner_zero_left, h3, Pi.smul_apply, smul_eq_mul, zero_add, Fin.sum_univ_three]
    ring
  refine (integral_congr_ae (.of_forall h4)).trans ?_
  rw [integral_const_mul]
  refine Eq.trans ?_ (neg_mul _ _).symm
  show -(_ / _) * formLengthSq D.frame h = _
  field_simp

/-- The sign of a rigid trajectory from that of its operator with a condition on the one-forms. -/
private theorem eq_of_isSignOf (ha : a ∈ stableClasses _ _ _) (hb : b ∈ stableClasses _ _ _)
    {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsLimitLine ρ) {d : D.OrientationData} {μ : D.BlownUpClass → ℤ}
    (hd : GivesSigns (fun s t => ρ (Sum.map (placed hD) id s) (Sum.map (placed hD) id t)) d μ)
    (hP : P ∈ rigidReducibleTrajectories _ _ _ a b) (hγ : γ ∈ P)
    {x y : D.Point} {g : D.turns} (hx : x.1 = d.representative a)
    (hy : y.1 = (d.representative b).gauge (e := D.frame) D.isLocalFrameOn D.field
      (fun y => (g.1 y : ℂ)))
    (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
    {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t)) (hς : ς * ς = 1)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : χ ≠ 0) {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ}
    (hℓ : ∀ v i, ℓ v i = ⟪D.pathLp fun t => (0, (χ t • h, 0)), D.spinc.pairs.jetValue v⟫) {s : ℤ}
    (hs : d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
      β.m = 0) a b P s) :
    (withForms (D.line c) ℓ).IsInvertible ∧ s = -(SignType.sign ς * (μ a * μ b *
      ρ (.inl (placed hD y)) (.inl (placed hD x)) (withForms (D.line c) ℓ))) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨h1, h2, h3, -, rfl⟩ := of_mem_rigidReducibleTrajectories hP hγ
  have hv0 := velocity_mem_decayingPaths hu hu0 hq h1 (hD.1 _ x.2) (hD.1 _ y.2) h₀ h₁
  obtain ⟨v, hv, hLv⟩ := exists_jet hD h1 h₀ h₁ hc hv0
    (pathOperator_velocity hu hu0 hq h1.1 h1.2.1 h1.2.2.1)
  obtain ⟨m, ψ, r, hm, hr, hr'⟩ := exists_hasKernelSign_rigid hD h1 h₀ h₁ hc hd hx hy
    (.inr ⟨h3, h2, ha⟩) hv
  have hab : ¬ (a ∈ stableClasses _ _ _ ∧ b ∈ unstableClasses _ _ _) := fun h =>
    notMem_unstableClasses hu hu0 hq hb h.2
  obtain ⟨-, rfl⟩ := hm.resolve_left fun h => hab ⟨h.1, h.2.1⟩
  have h4 : s = μ a * μ b * r := (hr' s).1 (by rwa [IsRigidSign, if_neg hab])
  have h5 := inner_velocity hD hh hχ hχ' hA h1
  have h6 : 0 < ∫ t, χ t * deriv (halfTurn D.frame h) t := by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hχ1
    have h6 (t : ℝ) := deriv_halfTurn_pos hh.formLengthSq_pos t
    have h7 : Continuous (deriv (halfTurn D.frame h)) := by
      have h7 := continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_halfTurn (e := D.frame) (h := h) t).continuousAt
      exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul h7))).congr
        fun t => (hasDerivAt_halfTurn t).deriv.symm
    exact (hχ.continuous.mul h7).integral_pos_of_hasCompactSupport_nonneg_nonzero hχ'.mul_right
      (fun t => mul_nonneg (hχ0 t) (h6 t).le) (mul_ne_zero ht (h6 t).ne')
  have hς0 : ς ≠ 0 := fun h => by simp [h] at hς
  have h7 : ℓ v 0 = -(ς / 2) * ∫ t, χ t * deriv (halfTurn D.frame h) t := by rw [hℓ, hv, h5]
  have h8 := line_mem_lines_of_forall_isPointTerm h1 h₀ h₁ hc
  obtain ⟨h9, rfl⟩ := hr.eq_sign_mul (hρ.orients (.inl (placed hD y)) (.inl (placed hD x))) h8
    (Limit.isFredholm_of_mem_lines (r := .inl (placed hD y)) (s := .inl (placed hD x)) h8) hLv
    (ℓ := ℓ) (by rw [h7]; exact mul_ne_zero (by simpa using hς0) h6.ne')
  refine ⟨h9, h4.trans ?_⟩
  have h10 : SignType.sign (ℓ v 0) = -SignType.sign ς := by
    rw [h7, sign_mul, sign_pos h6, mul_one, Left.sign_neg, div_eq_mul_inv, sign_mul,
      sign_pos (inv_pos.2 two_pos), mul_one]
  rw [h10, SignType.coe_neg]
  ring

end

/-- **The two rigid reducible trajectories** from one stable class to another one have opposite
signs. -/
theorem isSignOf_eq_neg (ha : a ∈ stableClasses _ _ _) (hb : b ∈ stableClasses _ _ _)
    (hf : HasFlatConnection D.isLocalFrameOn D.field) (d : D.OrientationData)
    {P P' : Set (ℝ → BlownUp D.Slice)} (hP : P ∈ rigidReducibleTrajectories _ _ _ a b)
    (hP' : P' ∈ rigidReducibleTrajectories _ _ _ a b) (hne : P ≠ P') {s s' : ℤ}
    (hs : d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
      β.m = 0) a b P s)
    (hs' : d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧
      β.m = 0) a b P' s') : s' = -s := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨ρ, hρ⟩ := exists_isLimitLine D
  obtain ⟨μ, -, hμ⟩ := exists_isGluingSign_point hD d (hρ.isPointLine hD)
  obtain ⟨γ, hγ, g, hg, h₀, h₁, -⟩ := id hs
  obtain ⟨γ', hγ', g', hg', h₀', h₁', -⟩ := id hs'
  obtain ⟨γ, hγ, h₀, h₁, m, ς, hm, hς, hA⟩ := exists_form_eq hD hh hf hP hγ h₀ h₁
  obtain ⟨γ', hγ', h₀', h₁', -, ς', -, hς', hA'⟩ := exists_form_eq hD hh hf hP' hγ' h₀' h₁'
  obtain ⟨h1, h2, h3, -, h5⟩ := of_mem_rigidReducibleTrajectories hP hγ
  obtain ⟨h1', h2', -, -, h5'⟩ := of_mem_rigidReducibleTrajectories hP' hγ'
  obtain rfl : ς' = -ς := by
    refine (mul_self_eq_mul_self_iff.1 (hς'.trans hς.symm)).resolve_left fun h => hne ?_
    subst h
    have h6 := h3.mem_gaugeOrbit hu hu0 hq h1 h2 hD.1 h1' h2' fun t => (hA' t).trans (hA t).symm
    rw [h5, h5', unparametrisedOrbit_eq hu0 (γ := γ) (δ := γ') ⟨0, by simpa using h6⟩]
  let x : D.Point := ⟨d.representative a, (d.isOrientation a).1.choose⟩
  let y : D.Point := ⟨d.representative b, (d.isOrientation b).1.choose⟩
  let k : D.turns := ⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩
  let k' : D.turns := ⟨fun y => ⟨g' y, mem_sphere_zero_iff_norm.2 (hg'.2 y)⟩, hg'.1⟩
  obtain ⟨c, hc⟩ := exists_forall_isPointTerm (x := x) (y := k • y) h1 h₀ h₁
  obtain ⟨c', hc'⟩ := exists_forall_isPointTerm (x := x) (y := k' • y) h1' h₀' h₁'
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ1 : (χ : ℝ → ℝ) ≠ 0 := fun h => by
    simpa [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)] using congrFun h 0
  let ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ := .pi fun _ =>
    innerSL ℝ (D.pathLp fun t => (0, (χ t • h, 0))) ∘L D.spinc.pairs.jetValue
  obtain ⟨hi, h6⟩ := eq_of_isSignOf hD hh χ.contDiff χ.hasCompactSupport hA ha hb hρ hμ hP hγ
    (x := x) (y := k • y) (g := k) rfl rfl h₀ h₁ hc hς (fun _ => χ.nonneg) hχ1 (ℓ := ℓ)
    (fun _ _ => rfl) hs
  obtain ⟨hi', h6'⟩ := eq_of_isSignOf hD hh χ.contDiff χ.hasCompactSupport hA' ha hb hρ hμ hP' hγ'
    (x := x) (y := k' • y) (g := k') rfl rfl h₀' h₁' hc' hς' (fun _ => χ.nonneg) hχ1 (ℓ := ℓ)
    (fun _ _ => rfl) hs'
  have h7 (k k' : D.turns) : (k' * k⁻¹) • k • y = k' • y := by
    rw [smul_smul, inv_mul_cancel_right]
  have h8 : ρ (.inl (placed hD (k' • y))) (.inl (placed hD x)) (withForms (D.line c') ℓ) =
      ρ (.inl (placed hD (k • y))) (.inl (placed hD x)) (withForms (D.line c) ℓ) := by
    obtain rfl | rfl := mul_self_eq_one_iff.1 hς
    · have h8 := hρ.eq_of_opposite_forms hD hh ha hb h1 h2 h1' h2' hm (by simpa using hA)
        (by simpa [sub_eq_add_neg] using hA') (x := x) (y := k • y) (g := k' * k⁻¹) h₀ h₁ h₀'
        (by rw [h7]; exact h₁') hc hc' χ.contDiff χ.hasCompactSupport (fun _ => χ.nonneg) hχ1
        (ℓ := ℓ) (fun _ _ => rfl) hi hi'
      rwa [h7] at h8
    · have h8 := hρ.eq_of_opposite_forms hD hh ha hb h1' h2' h1 h2 hm (by simpa using hA')
        (by simpa [sub_eq_add_neg] using hA) (x := x) (y := k' • y) (g := k * k'⁻¹) h₀' h₁' h₀
        (by rw [h7]; exact h₁) hc' hc χ.contDiff χ.hasCompactSupport (fun _ => χ.nonneg) hχ1
        (ℓ := ℓ) (fun _ _ => rfl) hi' hi
      rw [h7] at h8
      exact h8.symm
  rw [h6, h6', h8, Left.sign_neg, SignType.coe_neg]
  ring

end MonopoleKnot.SliceDatum

end FurtherProofs
