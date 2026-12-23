import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# Isotopy extension for three lines

The handlebody of a Y-graph is space less three skew lines. A smooth family of three disjoint
curves which far out are these lines is the end of an ambient isotopy that is the identity far out
and on any closed set that the family avoids: closed up by back arcs far away it is a family of
links.

## Main definitions

* `Canon.YGraphModel.planar`: the points of the three coordinate planes.
* `Canon.YGraphModel.line`: the three lines, parametrised.
* `Canon.YGraphModel.IsLineFamily`: the families.

## Main results

* `Canon.YGraphModel.IsLineFamily.exists_ambientIsotopy`
-/

noncomputable section

open Set Function Real Filter
open scoped ContDiff Topology

namespace Canon.YGraphModel

open UnknotTube (V)

/-- The point with coordinates `a` and `b` in the plane of the axes `j` and `j + 1`. -/
def planar (j : Fin 3) (a b : ℝ) : V :=
  WithLp.toLp 2 fun i => if i = j then a else if i = j + 1 then b else 0

theorem planar_apply_self (j : Fin 3) (a b : ℝ) : planar j a b j = a := by simp [planar]

theorem planar_apply_one (j : Fin 3) (a b : ℝ) : planar j a b (j + 1) = b := by
  fin_cases j <;> simp [planar]

theorem planar_apply_two (j : Fin 3) (a b : ℝ) : planar j a b (j + 2) = 0 := by
  fin_cases j <;> simp [planar]

theorem planar_eq_smul (j : Fin 3) (a b : ℝ) :
    planar j a b = a • planar j 1 0 + b • planar j 0 1 := by
  ext i
  fin_cases j <;> fin_cases i <;> simp [planar]

theorem contDiff_planar (j : Fin 3) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => planar j (f x) (g x) := by
  simp only [planar_eq_smul j (f _)]
  exact (hf.smul contDiff_const).add (hg.smul contDiff_const)

theorem hasDerivAt_planar (j : Fin 3) {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => planar j (f s) (g s)) (planar j f' g') t := by
  simp only [planar_eq_smul j (f _)]
  rw [planar_eq_smul j f']
  exact (hf.smul_const _).add (hg.smul_const _)

theorem abs_le_norm_planar (j : Fin 3) (a b : ℝ) :
    |a| ≤ ‖planar j a b‖ ∧ |b| ≤ ‖planar j a b‖ := by
  refine ⟨?_, ?_⟩
  · simpa only [planar_apply_self, Real.norm_eq_abs] using
      PiLp.norm_apply_le (planar j a b) j
  · simpa only [planar_apply_one, Real.norm_eq_abs] using
      PiLp.norm_apply_le (planar j a b) (j + 1)

theorem planar_eq_planar {j k : Fin 3} {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (h : planar j a b = planar k a' b') : j = k ∧ a = a' ∧ b = b' := by
  have h0 := congrArg (fun p : V => p 0) h
  have h1 := congrArg (fun p : V => p 1) h
  have h2 := congrArg (fun p : V => p 2) h
  fin_cases j <;> fin_cases k <;> simp [planar] at h0 h1 h2 ⊢ <;>
    first | exact ⟨by linarith, by linarith⟩ | linarith

/-- The line left out of the handlebody in direction `j`, parametrised. -/
def line (j : Fin 3) (b : ℝ) : V := planar j (7 / 3) b

theorem contDiff_line (j : Fin 3) : ContDiff ℝ ∞ (line j) :=
  contDiff_planar j contDiff_const contDiff_id

theorem notMem_yGraphDomain_iff {p : V} :
    p ∉ yGraphDomain ↔ ∃ j b, line j b = p := by
  simp only [yGraphDomain, mem_ofPred_eq, not_forall, not_not]
  constructor
  · rintro ⟨j, h0, h2⟩
    refine ⟨j, p (j + 1), ?_⟩
    ext i
    have key : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
    rcases key j i with rfl | rfl | rfl
    · rw [line, planar_apply_self, h0]
    · rw [line, planar_apply_one]
    · rw [line, planar_apply_two, h2]
  · rintro ⟨j, b, rfl⟩
    exact ⟨j, by rw [line, planar_apply_self], by rw [line, planar_apply_two]⟩

/-- A smooth family over `[0, 1]` of three disjoint regular curves which far out are the lines. -/
structure IsLineFamily (F : ℝ → Fin 3 → ℝ → V) : Prop where
  /-- The family is smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 j x.2
  /-- Far out it is the lines. -/
  eq_line : ∃ T, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j b, T ≤ |b| → F s j b = line j b
  /-- The curves are regular. -/
  deriv_ne_zero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j b, deriv (F s j) b ≠ 0
  /-- They are simple and disjoint. -/
  injective : ∀ s ∈ Icc (0 : ℝ) 1, Injective fun x : Fin 3 × ℝ => F s x.1 x.2

/-- The bump that pushes the back arcs out. -/
def backPush (θ : ℝ) : ℝ := expNegInvGlue (1 / 2 - cos θ)

theorem hasDerivAt_expNegInvGlue {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have h := (hasDerivAt_inv hx.ne').neg.exp
  rw [neg_neg] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.2 hy]

theorem expNegInvGlue_strictMonoOn {x y : ℝ} (hx : 0 < x) (h : x < y) :
    expNegInvGlue x < expNegInvGlue y := by
  simp only [expNegInvGlue, not_le.2 hx, not_le.2 (hx.trans h), if_false, exp_lt_exp,
      neg_lt_neg_iff]
  exact inv_strictAnti₀ hx h

/-- The closed curve made of the middle of a curve of a family and a back arc. -/
def closeUp (G : Fin 3 → ℝ → V) (M : ℝ) (j : Fin 3) (θ : ℝ) : V :=
  planar j (7 / 3 + M * backPush θ) (M * sin θ) +
    smoothTransition (4 * cos θ - 2) • (G j (M * sin θ) - line j (M * sin θ))

section CloseUp

variable {G : Fin 3 → ℝ → V} {M T : ℝ} (hT : ∀ j b, T ≤ |b| → G j b = line j b)
  (hM : 2 * T ≤ M) (hM0 : 0 < M)

theorem closeUp_periodic (G : Fin 3 → ℝ → V) (M : ℝ) (j : Fin 3) :
    Periodic (closeUp G M j) (2 * π) := fun θ => by
  simp [closeUp, backPush]

/-- Away from the middle the closed curve is the arc. -/
theorem closeUp_eq_arc {θ : ℝ} (j : Fin 3) (hc : cos θ ≤ 1 / 2 ∨ T ≤ |M * sin θ|) :
    (∀ j b, T ≤ |b| → G j b = line j b) →
      closeUp G M j θ = planar j (7 / 3 + M * backPush θ) (M * sin θ) := fun hT => by
  rcases hc with hc | hc
  · rw [closeUp, smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
  · rw [closeUp, hT j _ hc, sub_self, smul_zero, add_zero]

include hM hM0 in
theorem le_abs_of_cos_lt {θ : ℝ} (hc : cos θ < 3 / 4) (hc' : -3 / 4 < cos θ) :
    T ≤ |M * sin θ| := by
  have hs : 1 / 2 ≤ |sin θ| := by
    nlinarith [sin_sq_add_cos_sq θ, sq_abs (sin θ), abs_nonneg (sin θ)]
  rw [abs_mul, abs_of_pos hM0]
  nlinarith

include hT hM hM0 in
/-- In the middle the closed curve is the curve. -/
theorem closeUp_eq_middle {θ : ℝ} (j : Fin 3) (hc : 1 / 2 ≤ cos θ) :
    closeUp G M j θ = G j (M * sin θ) := by
  have hb : backPush θ = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  rcases lt_or_ge (cos θ) (3 / 4) with h | h
  · have hT' := le_abs_of_cos_lt hM hM0 h (by linarith)
    rw [closeUp_eq_arc j (.inr hT') hT, hb, hT j _ hT', mul_zero, add_zero]
    rfl
  · rw [closeUp, smoothTransition.one_of_one_le (by linarith), one_smul, hb, mul_zero, add_zero,
      ← line, add_sub_cancel]

include hT hM hM0 in
theorem deriv_closeUp_ne_zero (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hd : ∀ j b, deriv (G j) b ≠ 0) (j : Fin 3) (θ : ℝ) : deriv (closeUp G M j) θ ≠ 0 := by
  have hsin : HasDerivAt (fun t => M * sin t) (M * cos θ) θ := (hasDerivAt_sin θ).const_mul M
  rcases lt_or_ge (1 / 2) (cos θ) with hc | hc
  · have he : closeUp G M j =ᶠ[𝓝 θ] fun t => G j (M * sin t) :=
      (continuous_cos.continuousAt.eventually (lt_mem_nhds hc)).mono
        fun t ht => closeUp_eq_middle hT hM hM0 j (le_of_lt ht)
    rw [he.deriv_eq, show (fun t => G j (M * sin t)) = G j ∘ fun t => M * sin t from rfl,
      (((hG j).differentiable (by simp) _).hasDerivAt.scomp θ hsin).deriv]
    exact smul_ne_zero (mul_ne_zero hM0.ne' (by linarith)) (hd j _)
  · have he : closeUp G M j =ᶠ[𝓝 θ]
        fun t => planar j (7 / 3 + M * backPush t) (M * sin t) :=
      (continuous_cos.continuousAt.eventually (gt_mem_nhds (show cos θ < 3 / 4 by linarith))).mono
        fun t ht => closeUp_eq_arc j (by
          rcases le_or_gt (cos t) (1 / 2) with h | h
          · exact .inl h
          · exact .inr (le_abs_of_cos_lt hM hM0 ht (by linarith))) hT
    rw [he.deriv_eq]
    rcases eq_or_ne (cos θ) 0 with h0 | h0
    · have hp : HasDerivAt backPush (exp (-(1 / 2 - cos θ)⁻¹) * ((1 / 2 - cos θ) ^ 2)⁻¹ * sin θ) θ
        := by
        have := (hasDerivAt_expNegInvGlue (show 0 < 1 / 2 - cos θ by rw [h0]; norm_num)).comp θ
          ((hasDerivAt_cos θ).const_sub (1 / 2))
        have h' : HasDerivAt (fun x => expNegInvGlue (1 / 2 - cos x))
            (exp (-(1 / 2 - cos θ)⁻¹) * ((1 / 2 - cos θ) ^ 2)⁻¹ * sin θ) θ := by
          simpa [Function.comp_def] using this
        exact h'
      rw [(hasDerivAt_planar j ((hp.const_mul M).const_add _) hsin).deriv]
      intro e
      have := congrArg (fun p : V => p j) e
      simp only [planar_apply_self, PiLp.zero_apply, mul_eq_zero, inv_eq_zero, exp_ne_zero,
        hM0.ne', false_or] at this
      rcases this with h | h
      · rw [h0] at h; norm_num at h
      · simpa [h, h0] using sin_sq_add_cos_sq θ
    · have hp : DifferentiableAt ℝ backPush θ :=
        (expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _ |>.comp θ
          ((differentiableAt_cos).const_sub _)
      rw [(hasDerivAt_planar j ((hp.hasDerivAt.const_mul M).const_add _) hsin).deriv]
      intro e
      have := congrArg (fun p : V => p (j + 1)) e
      simp [planar_apply_one, hM0.ne', h0] at this

variable {R : ℝ} (hR : ∀ j b, |b| < T → ‖G j b‖ ≤ R) (hMR : 2 * R < M)
  (hMR' : R < M * expNegInvGlue 1)

include hT hM hM0 hR hMR hMR' in
theorem eq_of_closeUp_eq (hinj : Injective fun x : Fin 3 × ℝ => G x.1 x.2) {j k : Fin 3}
    {θ φ : ℝ} (h : closeUp G M j θ = closeUp G M k φ) :
    j = k ∧ cos θ = cos φ ∧ sin θ = sin φ := by
  -- a back arc stays clear of a middle
  have key : ∀ {j k : Fin 3} {θ φ : ℝ}, cos θ < 1 / 2 → 1 / 2 ≤ cos φ →
      closeUp G M j θ ≠ closeUp G M k φ := by
    intro j k θ φ hθ hφ e
    have hpos : 0 < backPush θ := expNegInvGlue.pos_of_pos (by linarith)
    rw [closeUp_eq_arc j (.inl hθ.le) hT, closeUp_eq_middle hT hM hM0 k hφ] at e
    rcases lt_or_ge |M * sin φ| T with hb | hb
    · have hn := e ▸ hR k _ hb
      obtain ⟨ha, hbb⟩ := abs_le_norm_planar j (7 / 3 + M * backPush θ) (M * sin θ)
      rcases lt_or_ge |sin θ| (1 / 2) with hs | hs
      · have hc : cos θ ≤ -1 / 2 := by
          nlinarith [sin_sq_add_cos_sq θ, sq_abs (sin θ), abs_nonneg (sin θ)]
        have h1 : expNegInvGlue 1 ≤ backPush θ := by
          rcases eq_or_lt_of_le (show (1 : ℝ) ≤ 1 / 2 - cos θ by linarith) with e' | e'
          · rw [backPush, ← e']
          · exact (expNegInvGlue_strictMonoOn one_pos e').le
        nlinarith [le_abs_self (7 / 3 + M * backPush θ)]
      · rw [abs_mul, abs_of_pos hM0] at hbb
        nlinarith
    · rw [hT k _ hb, line] at e
      obtain ⟨-, e, -⟩ := planar_eq_planar (by positivity) (by norm_num) e
      nlinarith
  have sq : ∀ {u v : ℝ}, M * u = M * v → u = v := fun e => mul_left_cancel₀ hM0.ne' e
  rcases lt_or_ge (cos θ) (1 / 2) with hθ | hθ <;> rcases lt_or_ge (cos φ) (1 / 2) with hφ | hφ
  · rw [closeUp_eq_arc j (.inl hθ.le) hT, closeUp_eq_arc k (.inl hφ.le) hT] at h
    have hp : ∀ {t}, cos t < 1 / 2 → 0 < backPush t := fun ht =>
      expNegInvGlue.pos_of_pos (by linarith)
    obtain ⟨e, ea, eb⟩ := planar_eq_planar (by nlinarith [hp hθ]) (by nlinarith [hp hφ]) h
    refine ⟨e, ?_, sq eb⟩
    have : backPush θ = backPush φ := sq (by linarith)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (expNegInvGlue_strictMonoOn (show 0 < 1 / 2 - cos φ by linarith)
        (show 1 / 2 - cos φ < 1 / 2 - cos θ by linarith)).ne this.symm
    · exact (expNegInvGlue_strictMonoOn (show 0 < 1 / 2 - cos θ by linarith)
        (show 1 / 2 - cos θ < 1 / 2 - cos φ by linarith)).ne this
  · exact absurd h (key hθ hφ)
  · exact absurd h.symm (key hφ hθ)
  · rw [closeUp_eq_middle hT hM hM0 j hθ, closeUp_eq_middle hT hM hM0 k hφ] at h
    have e := hinj (a₁ := (j, _)) (a₂ := (k, _)) h
    simp only [Prod.mk.injEq] at e
    refine ⟨e.1, (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 ?_, sq e.2⟩
    rw [cos_sq', cos_sq', sq e.2]

end CloseUp

namespace IsLineFamily

variable {F : ℝ → Fin 3 → ℝ → V}

/-- The middles of the curves of a family stay in a ball. -/
theorem exists_bound (hF : IsLineFamily F) (T : ℝ) :
    ∃ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j b, |b| ≤ T → ‖F s j b‖ ≤ R := by
  have h : ∀ j, BddAbove ((fun x : ℝ × ℝ => ‖F x.1 j x.2‖) '' (Icc 0 1 ×ˢ Icc (-T) T)) :=
    fun j => ((isCompact_Icc.prod isCompact_Icc).image
      (hF.contDiff j).continuous.norm).bddAbove
  choose c hc using h
  exact ⟨max (c 0) (max (c 1) (c 2)), fun s hs j b hb =>
    (hc j ⟨(s, b), ⟨hs, abs_le.1 hb⟩, rfl⟩).trans (by fin_cases j <;> simp)⟩

variable (hF : IsLineFamily F) {M T R : ℝ}
  (hT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j b, T ≤ |b| → F s j b = line j b)
  (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j b, |b| ≤ T → ‖F s j b‖ ≤ R)
  (hM : 2 * T ≤ M) (hM0 : 0 < M) (hMR : 2 * R < M) (hMR' : R < M * expNegInvGlue 1)

include hF in
theorem contDiff_closeUp (M : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      closeUp (F (smoothTransition x.1)) M j (2 * π * x.2) := by
  have hθ : ContDiff ℝ ∞ fun x : ℝ × ℝ => 2 * π * x.2 := contDiff_const.mul contDiff_snd
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => M * sin (2 * π * x.2) := contDiff_const.mul hθ.sin
  exact (contDiff_planar j (contDiff_const.add (contDiff_const.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub hθ.cos)))) hb).add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul hθ.cos).sub contDiff_const)).smul
      (((hF.contDiff j).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk hb)).sub
        ((contDiff_line j).comp hb)))

omit hF

include hT hR hM hM0 hMR hMR' in
/-- The closed-up curves of one member form a link. -/
theorem exists_link (hF : IsLineFamily F) (v : ℝ) :
    ∃ (L : Link) (e : Fin 3 ≃ Fin L.numComponents),
      ∀ j, L.curve (e j) = fun t => closeUp (F (smoothTransition v)) M j (2 * π * t) := by
  have hv : smoothTransition v ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩
  have hTv := hT _ hv
  have hRv : ∀ j b, |b| < T → ‖F (smoothTransition v) j b‖ ≤ R := fun j b hb => hR _ hv j b hb.le
  have hGv : ∀ j, ContDiff ℝ ∞ (F (smoothTransition v) j) := fun j =>
    (hF.contDiff j).comp (f := fun b : ℝ => (smoothTransition v, b))
      (contDiff_const.prodMk contDiff_id)
  have hdv := hF.deriv_ne_zero _ hv
  have hiv := hF.injective _ hv
  generalize hG : F (smoothTransition v) = G at hTv hRv hGv hdv hiv
  have hsm : ∀ j, ContDiff ℝ ∞ fun t => closeUp G M j (2 * π * t) := fun j => by
    rw [← hG]
    exact (hF.contDiff_closeUp M j).comp (f := fun t : ℝ => (v, t))
      (contDiff_const.prodMk contDiff_id)
  refine ⟨{ numComponents := 3
            curve := fun j t => closeUp G M j (2 * π * t)
            smooth := hsm
            periodic := fun j t => by
              show closeUp G M j _ = closeUp G M j _
              rw [mul_add, mul_one, closeUp_periodic]
            deriv_ne_zero := fun j t => ?_
            eq_imp := fun j k s t e => ?_ }, Equiv.refl _, fun j => rfl⟩
  · have hd := deriv_closeUp_ne_zero hTv hM hM0 hGv hdv j (2 * π * t)
    show deriv (fun u => closeUp G M j (2 * π * u)) t ≠ 0
    rw [deriv_comp_mul_left (f := closeUp G M j)]
    exact smul_ne_zero (by positivity) hd
  · obtain ⟨rfl, hc, hs⟩ := eq_of_closeUp_eq hTv hM hM0 hRv hMR hMR' hiv e
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs :
      ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle))
    exact ⟨-k, mul_left_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
      (by push_cast; linear_combination -hk)⟩

include hT hR hM hM0 in
/-- Where a closed-up family meets an open set that it avoids, or points far out, it stands
still. -/
theorem closeUp_static {U : Set V}
    (hstat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j b, F s j b ∈ U →
      ∀ v ∈ Icc (0 : ℝ) 1, F v j b = F s j b)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (j : Fin 3) (θ : ℝ)
    (hm : closeUp (F u) M j θ ∈ U ∪ {x | R < ‖x‖}) :
    closeUp (F v) M j θ = closeUp (F u) M j θ := by
  rcases le_or_gt (cos θ) (1 / 2) with hc | hc
  · rw [closeUp_eq_arc j (.inl hc) (hT v hv), closeUp_eq_arc j (.inl hc) (hT u hu)]
  rw [closeUp_eq_middle (hT u hu) hM hM0 j hc.le] at hm ⊢
  rw [closeUp_eq_middle (hT v hv) hM hM0 j hc.le]
  rcases le_or_gt T |M * sin θ| with hb | hb
  · rw [hT v hv j _ hb, hT u hu j _ hb]
  rcases hm with hm | hm
  · exact hstat _ hu j _ hm _ hv
  · exact absurd (hR _ hu j _ hb.le) (not_le.2 hm)

omit hF

/-- A line family is the end of an ambient isotopy fixed far out and on a closed set that it
avoids. -/
theorem exists_ambientIsotopy (hF : IsLineFamily F) {C U : Set V} (hC : IsClosed C)
    (hU : IsOpen U) (hCU : C ⊆ U)
    (hstat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j b, F s j b ∈ U →
      ∀ v ∈ Icc (0 : ℝ) 1, F v j b = F s j b) :
    ∃ (ψ : AmbientIsotopy) (R : ℝ), (∀ j b, ψ.toFun 1 (F 0 j b) = F 1 j b) ∧
      (∀ x ∈ C, ψ.toFun 1 x = x) ∧ ∀ x, R ≤ ‖x‖ → ψ.toFun 1 x = x := by
  obtain ⟨T, hT⟩ := hF.eq_line
  obtain ⟨R, hR⟩ := hF.exists_bound T
  have he : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  set M := max (max (2 * T) (2 * |R| + 2)) ((|R| + 1) / expNegInvGlue 1)
  have hM : 2 * T ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMR : 2 * |R| + 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hMR' : |R| + 1 ≤ M * expNegInvGlue 1 :=
    (div_le_iff₀ he).1 (le_max_right _ _)
  have hR' := le_abs_self R
  have hR0 := abs_nonneg R
  have hM0 : 0 < M := by linarith
  have hσ : ∀ v, smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨smoothTransition.nonneg v, smoothTransition.le_one v⟩
  obtain ⟨ψ, hψ, hfix⟩ := Link.exists_ambientIsotopy_of_family_fixing
    (H := fun j v t => closeUp (F (smoothTransition v)) M j (2 * π * t))
    (hF.contDiff_closeUp M) (a := 0) (b := 1)
    (fun v _ => exists_link hT hR hM hM0 (by linarith) (by linarith) hF v)
    (F := C ∪ {x | R + 1 ≤ ‖x‖}) (U := U ∪ {x | R < ‖x‖})
    (hC.union (isClosed_le continuous_const continuous_norm))
    (hU.union (isOpen_lt continuous_const continuous_norm))
    (union_subset_union hCU fun x (hx : R + 1 ≤ ‖x‖) => show R < ‖x‖ by linarith)
    fun j u _ t hm v => closeUp_static hT hR hM hM0 hstat (hσ u) (hσ v) j _ hm
  refine ⟨ψ, R + 1, fun j b => ?_, fun x hx => hfix x (.inl hx), fun x hx => hfix x (.inr hx)⟩
  rcases lt_or_ge |b| (M / 2 + 1 / 2) with hb | hb
  · have hs : |b / M| ≤ 3 / 4 := by
      rw [abs_div, abs_of_pos hM0, div_le_iff₀ hM0]
      linarith
    have hsin : sin (arcsin (b / M)) = b / M :=
      sin_arcsin (by linarith [abs_le.1 hs]) (by linarith [abs_le.1 hs])
    have hcos : 1 / 2 ≤ cos (arcsin (b / M)) := by
      rw [cos_arcsin]
      exact le_sqrt_of_sq_le (by nlinarith [abs_le.1 hs])
    have := hψ j (arcsin (b / M) / (2 * π))
    simp only [mul_div_cancel₀ _ (show 2 * π ≠ 0 by positivity)] at this
    rw [closeUp_eq_middle (hT _ (hσ 0)) hM hM0 j hcos,
      closeUp_eq_middle (hT _ (hσ 1)) hM hM0 j hcos, hsin,
      mul_div_cancel₀ _ hM0.ne'] at this
    simpa using this
  · rw [hT 0 (left_mem_Icc.2 zero_le_one) j b (by linarith),
      hT 1 (right_mem_Icc.2 zero_le_one) j b (by linarith)]
    exact hfix _ (.inr (show R + 1 ≤ ‖line j b‖ by
      have := (abs_le_norm_planar j (7 / 3) b).2
      rw [← line] at this
      linarith))

end IsLineFamily

end Canon.YGraphModel
