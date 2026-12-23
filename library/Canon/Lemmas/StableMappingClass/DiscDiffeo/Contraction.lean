/-
Smale's theorem: families of diffeomorphisms of the disc fixed near the boundary contract.
-/
import Canon.Lemmas.StableMappingClass.DiscDiffeo.Family
import Canon.Lemmas.Analysis.ContinuousExpLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Smale's theorem on the diffeomorphisms of the disc

The group of diffeomorphisms of the plane supported in a square, or in a disc, is contractible, in
the form: every smooth family of such diffeomorphisms over a finite-dimensional space of
parameters is joined to the constant family `id` by a smooth homotopy through such diffeomorphisms,
which is constant at the parameters where the family already is `id`.

The proof is Smale's. The image `X` of the constant field `1` under a member is `1` outside the
square and does not vanish, so it has a logarithm `L` which is `0` outside; the fields
`exp ((1 - t) L)` have straightenings joining the member to the identity
(`StableMappingClass.DiscDiffeo.straighten`).

## Main results

* `StableMappingClass.DiscDiffeo.exists_contraction_square`: the statement for the square.
* `StableMappingClass.DiscDiffeo.exists_contraction_disc`: the statement for a disc of the plane.
-/

open Set Filter Topology Function
open scoped ContDiff

namespace StableMappingClass.DiscDiffeo

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- A smooth family of nonvanishing fields that are `1` outside the square has a smooth family of
logarithms that are `0` outside the square. -/
theorem exists_log {X : P × ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hne : ∀ a, X a ≠ 0)
    (hstd : ∀ p, ∀ z : ℂ, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → X (p, z) = 1) :
    ∃ L : P × ℂ → ℂ, ContDiff ℝ ∞ L ∧ (∀ a, Complex.exp (L a) = X a) ∧
      ∀ p, ∀ z : ℂ, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → L (p, z) = 0 := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨X a, hne a⟩, hX.continuous.subtype_mk _⟩ : C(P × ℂ, {z : ℂ // z ≠ 0}))
    (0, 10) 0 (Subtype.ext (by simp [hstd 0 10 (Or.inl (by norm_num))]))
  have hexp : ∀ a, Complex.exp (F a) = X a := fun a => congrArg Subtype.val (congrFun hF a)
  refine ⟨F, ?_, hexp, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro a₀
    have hlog : ∀ᶠ a in 𝓝 a₀, F a = F a₀ + Complex.log (X a / X a₀) := by
      have hc : ContinuousAt (fun a => (F a - F a₀).im) a₀ :=
        (Complex.continuous_im.comp (F.continuous.sub continuous_const)).continuousAt
      filter_upwards [hc.eventually (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi)
        (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))] with a ha
      rw [← hexp a, ← hexp a₀, ← Complex.exp_sub, Complex.log_exp ha.1 ha.2.le, add_sub_cancel]
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const.add ?_) hlog
    exact (((Complex.contDiffAt_log (by simp [hne a₀])).restrict_scalars ℝ)).comp a₀
      (hX.contDiffAt.mul contDiffAt_const)
  · have key : ∀ S : Set (P × ℂ), IsPreconnected S → (∀ a ∈ S, X a = 1) → ∀ a ∈ S, F a = 0 →
        ∀ b ∈ S, F b = 0 := by
      intro S hS h1 a ha h0 b hb
      have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
      exact congrFun (Complex.eq_of_forall_exp_eq_exp (f := fun s : S => F s) (g := fun _ => 0)
        (F.continuous.comp continuous_subtype_val) continuous_const
        (fun s => by rw [hexp, h1 s s.2, Complex.exp_zero]) (x₀ := ⟨a, ha⟩) h0) ⟨b, hb⟩
    have h10 : ∀ p, F (p, 10) = 0 := fun p =>
      key (range fun p : P => (p, (10 : ℂ))) (isPreconnected_range (Continuous.prodMk_left 10))
        (by rintro _ ⟨p, rfl⟩; exact hstd p 10 (Or.inl (by norm_num))) (0, 10) ⟨0, rfl⟩ hF0 _
        ⟨p, rfl⟩
    intro p z hz
    have hside : ∀ S : Set ℂ, Convex ℝ S → (∀ w ∈ S, 1 ≤ |w.re| ∨ 1 ≤ |w.im|) → ∀ u ∈ S,
        F (p, u) = 0 → ∀ w ∈ S, F (p, w) = 0 := fun S hS h1 u hu h0 w hw =>
      key (Prod.mk p '' S) (hS.isPreconnected.image _ (Continuous.prodMk_right p).continuousOn)
        (by rintro _ ⟨w, hw, rfl⟩; exact hstd p w (h1 w hw)) _ ⟨u, hu, rfl⟩ h0 _ ⟨w, hw, rfl⟩
    have hright := hside {w | 1 ≤ w.re}
      (convex_halfSpace_ge Complex.reCLM.toLinearMap.isLinear 1)
      (fun w hw => Or.inl (hw.trans (le_abs_self _))) 10 (by simp) (h10 p)
    have htop := hside {w | 1 ≤ w.im}
      (convex_halfSpace_ge Complex.imCLM.toLinearMap.isLinear 1)
      (fun w hw => Or.inr (hw.trans (le_abs_self _))) (10 + 10 * Complex.I) (by simp)
      (hright _ (by simp))
    have hbot := hside {w | w.im ≤ -1}
      (convex_halfSpace_le Complex.imCLM.toLinearMap.isLinear (-1))
      (fun w hw => Or.inr (le_abs.2 (Or.inr (by linarith [show w.im ≤ -1 from hw]))))
      (10 - 10 * Complex.I) (by simp) (hright _ (by simp))
    have hleft := hside {w | w.re ≤ -1}
      (convex_halfSpace_le Complex.reCLM.toLinearMap.isLinear (-1))
      (fun w hw => Or.inl (le_abs.2 (Or.inr (by linarith [show w.re ≤ -1 from hw]))))
      (-10 + 10 * Complex.I) (by simp) (htop _ (by simp))
    rcases hz with hz | hz <;> rcases le_abs.1 hz with hz | hz
    · exact hright z hz
    · exact hleft z (show z.re ≤ -1 by linarith)
    · exact htop z hz
    · exact hbot z (show z.im ≤ -1 by linarith)

/-- A smooth family of diffeomorphisms supported in the square is joined to the identity by
straightenings, supported in the box `|re| < 2, |im| < 1`. -/
theorem exists_contraction_box {φ : P × ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hbij : ∀ p, Bijective fun z => φ (p, z))
    (hinj : ∀ p z, Injective (fderiv ℝ (fun z => φ (p, z)) z))
    (hsupp : ∀ p, ∀ z : ℂ, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → φ (p, z) = z) :
    ∃ Φ : ℝ × P × ℂ → ℂ, ContDiff ℝ ∞ Φ ∧
      (∀ t p, Bijective fun z => Φ (t, p, z)) ∧
      (∀ t p z, Injective (fderiv ℝ (fun z => Φ (t, p, z)) z)) ∧
      (∀ t p, ∀ z : ℂ, 2 ≤ |z.re| ∨ 1 ≤ |z.im| → Φ (t, p, z) = z) ∧
      (∀ p z, Φ (0, p, z) = φ (p, z)) ∧ (∀ p z, Φ (1, p, z) = z) ∧
      ∀ p, (∀ z, φ (p, z) = z) → ∀ t z, Φ (t, p, z) = z := by
  obtain ⟨g, hg, hgl, hgr⟩ := ContDiff.exists_family_inverse hφ hbij hinj
  have hD : ContDiff ℝ ∞ fun a : P × ℂ => fderiv ℝ (fun z => φ (a.1, z)) a.2 :=
    ContDiff.fderiv (m := ∞) (n := ∞) (f := fun a : P × ℂ => fun z => φ (a.1, z))
      (hφ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
  -- the image of the horizontal field
  set X : P × ℂ → ℂ := fun a => fderiv ℝ (fun z => φ (a.1, z)) (g a) 1 with hXdef
  have hX : ContDiff ℝ ∞ X := (hD.comp (contDiff_fst.prodMk hg)).clm_apply contDiff_const
  have hne : ∀ a, X a ≠ 0 := fun a e => by
    have := hinj a.1 (g a) (e.trans (map_zero _).symm)
    exact one_ne_zero this
  have hstd : ∀ p, ∀ z : ℂ, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → X (p, z) = 1 := by
    intro p z hz
    have hgz : g (p, z) = z := by
      conv_lhs => rw [← hsupp p z hz]
      exact hgl p z
    have hopen : ∀ w : ℂ, 1 < |w.re| ∨ 1 < |w.im| →
        fderiv ℝ (fun z => φ (p, z)) w 1 = 1 := by
      intro w hw
      have hU : IsOpen {w : ℂ | 1 < |w.re| ∨ 1 < |w.im|} :=
        (isOpen_lt continuous_const Complex.continuous_re.abs).union
          (isOpen_lt continuous_const Complex.continuous_im.abs)
      have : (fun z => φ (p, z)) =ᶠ[𝓝 w] id := by
        filter_upwards [hU.mem_nhds hw] with u hu
        exact hsupp p u (hu.imp le_of_lt le_of_lt)
      rw [this.fderiv_eq, fderiv_id]
      rfl
    have hc : Continuous fun w => fderiv ℝ (fun z => φ (p, z)) w 1 :=
      ((hD.continuous.comp (Continuous.prodMk_right p)).clm_apply continuous_const)
    have hlim : Tendsto (fun r : ℝ => r • z) (𝓝[>] 1) (𝓝 z) := by
      have h1 : Continuous fun r : ℝ => r • z := continuous_id.smul continuous_const
      simpa using (h1.tendsto 1).mono_left nhdsWithin_le_nhds
    rw [hXdef]
    simp only [hgz]
    refine tendsto_nhds_unique ((hc.tendsto z).comp hlim) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine (hopen _ ?_).symm
    have hr' : (1 : ℝ) < |r| := by rw [abs_of_pos (one_pos.trans hr)]; exact hr
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul]
    rcases hz with hz | hz
    · exact Or.inl (hr'.trans_le (le_mul_of_one_le_right (abs_nonneg r) hz))
    · exact Or.inr (hr'.trans_le (le_mul_of_one_le_right (abs_nonneg r) hz))
  obtain ⟨L, hL, hLX, hL0⟩ := exists_log hX hne hstd
  -- the homotopy of fields
  set Y : (ℝ × P) × ℂ → ℂ := fun a => Complex.exp ((1 - a.1.1 : ℝ) • L (a.1.2, a.2)) with hYdef
  have hY : ContDiff ℝ ∞ Y := Complex.contDiff_exp.comp
    ((contDiff_const.sub contDiff_fst.fst).smul (hL.comp (contDiff_fst.snd.prodMk contDiff_snd)))
  obtain ⟨Θ, hΘ, hflow⟩ := exists_family_flow hY
    (fun q z hz => by simp [hYdef, hL0 q.2 z hz])
    (fun q => ⟨fun z => (1 - q.1 : ℝ) • L (q.2, z),
      (continuous_const (y := (1 - q.1 : ℝ))).smul
        (hL.continuous.comp (Continuous.prodMk_right q.2)),
      fun z => rfl⟩)
  refine ⟨fun a => straighten (Θ (a.1, a.2.1)) a.2.2,
    (contDiff_straighten hΘ hflow).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd),
    fun t p => (hflow (t, p)).bijective_straighten,
    fun t p => (hflow (t, p)).injective_fderiv_straighten,
    fun t p z => (hflow (t, p)).straighten_eq_self, fun p => ?_, fun p => ?_, fun p hp t => ?_⟩
  · refine congrFun ((hflow (0, p)).straighten_eq_of_push
      ((hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) (fun w => ?_)
      (hsupp p))
    simp [hYdef, hLX, hXdef, hgl]
  · refine congrFun ((hflow (1, p)).straighten_eq_of_push (φ := id) differentiable_id
      (fun w => ?_) fun w _ => rfl)
    simp [hYdef]
  · have hX1 : ∀ z, X (p, z) = 1 := fun z => by
      change fderiv ℝ (fun z => φ (p, z)) (g (p, z)) 1 = 1
      rw [show (fun z => φ (p, z)) = id from funext hp, fderiv_id]
      rfl
    have hLp : ∀ z, L (p, z) = 0 := fun z => congrFun (Complex.eq_of_forall_exp_eq_exp
      (f := fun z => L (p, z)) (g := fun _ => 0) (hL.continuous.comp (Continuous.prodMk_right p))
      continuous_const (fun z => by rw [hLX, hX1, Complex.exp_zero]) (x₀ := 10)
      (hL0 p 10 (Or.inl (by norm_num)))) z
    refine congrFun ((hflow (t, p)).straighten_eq_of_push (φ := id) differentiable_id
      (fun w => ?_) fun w _ => rfl)
    simp [hYdef, hLp]

/-- A conjugate of a bijection by a dilation is bijective. -/
theorem bijective_dilate {f : ℂ → ℂ} {c : ℝ} (hc : c ≠ 0) (hf : Bijective f) :
    Bijective fun z => c • f (c⁻¹ • z) :=
  (MulAction.bijective₀ hc).comp (hf.comp (MulAction.bijective₀ (inv_ne_zero hc)))

/-- The differential of a conjugate by a dilation is that of the map at the corresponding
point. -/
theorem fderiv_dilate {f : ℂ → ℂ} {c : ℝ} (hc : c ≠ 0) (hf : Differentiable ℝ f) (z : ℂ) :
    fderiv ℝ (fun z => c • f (c⁻¹ • z)) z = fderiv ℝ f (c⁻¹ • z) := by
  have h := ((hf (c⁻¹ • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c⁻¹)).const_smul c
  refine (HasFDerivAt.fderiv (f := fun z => c • f (c⁻¹ • z)) h).trans ?_
  ext v
  simp [hc]

/-- **Smale's theorem for the square.** A smooth family of diffeomorphisms supported in the
square is joined to the identity through diffeomorphisms supported in the square, by a smooth
homotopy constant at the parameters where the family is the identity. -/
theorem exists_contraction_square {φ : P × ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hbij : ∀ p, Bijective fun z => φ (p, z))
    (hinj : ∀ p z, Injective (fderiv ℝ (fun z => φ (p, z)) z))
    (hsupp : ∀ p, ∀ z : ℂ, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → φ (p, z) = z) :
    ∃ Φ : ℝ × P × ℂ → ℂ, ContDiff ℝ ∞ Φ ∧
      (∀ t p, Bijective fun z => Φ (t, p, z)) ∧
      (∀ t p z, Injective (fderiv ℝ (fun z => Φ (t, p, z)) z)) ∧
      (∀ t p, ∀ z : ℂ, 1 ≤ |z.re| ∨ 1 ≤ |z.im| → Φ (t, p, z) = z) ∧
      (∀ t, t ≤ 0 → ∀ p z, Φ (t, p, z) = φ (p, z)) ∧ (∀ t, 1 ≤ t → ∀ p z, Φ (t, p, z) = z) ∧
      ∀ p, (∀ z, φ (p, z) = z) → ∀ t z, Φ (t, p, z) = z := by
  obtain ⟨Ψ, hΨ, hb, hi, hs, h0, h1, hid⟩ := exists_contraction_box hφ hbij hinj hsupp
  set c : ℝ → ℝ := fun t => 1 - Real.smoothTransition (2 * t) / 2 with hc
  set s : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1) with hs'
  have hcpos : ∀ t, 0 < c t := fun t => by
    simp only [hc]; linarith [Real.smoothTransition.le_one (2 * t)]
  have hcle : ∀ t, c t ≤ 1 := fun t => by
    simp only [hc]; linarith [Real.smoothTransition.nonneg (2 * t)]
  have hcs : ContDiff ℝ ∞ c := contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).div_const 2)
  have hss : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun a => c a.1 • Ψ (s a.1, a.2.1, (c a.1)⁻¹ • a.2.2), ?_,
    fun t p => bijective_dilate (hcpos t).ne' (hb (s t) p), fun t p z => ?_, fun t p z hz => ?_,
    fun t ht p z => ?_, fun t ht p z => ?_, fun p hp t z => ?_⟩
  · exact (hcs.comp contDiff_fst).smul (hΨ.comp ((hss.comp contDiff_fst).prodMk
      (contDiff_snd.fst.prodMk (((hcs.comp contDiff_fst).inv fun a => (hcpos a.1).ne').smul
        contDiff_snd.snd))))
  · rw [fderiv_dilate (f := fun w => Ψ (s t, p, w)) (hcpos t).ne'
      ((hΨ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp)) z]
    exact hi _ _ _
  · have hi1 : 1 ≤ (c t)⁻¹ := one_le_inv₀ (hcpos t) |>.2 (hcle t)
    have e : ∀ x : ℝ, |(c t)⁻¹ * x| = (c t)⁻¹ * |x| := fun x => by
      rw [abs_mul, abs_of_pos (inv_pos.2 (hcpos t))]
    change c t • Ψ (s t, p, (c t)⁻¹ • z) = z
    suffices h : Ψ (s t, p, (c t)⁻¹ • z) = (c t)⁻¹ • z by
      rw [h, smul_inv_smul₀ (hcpos t).ne']
    by_cases ht : t ≤ 1 / 2
    · rw [show s t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), h0]
      apply hsupp
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, e]
      exact hz.imp (fun h => one_le_mul_of_one_le_of_one_le hi1 h)
        fun h => one_le_mul_of_one_le_of_one_le hi1 h
    · apply hs
      have e2 : (c t)⁻¹ = 2 := by
        simp only [hc, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * t by linarith)]
        norm_num
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, e]
      rw [e2]
      exact hz.imp (fun h => by linarith) fun h => by linarith
  · have hc1 : c t = 1 := by
      simp [hc, Real.smoothTransition.zero_of_nonpos (show 2 * t ≤ 0 by linarith)]
    have hs0 : s t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [hc1, hs0, h0]
  · change c t • Ψ (s t, p, (c t)⁻¹ • z) = z
    rw [show s t = 1 from Real.smoothTransition.one_of_one_le (by linarith), h1,
      smul_inv_smul₀ (hcpos t).ne']
  · change c t • Ψ (s t, p, (c t)⁻¹ • z) = z
    rw [hid p hp, smul_inv_smul₀ (hcpos t).ne']

/-- **Smale's theorem for the disc.** A smooth family of diffeomorphisms of the plane supported
in the open disc of radius `R` is joined to the identity through such diffeomorphisms, by a smooth
homotopy constant at the parameters where the family is the identity. -/
theorem exists_contraction_disc {R : ℝ} (hR : 0 < R) {φ : P × ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hbij : ∀ p, Bijective fun z => φ (p, z))
    (hinj : ∀ p z, Injective (fderiv ℝ (fun z => φ (p, z)) z))
    (hsupp : ∀ p, ∀ z : ℂ, R ≤ ‖z‖ → φ (p, z) = z) :
    ∃ Φ : ℝ × P × ℂ → ℂ, ContDiff ℝ ∞ Φ ∧
      (∀ t p, Bijective fun z => Φ (t, p, z)) ∧
      (∀ t p z, Injective (fderiv ℝ (fun z => Φ (t, p, z)) z)) ∧
      (∀ t p, ∀ z : ℂ, R ≤ ‖z‖ → Φ (t, p, z) = z) ∧
      (∀ t, t ≤ 0 → ∀ p z, Φ (t, p, z) = φ (p, z)) ∧ (∀ t, 1 ≤ t → ∀ p z, Φ (t, p, z) = z) ∧
      ∀ p, (∀ z, φ (p, z) = z) → ∀ t z, Φ (t, p, z) = z := by
  have hφp : ∀ p, Differentiable ℝ fun z => φ (p, z) := fun p =>
    (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  -- rescale the disc to radius one
  set ψ : P × ℂ → ℂ := fun a => R⁻¹ • φ (a.1, R⁻¹⁻¹ • a.2) with hψ
  have hψs : ContDiff ℝ ∞ ψ :=
    (hφ.comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))).const_smul _
  obtain ⟨Ψ, hΨ, hb, hi, hs, h0, h1, hid⟩ := exists_contraction_square hψs
    (fun p => bijective_dilate (inv_ne_zero hR.ne') (hbij p))
    (fun p z => by
      rw [fderiv_dilate (f := fun w => φ (p, w)) (inv_ne_zero hR.ne') (hφp p) z]
      exact hinj _ _)
    (fun p z hz => by
      change R⁻¹ • φ (p, R⁻¹⁻¹ • z) = z
      rw [hsupp p (R⁻¹⁻¹ • z) ?_, smul_smul, inv_inv, inv_mul_cancel₀ hR.ne', one_smul]
      rw [norm_smul, inv_inv, Real.norm_of_nonneg hR.le]
      refine le_mul_of_one_le_right hR.le ?_
      exact hz.elim (fun h => h.trans (Complex.abs_re_le_norm z))
        fun h => h.trans (Complex.abs_im_le_norm z))
  -- the dilations, down to half the radius and then the contraction of the square
  set c : ℝ → ℝ := fun t => R * (1 - Real.smoothTransition (2 * t) / 2) with hc
  set s : ℝ → ℝ := fun t => 2 * t - 1 with hs'
  have hcpos : ∀ t, 0 < c t := fun t => by
    simp only [hc]; exact mul_pos hR (by linarith [Real.smoothTransition.le_one (2 * t)])
  have hcle : ∀ t, c t ≤ R := fun t => by
    simp only [hc]
    exact mul_le_of_le_one_right hR.le (by linarith [Real.smoothTransition.nonneg (2 * t)])
  have hcs : ContDiff ℝ ∞ c := contDiff_const.mul (contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).div_const 2))
  have hss : ContDiff ℝ ∞ s := (contDiff_const.mul contDiff_id).sub contDiff_const
  refine ⟨fun a => c a.1 • Ψ (s a.1, a.2.1, (c a.1)⁻¹ • a.2.2), ?_,
    fun t p => bijective_dilate (hcpos t).ne' (hb (s t) p), fun t p z => ?_, fun t p z hz => ?_,
    fun t ht p z => ?_, fun t ht p z => ?_, fun p hp t z => ?_⟩
  · exact (hcs.comp contDiff_fst).smul (hΨ.comp ((hss.comp contDiff_fst).prodMk
      (contDiff_snd.fst.prodMk (((hcs.comp contDiff_fst).inv fun a => (hcpos a.1).ne').smul
        contDiff_snd.snd))))
  · rw [fderiv_dilate (f := fun w => Ψ (s t, p, w)) (hcpos t).ne'
      ((hΨ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
        (by simp)) z]
    exact hi _ _ _
  · change c t • Ψ (s t, p, (c t)⁻¹ • z) = z
    suffices h : Ψ (s t, p, (c t)⁻¹ • z) = (c t)⁻¹ • z by
      rw [h, smul_inv_smul₀ (hcpos t).ne']
    have hn : ‖(c t)⁻¹ • z‖ = (c t)⁻¹ * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hcpos t).le)]
    by_cases ht : t ≤ 1 / 2
    · rw [h0 _ (show s t ≤ 0 by simp only [hs']; linarith)]
      change R⁻¹ • φ (p, R⁻¹⁻¹ • (c t)⁻¹ • z) = (c t)⁻¹ • z
      rw [hsupp p _ ?_, smul_smul, inv_inv, inv_mul_cancel₀ hR.ne', one_smul]
      rw [inv_inv, norm_smul, hn, Real.norm_of_nonneg hR.le]
      refine le_mul_of_one_le_right hR.le ?_
      rw [inv_mul_eq_div, one_le_div (hcpos t)]
      exact (hcle t).trans hz
    · apply hs
      have e2 : c t = R / 2 := by
        simp only [hc, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * t by linarith)]
        ring
      have h2 : 2 ≤ ‖(c t)⁻¹ • z‖ := by
        rw [hn, e2, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      have h3 := Complex.norm_le_abs_re_add_abs_im ((c t)⁻¹ • z)
      by_contra hcon
      push Not at hcon
      linarith [hcon.1, hcon.2]
  · have hc1 : c t = R := by
      simp [hc, Real.smoothTransition.zero_of_nonpos (show 2 * t ≤ 0 by linarith)]
    change c t • Ψ (s t, p, (c t)⁻¹ • z) = φ (p, z)
    rw [h0 _ (show s t ≤ 0 by simp only [hs']; linarith), hc1]
    simp [hψ, hR.ne']
  · change c t • Ψ (s t, p, (c t)⁻¹ • z) = z
    rw [h1 _ (show 1 ≤ s t by simp only [hs']; linarith), smul_inv_smul₀ (hcpos t).ne']
  · change c t • Ψ (s t, p, (c t)⁻¹ • z) = z
    rw [hid p (fun w => ?_), smul_inv_smul₀ (hcpos t).ne']
    change R⁻¹ • φ (p, R⁻¹⁻¹ • w) = w
    rw [hp, smul_smul, inv_inv, inv_mul_cancel₀ hR.ne', one_smul]

end StableMappingClass.DiscDiffeo
