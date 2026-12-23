/-
Coordinates adapted to a function on a family of curves, in a chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Normal forms with parameters

A holomorphic function of a variable and parameters whose derivative in the variable does not
vanish can be taken as the variable; where it has a simple critical point, it is a holomorphic
function of the parameters plus the square of a variable.

## Main results

* `StableMappingClass.Moduli.exists_sliceHomeomorph`
* `StableMappingClass.Moduli.exists_critical_normalForm`
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]

/-- **A function regular in the variable can be taken as the variable.** -/
theorem exists_sliceHomeomorph {T : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O)
    (hT : DifferentiableOn ℂ T O) {p : ℂ × P} (hp : p ∈ O)
    (hd : deriv (fun z => T (z, p.2)) p.1 ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℂ × P) (ℂ × P), p ∈ e.source ∧ e.source ⊆ O ∧
      (∀ q, e q = (T q, q.2)) ∧ DifferentiableOn ℂ e.symm e.target := by
  have := FiniteDimensional.complete ℂ (ℂ × P)
  set g : ℂ × P → ℂ × P := fun q => (T q, q.2)
  have hg : DifferentiableOn ℂ g O := hT.prodMk differentiableOn_snd
  have hgc : ContDiffAt ℂ 1 g p :=
    ((contDiffOn_of_differentiableOn hO hg).contDiffAt (hO.mem_nhds hp)).of_le (by simp)
  set L := fderiv ℂ g p
  have hL : ∀ v, L v = (fderiv ℂ T p v, v.2) := fun v => by
    change fderiv ℂ (fun q => (T q, q.2)) p v = _
    rw [((hT p hp).differentiableAt (hO.mem_nhds hp)).fderiv_prodMk differentiableAt_snd,
      fderiv_snd]
    rfl
  have hT1 : fderiv ℂ T p (1, 0) = deriv (fun z => T (z, p.2)) p.1 := by
    refine (HasDerivAt.deriv ?_).symm
    have h := ((hT p hp).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
    exact h.comp_hasDerivAt (f := fun z : ℂ => (z, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [hL, Prod.mk_eq_zero] at hv
    have hv' : v = v.1 • ((1 : ℂ), (0 : P)) := by ext <;> simp [hv.2]
    have h := hv.1
    rw [hv', map_smul, hT1, smul_eq_mul, mul_eq_zero] at h
    exact Prod.ext (h.resolve_right hd) hv.2
  set L' : (ℂ × P) ≃L[ℂ] ℂ × P := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1
      hinj⟩).toContinuousLinearEquiv
  have hg' : HasFDerivAt g (L' : ℂ × P →L[ℂ] ℂ × P) p :=
    ((hg p hp).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
  set e₀ := hgc.toOpenPartialHomeomorph g hg' one_ne_zero
  have he₀ : (e₀ : ℂ × P → ℂ × P) = g := hgc.toOpenPartialHomeomorph_coe hg' one_ne_zero
  set W := O ∩ fderiv ℂ g ⁻¹' range ((↑) : ((ℂ × P) ≃L[ℂ] (ℂ × P)) → (ℂ × P →L[ℂ] ℂ × P))
  have hW : IsOpen W := (differentiableOn_fderiv hO hg).continuousOn.isOpen_inter_preimage hO
    ContinuousLinearEquiv.isOpen
  refine ⟨e₀.restrOpen W hW, ⟨hgc.mem_toOpenPartialHomeomorph_source hg' one_ne_zero, hp,
    ⟨L', hg'.fderiv.symm⟩⟩, fun q hq => hq.2.1, fun q => congrFun he₀ q, fun q hq => ?_⟩
  have hmem : e₀.symm q ∈ W := ((e₀.restrOpen W hW).map_target hq).2
  obtain ⟨L₁, hL₁⟩ := hmem.2
  refine ((e₀.restrOpen W hW).hasFDerivAt_symm (f' := L₁) hq
    ?_).differentiableAt.differentiableWithinAt
  change HasFDerivAt e₀ (L₁ : ℂ × P →L[ℂ] ℂ × P) (e₀.symm q)
  rw [hL₁, he₀]
  exact ((hg _ hmem.1).differentiableAt (hO.mem_nhds hmem.1)).hasFDerivAt

/-- The second divided difference at a critical point, as a Cauchy integral. -/
theorem eq_add_sq_mul_circleIntegral {u : ℂ → ℂ} {c : ℂ} {R : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall c R ⊆ U) (hu : DifferentiableOn ℂ u U) {a : ℂ} (ha : a ∈ ball c R)
    (hcrit : deriv u a = 0) {z : ℂ} (hz : z ∈ ball c R) :
    u z = u a + (z - a) ^ 2 *
      ((2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(c, R), (u w - u a) / ((w - a) ^ 2 * (w - z))) := by
  have hR : 0 < R := nonempty_ball.1 ⟨z, hz⟩
  have haU : a ∈ U := hsub (ball_subset_closedBall ha)
  set v : ℂ → ℂ := dslope (dslope u a) a
  have hv : DifferentiableOn ℂ v U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds haU)).2
      ((Complex.differentiableOn_dslope (hU.mem_nhds haU)).2 hu)
  have hsq : ∀ w, u w - u a = (w - a) ^ 2 * v w := fun w => by
    have h1 := sub_smul_dslope u a w
    have h2 := sub_smul_dslope (dslope u a) a w
    simp only [smul_eq_mul, dslope_same, hcrit, sub_zero] at h1 h2
    rw [← h1, ← h2]
    simp only [v]
    ring
  have hI : (∮ w in C(c, R), (u w - u a) / ((w - a) ^ 2 * (w - z))) =
      ∮ w in C(c, R), (w - z)⁻¹ • v w := by
    refine circleIntegral.integral_congr hR.le fun w hw => ?_
    have h1 : w - a ≠ 0 := sub_ne_zero.2 fun h => by
      rw [h] at hw
      exact (mem_ball.1 ha).ne (mem_sphere.1 hw)
    change (u w - u a) / ((w - a) ^ 2 * (w - z)) = (w - z)⁻¹ • v w
    rw [hsq w, mul_div_mul_left _ _ (pow_ne_zero 2 h1), smul_eq_mul, div_eq_inv_mul]
  rw [hI, (hv.mono hsub).diffContOnCl_ball Subset.rfl |>.circleIntegral_sub_inv_smul hz,
    smul_eq_mul,
    inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero]), ← hsq z, add_sub_cancel]

/-- **Normal form at a simple critical point, with parameters.** -/
theorem exists_critical_normalForm {f : ℂ × P → ℂ} {O : Set (ℂ × P)} (hO : IsOpen O)
    (hf : DifferentiableOn ℂ f O) {z₀ : ℂ} {h₀ : P} (hz₀ : (z₀, h₀) ∈ O)
    (h₁ : deriv (fun z => f (z, h₀)) z₀ = 0) (h₂ : deriv (deriv fun z => f (z, h₀)) z₀ ≠ 0) :
    ∃ (U : Set P) (a : P → ℂ) (O' : Set (ℂ × P)) (T : ℂ × P → ℂ), IsOpen U ∧ h₀ ∈ U ∧
      DifferentiableOn ℂ a U ∧ a h₀ = z₀ ∧ IsOpen O' ∧ O' ⊆ O ∧
      (∀ h ∈ U, (a h, h) ∈ O' ∧ deriv (fun z => f (z, h)) (a h) = 0 ∧ T (a h, h) = 0) ∧
      DifferentiableOn ℂ T O' ∧ deriv (fun z => T (z, h₀)) z₀ ≠ 0 ∧
      ∀ p ∈ O', p.2 ∈ U ∧ f p = f (a p.2, p.2) + T p ^ 2 ∧
        (deriv (fun z => f (z, p.2)) p.1 = 0 → p.1 = a p.2) := by
  set f₁ : ℂ × P → ℂ := fun p => fderiv ℂ f p (1, 0)
  have hline : ∀ p ∈ O, HasDerivAt (fun z => f (z, p.2)) (f₁ p) p.1 := fun p hp =>
    ((hf p hp).differentiableAt (hO.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt
      (f := fun z : ℂ => (z, p.2)) p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hslice : ∀ p ∈ O, ∀ᶠ z in 𝓝 p.1, (z, p.2) ∈ O := fun p hp =>
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds hp)
  have hdd : deriv (fun z => f₁ (z, h₀)) z₀ ≠ 0 := by
    refine ne_of_eq_of_ne (EventuallyEq.deriv_eq ?_) h₂
    filter_upwards [hslice _ hz₀] with z hz
    exact (hline (z, h₀) hz).deriv.symm
  obtain ⟨e, hpe, heO, he, he'⟩ := exists_sliceHomeomorph hO
    (differentiableOn_fderiv_apply hO hf (1, 0)) hz₀ hdd
  have hf₁₀ : f₁ (z₀, h₀) = 0 := (hline _ hz₀).deriv.symm.trans h₁
  set U₀ : Set P := (fun h => ((0 : ℂ), h)) ⁻¹' e.target
  have hU₀ : IsOpen U₀ := e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hU₀h : h₀ ∈ U₀ := by
    have := e.map_source hpe
    rwa [he, show ((f₁ (z₀, h₀), (z₀, h₀).2) : ℂ × P) = (0, h₀) by rw [hf₁₀]] at this
  set a : P → ℂ := fun h => (e.symm (0, h)).1
  have hae : ∀ h ∈ U₀, (a h, h) = e.symm (0, h) ∧ f₁ (a h, h) = 0 := fun h hh => by
    have hr := e.right_inv hh
    rw [he] at hr
    have h2 : (e.symm (0, h)).2 = h := congrArg Prod.snd hr
    have heq : (a h, h) = e.symm (0, h) := Prod.ext rfl h2.symm
    exact ⟨heq, heq ▸ congrArg Prod.fst hr⟩
  have had : DifferentiableOn ℂ a U₀ :=
    differentiableOn_fst.comp (t := univ) (he'.comp (by fun_prop) fun h hh => hh) fun _ _ => trivial
  have ha0 : a h₀ = z₀ := by
    change (e.symm (0, h₀)).1 = z₀
    rw [show ((0 : ℂ), h₀) = e (z₀, h₀) from
      (Prod.ext hf₁₀ rfl : (f₁ (z₀, h₀), h₀) = (0, h₀)).symm.trans
      (he (z₀, h₀)).symm, e.left_inv hpe]
  -- the circle
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO _ hz₀
  set R : ℝ := ρ / 2 with hR_def
  have hR : 0 < R := by positivity
  have hcl : closedBall z₀ R ×ˢ ball h₀ R ⊆ O := fun p hp => hρO (by
    rw [← ball_prod_same]
    exact ⟨closedBall_subset_ball (by linarith) hp.1, ball_subset_ball (by linarith) hp.2⟩)
  set U₁ : Set P := U₀ ∩ ball h₀ R ∩ a ⁻¹' ball z₀ R
  have hU₁ : IsOpen U₁ := (had.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hU₀.inter isOpen_ball) isOpen_ball
  have hU₁h : h₀ ∈ U₁ := ⟨⟨hU₀h, mem_ball_self hR⟩, by
    rw [mem_preimage, ha0]; exact mem_ball_self hR⟩
  set Φ : (ℂ × P) × ℂ → ℂ := fun q =>
    (f (q.2, q.1.2) - f (a q.1.2, q.1.2)) / ((q.2 - a q.1.2) ^ 2 * (q.2 - q.1.1))
  set W : Set ((ℂ × P) × ℂ) := {q | q.1.2 ∈ U₁ ∧ (q.2, q.1.2) ∈ O} ∩
    (fun q => ((q.2 - a q.1.2) ^ 2 * (q.2 - q.1.1), q.1.2)) ⁻¹' ({0}ᶜ ×ˢ univ)
  have hbase : IsOpen {q : (ℂ × P) × ℂ | q.1.2 ∈ U₁ ∧ (q.2, q.1.2) ∈ O} :=
    (hU₁.preimage (by fun_prop)).inter (hO.preimage (by fun_prop))
  have hac : DifferentiableOn ℂ (fun q : (ℂ × P) × ℂ => a q.1.2)
      {q | q.1.2 ∈ U₁ ∧ (q.2, q.1.2) ∈ O} :=
    had.comp (differentiableOn_fst.snd) fun q hq => hq.1.1.1
  have hW : IsOpen W := (((((continuousOn_snd).sub hac.continuousOn).pow 2).mul
    (continuousOn_snd.sub continuous_fst.fst.continuousOn)).prodMk
      continuous_fst.snd.continuousOn).isOpen_inter_preimage hbase
      (isClosed_singleton.isOpen_compl.prod isOpen_univ)
  have hΦ : DifferentiableOn ℂ Φ W := by
    have hf' : DifferentiableOn ℂ (fun q : (ℂ × P) × ℂ => f (q.2, q.1.2)) W :=
      hf.comp (differentiableOn_snd.prodMk differentiableOn_fst.snd) fun q hq => hq.1.2
    have ha' : DifferentiableOn ℂ (fun q : (ℂ × P) × ℂ => f (a q.1.2, q.1.2)) W :=
      hf.comp ((hac.mono inter_subset_left).prodMk differentiableOn_fst.snd) fun q hq =>
        hcl ⟨ball_subset_closedBall hq.1.1.2, hq.1.1.1.2⟩
    have hd' : DifferentiableOn ℂ (fun q : (ℂ × P) × ℂ => (q.2 - a q.1.2) ^ 2 * (q.2 - q.1.1)) W :=
      ((differentiableOn_snd.sub (hac.mono inter_subset_left)).pow 2).mul
        (differentiableOn_snd.sub differentiableOn_fst.fst)
    exact ((hf'.sub ha').mul (hd'.inv fun q hq => hq.2.1)).congr fun q _ => div_eq_mul_inv _ _
  set g : ℂ × P → ℂ := fun p => (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(z₀, R), Φ (p, w)
  set O₁ : Set (ℂ × P) := ball z₀ R ×ˢ U₁
  have hO₁ : IsOpen O₁ := isOpen_ball.prod hU₁
  have hg : DifferentiableOn ℂ g O₁ := fun p hp => by
    obtain ⟨L, hL, -⟩ := hasFDerivAt_circleIntegral_param hW hΦ (b₀ := p) (c := z₀) hR.le
      fun w hw => by
        refine ⟨⟨hp.2, hcl ⟨sphere_subset_closedBall hw, hp.2.1.2⟩⟩, ?_, mem_univ _⟩
        refine mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 fun (h : w = a p.2) => ?_))
          (sub_ne_zero.2 fun (h : w = p.1) => ?_)
        · rw [h] at hw
          exact (mem_ball.1 hp.2.2).ne (mem_sphere.1 hw)
        · rw [h] at hw
          exact (mem_ball.1 hp.1).ne (mem_sphere.1 hw)
    exact (hL.differentiableAt.const_mul _).differentiableWithinAt
  have hfg : ∀ p ∈ O₁, f p = f (a p.2, p.2) + (p.1 - a p.2) ^ 2 * g p := fun p hp => by
    have hU : IsOpen ((fun z : ℂ => (z, p.2)) ⁻¹' O) := hO.preimage (by fun_prop)
    have hsub : closedBall z₀ R ⊆ (fun z : ℂ => (z, p.2)) ⁻¹' O :=
      fun z hz => hcl ⟨hz, hp.2.1.2⟩
    exact eq_add_sq_mul_circleIntegral (u := fun z => f (z, p.2)) hU hsub
      (hf.comp (differentiableOn_id.prodMk (differentiableOn_const _)) fun z hz => hz) hp.2.2
      ((hline (a p.2, p.2) (hcl ⟨ball_subset_closedBall hp.2.2, hp.2.1.2⟩)).deriv.trans
        (hae _ hp.2.1.1).2)
      hp.1
  have hp₀ : (z₀, h₀) ∈ O₁ := ⟨mem_ball_self hR, hU₁h⟩
  have hc₁ : ∀ z ∈ ball z₀ R, DifferentiableAt ℂ (fun z => g (z, h₀)) z := fun z hz =>
    ((hg _ ⟨hz, hU₁h⟩).differentiableAt (hO₁.mem_nhds ⟨hz, hU₁h⟩)).comp z
      (differentiableAt_id.prodMk (differentiableAt_const h₀))
  have hg0 : g (z₀, h₀) ≠ 0 := fun h0 => by
    set G : ℂ → ℂ := fun z => g (z, h₀)
    have hGd : DifferentiableOn ℂ G (ball z₀ R) := fun z hz => (hc₁ z hz).differentiableWithinAt
    refine h₂ ?_
    have hev : deriv (fun z => f (z, h₀)) =ᶠ[𝓝 z₀]
        fun z => 2 * (z - z₀) * G z + (z - z₀) ^ 2 * deriv G z := by
      filter_upwards [ball_mem_nhds z₀ hR] with z hz
      refine HasDerivAt.deriv ?_
      have h := (((hasDerivAt_id z).sub_const z₀).fun_pow 2).mul (hc₁ z hz).hasDerivAt
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at h
      refine (h.const_add (f (z₀, h₀))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have := hfg (w, h₀) ⟨hw, hU₁h⟩
      rwa [ha0] at this
    rw [hev.deriv_eq]
    have h1 := (((hasDerivAt_id z₀).sub_const z₀).const_mul (2 : ℂ)).mul
      (hc₁ z₀ (mem_ball_self hR)).hasDerivAt
    have h2 := (((hasDerivAt_id z₀).sub_const z₀).fun_pow 2).mul
      ((hGd.deriv isOpen_ball).differentiableAt (ball_mem_nhds z₀ hR)).hasDerivAt
    have h3 := (h1.add h2).deriv
    simp only [id_eq, sub_self, mul_zero, zero_mul, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, mul_one, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h3
    exact h3.trans (by rw [show G z₀ = 0 from h0, mul_zero])
  -- the square root
  set O' : Set (ℂ × P) :=
    (O₁ ∩ e.source) ∩ (fun p => g p / g (z₀, h₀)) ⁻¹' Complex.slitPlane
  have hO' : IsOpen O' :=
    ((hg.continuousOn.mono inter_subset_left).div_const _).isOpen_inter_preimage
      (hO₁.inter e.open_source) Complex.isOpen_slitPlane
  have hp₀' : (z₀, h₀) ∈ O' := ⟨⟨hp₀, hpe⟩, by simp [div_self hg0]⟩
  set U : Set P := U₁ ∩ ((fun h => (a h, h)) ⁻¹' O')
  have hU : IsOpen U :=
    ((had.continuousOn.mono fun h hh => hh.1.1).prodMk continuousOn_id).isOpen_inter_preimage
      hU₁ hO'
  set ν : ℂ × P → ℂ := fun p => Complex.exp (Complex.log (g (z₀, h₀)) / 2) *
    Complex.exp (Complex.log (g p / g (z₀, h₀)) / 2)
  have hν : ∀ p ∈ O', DifferentiableAt ℂ ν p := fun p hp => by
    have h₁ : DifferentiableAt ℂ g p := (hg p hp.1.1).differentiableAt (hO₁.mem_nhds hp.1.1)
    have h₂ : DifferentiableAt ℂ (fun q => g q / g (z₀, h₀)) p := by
      simp only [div_eq_mul_inv]
      exact h₁.mul_const _
    simp only [ν, div_eq_mul_inv _ (2 : ℂ)]
    exact ((h₂.clog hp.2).mul_const (2 : ℂ)⁻¹).cexp.const_mul _
  have hν2 : ∀ p ∈ O', ν p ^ 2 = g p := fun p hp => by
    simp only [ν, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ (two_ne_zero' ℂ),
      Complex.exp_log hg0, Complex.exp_log (Complex.slitPlane_ne_zero hp.2)]
    rw [mul_div_cancel₀ _ hg0]
  have hh₀U : h₀ ∈ U := ⟨hU₁h, by rw [mem_preimage, ha0]; exact hp₀'⟩
  refine ⟨U, a, O' ∩ Prod.snd ⁻¹' U, fun p => (p.1 - a p.2) * ν p, hU, hh₀U,
    had.mono fun h hh => hh.1.1.1, ha0, hO'.inter (hU.preimage continuous_snd),
    fun p hp => heO hp.1.1.2, fun h hh => ⟨⟨hh.2, hh⟩, ?_, by simp⟩, ?_, ?_,
    fun p hp => ⟨hp.2, ?_, ?_⟩⟩
  · exact (hline _ (heO hh.2.1.2)).deriv.trans (hae _ hh.1.1.1).2
  · intro p hp
    exact ((differentiableAt_fst.sub (((had p.2 hp.2.1.1.1).differentiableAt
      (hU₀.mem_nhds hp.2.1.1.1)).comp p differentiableAt_snd)).mul
        (hν p hp.1)).differentiableWithinAt
  · have hνs : DifferentiableAt ℂ (fun z => ν (z, h₀)) z₀ :=
      DifferentiableAt.comp (g := ν) (f := fun z : ℂ => (z, h₀)) z₀ (hν _ hp₀')
        (differentiableAt_id.prodMk (differentiableAt_const h₀))
    have h := (((hasDerivAt_id z₀).sub_const z₀).mul hνs.hasDerivAt).deriv
    simp only [id_eq, sub_self, zero_mul, one_mul, add_zero] at h
    change deriv (fun z => (z - a h₀) * ν (z, h₀)) z₀ ≠ 0
    rw [ha0]
    exact h.trans_ne (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  · rw [hfg p hp.1.1.1, mul_pow, hν2 p hp.1]
  · intro h0
    have hpO : p ∈ e.source := hp.1.1.2
    rw [(hline p (heO hpO)).deriv] at h0
    have ha := hp.2.2.1.2
    have heq : p = (a p.2, p.2) := e.injOn hpO ha (by
      rw [he, he]
      exact Prod.ext (h0.trans (hae _ hp.2.1.1.1).2.symm) rfl)
    have h := congrArg Prod.fst heq
    exact h

end StableMappingClass.Moduli
