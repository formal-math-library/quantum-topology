/-
The tube about the core of an annulus of a page.
-/
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Monodromy
import Canon.Lemmas.Topology.CircleDegree

/-!
# The tube about the core of an annulus

The annulus of a page sweeps a solid torus about its core, a quarter turn before its page.  When
the twist of the annulus is removed from the open book, the solid torus goes to that of the new
open book, and its boundary is twisted along the core.

## Main definitions

* `RefinedNotions.OpenBookClass.nearCore`: the coordinates about the core.
* `RefinedNotions.OpenBookClass.lag`: the angle of the twist.

## Main results

* `RefinedNotions.OpenBookClass.exists_coreTube`
-/

open Set Function Filter Topology Manifold FurtherProofs.ContactClass Knot
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The time and the point of the plane annulus with the angle `p.1` and the offset `p.2` from the
core a quarter turn before the page. -/
def nearCore (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.2.re - π / 2, (3 / 2 + p.2.im) • Complex.exp (p.1 * Complex.I))

/-- The coordinates about the core are smooth. -/
theorem contDiff_nearCore : ContDiff ℝ ∞ nearCore := by
  unfold nearCore
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact (h1.sub contDiff_const).prodMk ((contDiff_const.add h2).smul (h3.mul contDiff_const).cexp)

/-- The differential of the coordinates about the core. -/
theorem fderiv_nearCore (p v : ℝ × ℂ) : fderiv ℝ nearCore p v =
    (v.2.re, Complex.exp (p.1 * Complex.I) * (v.2.im + (3 / 2 + p.2.im) * v.1 * Complex.I)) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => p.2.re - π / 2)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd).sub_const _
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => 3 / 2 + p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd).const_add _
  have h3 : HasFDerivAt (fun p : ℝ × ℂ => Complex.exp (p.1 * Complex.I))
      (Complex.exp (p.1 * Complex.I) • (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.fst ℝ ℝ ℂ) Complex.I)) p := by
    have h4 := (Complex.ofRealCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))).mul_const
      Complex.I
    refine h4.cexp.congr_fderiv ?_
    ext v <;> simp [mul_comm]
  have h4 : HasFDerivAt nearCore _ p := h1.prodMk (h2.smul h3)
  rw [h4.fderiv]
  refine Prod.ext rfl ?_
  have h5 : (3 / 2 + p.2.im) • (Complex.exp (p.1 * Complex.I) * (v.1 * Complex.I)) +
      v.2.im • Complex.exp (p.1 * Complex.I) = Complex.exp (p.1 * Complex.I) *
        (v.2.im + (3 / 2 + p.2.im) * v.1 * Complex.I) := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [← h5]
  simp

/-- The differential of the coordinates about the core is injective. -/
theorem injective_fderiv_nearCore {p : ℝ × ℂ} (hp : 0 < 3 / 2 + p.2.im) :
    Injective (fderiv ℝ nearCore p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_nearCore] at hv
  have h5 : v.2.re = 0 := congrArg Prod.fst hv
  have h8 := (mul_eq_zero.1 (congrArg Prod.snd hv)).resolve_left (Complex.exp_ne_zero _)
  have h9 : v.2.im = 0 := by simpa using congrArg Complex.re h8
  have h10 : v.1 = 0 := by simpa [hp.ne'] using congrArg Complex.im h8
  exact Prod.ext h10 (Complex.ext h5 h9)

/-- The distance of a point near the core from the centre of the plane annulus. -/
theorem norm_nearCore {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) : ‖(nearCore p).2‖ = 3 / 2 + p.2.im := by
  have h1 := neg_le_of_abs_le (Complex.abs_im_le_norm p.2)
  rw [nearCore, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (by linarith)]

/-- The points near the core lie on the swept annulus. -/
theorem nearCore_mem {p : ℝ × ℂ} (hp : ‖p.2‖ < 1) : nearCore p ∈ Ioo (-π) 0 ×ˢ ring := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm p.2).trans hp.le)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm p.2).trans_lt hp)
  have h3 := Real.pi_gt_three
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show -π < p.2.re - π / 2
    linarith
  · show p.2.re - π / 2 < 0
    linarith
  · rw [ring, mem_ofPred_eq, norm_nearCore hp]
    constructor <;> linarith

/-- The coordinates about the core are those of a solid torus. -/
theorem eq_of_nearCore_eq {s t : ℝ} {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (h : nearCore (s, x) = nearCore (t, y)) : x = y ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have h1 : x.re - π / 2 = y.re - π / 2 := congrArg Prod.fst h
  have h2 := congrArg (fun q : ℝ × ℂ => ‖q.2‖) h
  simp only [norm_nearCore (p := (s, x)) hx, norm_nearCore (p := (t, y)) hy] at h2
  have h3 : x = y := Complex.ext (by linarith) (by linarith)
  subst h3
  refine ⟨rfl, ?_⟩
  have h4 := neg_le_of_abs_le (Complex.abs_im_le_norm x)
  have h5 : Circle.exp s = Circle.exp t := Subtype.ext (by
    rw [Circle.coe_exp, Circle.coe_exp]
    exact smul_right_injective ℂ (by linarith : 3 / 2 + x.im ≠ 0) (congrArg Prod.snd h))
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h5
  exact ⟨k, by linarith⟩

/-- A shrunk point lies in the unit disc. -/
theorem norm_radialShrink_one_lt (w : ℂ) : ‖radialShrink 1 w‖ < 1 := by
  have h1 := mul_normSq_radialShrink_lt zero_le_one w
  rw [one_mul, Complex.normSq_eq_norm_sq] at h1
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h1

/-- The points of small norm are shrunk points of small norm. -/
theorem exists_radialShrink_eq {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    ∃ w : ℂ, ‖w‖ ≤ 1 / 2 ∧ radialShrink 1 (2 * w) = x := by
  have h1 : 0 < 1 - Complex.normSq x := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg x]
  have h2 : 0 < √(1 - Complex.normSq x) := Real.sqrt_pos.2 h1
  refine ⟨(√(1 - Complex.normSq x))⁻¹ • (x / 2), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg h2.le, norm_div, Complex.norm_two,
      inv_mul_le_iff₀ h2]
    have h3 : ‖x‖ ≤ √(1 - Complex.normSq x) := by
      rw [Complex.normSq_eq_norm_sq]
      exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg x])
    linarith
  · have h3 : 2 * (√(1 - Complex.normSq x))⁻¹ • (x / 2) = (√(1 - Complex.normSq x))⁻¹ • x := by
      rw [mul_smul_comm, mul_div_cancel₀ _ two_ne_zero]
    have h4 : 1 + 1 * Complex.normSq ((√(1 - Complex.normSq x))⁻¹ • x) =
        (1 - Complex.normSq x)⁻¹ := by
      rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_inv,
        Real.mul_self_sqrt h1.le]
      field_simp
      ring
    rw [h3, radialShrink, h4, Real.sqrt_inv, inv_inv, smul_inv_smul₀ h2.ne']

/-- The inverse twist turns the circles about the centre. -/
theorem planeUntwist_eq (z : ℂ) : planeUntwist z =
    Complex.exp ((2 * π * Real.smoothTransition (‖z‖ - 1) : ℝ) * Complex.I) * z := by
  rw [planeUntwist, planeTwist, map_mul, Complex.conj_conj, ← Complex.exp_conj, RCLike.norm_conj,
    map_mul, Complex.conj_I, ← Complex.ofReal_neg, Complex.conj_ofReal, Complex.ofReal_neg,
    neg_mul_neg]

/-- The inverse twist in the coordinates about the core. -/
theorem planeUntwist_nearCore {s : ℝ} {x : ℂ} (hx : ‖x‖ < 1) :
    ((nearCore (s, x)).1, planeUntwist (nearCore (s, x)).2) =
      nearCore (s + 2 * π * Real.smoothTransition (1 / 2 + x.im), x) := by
  refine Prod.ext rfl ?_
  rw [planeUntwist_eq, norm_nearCore hx, show 3 / 2 + x.im - 1 = 1 / 2 + x.im by ring, nearCore,
    nearCore, mul_smul_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_comm s]

/-- The angle by which the boundary of the tube about the core is twisted. -/
def lag (w : ℂ) : ℝ :=
  if 0 ≤ w.re then 0 else 2 * π * Real.smoothTransition (1 / 2 + (radialShrink 1 (2 * w)).im)

/-- The height above the core of a point of the unit circle. -/
theorem im_radialShrink_coe (θ : Circle) :
    (radialShrink 1 (2 * (θ : ℂ))).im = (√5)⁻¹ * (2 * (θ : ℂ).im) := by
  have h1 : (1 : ℝ) + 1 * Complex.normSq (2 * (θ : ℂ)) = 5 := by
    rw [Complex.normSq_mul, Circle.normSq_coe]
    norm_num
  rw [radialShrink, h1, Complex.smul_im, smul_eq_mul, ← Complex.ofReal_ofNat, Complex.im_ofReal_mul]

/-- The twist of the unit circle along the core. -/
theorem exists_twistMap : ∃ κ : C(Circle, Circle), (∀ θ : Circle, κ θ = Circle.exp (lag θ)) ∧
    Circle.degree κ ≠ 0 := by
  have hπ := Real.pi_pos
  have h5 : 1 / 2 < (√5)⁻¹ * 2 := by
    rw [inv_mul_eq_div, lt_div_iff₀ (by positivity), one_div_mul_eq_div, div_lt_iff₀ two_pos,
      Real.sqrt_lt' (by norm_num)]
    norm_num
  let g : Circle → ℝ := fun θ =>
    2 * π * Real.smoothTransition (1 / 2 + (√5)⁻¹ * (2 * (θ : ℂ).im))
  have hg : Continuous g := by
    have := Real.smoothTransition.continuous
    fun_prop
  have hlag (θ : Circle) : lag θ = if 0 ≤ (θ : ℂ).re then 0 else g θ := by
    rw [lag, im_radialShrink_coe]
  have him {θ : Circle} (hθ : 0 = (θ : ℂ).re) : (θ : ℂ).im = 1 ∨ (θ : ℂ).im = -1 := by
    have h1 := Circle.normSq_coe θ
    rw [Complex.normSq_apply, ← hθ, mul_zero, zero_add] at h1
    exact mul_self_eq_one_iff.1 h1
  have hup {θ : Circle} (hθ : (θ : ℂ).im = 1) : g θ = 2 * π := by
    show 2 * π * Real.smoothTransition (1 / 2 + (√5)⁻¹ * (2 * (θ : ℂ).im)) = _
    rw [hθ, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hdown {θ : Circle} (hθ : (θ : ℂ).im = -1) : g θ = 0 := by
    show 2 * π * Real.smoothTransition (1 / 2 + (√5)⁻¹ * (2 * (θ : ℂ).im)) = _
    rw [hθ, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  let κ : C(Circle, Circle) := ⟨fun θ => if 0 ≤ (θ : ℂ).re then 1 else Circle.exp (g θ),
    Continuous.if_le continuous_const (by fun_prop) continuous_const (by fun_prop) fun θ hθ => by
      rcases him hθ with h1 | h1
      · rw [hup h1, Circle.exp_two_pi]
      · rw [hdown h1, Circle.exp_zero]⟩
  refine ⟨κ, fun θ => ?_, fun hκ => ?_⟩
  · rw [hlag]
    show (if 0 ≤ (θ : ℂ).re then 1 else Circle.exp (g θ)) = _
    split_ifs
    · exact Circle.exp_zero.symm
    · rfl
  · obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hκ
    have hre (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him' (t : ℝ) : (Circle.exp t : ℂ).im = Real.sin t := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := -(π / 2)) (b := π / 2))
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := π / 2) (b := π / 2 + π))
    have : Nonempty (Icc (-(π / 2)) (π / 2)) := ⟨⟨0, by constructor <;> linarith⟩⟩
    have : Nonempty (Icc (π / 2) (π / 2 + π)) := ⟨⟨π, by constructor <;> linarith⟩⟩
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (-(π / 2)) (π / 2))
      (F := fun t => φ (Circle.exp t)) (G := fun _ => 0) (by fun_prop) continuous_const fun t => by
        rw [← hφ, Circle.exp_zero]
        exact if_pos (by rw [hre]; exact Real.cos_nonneg_of_mem_Icc t.2)
    obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (A := Icc (π / 2) (π / 2 + π))
      (F := fun t => φ (Circle.exp t)) (G := fun t => g (Circle.exp t)) (by fun_prop) (by fun_prop)
      fun t => by
        rw [← hφ]
        show (if 0 ≤ (Circle.exp t : ℂ).re then 1 else Circle.exp (g (Circle.exp t))) = _
        split_ifs with h0
        · rcases him (h0.antisymm (by
            rw [hre]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le t.2.1 (by linarith [t.2.2]))) with h1 | h1
          · rw [hup h1, Circle.exp_two_pi]
          · rw [hdown h1, Circle.exp_zero]
        · rfl
    have h1 := hm ⟨-(π / 2), by constructor <;> linarith⟩
    have h2 := hm ⟨π / 2, by constructor <;> linarith⟩
    have h3 := hk ⟨π / 2, by constructor <;> linarith⟩
    have h4 := hk ⟨π / 2 + π, by constructor <;> linarith⟩
    rw [hup (by rw [him', Real.sin_pi_div_two])] at h3
    rw [hdown (by rw [him', Real.sin_add_pi, Real.sin_pi_div_two])] at h4
    have h6 : Circle.exp (π / 2 + π) = Circle.exp (-(π / 2)) :=
      Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
    simp only [h6] at h4
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Link (𝓡 3) M n} {T : Tube L} {ρ : M → ℂ} {A : ℂ → M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- **The tube about the core** of an annulus, a quarter turn before its page. -/
theorem exists_coreTube [T2Space M] (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A) :
    ∃ (K : Link (𝓡 3) M 1) (S : Tube K), ∀ s w,
      S 0 (s, w) = sweep H A (nearCore (s, radialShrink 1 (2 * w))) := by
  let g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, radialShrink 1 p.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk (contDiff_radialShrink
    (g := fun _ : ℝ × ℂ => 1) contDiff_const contDiff_snd fun _ => zero_le_one)
  have hmem (p : ℝ × ℂ) : nearCore (g p) ∈ Ioo (-π) 0 ×ˢ ring :=
    nearCore_mem (norm_radialShrink_one_lt p.2)
  have hs (p : ℝ × ℂ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sweep H A) (nearCore (g p)) :=
    hA.isLocalDiffeomorphAt_sweep h.contMDiffAt_angle h.contMDiff h.isPageTurn (hmem p).2
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => sweep H A (nearCore (g p)) := fun p =>
    (hs p).contMDiffAt.comp p (contDiff_nearCore.comp hg).contMDiff.contMDiffAt
  have hd (p : ℝ × ℂ) :
      Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => sweep H A (nearCore (g p))) p) := by
    intro v v' hv
    have hc (v : ℝ × ℂ) := mfderiv_comp_apply (g := sweep H A) (f := nearCore ∘ g) p
      ((hs p).contMDiffAt.mdifferentiableAt (by simp))
      ((contDiff_nearCore.comp hg).contMDiff.mdifferentiable (by simp) p) v
    have h1 := ((hs p).mfderivToContinuousLinearEquiv (by simp)).injective
      ((hc v).symm.trans (hv.trans (hc v')))
    rw [mfderiv_eq_fderiv, fderiv_comp p (contDiff_nearCore.differentiable (by simp) _)
      (hg.differentiable (by simp) p)] at h1
    refine fderiv_prod_radialShrink_injective zero_le_one p (injective_fderiv_nearCore ?_ h1)
    linarith [neg_le_of_abs_le (Complex.abs_im_le_norm (g p).2), norm_radialShrink_one_lt p.2]
  obtain ⟨K, S, hS⟩ := Tube.exists_of_family (fun (_ : Fin 1) p => sweep H A (nearCore (g p)))
    (fun i => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hG)
    (fun i t w => by simp [g, nearCore, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I])
    (fun i p => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hd p)
    fun i j s t w w' he => by
      obtain ⟨h1, h2⟩ := eq_of_nearCore_eq (norm_radialShrink_one_lt w)
        (norm_radialShrink_one_lt w') (hA.injOn_sweep h.isPageTurn (by linarith [Real.pi_pos])
          (hmem (s, w)) (hmem (t, w')) he)
      exact ⟨Subsingleton.elim i j, radialShrink_injective zero_le_one h1, h2⟩
  exact ⟨K, S.scale 2 two_ne_zero, fun s w => by rw [Tube.scale_apply, hS]; simp [g]⟩

section Untwisted

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {L' : Link (𝓡 3) N n} {o' : Manifold.Orientation (𝓡 3) N} {T' : Tube L'}
  {ρ' : N → ℂ} {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {ι : M → N}
  (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A)
  (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι)

include h hA hU

/-- From the page of the annulus back to the cut the page turns correspond, off the cut. -/
theorem turn_page {q : M} (hq : q ∉ L.carrier) (hρ : ρ q = -1) {t : ℝ} (ht : t ∈ Icc (-(π / 2)) 0)
    (hc : H t q ∉ cutRing H A) : H' t (ι q) = ι (H t q) := by
  refine hU.turn_apply q t fun s hs hsc => ?_
  rw [uIcc_of_ge ht.2] at hs
  have h1 := congrArg Complex.re (h.angle_of_mem_cutRing hA hsc)
  rw [h.angle_turn s hq, hρ, mul_neg, mul_one, Complex.neg_re, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.I_re, neg_eq_zero] at h1
  rcases (ht.1.trans hs.1).eq_or_lt with h2 | h2
  · exact hc (by rwa [le_antisymm (hs.1.trans h2.symm.le) ht.1, h2])
  · exact (Real.cos_pos_of_mem_Ioo ⟨h2, hs.2.trans_lt (by positivity)⟩).ne' h1

/-- The cuts correspond. -/
theorem mem_cutRing_iff (h' : IsTurnedBook o' T' ρ' H') {q : M} :
    ι q ∈ cutRing H' (ι ∘ A) ↔ q ∈ cutRing H A := by
  have hπ := Real.pi_pos
  have hA' := hU.isTwistAnnulus h hA hA
  have hring {z : ℂ} (hz : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) : z ∈ ring :=
    ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩
  have hpage {q : M} (hq : q ∉ L.carrier) (hρ : ρ q = Complex.I) : ρ (H (π / 2) q) = -1 := by
    rw [h.angle_turn _ hq, hρ, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
  have hback {q : M} : H (-(π / 2)) (H (π / 2) q) = q := by
    rw [← h.map_add, neg_add_cancel, h.turn_zero]
  have hback' {q : N} : H' (-(π / 2)) (H' (π / 2) q) = q := by
    rw [← h'.map_add, neg_add_cancel, h'.turn_zero]
  constructor
  · intro hq
    by_contra hqc
    have h1 := h'.notMem_of_mem_cutRing hA' hq
    have h2 : q ∉ L.carrier := fun hc => h1 (hU.mem_carrier_iff.2 hc)
    have h3 : ρ q = Complex.I := (hU.angle_apply q).symm.trans (h'.angle_of_mem_cutRing hA' hq)
    have h4 := turn_page h hA hU (h.turn_notMem _ h2) (hpage h2 h3) (t := -(π / 2))
      ⟨le_rfl, by linarith⟩ (by rwa [hback])
    rw [hback] at h4
    obtain ⟨z, hz, he⟩ := hq
    have h5 : H (π / 2) q = A z := hU.bijective.1 ((H' (-(π / 2))).injective (h4.trans he.symm))
    exact hqc ⟨z, hz, (congrArg (H (-(π / 2))) h5).symm.trans hback⟩
  · intro hq
    have h1 := h.notMem_of_mem_cutRing hA hq
    have h2 : ι q ∉ L'.carrier := fun hc => h1 (hU.mem_carrier_iff.1 hc)
    obtain ⟨p, hp⟩ := hU.bijective.2 (H' (π / 2) (ι q))
    have h3 : p ∉ L.carrier := fun hc =>
      h'.turn_notMem _ h2 (by rw [← hp]; exact hU.mem_carrier_iff.2 hc)
    have h4 : ρ p = -1 := by
      rw [← hU.angle_apply, hp, h'.angle_turn _ h2, hU.angle_apply, ← hpage h1
        (h.angle_of_mem_cutRing hA hq), h.angle_turn _ h1]
    by_cases hc : H (-(π / 2)) p ∈ cutRing H A
    · obtain ⟨z, hz, he⟩ := hc
      refine ⟨z, hz, ?_⟩
      have h5 : A z = p := (H (-(π / 2))).injective he
      show H' (-(π / 2)) (ι (A z)) = ι q
      rw [h5, hp, hback']
    · have h5 := turn_page h hA hU h3 h4 (t := -(π / 2)) ⟨le_rfl, by linarith⟩ hc
      rw [hp, hback'] at h5
      exact absurd (hU.bijective.1 h5 ▸ hq) hc

/-- Between the cut and the page the swept annuli correspond. -/
theorem apply_sweep_of_ge {p : ℝ × ℂ} (hp : p.1 ∈ Icc (-(π / 2)) 0) (hz : p.2 ∈ ring)
    (hc : sweep H A p ∉ cutRing H A) : ι (sweep H A p) = sweep H' (ι ∘ A) p :=
  (turn_page h hA hU (hA.mapsTo hz).2 (hA.mapsTo hz).1 hp hc).symm

/-- Before the cut the swept annuli differ by the twist. -/
theorem apply_sweep_of_le (h' : IsTurnedBook o' T' ρ' H') {p : ℝ × ℂ}
    (hp : p.1 ∈ Icc (-π) (-(π / 2))) (hz : p.2 ∈ ring) (hc : sweep H A p ∉ cutRing H A) :
    ι (sweep H A p) = sweep H' (ι ∘ A) (p.1, planeUntwist p.2) := by
  have h1 : H' (p.1 + π) (ι (H (-π) (A p.2))) = ι (H (p.1 + π) (H (-π) (A p.2))) := by
    refine hU.turn_apply _ _ fun s hs hsc => ?_
    rw [uIcc_of_le (by linarith [hp.1])] at hs
    rw [← h.map_add] at hsc
    have h2 := congrArg Complex.re ((hA.angle_sweep h.isPageTurn (p := (s + -π, p.2)) hz).symm.trans
      (h.angle_of_mem_cutRing hA hsc))
    rw [Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← sub_eq_add_neg,
      Real.cos_sub_pi, neg_neg, Complex.I_re] at h2
    rcases (hs.2.trans (by linarith [hp.2] : p.1 + π ≤ π / 2)).eq_or_lt with h3 | h3
    · refine hc ?_
      rwa [show s + -π = p.1 by linarith [hp.2, hs.2]] at hsc
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], h3⟩).ne' h2
  rw [← h.map_add, add_neg_cancel_right] at h1
  refine h1.symm.trans ?_
  rw [h'.map_add, hU.turn_annulus _ hz]
  rfl

omit [IsManifold (𝓡 3) ∞ M] h hA hU in
/-- The cut lies near the core. -/
theorem exists_sweep_nearCore_eq {q : M} (hq : q ∈ cutRing H A) :
    ∃ (s : ℝ) (w : ℂ), ‖w‖ ≤ 1 / 2 ∧ sweep H A (nearCore (s, radialShrink 1 (2 * w))) = q := by
  obtain ⟨z, hz, rfl⟩ := hq
  obtain ⟨w, hw, he⟩ := exists_radialShrink_eq (x := (‖z‖ - 3 / 2 : ℝ) * Complex.I) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hz.1, hz.2])
  refine ⟨Complex.arg z, w, hw, congrArg (sweep H A) ?_⟩
  rw [he]
  refine Prod.ext ?_ ?_
  · simp [nearCore]
  · show (3 / 2 + ((‖z‖ - 3 / 2 : ℝ) * Complex.I).im) • Complex.exp (Complex.arg z * Complex.I) = z
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, add_sub_cancel, Complex.real_smul,
      Complex.norm_mul_exp_arg_mul_I]

/-- **The tubes about the cores differ by a twist along the core.** -/
theorem apply_sweep_nearCore (h' : IsTurnedBook o' T' ρ' H') {s : ℝ} {w : ℂ}
    (hc : sweep H A (nearCore (s, radialShrink 1 (2 * w))) ∉ cutRing H A) :
    ι (sweep H A (nearCore (s, radialShrink 1 (2 * w)))) =
      sweep H' (ι ∘ A) (nearCore (s + lag w, radialShrink 1 (2 * w))) := by
  have h1 := norm_radialShrink_one_lt (2 * w)
  have h2 := nearCore_mem (p := (s, radialShrink 1 (2 * w))) h1
  obtain ⟨c, hc0, hre⟩ : ∃ c : ℝ, 0 < c ∧ (radialShrink 1 (2 * w)).re = c * w.re := by
    have h3 := Complex.normSq_nonneg (2 * w)
    refine ⟨(√(1 + 1 * Complex.normSq (2 * w)))⁻¹ * 2, by positivity, ?_⟩
    rw [radialShrink, Complex.smul_re, smul_eq_mul, ← Complex.ofReal_ofNat, Complex.re_ofReal_mul,
      mul_assoc]
  by_cases hw : 0 ≤ w.re
  · rw [lag, if_pos hw, add_zero]
    refine apply_sweep_of_ge h hA hU ⟨?_, h2.1.2.le⟩ h2.2 hc
    show -(π / 2) ≤ (radialShrink 1 (2 * w)).re - π / 2
    rw [hre]
    linarith [mul_nonneg hc0.le hw]
  · rw [lag, if_neg hw, ← planeUntwist_nearCore h1]
    refine apply_sweep_of_le h hA hU h' ⟨h2.1.1.le, ?_⟩ h2.2 hc
    show (radialShrink 1 (2 * w)).re - π / 2 ≤ -(π / 2)
    rw [hre]
    linarith [mul_neg_of_pos_of_neg hc0 (not_le.1 hw)]

variable {K : Link (𝓡 3) M 1} {S : Tube K} {K' : Link (𝓡 3) N 1} {S' : Tube K'}
  (hS : ∀ s w, S 0 (s, w) = sweep H A (nearCore (s, radialShrink 1 (2 * w))))
  (hS' : ∀ s w, S' 0 (s, w) = sweep H' (ι ∘ A) (nearCore (s, radialShrink 1 (2 * w))))

include hS

omit [IsManifold (𝓡 3) ∞ M] h hA hU in
/-- The cut lies in the tube about the core. -/
theorem mem_coreTube_of_mem_cutRing {q : M} (hq : q ∈ cutRing H A) :
    q ∈ S 0 '' {p | ‖p.2‖ ≤ 1 / 2} := by
  obtain ⟨s, w, hw, rfl⟩ := exists_sweep_nearCore_eq hq
  exact ⟨(s, w), hw, hS s w⟩

include hS'

/-- Off the cut the tubes about the cores differ by a twist. -/
theorem apply_coreTube (h' : IsTurnedBook o' T' ρ' H') {s : ℝ} {w : ℂ}
    (hc : S 0 (s, w) ∉ cutRing H A) : ι (S 0 (s, w)) = S' 0 (s + lag w, w) := by
  rw [hS] at hc
  rw [hS, hS', apply_sweep_nearCore h hA hU h' hc]

/-- The solid tori about the cores correspond. -/
theorem mem_coreTube_iff (h' : IsTurnedBook o' T' ρ' H') {r : ℝ} (hr : 1 / 2 ≤ r) (q : M) :
    ι q ∈ S' 0 '' {p | ‖p.2‖ ≤ r} ↔ q ∈ S 0 '' {p | ‖p.2‖ ≤ r} := by
  have hA' := hU.isTwistAnnulus h hA hA
  constructor
  · rintro ⟨⟨s, w⟩, hw, he⟩
    by_cases hq : q ∈ cutRing H A
    · exact image_mono (fun p hp => hp.trans hr) (mem_coreTube_of_mem_cutRing hS hq)
    refine ⟨(s - lag w, w), hw, hU.bijective.1 ((apply_coreTube h hA hU hS hS' h'
      fun hc => hq ?_).trans ?_)⟩
    · have h1 := norm_radialShrink_one_lt (2 * w)
      rw [hS, hA.sweep_mem_cutRing_iff h.isPageTurn (nearCore_mem h1), norm_nearCore h1] at hc
      rw [← mem_cutRing_iff h hA hU h', ← he, hS', hA'.sweep_mem_cutRing_iff h'.isPageTurn
        (nearCore_mem h1), norm_nearCore h1]
      exact hc
    · rw [sub_add_cancel, he]
  · rintro ⟨⟨s, w⟩, hw, rfl⟩
    by_cases hc : S 0 (s, w) ∈ cutRing H A
    · exact image_mono (fun p hp => hp.trans hr)
        (mem_coreTube_of_mem_cutRing hS' ((mem_cutRing_iff h hA hU h').2 hc))
    · exact ⟨(s + lag w, w), hw, (apply_coreTube h hA hU hS hS' h' hc).symm⟩

omit hS hS'

/-- **The tubes about the cores of an annulus before and after its twist is removed.**  The solid
tori correspond, and their boundaries differ by a twist along the core. -/
theorem exists_coreTubes [T2Space M] [T2Space N] (h' : IsTurnedBook o' T' ρ' H') :
    ∃ (K : Link (𝓡 3) M 1) (S : Tube K) (K' : Link (𝓡 3) N 1) (S' : Tube K')
      (κ : C(Circle, Circle)),
      (∀ q ∉ S 0 '' {p | ‖p.2‖ ≤ 1 / 2}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι q) ∧
      (∀ r, 1 / 2 ≤ r → ∀ q, ι q ∈ S' 0 '' {p | ‖p.2‖ ≤ r} ↔ q ∈ S 0 '' {p | ‖p.2‖ ≤ r}) ∧
      Circle.degree κ ≠ 0 ∧
      (∀ θ : Circle, ∃ s : ℝ, κ θ = Circle.exp s ∧ ι (S 0 (0, θ)) = S' 0 (s, θ)) ∧
      ∀ s : ℝ, S' 0 (s, 0) = H' (-(π / 2)) (ι (A (3 / 2 * Circle.exp s))) := by
  obtain ⟨K, S, hS⟩ := exists_coreTube h hA
  obtain ⟨K', S', hS'⟩ := exists_coreTube h' (hU.isTwistAnnulus h hA hA)
  obtain ⟨κ, hκ, hκd⟩ := exists_twistMap
  have hcut {q : M} (hq : q ∈ cutRing H A) := mem_coreTube_of_mem_cutRing hS hq
  refine ⟨K, S, K', S', κ, fun q hq => hU.isLocalDiffeomorphAt q fun hc => hq (hcut hc),
    fun r hr => mem_coreTube_iff h hA hU hS hS' h' hr, hκd, fun θ => ⟨lag θ, hκ θ, ?_⟩, fun s => ?_⟩
  · refine (apply_coreTube h hA hU hS hS' h' fun hc => ?_).trans (by rw [zero_add])
    obtain ⟨⟨s, w⟩, hw, he⟩ := hcut hc
    rw [mem_ofPred_eq, (S.injective he).2.1, Circle.norm_coe] at hw
    norm_num at hw
  · rw [hS', mul_zero, radialShrink_zero]
    simp [nearCore, sweep, Circle.coe_exp]

end Untwisted

end RefinedNotions.OpenBookClass
