/-
The two sides of the circle of end points.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.BoundaryCurve
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The two sides of the boundary curve of a nearly isometric frame map

Seen from every frame the circle of end points is close to the extended real line.  Hence the
images of `i` under all the frames lie in one component of its complement, those of `-i` in
another, and these two components fill the complement.  An almost equivariant matrix therefore
leaves each component invariant.
-/

open Matrix Filter Topology Hyperbolic OnePoint Set ContinuousLog
open scoped MatrixGroups Matrix.Norms.Frobenius ComplexConjugate

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

/-- The Cayley transformation, which sends `i` to `0`, `-i` to `∞` and the real line to the unit
circle. -/
def cayley : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, -Complex.I; 1, Complex.I]
    (by simp [Matrix.det_fin_two])

theorem cayley_apply : cayley 0 0 = 1 ∧ cayley 0 1 = -Complex.I ∧ cayley 1 0 = 1 ∧
    cayley 1 1 = Complex.I := by
  simp [cayley, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem cayley_smul_tip (g : SL(2, ℂ)) : cayley • tip g =
    if g 0 0 + Complex.I * g 1 0 = 0 then (∞ : OnePoint ℂ)
    else (((g 0 0 - Complex.I * g 1 0) / (g 0 0 + Complex.I * g 1 0) : ℂ) : OnePoint ℂ) := by
  rw [tip, moebiusAtInfinity, ← mul_smul, smul_infty_eq_ite]
  simp [cayley, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two,
    sub_eq_add_neg]

theorem continuous_moebiusAtInfinity (g : SL(2, ℂ)) : Continuous (moebiusAtInfinity g) :=
  OnePoint.continuous_gl_smul _

theorem moebiusAtInfinity_mul (g h : SL(2, ℂ)) (p : OnePoint ℂ) :
    moebiusAtInfinity g (moebiusAtInfinity h p) = moebiusAtInfinity (g * h) p := by
  simp [moebiusAtInfinity, map_mul, mul_smul]

/-- A matrix near the identity moves `±i` little. -/
theorem exists_moebius_near_eq {h : SL(2, ℂ)} {δ : ℝ} (H : SignNear h 1 δ) (hδ : δ ≤ 1 / 40)
    {e : ℂ} (he : e = Complex.I ∨ e = -Complex.I) :
    ∃ z : ℂ, ‖z - e‖ ≤ 1 / 4 ∧ moebiusAtInfinity h e = z := by
  obtain ⟨h', hh', hn⟩ := H.exists_norm_sub_le
  obtain ⟨s, hs, e00, e01, e10, e11⟩ : ∃ s : ℂ, ‖s‖ = 1 ∧ h' 0 0 = s ∧ h' 0 1 = 0 ∧ h' 1 0 = 0 ∧
      h' 1 1 = s := by
    rcases hh' with rfl | rfl
    · exact ⟨1, norm_one, by simp, by simp, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp, by simp, by simp, by simp⟩
  have d : ∀ i j, ‖h i j - h' i j‖ ≤ δ := fun i j => (norm_apply_le _ i j).trans hn
  have d00 := d 0 0; have d01 := d 0 1; have d10 := d 1 0; have d11 := d 1 1
  rw [e00] at d00; rw [e01, sub_zero] at d01; rw [e10, sub_zero] at d10; rw [e11] at d11
  have he1 : ‖e‖ = 1 := by rcases he with rfl | rfl <;> simp
  have hden : 9 / 10 ≤ ‖h 1 0 * e + h 1 1‖ := by
    have e2 : s = (h 1 0 * e + h 1 1) - h 1 0 * e - (h 1 1 - s) := by ring
    have := norm_sub_le ((h 1 0 * e + h 1 1) - h 1 0 * e) (h 1 1 - s)
    have := norm_sub_le (h 1 0 * e + h 1 1) (h 1 0 * e)
    rw [← e2, hs] at *
    rw [norm_mul, he1, mul_one] at *
    linarith
  have hne : h 1 0 * e + h 1 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨(h 0 0 * e + h 0 1) / (h 1 0 * e + h 1 1), ?_, ?_⟩
  · have e3 : (h 0 0 * e + h 0 1) / (h 1 0 * e + h 1 1) - e =
        ((h 0 0 - s) * e + h 0 1 - h 1 0 * e * e - (h 1 1 - s) * e) /
          (h 1 0 * e + h 1 1) := by
      rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring
    rw [e3, norm_div, div_le_iff₀ (by linarith)]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le ((h 0 0 - s) * e + h 0 1) (h 1 0 * e * e)
    have := norm_add_le ((h 0 0 - s) * e) (h 0 1)
    simp only [norm_mul, he1, mul_one] at *
    linarith
  · simp only [moebiusAtInfinity]
    rw [smul_some_eq_ite]
    exact if_neg hne

/-- A continuous path of real frames from the identity. -/
theorem exists_path_frames (m : SL(2, ℝ)) :
    ∃ γ : ℝ → SL(2, ℝ), Continuous γ ∧ γ 0 = 1 ∧ γ 1 = m := by
  obtain ⟨θ, hθ⟩ := exists_rotation_mul_eq m
  set P := (rotation θ)⁻¹ * m with hP
  have hd := det_eq_one P
  rw [hθ, mul_zero, sub_zero] at hd
  have hP0 : P 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  obtain ⟨φ, Q, hQ, hQ0, hm⟩ : ∃ (φ : ℝ) (Q : SL(2, ℝ)), Q 1 0 = 0 ∧ 0 < Q 0 0 ∧
      m = rotation φ * Q := by
    rcases hP0.lt_or_gt with h | h
    · refine ⟨θ + Real.pi, -P, by simp [hθ], by simpa using h, ?_⟩
      have : rotation Real.pi = -1 := by
        refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
        obtain ⟨r00, r01, r10, r11⟩ := rotation_apply Real.pi
        fin_cases i <;> fin_cases j <;> simp [r00, r01, r10, r11]
      rw [rotation_add, this, hP]
      simp
    · exact ⟨θ, P, hθ, h, by rw [hP]; group⟩
  have hd' := det_eq_one Q
  rw [hQ, mul_zero, sub_zero] at hd'
  set a : ℝ → ℝ := fun t => Real.exp (t * Real.log (Q 0 0))
  obtain ⟨T, hTc, hT0, hT1⟩ : ∃ T : ℝ → SL(2, ℝ), Continuous T ∧ T 0 = 1 ∧ T 1 = Q := by
    refine ⟨fun t => ⟨!![a t, t * Q 0 1; 0, (a t)⁻¹], by simp [Matrix.det_fin_two, a]⟩, ?_, ?_, ?_⟩
    · refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
      fin_cases i <;> fin_cases j <;> simp [a] <;>
        first | fun_prop | exact (Real.continuous_exp.comp (by fun_prop)).inv₀ fun t => (Real.exp_pos _).ne'
    · refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [a]
    · refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [a, Real.exp_log hQ0, hQ, eq_inv_of_mul_eq_one_right hd']
  refine ⟨fun t => rotation (t * φ) * T t, Continuous.mul ?_ hTc, by simp [rotation_zero, hT0],
    by simp [hT1, hm]⟩
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

variable {η : ℝ} {Φ : SL(2, ℝ) → SL(2, ℂ)} (hΦ : IsNearlyFrameMap Φ η) (hη : η ≤ 1 / 1000)

include hΦ hη

/-- The images of the disc about `±i` in a frame lie in one component of the complement. -/
theorem moebius_mem_component (m : SL(2, ℝ)) {e z : ℂ} (he : e = Complex.I ∨ e = -Complex.I)
    (hz : ‖z - e‖ ≤ 1 / 4) :
    moebiusAtInfinity (Φ m) z ∈
      connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ m) e) := by
  have hsub : (fun x : ℂ => moebiusAtInfinity (Φ m) x) '' Metric.closedBall e (1 / 4) ⊆
      (range (endPoint Φ))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨n, hn⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact endPoint_ne_moebius_coe hΦ hη m n he hx hn
  have hpre : IsPreconnected ((fun x : ℂ => moebiusAtInfinity (Φ m) x) ''
      Metric.closedBall e (1 / 4)) :=
    (convex_closedBall e _).isPreconnected.image _
      ((continuous_moebiusAtInfinity _).comp continuous_coe).continuousOn
  exact hpre.subset_connectedComponentIn ⟨e, Metric.mem_closedBall_self (by norm_num), rfl⟩ hsub
    ⟨z, by rwa [Metric.mem_closedBall, dist_eq_norm], rfl⟩

/-- Nearby frames send `±i` to one component. -/
theorem component_eq_of_near {m n : SL(2, ℝ)}
    (h : ‖((m⁻¹ * n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ ≤ 1 / 50)
    {e : ℂ} (he : e = Complex.I ∨ e = -Complex.I) :
    connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ n) e) =
      connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ m) e) := by
  have hq : SignNear (complexify (m⁻¹ * n)) 1 (1 / 50) := by
    revert h
    generalize m⁻¹ * n = q
    intro h
    refine Or.inl (le_of_eq_of_le ?_ h)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq, norm_sq_eq]
    simp only [Matrix.sub_apply, complexify_apply, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne, sub_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real]
  have hsz : size (m⁻¹ * n) ≤ 10 := by
    have h1 := hq.size_le
    rw [size_complexify] at h1
    linarith [size_one_le (𝕜 := ℂ)]
  obtain ⟨z, hz, hze⟩ := exists_moebius_near_eq
    (((hΦ m n hsz).trans hq).mono (by linarith : η + 1 / 50 ≤ 1 / 40)) le_rfl he
  have := moebius_mem_component hΦ hη m he hz
  rw [← hze, moebiusAtInfinity_mul, mul_inv_cancel_left] at this
  exact (connectedComponentIn_eq this).symm

/-- All frames send `i` to one component, and `-i` to one component. -/
theorem component_eq (m : SL(2, ℝ)) {e : ℂ} (he : e = Complex.I ∨ e = -Complex.I) :
    connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ m) e) =
      connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ 1) e) := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_path_frames m
  set f : ℝ → Set (OnePoint ℂ) := fun t =>
    connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ (γ t)) e)
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun t₀ => ?_
    have hc₀ : Continuous fun t => ((γ t₀)⁻¹ * γ t : SL(2, ℝ)) := continuous_const.mul hγ
    have hc : Continuous fun t =>
        ‖(((γ t₀)⁻¹ * γ t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) - 1‖ :=
      ((continuous_subtype_val.comp hc₀).sub continuous_const).norm
    have := (hc.tendsto t₀).eventually_lt_const (by simp : _ < (1 / 50 : ℝ))
    exact this.mono fun t ht => component_eq_of_near hΦ hη ht.le he
  have := hf.apply_eq_of_preconnectedSpace 1 0
  simpa [f, h0, h1] using this

/-- The curve in the coordinate of the Cayley transformation of the first frame. -/
theorem exists_cayley_curve : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
    (fun z : ℂ => (z : OnePoint ℂ)) '' range γ =
      (fun p => cayley • moebiusAtInfinity (Φ 1)⁻¹ p) '' range (endPoint Φ) ∧
    ∀ q : Circle, ‖γ q * (q : ℂ) - 1‖ ≤ 1 / 10 := by
  set F : OnePoint ℂ → OnePoint ℂ := fun p => cayley • moebiusAtInfinity (Φ 1)⁻¹ p with hF
  have hFc : Continuous F :=
    (OnePoint.continuous_gl_smul cayley).comp (continuous_moebiusAtInfinity _)
  have hFi : Function.Injective F :=
    (MulAction.injective cayley).comp (MulAction.injective _)
  have key : ∀ θ : ℝ, ∃ u : ℂ, F (endPoint Φ (rotation θ)) = u ∧
      ‖u * Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ ≤ 1 / 10 := by
    intro θ
    have hsz : size ((1 : SL(2, ℝ))⁻¹ * rotation θ) ≤ 10 := by
      simpa using (size_rotation_le θ).trans (by norm_num)
    have H := hΦ 1 (rotation θ) hsz
    rw [inv_one, one_mul] at H
    have e1 : moebiusAtInfinity (Φ 1)⁻¹ (endPoint Φ (rotation θ)) =
        tip ((Φ 1)⁻¹ * Φ (rotation θ) * lower (endCoord Φ (rotation θ))) := by
      rw [endPoint, moebiusAtInfinity_tip, mul_assoc]
    obtain ⟨s, hs, dU, dV⟩ := exists_col_near H hη (norm_endCoord_le hΦ hη (rotation θ))
    simp only [hF]
    rw [e1, cayley_smul_tip]
    generalize ((Φ 1)⁻¹ * Φ (rotation θ) * lower (endCoord Φ (rotation θ))) = g at *
    set E : ℂ := Complex.exp ((θ : ℝ) * Complex.I) with hE
    have hEn : ‖E‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hEe : E = (Real.cos θ : ℂ) + Complex.I * Real.sin θ := by
      rw [hE, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have hEc : (starRingEnd ℂ) E = (Real.cos θ : ℂ) - Complex.I * Real.sin θ := by
      rw [hEe]; simp [Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    have hEE : (starRingEnd ℂ) E * E = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hEn]; simp
    have hE2 : Complex.exp ((2 * θ : ℝ) * Complex.I) = E * E := by
      rw [hE, ← Complex.exp_add]; push_cast; ring_nf
    have hd : 99 / 100 ≤ ‖g 0 0 + Complex.I * g 1 0‖ := by
      have e2 : s * E = (g 0 0 + Complex.I * g 1 0) - (g 0 0 - s * Real.cos θ) -
          Complex.I * (g 1 0 - s * Real.sin θ) := by rw [hEe]; ring
      have := congrArg norm e2
      rw [norm_mul, hs, hEn] at this
      have := norm_sub_le ((g 0 0 + Complex.I * g 1 0) - (g 0 0 - s * Real.cos θ))
        (Complex.I * (g 1 0 - s * Real.sin θ))
      have := norm_sub_le (g 0 0 + Complex.I * g 1 0) (g 0 0 - s * Real.cos θ)
      rw [norm_mul, Complex.norm_I, one_mul] at *
      linarith
    rw [if_neg (norm_pos_iff.1 (by linarith))]
    refine ⟨_, rfl, ?_⟩
    rw [hE2, div_mul_eq_mul_div, div_sub_one (norm_pos_iff.1 (by linarith)), norm_div,
      div_le_iff₀ (by linarith)]
    have e3 : (g 0 0 - Complex.I * g 1 0) * (E * E) - (g 0 0 + Complex.I * g 1 0) =
        ((g 0 0 - s * Real.cos θ) - Complex.I * (g 1 0 - s * Real.sin θ)) * (E * E) -
          ((g 0 0 - s * Real.cos θ) + Complex.I * (g 1 0 - s * Real.sin θ)) := by
      have : s * (starRingEnd ℂ) E * (E * E) = s * E := by rw [← mul_assoc, mul_assoc s, hEE]; ring
      rw [hEc] at this
      linear_combination this + s * hEe
    rw [e3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hEn]
    have := norm_sub_le (g 0 0 - s * Real.cos θ) (Complex.I * (g 1 0 - s * Real.sin θ))
    have := norm_add_le (g 0 0 - s * Real.cos θ) (Complex.I * (g 1 0 - s * Real.sin θ))
    rw [norm_mul, Complex.norm_I, one_mul] at *
    linarith
  have hper : Function.Periodic (fun θ => endPoint Φ (rotation θ)) Real.pi := fun θ => by
    refine endPoint_congr hΦ hη ?_
    rw [rotation_inv, ← rotation_add, neg_add_cancel_left]
    simp [rotation]
  have := Fact.mk Real.pi_pos
  set e : AddCircle Real.pi ≃ₜ Circle := AddCircle.homeomorphCircle Real.pi_ne_zero with he
  have hlift : Continuous hper.lift :=
    continuous_coinduced_dom.2 (continuous_endPoint_rotation hΦ hη)
  have hval : ∀ q : Circle, ∃ u : ℂ, F (hper.lift (e.symm q)) = u ∧ ‖u * (q : ℂ) - 1‖ ≤ 1 / 10 := by
    intro q
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (e.symm q)
    obtain ⟨u, hu, hu'⟩ := key θ
    refine ⟨u, by rw [← hθ]; exact hu, ?_⟩
    have hq : q = e (θ : AddCircle Real.pi) := by
      rw [show ((θ : ℝ) : AddCircle Real.pi) = e.symm q from hθ, e.apply_symm_apply]
    rw [hq, he, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    convert hu' using 4
    push_cast
    field_simp
  choose γ hγ hγ' using hval
  have heq : (fun z : ℂ => (z : OnePoint ℂ)) ∘ γ = F ∘ hper.lift ∘ e.symm :=
    funext fun q => (hγ q).symm
  have hγc : Continuous γ := OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2
    (heq ▸ hFc.comp (hlift.comp e.symm.continuous))
  refine ⟨γ, hγc, fun a b hab => ?_, ?_, hγ'⟩
  · have h1 : F (hper.lift (e.symm a)) = F (hper.lift (e.symm b)) := by rw [hγ, hγ, hab]
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (e.symm a)
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (e.symm b)
    have h2 := hFi h1
    rw [← hx, ← hy] at h2
    have h := (endPoint_eq_iff hΦ hη).1 h2
    rw [rotation_inv, ← rotation_add] at h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (by simpa [rotation] using h)
    refine e.symm.injective ?_
    rw [← hx, ← hy]
    exact QuotientAddGroup.eq.2 ⟨-n, by simp; linarith⟩
  · rw [← range_comp, heq, range_comp, range_comp, e.symm.surjective.range_eq, image_univ]
    congr 1
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
      exact ⟨rotation x, rfl⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨θ, hθ⟩ := exists_rotation_mul_eq m
      exact ⟨(θ : AddCircle Real.pi), (endPoint_congr hΦ hη hθ).symm⟩

/-- The images of `i` and `-i` are on different sides, and every point off the curve is on one
of the two sides. -/
theorem separation :
    connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ 1) Complex.I) ≠
      connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ 1) (-Complex.I : ℂ)) ∧
    ∀ p ∉ range (endPoint Φ),
      connectedComponentIn (range (endPoint Φ))ᶜ p =
          connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ 1) Complex.I) ∨
        connectedComponentIn (range (endPoint Φ))ᶜ p =
          connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ 1) (-Complex.I : ℂ)) := by
  obtain ⟨γ, hγc, hγi, himg, hnear⟩ := exists_cayley_curve hΦ hη
  have hqn : ∀ q : Circle, ‖(q : ℂ)‖ = 1 := fun q => Circle.norm_coe q
  have hK : IsCompact (range γ) := isCompact_range hγc
  have hKn : ∀ z ∈ range γ, ‖z‖ ≤ 2 := by
    rintro _ ⟨q, rfl⟩
    have := norm_le_norm_add_norm_sub' (γ q * (q : ℂ)) 1
    have := hnear q
    rw [norm_mul, hqn, mul_one, norm_one] at *
    linarith
  have h0K : (0 : ℂ) ∉ range γ := by
    rintro ⟨q, hq⟩
    have := hnear q
    simp [hq] at this
    linarith
  have h0 : (0 : ℂ) ∈ Jordan.inside (range γ) := by
    refine ⟨h0K, by_contra fun hunb => ?_⟩
    have hbK : (10 : ℂ) ∉ range γ := fun hb => by
      have := hKn _ hb; norm_num at this
    have hbb : ¬ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ (10 : ℂ)) := by
      have hout := Jordan.compl_closedBall_subset_outside (c := (0 : ℂ)) (R := 2)
        (K := range γ) (fun z hz => by simpa using hKn z hz)
      exact (hout (by simp; norm_num : (10 : ℂ) ∈ (Metric.closedBall (0 : ℂ) 2)ᶜ)).2
    obtain ⟨φ, hφc, hφ⟩ := Jordan.hasLogOn_div_of_mem_connectedComponentIn hK.isClosed
      (Jordan.mem_connectedComponentIn_of_not_isBounded hK hunb hbb)
    have hlog10 : HasLogOn (fun z : ℂ => 10 - z) (range γ) := by
      refine ⟨fun z => Complex.log (10 - z), ContinuousOn.clog (by fun_prop) fun z hz => ?_,
        fun z hz => (Complex.exp_log ?_).symm⟩
      · refine Or.inl ?_
        have := (Complex.abs_re_le_norm z).trans (hKn z hz)
        rw [abs_le] at this
        simp; linarith
      · intro h
        have := hKn z hz
        rw [← sub_eq_zero.1 h] at this
        norm_num at this
    have hid : HasLogOn (fun z : ℂ => -z) (range γ) := by
      refine (HasLogOn.mul ⟨φ, hφc, hφ⟩ hlog10).congr fun z hz => ?_
      have : z - 10 ≠ 0 := sub_ne_zero.2 fun h => hbK (h ▸ hz)
      field_simp
      ring
    obtain ⟨ψ, hψc, hψ⟩ := hid
    have hgc : Continuous fun q : Circle => ψ (γ q⁻¹) :=
      hψc.comp_continuous (hγc.comp continuous_inv) fun q => mem_range_self _
    have hrc : Continuous fun q : Circle => Complex.log (γ q⁻¹ * ((q⁻¹ : Circle) : ℂ)) := by
      refine Continuous.clog ((hγc.comp continuous_inv).mul
        (continuous_subtype_val.comp continuous_inv)) fun q => Or.inl ?_
      have := (Complex.abs_re_le_norm _).trans (hnear q⁻¹)
      rw [abs_le, Complex.sub_re, Complex.one_re] at this
      show 0 < (γ q⁻¹ * ((q⁻¹ : Circle) : ℂ)).re
      linarith
    refine one_ne_zero (eq_zero_of_hasLogOn_zpow_sphere (c := 0) (r := 1) one_pos (d := 1) ?_)
    classical
    let c : ∀ z : ℂ, ‖z‖ = 1 → Circle := fun z hz => ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
    refine ⟨fun z => if hz : ‖z‖ = 1 then ψ (γ (c z hz)⁻¹) -
        Complex.log (γ (c z hz)⁻¹ * (((c z hz)⁻¹ : Circle) : ℂ)) + Real.pi * Complex.I
      else 0, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hcc : Continuous fun z : Metric.sphere (0 : ℂ) 1 =>
          c z (mem_sphere_zero_iff_norm.1 z.2) :=
        continuous_subtype_val.subtype_mk _
      refine (((hgc.sub hrc).comp hcc).add
        (continuous_const (y := (Real.pi : ℂ) * Complex.I))).congr fun z => ?_
      have hz : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
      simp [Set.domRestrict_apply]
    · intro z hz
      have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      simp only [dif_pos hz']
      set q : Circle := c z hz' with hq
      rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log, ← hψ _ (mem_range_self _),
        Complex.exp_pi_mul_I]
      · have hne : γ q⁻¹ ≠ 0 := fun h => h0K ⟨_, h⟩
        have hqz : (q : ℂ) = z := rfl
        have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz']; exact one_ne_zero)
        rw [Circle.coe_inv, hqz]
        field_simp
        simp
      · exact mul_ne_zero (fun h => h0K ⟨_, h⟩) (Circle.coe_ne_zero _)
  obtain ⟨-, hin, hbdd, hoo, hout, -⟩ := Jordan.jordan_curve_theorem hγc hγi
  set Ko := (fun z : ℂ => (z : OnePoint ℂ)) '' range γ
  set I' := (fun z : ℂ => (z : OnePoint ℂ)) '' Jordan.inside (range γ)
  set O' := insert (∞ : OnePoint ℂ) ((fun z : ℂ => (z : OnePoint ℂ)) '' Jordan.outside (range γ))
  have hIK : I' ⊆ Koᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact hz.1 (OnePoint.coe_injective hwz ▸ hw)
  have hOK : O' ⊆ Koᶜ := by
    rintro p hp ⟨w, hw, rfl⟩
    rcases hp with hp | ⟨z, hz, hzw⟩
    · exact OnePoint.coe_ne_infty w hp
    · exact hz.1 (OnePoint.coe_injective hzw ▸ hw)
  have hIpre : IsPreconnected I' := hin.isPreconnected.image _ continuous_coe.continuousOn
  have hOinf : (∞ : OnePoint ℂ) ∈ closure ((fun z : ℂ => (z : OnePoint ℂ)) ''
      Jordan.outside (range γ)) := by
    refine mem_closure_iff_nhds.2 fun s hs => ?_
    obtain ⟨t, ⟨-, htc⟩, hts⟩ := hasBasis_nhds_infty.mem_iff.1 hs
    obtain ⟨z, hz, hzt⟩ := not_subset.1 fun hsub : Jordan.outside (range γ) ⊆ t =>
      Jordan.not_isBounded_outside hK (htc.isBounded.subset hsub)
    exact ⟨z, hts (Or.inl ⟨z, hzt, rfl⟩), z, hz, rfl⟩
  have hOpre : IsPreconnected O' :=
    (hout.isPreconnected.image _ continuous_coe.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hOinf subset_closure)
  have hcover : ∀ p ∈ Koᶜ, p ∈ I' ∨ p ∈ O' := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact Or.inr (mem_insert _ _)
    | coe z =>
      rcases Jordan.mem_inside_or_mem_outside (fun h => hp ⟨z, h, rfl⟩) with h | h
      · exact Or.inl ⟨z, h, rfl⟩
      · exact Or.inr (Or.inr ⟨z, h, rfl⟩)
  set F : OnePoint ℂ → OnePoint ℂ := fun p => cayley • moebiusAtInfinity (Φ 1)⁻¹ p with hF
  set G : OnePoint ℂ → OnePoint ℂ := fun p => moebiusAtInfinity (Φ 1) (cayley⁻¹ • p) with hG
  have hGF : ∀ p, G (F p) = p := fun p => by
    simp [hF, hG, moebiusAtInfinity]
  have hFG : ∀ p, F (G p) = p := fun p => by
    simp [hF, hG, moebiusAtInfinity, map_inv]
  have hGc : Continuous G :=
    (continuous_moebiusAtInfinity _).comp (OnePoint.continuous_gl_smul _)
  have hC : range (endPoint Φ) = G '' Ko := by
    rw [himg, image_image]
    exact ((image_congr fun p _ => hGF p).trans (image_id' _)).symm
  have hGK : ∀ s ⊆ Koᶜ, G '' s ⊆ (range (endPoint Φ))ᶜ := by
    rintro s hs _ ⟨p, hp, rfl⟩ hmem
    rw [hC] at hmem
    obtain ⟨p', hp', he⟩ := hmem
    exact hs hp (Function.LeftInverse.injective hFG he ▸ hp')
  obtain ⟨c00, c01, c10, c11⟩ := cayley_apply
  have hFm : ∀ x : OnePoint ℂ, F (moebiusAtInfinity (Φ 1) x) = cayley • x := fun x => by
    simp only [hF, moebiusAtInfinity_mul, inv_mul_cancel]
    simp [moebiusAtInfinity]
  have hFi : F (moebiusAtInfinity (Φ 1) Complex.I) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hFm, smul_some_eq_ite, c00, c01, c10, c11]
    simp [← two_mul]
  have hFni : F (moebiusAtInfinity (Φ 1) (-Complex.I : ℂ)) = ∞ := by
    rw [hFm, smul_some_eq_ite, c00, c01, c10, c11]
    simp
  have hall : ∀ p ∉ range (endPoint Φ),
      connectedComponentIn (range (endPoint Φ))ᶜ p =
          connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ 1) Complex.I) ∨
        connectedComponentIn (range (endPoint Φ))ᶜ p =
          connectedComponentIn (range (endPoint Φ))ᶜ
            (moebiusAtInfinity (Φ 1) (-Complex.I : ℂ)) := by
    intro p hp
    have hpK : F p ∈ Koᶜ := fun h => hp (hC ▸ ⟨F p, h, hGF p⟩)
    rcases hcover _ hpK with h | h
    · refine Or.inl (connectedComponentIn_eq ?_)
      refine (hIpre.image G hGc.continuousOn).subset_connectedComponentIn ⟨F p, h, hGF p⟩
        (hGK _ hIK) ⟨F (moebiusAtInfinity (Φ 1) Complex.I), ?_, hGF _⟩
      rw [hFi]; exact ⟨0, h0, rfl⟩
    · refine Or.inr (connectedComponentIn_eq ?_)
      refine (hOpre.image G hGc.continuousOn).subset_connectedComponentIn ⟨F p, h, hGF p⟩
        (hGK _ hOK) ⟨F (moebiusAtInfinity (Φ 1) (-Complex.I : ℂ)), ?_, hGF _⟩
      rw [hFni]; exact mem_insert _ _
  refine ⟨fun heq => ?_, hall⟩
  set W := connectedComponentIn (range (endPoint Φ))ᶜ (moebiusAtInfinity (Φ 1) Complex.I)
  have hsub : F '' W ⊆ I' ∪ O' := by
    rintro _ ⟨p, hp, rfl⟩
    refine hcover _ fun h => ?_
    have h1 : p ∉ range (endPoint Φ) := connectedComponentIn_subset _ _ hp
    exact h1 (hC ▸ ⟨F p, h, hGF p⟩)
  have hi0 : moebiusAtInfinity (Φ 1) (Complex.I : ℂ) ∉ range (endPoint Φ) := fun ⟨n, hn⟩ =>
    endPoint_ne_moebius_coe hΦ hη 1 n (Or.inl rfl) (by simp) hn
  have hj0 : moebiusAtInfinity (Φ 1) ((-Complex.I : ℂ) : OnePoint ℂ) ∉ range (endPoint Φ) :=
    fun ⟨n, hn⟩ => endPoint_ne_moebius_coe hΦ hη 1 n (Or.inr rfl) (by simp) hn
  have hFW : IsPreconnected (F '' W) := isPreconnected_connectedComponentIn.image F
    (((OnePoint.continuous_gl_smul cayley).comp (continuous_moebiusAtInfinity _)).continuousOn)
  have hIopen : IsOpen I' := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (Jordan.isOpen_inside hK.isClosed)
  have hOopen : IsOpen O' := by
    rw [OnePoint.isOpen_iff_of_mem (mem_insert _ _)]
    have e : ((↑) : ℂ → OnePoint ℂ) ⁻¹' O' = Jordan.outside (range γ) := by
      ext z
      simp [O', OnePoint.coe_ne_infty]
    rw [e]
    refine ⟨hoo.isClosed_compl, Metric.isCompact_of_isClosed_isBounded hoo.isClosed_compl ?_⟩
    refine (hbdd.union hK.isBounded).subset fun z hz => ?_
    by_cases h : z ∈ range γ
    · exact Or.inr h
    · exact Or.inl ((Jordan.mem_inside_or_mem_outside h).resolve_right hz)
  have hdisj : Disjoint I' O' := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (h | ⟨w, hw, hwz⟩)
    · exact OnePoint.coe_ne_infty z h
    · exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside _) hz
        (OnePoint.coe_injective hwz ▸ hw)
  have hinW := hFW.subset_left_of_subset_union hIopen hOopen hdisj hsub
    ⟨((0 : ℂ) : OnePoint ℂ), ⟨_, mem_connectedComponentIn hi0, hFi⟩, ⟨0, h0, rfl⟩⟩
  obtain ⟨z, -, hz⟩ := hinW ⟨_, (heq ▸ mem_connectedComponentIn hj0 :
    moebiusAtInfinity (Φ 1) ((-Complex.I : ℂ) : OnePoint ℂ) ∈ W), hFni⟩
  exact OnePoint.coe_ne_infty z hz

end SurfaceSubgroups.NearlyFuchsian

end
