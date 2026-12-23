/-
Necks seen from the other end.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Necks seen from the other end

The inversion in the unit sphere is an isometry of the cylinder that exchanges its ends, so
composed with it a good enough neck is a neck of any prescribed quality.  A dilation reduces the
bounds on the derivatives to the unit sphere, where those of the inversion are bounded.

* `Riemannian.Surgery.inversion_mem_shell`, `exists_isNeck_inversion`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Filter Metric
open EuclideanGeometry (inversion)

noncomputable section

set_option maxSynthPendingDepth 6

namespace Riemannian.Surgery

open Coord (Space)

/-- The derivatives of `y ↦ a F (c y)`. -/
theorem norm_iteratedFDeriv_smul_comp_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Space 3 → V) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (j : ℕ) (x : Space 3) :
    ‖iteratedFDeriv ℝ j (fun y => a • F (c • y)) x‖ =
      |a| * |c| ^ j * ‖iteratedFDeriv ℝ j F (c • x)‖ := by
  let e : Space 3 ≃L[ℝ] Space 3 := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  let k : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
  have h : iteratedFDeriv ℝ j (fun y => a • F (c • y)) x =
      (a * c ^ j) • iteratedFDeriv ℝ j F (c • x) := by
    rw [show (fun y => a • F (c • y)) = k ∘ (F ∘ e) from rfl,
      ContinuousLinearEquiv.iteratedFDeriv_comp_left,
      ← iteratedFDerivWithin_univ, show (univ : Set (Space 3)) = e ⁻¹' univ from rfl,
      e.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ (mem_univ _) j,
      iteratedFDerivWithin_univ]
    ext v
    show a • iteratedFDeriv ℝ j F (c • x) (fun i => c • v i) =
      (a * c ^ j) • iteratedFDeriv ℝ j F (c • x) v
    rw [(iteratedFDeriv ℝ j F (c • x)).map_smul_univ, smul_smul]
    simp
  rw [h, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]

/-- The inversion in the unit sphere of the coordinate space. -/
private abbrev inv₀ : Space 3 → Space 3 := inversion 0 1

private theorem inv₀_apply (z : Space 3) : inv₀ z = (‖z‖ ^ 2)⁻¹ • z := by
  simp [inv₀, inversion, dist_eq_norm]

private theorem norm_inv₀ (z : Space 3) : ‖inv₀ z‖ = ‖z‖⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [inv₀_apply, norm_smul, norm_inv, norm_pow, norm_norm]
    field_simp

/-- The inversion in the unit sphere keeps every shell. -/
theorem inversion_mem_shell {L : ℝ} {z : Space 3} (hz : z ∈ shell 3 L) :
    inversion 0 1 z ∈ shell 3 L := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem_shell hz)
  refine ⟨?_, ?_⟩ <;> rw [show ‖inversion 0 1 z‖ = ‖z‖⁻¹ from norm_inv₀ z]
  · rw [Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) hz0).2 hz.2
  · rw [← inv_inv (Real.exp L), ← Real.exp_neg]
    exact (inv_lt_inv₀ hz0 (Real.exp_pos _)).2 hz.1

private theorem inv₀_smul (r : ℝ) (z : Space 3) : inv₀ (r • z) = r⁻¹ • inv₀ z := by
  rw [inv₀_apply, inv₀_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_smul, smul_smul]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  congr 1
  field_simp

private theorem contDiffAt_inv₀ {z : Space 3} (hz : z ≠ 0) : ContDiffAt ℝ ∞ inv₀ z :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hz

private theorem fderiv_inv₀_smul {r : ℝ} (hr : r ≠ 0) {z : Space 3} (hz : z ≠ 0) (u : Space 3) :
    fderiv ℝ inv₀ (r • z) u = (r ^ 2)⁻¹ • fderiv ℝ inv₀ z u := by
  have h1 : HasFDerivAt (fun y => inv₀ (r • y))
      ((fderiv ℝ inv₀ (r • z)).comp (r • ContinuousLinearMap.id ℝ (Space 3))) z :=
    ((contDiffAt_inv₀ (smul_ne_zero hr hz)).differentiableAt (by simp)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul r)
  have h2 : HasFDerivAt (fun y => inv₀ (r • y)) (r⁻¹ • fderiv ℝ inv₀ z) z := by
    simp only [inv₀_smul]
    exact ((contDiffAt_inv₀ hz).differentiableAt (by simp)).hasFDerivAt.const_smul r⁻¹
  have h := congrArg (fun L : Space 3 →L[ℝ] Space 3 => r⁻¹ • L u) (h1.unique h2)
  simpa [smul_smul, hr, sq, mul_inv] using h

private theorem inner_fderiv_inv₀ {z : Space 3} (hz : z ≠ 0) (u v : Space 3) :
    ⟪fderiv ℝ inv₀ z u, fderiv ℝ inv₀ z v⟫ = ⟪u, v⟫ / ‖z‖ ^ 4 := by
  have key : ∀ w : Space 3,
      fderiv ℝ inv₀ z w = (‖z‖ ^ 2)⁻¹ • (ℝ ∙ z)ᗮ.reflection w := fun w => by
    rw [(EuclideanGeometry.hasFDerivAt_inversion (R := 1) hz).fderiv]
    simp
  rw [key u, key v, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
  field_simp

/-- A form pulled back by the derivative of the inversion. -/
private def invComp (y : Space 3) :
    (Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) →L[ℝ] Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A.bilinearComp (fderiv ℝ inv₀ y) (fderiv ℝ inv₀ y)
      map_add' := fun A B => by ext u v; simp
      map_smul' := fun t A => by ext u v; simp }

private theorem contDiffOn_invComp : ContDiffOn ℝ ∞ invComp {(0 : Space 3)}ᶜ := by
  have hD : ∀ u, ContDiffOn ℝ ∞ (fun y => fderiv ℝ inv₀ y u) {(0 : Space 3)}ᶜ := fun u y hy =>
    (((contDiffAt_inv₀ hy).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  refine contDiffOn_clm_apply.2 fun A => contDiffOn_clm_apply.2 fun u =>
    contDiffOn_clm_apply.2 fun v => ?_
  exact (contDiffOn_const (c := A).clm_apply (hD u)).clm_apply (hD v)

/-- The derivatives at the unit sphere of a form pulled back by the inversion. -/
private theorem exists_bound_invComp (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ (P : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (s t : Set (Space 3)) (b : ℝ),
      IsOpen s → IsOpen t → s ⊆ {0}ᶜ → MapsTo inv₀ s t → ContDiffOn ℝ ∞ P t →
      ∀ θ ∈ s, ‖θ‖ = 1 → (∀ i ≤ J, ‖iteratedFDeriv ℝ i P (inv₀ θ)‖ ≤ b) → ∀ j ≤ J,
        ‖iteratedFDeriv ℝ j (fun y => invComp y (P (inv₀ y))) θ‖ ≤ C * b := by
  have hsph : sphere (0 : Space 3) 1 ⊆ {0}ᶜ := fun z hz h => by simp_all
  have hbd : ∀ i, ∃ B, ∀ θ ∈ sphere (0 : Space 3) 1,
      ‖iteratedFDeriv ℝ i invComp θ‖ ≤ B ∧ ‖iteratedFDeriv ℝ i inv₀ θ‖ ≤ B := by
    intro i
    have hc : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Space 3 → W},
        ContDiffOn ℝ ∞ f {(0 : Space 3)}ᶜ →
        ∃ B, ∀ θ ∈ sphere (0 : Space 3) 1, ‖iteratedFDeriv ℝ i f θ‖ ≤ B := fun {W} _ _ f hf =>
      (isCompact_sphere _ _).exists_bound_of_continuousOn
        (((hf.continuousOn_iteratedFDerivWithin (m := i) (WithTop.coe_le_coe.2 le_top)
          isOpen_compl_singleton.uniqueDiffOn).congr
            fun z hz => (iteratedFDerivWithin_of_isOpen i isOpen_compl_singleton hz).symm).mono
          hsph)
    obtain ⟨B₁, h₁⟩ := hc contDiffOn_invComp
    obtain ⟨B₂, h₂⟩ := hc (f := inv₀) fun z hz => (contDiffAt_inv₀ hz).contDiffWithinAt
    exact ⟨max B₁ B₂, fun θ hθ => ⟨(h₁ θ hθ).trans (le_max_left _ _),
      (h₂ θ hθ).trans (le_max_right _ _)⟩⟩
  choose B hB using hbd
  set D := max 1 (∑ i ∈ Finset.range (J + 1), |B i|) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hBD : ∀ i ≤ J, B i ≤ D := fun i hi => (le_abs_self _).trans
    ((Finset.single_le_sum (fun k _ => abs_nonneg (B k)) (Finset.mem_range.2 (by omega))).trans
      (le_max_right _ _))
  refine ⟨(J + 1) * (2 ^ J * D * (J.factorial * D ^ J)), by positivity, ?_⟩
  intro P s t b hs ht hs0 hst hP θ hθ hθ1 hb j hj
  have hθS : θ ∈ sphere (0 : Space 3) 1 := mem_sphere_zero_iff_norm.2 hθ1
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hI : ContDiffOn ℝ ∞ inv₀ s := fun z hz => (contDiffAt_inv₀ (hs0 hz)).contDiffWithinAt
  have hPI : ContDiffOn ℝ ∞ (P ∘ inv₀) s := hP.comp hI hst
  have hn : ∀ k : ℕ, (k : ℕ∞ω) ≤ ∞ := fun k => WithTop.coe_le_coe.2 le_top
  have hPI_bd : ∀ i ≤ J, ‖iteratedFDerivWithin ℝ i (P ∘ inv₀) s θ‖ ≤ J.factorial * b * D ^ J := by
    intro i hi
    refine (norm_iteratedFDerivWithin_comp_le hP hI (hn i) ht.uniqueDiffOn hs.uniqueDiffOn hst hθ
      (C := b) (D := D) (fun k hk => ?_) fun k hk1 hk => ?_).trans ?_
    · rw [iteratedFDerivWithin_of_isOpen k ht (hst hθ)]
      exact hb k (hk.trans hi)
    · rw [iteratedFDerivWithin_of_isOpen k hs hθ]
      exact ((hB k θ hθS).2.trans (hBD k (hk.trans hi))).trans (le_self_pow₀ hD1 (by omega))
    · gcongr
  rw [← iteratedFDerivWithin_of_isOpen j hs hθ]
  refine (norm_iteratedFDerivWithin_clm_apply (contDiffOn_invComp.mono hs0) hPI hs.uniqueDiffOn hθ
    (hn j)).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ J * D * (J.factorial * b * D ^ J))
      fun i hi => ?_).trans ?_)
  · have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h2 : (j.choose i : ℝ) ≤ 2 ^ J := by
      exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right two_pos hj)
    rw [iteratedFDerivWithin_of_isOpen i hs hθ]
    exact mul_le_mul (mul_le_mul h2 ((hB i θ hθS).1.trans (hBD i (hi'.trans hj))) (norm_nonneg _)
      (by positivity)) (hPI_bd _ (by omega)) (norm_nonneg _) (by positivity)
  · rw [Finset.card_range, nsmul_eq_mul]
    push_cast
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
    have h0 : 0 ≤ 2 ^ J * D * (J.factorial * b * D ^ J) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hjJ h0]

/-- **Necks seen from the other end.** Composed with the inversion in the unit sphere, necks of
small enough quality are necks of the prescribed quality. -/
theorem exists_isNeck_inversion {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ε₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε Q : ℝ} {φ : Space 3 → M}, ε ≤ ε₀ → IsNeck g ε Q φ →
      IsNeck g ε' Q fun x => φ (inversion 0 1 x) := by
  set J := ⌊ε'⁻¹⌋₊
  obtain ⟨C, hC0, hC⟩ := exists_bound_invComp J
  refine ⟨min ε' (ε' / (C + 1)), lt_min hε' (by positivity), ?_⟩
  intro M _ _ _ g ε Q φ hεε h
  have hεε' : ε ≤ ε' := hεε.trans (min_le_left _ _)
  have hinv : ε'⁻¹ ≤ ε⁻¹ := inv_anti₀ h.quality_pos hεε'
  have hmem : ∀ {L : ℝ} {z : Space 3}, z ∈ shell 3 L → inv₀ z ∈ shell 3 L :=
    fun hz => inversion_mem_shell hz
  have hIs : MapsTo inv₀ (shell 3 ε'⁻¹) (shell 3 ε⁻¹) := fun z hz => shell_mono hinv (hmem hz)
  refine ⟨hε', h.scale_pos, ?_, ?_, fun j hj x hx => ?_⟩
  · refine h.contMDiffOn.comp (fun z hz => ?_) hIs
    exact (contDiffAt_inv₀ (ne_zero_of_mem_shell hz)).contMDiffAt.contMDiffWithinAt
  · intro a ha b hb hab
    have := congrArg inv₀ (h.injOn (hIs ha) (hIs hb) hab)
    simpa [inv₀, EuclideanGeometry.inversion_inversion] using this
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (ne_zero_of_mem_shell hx)
  set U := shell 3 ε⁻¹
  set F := fun z => Q • pullback g φ z - cylinder z with hF
  set P := fun w => (r ^ 2)⁻¹ • F (r⁻¹ • w) with hP
  set H := fun z => Q • pullback g (fun x => φ (inv₀ x)) z - cylinder z with hH
  set θ := r⁻¹ • x with hθ
  have hθ1 : ‖θ‖ = 1 := by
    rw [hθ, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
  set s := {y : Space 3 | r • y ∈ U}
  set t := {w : Space 3 | r⁻¹ • w ∈ U}
  have hso : IsOpen s := (isOpen_shell _ _).preimage (continuous_const_smul r)
  have hto : IsOpen t := (isOpen_shell _ _).preimage (continuous_const_smul r⁻¹)
  have hs0 : s ⊆ {0}ᶜ := fun y hy h0 => ne_zero_of_mem_shell hy (by
    rw [mem_singleton_iff.1 h0, smul_zero])
  have hst : MapsTo inv₀ s t := fun y hy => by
    show r⁻¹ • inv₀ y ∈ U
    rw [← inv₀_smul]
    exact hmem hy
  have hFd : ∀ z ∈ U, ContDiffAt ℝ ∞ F z := fun z hz => by
    refine ((h.contDiffAt_pullback hz).const_smul Q).sub ?_
    exact ((contDiffAt_const.div (contDiff_norm_sq ℝ).contDiffAt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (ne_zero_of_mem_shell hz)))).smul contDiffAt_const)
  have hPd : ContDiffOn ℝ ∞ P t := fun w hw =>
    (((hFd _ hw).comp w (contDiff_const_smul r⁻¹).contDiffAt).const_smul
      (r ^ 2)⁻¹).contDiffWithinAt
  have hrθ : r • θ = x := smul_inv_smul₀ hr0.ne' x
  have hθs : θ ∈ s := by
    show r • θ ∈ U
    rw [hrθ]
    exact shell_mono hinv hx
  -- the two forms agree after the dilation
  have hEq : ∀ y ∈ s, r ^ 2 • H (r • y) = invComp y (P (inv₀ y)) := by
    intro y hy
    have hy0 : y ≠ 0 := hs0 hy
    have hz0 : r • y ≠ 0 := ne_zero_of_mem_shell hy
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) φ (inv₀ (r • y)) :=
      ((h.contMDiffOn _ (hmem hy)).contMDiffAt
        ((isOpen_shell _ _).mem_nhds (hmem hy))).mdifferentiableAt (by simp)
    let A : Space 3 →L[ℝ] Space 3 := mfderiv (𝓡 3) (𝓡 3) φ (inv₀ (r • y))
    have hA : (mfderiv (𝓡 3) (𝓡 3) (fun x => φ (inv₀ x)) (r • y) : Space 3 →L[ℝ] Space 3) =
        A.comp (fderiv ℝ inv₀ (r • y)) :=
      (hd.hasMFDerivAt.comp (r • y)
        ((contDiffAt_inv₀ hz0).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).mfderiv
    let B : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ := g.inner (φ (inv₀ (r • y)))
    ext u v
    show r ^ 2 * (Q * B ((mfderiv (𝓡 3) (𝓡 3) (fun x => φ (inv₀ x)) (r • y) :
        Space 3 →L[ℝ] Space 3) u) ((mfderiv (𝓡 3) (𝓡 3) (fun x => φ (inv₀ x)) (r • y) :
        Space 3 →L[ℝ] Space 3) v) - cylinder (r • y) u v) =
      (r ^ 2)⁻¹ * (Q * pullback g φ (r⁻¹ • inv₀ y) (fderiv ℝ inv₀ y u) (fderiv ℝ inv₀ y v) -
        cylinder (r⁻¹ • inv₀ y) (fderiv ℝ inv₀ y u) (fderiv ℝ inv₀ y v))
    rw [← inv₀_smul, hA]
    show r ^ 2 * (Q * B (A (fderiv ℝ inv₀ (r • y) u)) (A (fderiv ℝ inv₀ (r • y) v)) - _) =
      (r ^ 2)⁻¹ * (Q * B (A (fderiv ℝ inv₀ y u)) (A (fderiv ℝ inv₀ y v)) - _)
    rw [fderiv_inv₀_smul hr0.ne' hy0, fderiv_inv₀_smul hr0.ne' hy0, cylinder_apply,
      cylinder_apply, inner_fderiv_inv₀ hy0, norm_inv₀, norm_smul, Real.norm_of_nonneg hr0.le]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have := norm_ne_zero_iff.2 hy0
    field_simp
  have hbd : ∀ i ≤ J, ‖iteratedFDeriv ℝ i P (inv₀ θ)‖ ≤ ε := fun i hi => by
    have hi' : (i : ℝ) ≤ ε⁻¹ :=
      ((Nat.cast_le.2 hi).trans (Nat.floor_le (inv_nonneg.2 hε'.le))).trans hinv
    have := h.close i hi' _ (hIs hx)
    rw [norm_inv₀, ← hr] at this
    rw [hP, norm_iteratedFDeriv_smul_comp_smul F (inv_ne_zero (pow_ne_zero 2 hr0.ne'))
      (inv_ne_zero hr0.ne'), ← inv₀_smul, hrθ, abs_of_pos (by positivity),
      abs_of_pos (by positivity), ← inv_pow, ← pow_add]
    exact this
  have hfin := hC P s t ε hso hto hs0 hst hPd θ hθs hθ1 hbd j (Nat.le_floor hj)
  have hev : (fun y => invComp y (P (inv₀ y))) =ᶠ[𝓝 θ] fun y => r ^ 2 • H (r • y) :=
    eventually_of_mem (hso.mem_nhds hθs) fun y hy => (hEq y hy).symm
  rw [(hev.iteratedFDeriv ℝ j).self_of_nhds,
    norm_iteratedFDeriv_smul_comp_smul H (pow_ne_zero 2 hr0.ne') hr0.ne', hrθ,
    abs_of_pos (by positivity), abs_of_pos hr0, ← pow_add] at hfin
  refine hfin.trans ?_
  calc C * ε ≤ C * (ε' / (C + 1)) :=
        mul_le_mul_of_nonneg_left (hεε.trans (min_le_right _ _)) hC0
    _ ≤ ε' := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

end Riemannian.Surgery
