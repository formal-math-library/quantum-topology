/-
Standard solutions far from the cap.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.DerivEvolution
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.Basic
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CylinderDefect
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.ExhaustionMaximum
import Mathlib.Analysis.ODE.Gronwall

/-!
# A standard solution is asymptotic to the shrinking cylinder

On the cylinder the quantities `|∇Rm|²`, `|∇²Rm|²` and `R² - 2|Ric|²` vanish, and along a flow
with bounded non-negative curvature they are subsolutions of linear heat equations with sources
made of the earlier ones. With an exhaustion they stay below a multiple of a positive weight that
they are below at time `0`, and then `∂R/∂t = ΔR + R² - (R² - 2|Ric|²)` gives that `R - 1/(1-t)`
is small where the weight is. No limit at infinity is taken.

* `Riemannian.Coord.le_exp_mul_weight`: a subsolution stays below a weight.
* `Riemannian.IsStandardSolution.exists_abs_scal_sub_le`: `|R - 1/(1-t)| ≤ A √w`, uniformly in
  the standard solution.
-/

open scoped ContDiff Topology
open Set Filter Function

namespace Riemannian

namespace Coord

variable {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- **A subsolution stays below a weight.** If `ρ` is an exhaustion with `Δρ ≤ C`, the weight
`w ≥ 0` has `Δw ≤ C w`, and `u`, bounded above, is at most `A w` at time `0` and has
`∂u - Δu ≤ L u + B e^(M t) w`, then `u ≤ max A B * e^(M t) w` once `M ≥ L + C + 1`. -/
theorem le_exp_mul_weight {ρ w : Space n → ℝ} {u : ℝ → Space n → ℝ} {τ bd C L A B M : ℝ}
    (hg : ∀ t ∈ Ioc 0 τ, IsMetricOn (G t) univ) (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρc : ∀ c, IsCompact {y | ρ y ≤ c}) (hΔρ : ∀ t ∈ Ioc 0 τ, ∀ y, lap (G t) ρ y ≤ C)
    (hw : ContDiff ℝ ∞ w) (hw0 : ∀ y, 0 ≤ w y)
    (hΔw : ∀ t ∈ Ioc 0 τ, ∀ y, lap (G t) w y ≤ C * w y)
    (hu : ContinuousOn (uncurry u) (Icc 0 τ ×ˢ (univ : Set (Space n))))
    (hu2 : ∀ t ∈ Ioc 0 τ, ContDiff ℝ ∞ (u t)) (hbd : ∀ t ∈ Icc 0 τ, ∀ y, u t y ≤ bd)
    (hA : 0 ≤ max A B) (hM : L + C + 1 ≤ M)
    (hsub : ∀ t ∈ Ioc 0 τ, ∀ y, ∃ d, HasDerivWithinAt (fun s => u s y) d (Icc 0 t) t ∧
      d ≤ lap (G t) (u t) y + L * u t y + B * Real.exp (M * t) * w y)
    (h0 : ∀ y, u 0 y ≤ A * w y) {t : ℝ} (ht : t ∈ Icc 0 τ) (y : Space n) :
    u t y ≤ max A B * Real.exp (M * t) * w y := by
  set D := max A B
  set a : ℝ → ℝ := fun s => D * Real.exp (M * s) with ha
  have had : ∀ s, HasDerivAt a (a s * M) s := fun s => by
    have h1 : HasDerivAt (fun r => M * r) M s := by simpa using (hasDerivAt_id s).const_mul M
    exact (h1.exp.const_mul D).congr_deriv (by simp only [ha]; ring)
  have ha0 : ∀ s, 0 ≤ a s := fun s => mul_nonneg hA (Real.exp_pos _).le
  have hac : Continuous a := continuous_const.mul (continuous_const.mul continuous_id).rexp
  suffices h : u t y - a t * w y ≤ 0 by simpa [ha] using sub_nonpos.1 h
  refine nonpos_of_exhaustion (v := fun s z => u s z - a s * w z)
    (v' := fun s z => derivWithin (fun r => u r z) (Icc 0 s) s - a s * M * w z) (B := bd) (L := L)
    hg hρ hρ0 hρc hΔρ ?_ ?_ ?_ ?_ ?_ (fun z => ?_) ht y
  · exact hu.sub ((hac.comp continuous_fst).mul (hw.continuous.comp continuous_snd)).continuousOn
  · exact fun s hs => (hu2 s hs).sub (contDiff_const.mul hw)
  · exact fun s hs z => by linarith [hbd s hs z, mul_nonneg (ha0 s) (hw0 z)]
  · intro s hs z
    obtain ⟨d, hd, -⟩ := hsub s hs z
    exact hd.differentiableWithinAt.hasDerivWithinAt.sub
      ((had s).hasDerivWithinAt.mul_const (w z))
  · intro s hs z _
    have hl : lap (G s) (fun x => u s x - a s * w x) z =
        lap (G s) (u s) z - a s * lap (G s) w z := by
      rw [show (fun x => u s x - a s * w x) = u s - a s • w from rfl,
        lap_sub isOpen_univ (hu2 s hs).contDiffOn
          (show ContDiffOn ℝ ∞ (a s • w) univ from hw.contDiffOn.const_smul (a s)) (mem_univ z),
        lap_const_smul isOpen_univ hw.contDiffOn (mem_univ z)]
    rw [hl]
    obtain ⟨d, hd, h1⟩ := hsub s hs z
    rw [hd.derivWithin (uniqueDiffOn_Icc hs.1 s (right_mem_Icc.2 hs.1.le))]
    have h2 : B * Real.exp (M * s) * w z ≤ a s * w z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right A B)
        (Real.exp_pos _).le) (hw0 z)
    have h3 := mul_le_mul_of_nonneg_left (hΔw s hs z) (ha0 s)
    have h4 := mul_le_mul_of_nonneg_right hM (mul_nonneg (ha0 s) (hw0 z))
    linarith
  · have : A * w z ≤ a 0 * w z := by
      refine mul_le_mul_of_nonneg_right ?_ (hw0 z)
      simp [ha, D]
    linarith [h0 z]

/-- A continuous function that vanishes outside the closed unit ball is at most a multiple of a
continuous positive function. -/
theorem exists_le_mul_of_eq_zero {f w : Space n → ℝ} (hf : Continuous f) (hw : Continuous w)
    (hw0 : ∀ y, 0 < w y) (h : ∀ y, 1 < ‖y‖ → f y = 0) :
    ∃ A, 0 ≤ A ∧ ∀ y, f y ≤ A * w y := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space n) 1).bddAbove_image
    ((hf.div hw fun y => (hw0 y).ne').continuousOn)
  refine ⟨max B 0, le_max_right _ _, fun y => ?_⟩
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · refine (div_le_iff₀ (hw0 y)).1 (le_trans ?_ (le_max_left _ _))
    exact hB ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩
  · rw [h y hy]
    exact mul_nonneg (le_max_right _ _) (hw0 y).le

/-- The square of the scalar curvature is bounded by the square norm of the curvature. -/
theorem sq_scal_le_derivSq_zero {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    {y : Space n} (hg : IsMetricOn g U) (hy : y ∈ U) :
    scal g y ^ 2 ≤ (n : ℝ) ^ 4 * derivSq g 0 y := by
  refine le_of_eq_of_le ?_ (compSq_covIter_scal_le hg hy 0)
  simp [compSq, compInner, covIter, sq]

end Coord

namespace IsStandardSolution

open Coord

/-- The data of the cap that the argument at infinity uses: outside the unit ball it is a
cylinder with scalar curvature `1`. -/
theorem exists_initial_le {w : Space 3 → ℝ} (hw : Continuous w) (hw0 : ∀ y, 0 < w y)
    (hcyl : ∀ y : Space 3, 1 < ‖y‖ → derivSq StandardCap.capCoord 1 y = 0 ∧
      derivSq StandardCap.capCoord 2 y = 0 ∧ scal StandardCap.capCoord y = 1 ∧
      2 * tensorInner StandardCap.capCoord (ric StandardCap.capCoord) (ric StandardCap.capCoord)
        y = 1) :
    ∃ A, 0 ≤ A ∧ ∀ y, derivSq StandardCap.capCoord 1 y ≤ A * w y ∧
      derivSq StandardCap.capCoord 2 y ≤ A * w y ∧
      scal StandardCap.capCoord y ^ 2 - 2 * tensorInner StandardCap.capCoord
        (ric StandardCap.capCoord) (ric StandardCap.capCoord) y ≤ A * w y ∧
      |scal (StandardCap.capCoord (E := Space 3)) y - 1| ≤ A * √(w y) := by
  have hg := StandardCap.isMetricOn_capCoord (E := Space 3)
  have hsq : Continuous fun y => √(w y) := hw.sqrt
  obtain ⟨A₁, hA₁, h₁⟩ := exists_le_mul_of_eq_zero
    ((contDiffOn_univ.1 (contDiffOn_derivSq hg 1)).continuous) hw hw0 fun y hy => (hcyl y hy).1
  obtain ⟨A₂, hA₂, h₂⟩ := exists_le_mul_of_eq_zero
    ((contDiffOn_univ.1 (contDiffOn_derivSq hg 2)).continuous) hw hw0 fun y hy => (hcyl y hy).2.1
  have hS : Continuous (scal (StandardCap.capCoord (E := Space 3))) :=
    (contDiffOn_univ.1 (contDiffOn_scal hg)).continuous
  obtain ⟨A₃, hA₃, h₃⟩ := exists_le_mul_of_eq_zero
    (f := fun y => scal StandardCap.capCoord y ^ 2 - 2 * tensorInner StandardCap.capCoord
      (ric StandardCap.capCoord) (ric StandardCap.capCoord) y)
    ((hS.pow 2).sub (continuous_const.mul (contDiffOn_univ.1
      (contDiffOn_tensorInner hg (contDiffOn_ric hg) (contDiffOn_ric hg))).continuous)) hw hw0
    fun y hy => by rw [(hcyl y hy).2.2.1, (hcyl y hy).2.2.2]; norm_num
  obtain ⟨A₄, hA₄, h₄⟩ := exists_le_mul_of_eq_zero
    (f := fun y => |scal (StandardCap.capCoord (E := Space 3)) y - 1|)
    (hS.sub continuous_const).abs hsq (fun y => Real.sqrt_pos.2 (hw0 y))
    fun y hy => by simp [(hcyl y hy).2.2.1]
  refine ⟨A₁ + A₂ + A₃ + A₄, by positivity, fun y => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (h₁ y).trans (mul_le_mul_of_nonneg_right (by linarith) (hw0 y).le)
  · exact (h₂ y).trans (mul_le_mul_of_nonneg_right (by linarith) (hw0 y).le)
  · exact (h₃ y).trans (mul_le_mul_of_nonneg_right (by linarith) (hw0 y).le)
  · exact (h₄ y).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

variable {G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {T τ C κ M A₀ : ℝ} {ρ w : Space 3 → ℝ}

/-- The interval of existence is nontrivial. -/
theorem nontrivial_Ico (h : IsStandardSolution G T) : (Ico (0 : ℝ) T).Nontrivial :=
  nontrivial_of_mem_mem_ne (left_mem_Ico.2 h.pos) (⟨by linarith [h.pos], by linarith [h.pos]⟩ :
    T / 2 ∈ Ico (0 : ℝ) T) (by linarith [h.pos])

/-- The smooth dependence on time of a standard solution. -/
theorem isMetricFamilyOn (h : IsStandardSolution G T) : IsMetricFamilyOn G (Ico 0 T) univ :=
  h.isFlowOn.isMetricFamilyOn ordConnected_Ico h.nontrivial_Ico

/-- The exhaustion and the weight on `[0, τ]` of a standard solution. -/
structure IsWeighted (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (τ C : ℝ)
    (ρ w : Space 3 → ℝ) : Prop where
  /-- The exhaustion is smooth. -/
  contDiff_exhaustion : ContDiff ℝ ∞ ρ
  /-- The exhaustion is non-negative. -/
  exhaustion_nonneg : ∀ y, 0 ≤ ρ y
  /-- The exhaustion is proper. -/
  isCompact_le : ∀ c, IsCompact {y | ρ y ≤ c}
  /-- The weight is smooth. -/
  contDiff_weight : ContDiff ℝ ∞ w
  /-- The weight is positive. -/
  weight_pos : ∀ y, 0 < w y
  /-- The weight is at most one. -/
  weight_le : ∀ y, w y ≤ 1
  /-- The Laplacian of the exhaustion is bounded above. -/
  lap_exhaustion_le : ∀ t ∈ Ioc 0 τ, ∀ y, lap (G t) ρ y ≤ C
  /-- The weight is a supersolution up to its multiples. -/
  lap_weight_le : ∀ t ∈ Ioc 0 τ, ∀ y, lap (G t) w y ≤ C * w y

/-- The first derivative of the curvature stays below the weight. -/
theorem derivSq_one_le_weight {c : ℝ} (hc : 0 ≤ c)
    (hev : ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (I : Set ℝ) (U : Set (Space 3)),
      IsFlowOn G I U → I.OrdConnected → I.Nontrivial → ∀ t ∈ I, ∀ y ∈ U,
      ∃ f', HasDerivWithinAt (fun s => derivSq (G s) 1 y) f' I t ∧
        f' - lap (G t) (derivSq (G t) 1) y ≤ -2 * derivSq (G t) (1 + 1) y +
          c * √(derivSq (G t) 0 y) * derivSq (G t) 1 y +
          c * √(derivSq (G t) 1 y) *
            ∑ i ∈ Finset.Ico 1 1, √(derivSq (G t) i y) * √(derivSq (G t) (1 - i) y))
    (h : IsStandardSolution G T) (hτT : τ < T) (W : IsWeighted G τ C ρ w)
    (hK : ∀ t ∈ Icc 0 τ, ∀ y, √(derivSq (G t) 0 y) ≤ κ) (hA : 0 ≤ A₀)
    (h0 : ∀ y, derivSq (G 0) 1 y ≤ A₀ * w y) (hM : c * κ + C + 1 ≤ M) {t : ℝ}
    (ht : t ∈ Icc 0 τ) (y : Space 3) : derivSq (G t) 1 y ≤ A₀ * Real.exp (M * t) * w y := by
  obtain ⟨bd, hbd⟩ := h.bounded τ hτT 1
  have hsub : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτT
  refine (le_exp_mul_weight (A := A₀) (B := 0) (L := c * κ) (M := M) (C := C)
    (u := fun r => derivSq (G r) 1) (fun r _ => h.isFlowOn.isMetricOn r) W.contDiff_exhaustion
    W.exhaustion_nonneg W.isCompact_le W.lap_exhaustion_le W.contDiff_weight
    (fun x => (W.weight_pos x).le) W.lap_weight_le
    ((h.isMetricFamilyOn.contDiffOn_derivSq 1).continuousOn.mono (prod_mono hsub subset_rfl))
    (fun r _ => contDiffOn_univ.1 (contDiffOn_derivSq (h.isFlowOn.isMetricOn r) 1)) hbd
    (le_max_of_le_left hA) hM (fun r hr x => ?_) h0 ht y).trans_eq (by rw [max_eq_left hA])
  obtain ⟨d, hd, hle⟩ := hev G _ univ h.isFlowOn ordConnected_Ico h.nontrivial_Ico r
    (hsub (Ioc_subset_Icc_self hr)) x (mem_univ x)
  refine ⟨d, hd.mono fun s hs => hsub ⟨hs.1, hs.2.trans hr.2⟩, ?_⟩
  simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at hle
  have hf0 := fun k => compSq_nonneg (h.isFlowOn.isMetricOn r) (mem_univ x)
    (covIter (G r) k (rmComp (G r)))
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hK r (Ioc_subset_Icc_self hr) x) hc) (hf0 1)
  have h2 := hf0 2
  simp only [derivSq] at *
  linarith

/-- The defect `R² - 2|Ric|²` of the cylinder stays below the weight. -/
theorem sq_scal_sub_le_weight {c B S : ℝ} (hc : 0 ≤ c)
    (hev : ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (I : Set ℝ) (U : Set (Space 3)),
      IsFlowOn G I U → I.OrdConnected → I.Nontrivial → ∀ t ∈ I, ∀ y ∈ U,
        (∀ u v, 0 ≤ G t y (curvature (G t) y u v v) u) →
        ∃ r, HasDerivWithinAt
            (fun s => scal (G s) y ^ 2 - 2 * tensorInner (G s) (ric (G s)) (ric (G s)) y) r I t ∧
          r - lap (G t)
              (fun z => scal (G t) z ^ 2 - 2 * tensorInner (G t) (ric (G t)) (ric (G t)) z) y ≤
            2 * scal (G t) y *
                (scal (G t) y ^ 2 - 2 * tensorInner (G t) (ric (G t)) (ric (G t)) y) +
              c * derivSq (G t) 1 y)
    (h : IsStandardSolution G T) (hτT : τ < T) (W : IsWeighted G τ C ρ w)
    (hS : ∀ t ∈ Icc 0 τ, ∀ y, |scal (G t) y| ≤ S) (hA : 0 ≤ A₀)
    (h0 : ∀ y, scal (G 0) y ^ 2 - 2 * tensorInner (G 0) (ric (G 0)) (ric (G 0)) y ≤ A₀ * w y)
    (hB : ∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 1 y ≤ B * Real.exp (M * t) * w y)
    (hM : 2 * S + C + 1 ≤ M) {t : ℝ} (ht : t ∈ Icc 0 τ) (y : Space 3) :
    scal (G t) y ^ 2 - 2 * tensorInner (G t) (ric (G t)) (ric (G t)) y ≤
      max A₀ (c * B) * Real.exp (M * t) * w y := by
  have hsub : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτT
  have hfam := h.isMetricFamilyOn
  have hg := h.isFlowOn.isMetricOn
  refine le_exp_mul_weight (bd := S ^ 2) (L := 2 * S) (C := C)
    (u := fun r x => scal (G r) x ^ 2 - 2 * tensorInner (G r) (ric (G r)) (ric (G r)) x)
    (fun r _ => hg r) W.contDiff_exhaustion
    W.exhaustion_nonneg W.isCompact_le W.lap_exhaustion_le W.contDiff_weight
    (fun x => (W.weight_pos x).le) W.lap_weight_le
    (((hfam.contDiffOn_scal.pow 2).sub (contDiffOn_const.mul
      (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
        ContDiffOn.sum fun l _ => ((hfam.contDiffOn_ginv i k).mul
          (hfam.contDiffOn_ginv j l)).mul ((hfam.contDiffOn_ric i j).mul
            (hfam.contDiffOn_ric k l))))).continuousOn.mono (prod_mono hsub subset_rfl))
    (fun r _ => ((contDiffOn_univ.1 (contDiffOn_scal (hg r))).pow 2).sub
      (contDiff_const.mul (contDiffOn_univ.1
        (contDiffOn_tensorInner (hg r) (contDiffOn_ric (hg r)) (contDiffOn_ric (hg r))))))
    (fun r hr x => ?_) (le_max_of_le_left hA) hM (fun r hr x => ?_) h0 ht y
  · have hN : 0 ≤ tensorInner (G r) (ric (G r)) (ric (G r)) x := by
      rw [← compInner_two]
      exact compSq_nonneg (hg r) (mem_univ x) _
    have := pow_le_pow_left₀ (abs_nonneg (scal (G r) x)) (hS r hr x) 2
    rw [sq_abs] at this
    linarith
  · have hr' := Ioc_subset_Icc_self hr
    obtain ⟨d, hd, hle⟩ := hev G _ univ h.isFlowOn ordConnected_Ico h.nontrivial_Ico r
      (hsub hr') x (mem_univ x) (h.nonneg r (hsub hr') x)
    refine ⟨d, hd.mono fun s hs => hsub ⟨hs.1, hs.2.trans hr.2⟩, ?_⟩
    have hF0 := sub_nonneg.2 (ThreeDim.two_mul_tensorInner_ric_le (hg r) (mem_univ x)
      (h.nonneg r (hsub hr') x))
    have h1 := mul_le_mul_of_nonneg_right (abs_le.1 (hS r hr' x)).2 hF0
    have h2 := mul_le_mul_of_nonneg_left (hB r hr' x) hc
    linarith

/-- The second derivative of the curvature stays below the weight. -/
theorem derivSq_two_le_weight {c B : ℝ} (hc : 0 ≤ c)
    (hev : ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (I : Set ℝ) (U : Set (Space 3)),
      IsFlowOn G I U → I.OrdConnected → I.Nontrivial → ∀ t ∈ I, ∀ y ∈ U,
      ∃ f', HasDerivWithinAt (fun s => derivSq (G s) 2 y) f' I t ∧
        f' - lap (G t) (derivSq (G t) 2) y ≤ -2 * derivSq (G t) (2 + 1) y +
          c * √(derivSq (G t) 0 y) * derivSq (G t) 2 y +
          c * √(derivSq (G t) 2 y) *
            ∑ i ∈ Finset.Ico 1 2, √(derivSq (G t) i y) * √(derivSq (G t) (2 - i) y))
    (h : IsStandardSolution G T) (hτT : τ < T) (W : IsWeighted G τ C ρ w)
    (hK : ∀ t ∈ Icc 0 τ, ∀ y, √(derivSq (G t) 0 y) ≤ κ) (hA : 0 ≤ A₀)
    (h0 : ∀ y, derivSq (G 0) 2 y ≤ A₀ * w y)
    (hB : ∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 1 y ≤ B * w y) (hM0 : 0 ≤ M)
    (hM : c * κ + c + C + 1 ≤ M) {t : ℝ} (ht : t ∈ Icc 0 τ) (y : Space 3) :
    derivSq (G t) 2 y ≤ max A₀ (c * B ^ 2) * Real.exp (M * t) * w y := by
  obtain ⟨bd, hbd⟩ := h.bounded τ hτT 2
  have hsub : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτT
  refine le_exp_mul_weight (L := c * κ + c) (C := C)
    (u := fun r => derivSq (G r) 2) (fun r _ => h.isFlowOn.isMetricOn r) W.contDiff_exhaustion
    W.exhaustion_nonneg W.isCompact_le W.lap_exhaustion_le W.contDiff_weight
    (fun x => (W.weight_pos x).le) W.lap_weight_le
    ((h.isMetricFamilyOn.contDiffOn_derivSq 2).continuousOn.mono (prod_mono hsub subset_rfl))
    (fun r _ => contDiffOn_univ.1 (contDiffOn_derivSq (h.isFlowOn.isMetricOn r) 2)) hbd
    (le_max_of_le_left hA) hM (fun r hr x => ?_) h0 ht y
  have hr' := Ioc_subset_Icc_self hr
  obtain ⟨d, hd, hle⟩ := hev G _ univ h.isFlowOn ordConnected_Ico h.nontrivial_Ico r
    (hsub hr') x (mem_univ x)
  refine ⟨d, hd.mono fun s hs => hsub ⟨hs.1, hs.2.trans hr.2⟩, ?_⟩
  have hf0 : ∀ k, 0 ≤ derivSq (G r) k x := fun k =>
    compSq_nonneg (h.isFlowOn.isMetricOn r) (mem_univ x) _
  rw [show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton,
    show 2 - 1 = 1 from rfl, Real.mul_self_sqrt (hf0 1)] at hle
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK r hr' x) hc) (hf0 2)
  have h2 : derivSq (G r) 1 x ^ 2 ≤ B ^ 2 * w x ^ 2 :=
    (pow_le_pow_left₀ (hf0 1) (hB r hr' x) 2).trans_eq (mul_pow B (w x) 2)
  have h3 : w x ^ 2 ≤ Real.exp (M * r) * w x := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((W.weight_le x).trans
      (Real.one_le_exp (mul_nonneg hM0 hr.1.le))) (W.weight_pos x).le
  have h4 := two_mul_le_add_sq (√(derivSq (G r) 2 x)) (derivSq (G r) 1 x)
  rw [Real.sq_sqrt (hf0 2)] at h4
  have h5 : √(derivSq (G r) 2 x) * derivSq (G r) 1 x ≤
      derivSq (G r) 2 x + B ^ 2 * (Real.exp (M * r) * w x) := by
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg B), hf0 2,
      mul_nonneg (Real.sqrt_nonneg (derivSq (G r) 2 x)) (hf0 1)]
  have h6 := mul_le_mul_of_nonneg_left h5 hc
  linarith [hf0 (2 + 1)]

/-- **A standard solution is asymptotic to the shrinking cylinder, uniformly.** Given `τ < 1`, a
bound `K` of `|Rm|²` and a bound `C` of the Laplacians of an exhaustion and of a weight `w` in
`(0, 1]`, every standard solution with these bounds has `|R - 1/(1-t)| ≤ A √w` on `[0, τ]`. -/
theorem exists_abs_scal_sub_le {ρ w : Space 3 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρc : ∀ c, IsCompact {y | ρ y ≤ c}) (hw : ContDiff ℝ ∞ w) (hw0 : ∀ y, 0 < w y)
    (hw1 : ∀ y, w y ≤ 1)
    (hcyl : ∀ y : Space 3, 1 < ‖y‖ → derivSq StandardCap.capCoord 1 y = 0 ∧
      derivSq StandardCap.capCoord 2 y = 0 ∧ scal StandardCap.capCoord y = 1 ∧
      2 * tensorInner StandardCap.capCoord (ric StandardCap.capCoord) (ric StandardCap.capCoord)
        y = 1) {τ : ℝ} (hτ1 : τ < 1) (K C : ℝ) :
    ∃ A, ∀ (G : ℝ → Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (T : ℝ),
      IsStandardSolution G T → τ < T → (∀ t ∈ Icc 0 τ, ∀ y, derivSq (G t) 0 y ≤ K) →
      (∀ t ∈ Ioc 0 τ, ∀ y, lap (G t) ρ y ≤ C) → (∀ t ∈ Ioc 0 τ, ∀ y, lap (G t) w y ≤ C * w y) →
      ∀ t ∈ Icc 0 τ, ∀ y, |scal (G t) y - 1 / (1 - t)| ≤ A * √(w y) := by
  rcases lt_or_ge τ 0 with hτ0 | hτ0
  · exact ⟨0, fun G T _ _ _ _ _ t ht => absurd (ht.1.trans ht.2) hτ0.not_ge⟩
  obtain ⟨A₀, hA₀, hinit⟩ := exists_initial_le hw.continuous hw0 hcyl
  obtain ⟨c₁, hc₁, hev₁⟩ := exists_heat_derivSq_split 3 (k := 1) le_rfl
  obtain ⟨c₂, hc₂, hev₂⟩ := exists_heat_derivSq_split 3 (k := 2) one_le_two
  obtain ⟨c₃, hc₃, hev₃⟩ := ThreeDim.exists_hasDerivWithinAt_sq_scal_sub_le
  set κ := √K
  set S := 9 * κ with hS
  set M := c₁ * κ + c₂ * κ + c₂ + 2 * S + |C| + 1 with hM
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := by positivity
  have hM0 : 0 ≤ M := by positivity
  set E := Real.exp (M * τ) with hE
  -- the bounds of `|∇Rm|²`, `R² - 2|Ric|²` and `|∇²Rm|²` against `w`
  set B₁ := A₀ * E with hB₁
  set B₃ := max A₀ (c₃ * A₀) * E with hB₃
  set B₂ := max A₀ (c₂ * B₁ ^ 2) * E with hB₂
  set ε := 27 * √B₂ + B₃ with hε
  set Λ := S + 1 / (1 - τ) + 1 with hΛ
  have hE0 : 0 < E := Real.exp_pos _
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hB₂0 : 0 ≤ B₂ := mul_nonneg (le_max_of_le_left hA₀) hE0.le
  have hB₃0 : 0 ≤ B₃ := mul_nonneg (le_max_of_le_left hA₀) hE0.le
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ 1 / (1 - τ) := div_nonneg one_pos.le (sub_nonneg.2 hτ1.le)
    linarith
  have hε0 : 0 ≤ ε := by positivity
  refine ⟨(A₀ + ε) * Real.exp (Λ * τ), fun G T h hτT hK hΔρ hΔw t ht y => ?_⟩
  have hf := h.isFlowOn
  have hI := (ordConnected_Ico : (Ico (0 : ℝ) T).OrdConnected)
  have hI' := h.nontrivial_Ico
  have hsub : Icc 0 τ ⊆ Ico 0 T := Icc_subset_Ico_right hτT
  have hg : ∀ s, IsMetricOn (G s) univ := hf.isMetricOn
  have hf0 : ∀ s k z, 0 ≤ derivSq (G s) k z := fun s k z => compSq_nonneg (hg s) (mem_univ z) _
  have hscal : ∀ s ∈ Icc 0 τ, ∀ z, |scal (G s) z| ≤ S := fun s hs z => by
    refine (Real.abs_le_sqrt ((sq_scal_le_derivSq_zero (hg s) (mem_univ z)).trans
      (mul_le_mul_of_nonneg_left (hK s hs z) (by positivity)))).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), show ((3 : ℕ) : ℝ) ^ 4 = 9 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
  have hroot : ∀ s ∈ Icc 0 τ, ∀ z, √(derivSq (G s) 0 z) ≤ κ :=
    fun s hs z => Real.sqrt_le_sqrt (hK s hs z)
  have hexp : ∀ s ∈ Icc 0 τ, Real.exp (M * s) ≤ E := fun s hs =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hM0)
  have h00 : G 0 = StandardCap.capCoord := h.initial
  have W : IsWeighted G τ C ρ w := ⟨hρ, hρ0, hρc, hw, hw0, hw1, hΔρ, hΔw⟩
  have hCabs := le_abs_self C
  have hc₁κ : 0 ≤ c₁ * κ := mul_nonneg hc₁ hκ
  have hc₂κ : 0 ≤ c₂ * κ := mul_nonneg hc₂ hκ
  have hb₁' : ∀ s ∈ Icc 0 τ, ∀ z, derivSq (G s) 1 z ≤ A₀ * Real.exp (M * s) * w z :=
    fun s hs z => derivSq_one_le_weight hc₁ hev₁ h hτT W hroot hA₀
      (fun x => h00 ▸ (hinit x).1) (by linarith) hs z
  have hb₁ : ∀ s ∈ Icc 0 τ, ∀ z, derivSq (G s) 1 z ≤ B₁ * w z := fun s hs z =>
    (hb₁' s hs z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp s hs) hA₀) (hw0 z).le)
  have hb₃ : ∀ s ∈ Icc 0 τ, ∀ z,
      scal (G s) z ^ 2 - 2 * tensorInner (G s) (ric (G s)) (ric (G s)) z ≤ B₃ * w z :=
    fun s hs z => (sq_scal_sub_le_weight hc₃ hev₃ h hτT W hscal hA₀
      (fun x => by simp only [h00]; exact (hinit x).2.2.1) hb₁' (by linarith) hs z).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hexp s hs)
        (le_max_of_le_left hA₀)).trans_eq rfl) (hw0 z).le)
  have hb₂ : ∀ s ∈ Icc 0 τ, ∀ z, derivSq (G s) 2 z ≤ B₂ * w z := fun s hs z =>
    (derivSq_two_le_weight hc₂ hev₂ h hτT W hroot hA₀ (fun x => h00 ▸ (hinit x).2.1) hb₁ hM0
      (by linarith) hs z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hexp s hs) (le_max_of_le_left hA₀)) (hw0 z).le)
  -- the ordinary differential equation at the point
  set φ : ℝ → ℝ := fun r => scal (G r) y - 1 / (1 - r) with hφ
  have hne : ∀ r ∈ Icc 0 τ, (1 : ℝ) - r ≠ 0 := fun r hr => by linarith [hr.2]
  set ψ : ℝ → ℝ := fun r => lap (G r) (scal (G r)) y +
    2 * tensorInner (G r) (ric (G r)) (ric (G r)) y - 1 / (1 - r) ^ 2
  have hφd : ∀ r ∈ Icc 0 τ, HasDerivWithinAt φ (ψ r) (Icc 0 τ) r := fun r hr => by
    refine ((hf.hasDerivWithinAt_scal hI hI' (hsub hr) (mem_univ y)).mono hsub).sub ?_
    refine ((hasDerivAt_const r (1 : ℝ)).fun_div ((hasDerivAt_id r).const_sub 1)
      (hne r hr)).hasDerivWithinAt.congr_deriv ?_
    simp
  have hbound : ∀ r ∈ Ico 0 τ, ‖ψ r‖ ≤ Λ * ‖φ r‖ + ε * √(w y) := by
    intro r hr
    have hr' := Ico_subset_Icc_self hr
    set F := scal (G r) y ^ 2 - 2 * tensorInner (G r) (ric (G r)) (ric (G r)) y with hFdef
    have hF0 : 0 ≤ F := sub_nonneg.2 (ThreeDim.two_mul_tensorInner_ric_le (hg r) (mem_univ y)
      (h.nonneg r (hsub hr') y))
    have e : ψ r = (scal (G r) y + 1 / (1 - r)) * φ r + (lap (G r) (scal (G r)) y - F) := by
      simp only [ψ, hφ, hFdef]
      rw [← one_div_pow]
      ring
    have hl : |lap (G r) (scal (G r)) y| ≤ 27 * √B₂ * √(w y) := by
      refine (Real.abs_le_sqrt ((sq_lap_scal_le (hg r) (mem_univ y)).trans
        (mul_le_mul_of_nonneg_left (hb₂ r hr' y) (by positivity)))).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hB₂0,
        show ((3 : ℕ) : ℝ) ^ 6 = 27 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 27)]
      ring
    have hFw : F ≤ B₃ * √(w y) := (hb₃ r hr' y).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by nlinarith [hw0 y, hw1 y])) hB₃0)
    have hcoef : |scal (G r) y + 1 / (1 - r)| ≤ Λ := by
      have h1 : 0 < 1 - τ := sub_pos.2 hτ1
      have h2 : 1 / (1 - r) ≤ 1 / (1 - τ) := one_div_le_one_div_of_le h1 (by linarith [hr.2])
      have h3 : 0 ≤ 1 / (1 - r) := div_nonneg one_pos.le (by linarith [hr.2])
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg h3]
      linarith [hscal r hr' y]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sub _ _).trans ?_))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    · rw [abs_of_nonneg hF0, hε]
      linarith
  have hφ0 : ‖φ 0‖ ≤ A₀ * √(w y) := by
    simpa [hφ, h00, Real.norm_eq_abs] using (hinit y).2.2.2
  refine (norm_le_gronwallBound_of_norm_deriv_right_le (f := φ) (f' := ψ)
    (fun r hr => (hφd r hr).continuousWithinAt)
    (fun r hr => (hφd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hr)) hφ0 hbound t ht).trans ?_
  rw [gronwallBound_of_K_ne_0 (by linarith : Λ ≠ 0), sub_zero]
  have he : Real.exp (Λ * t) ≤ Real.exp (Λ * τ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by linarith))
  have he1 : 1 ≤ Real.exp (Λ * t) := Real.one_le_exp (mul_nonneg (by linarith) ht.1)
  have hsw := Real.sqrt_nonneg (w y)
  have h1 : ε * √(w y) / Λ ≤ ε * √(w y) := div_le_self (mul_nonneg hε0 hsw) hΛ1
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 he1)
  have h3 := mul_le_mul_of_nonneg_left he (mul_nonneg (add_nonneg hA₀ hε0) hsw)
  nlinarith [mul_nonneg hε0 hsw]

end IsStandardSolution

end Riemannian
