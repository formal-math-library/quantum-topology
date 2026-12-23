/-
All derivatives of a metric in normal coordinates are bounded by those of the curvature.
-/
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.DerivativeBounds
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Ellipticity
import Canon.Lemmas.Riemannian.Surgery.Compactness.InitialBound
import Mathlib.Topology.Compactness.Compact

/-!
# Bounded geometry in normal coordinates

A metric in normal coordinates on a star-shaped domain of radius `r`, with `|∇^m Rm|² ≤ C m` for
all `m` and `C 0 · r⁴` below a constant of the dimension, has all its derivatives bounded by
constants that depend only on the dimension, `r`, `C` and the order.  This is the step from
curvature bounds to compactness in the theorem of Cheeger and Gromov.

The induction on the order uses the radial equations for the rescaled maps `z ↦ g (t • z)`: the
derivative of order `k + 1` of the curvature components is affine in that of the metric, so the
two equations close up to a linear comparison.

* `Riemannian.Coord.exists_iteratedFDeriv_normal_le`: the bounds.
-/

open scoped ContDiff Topology
open Set Filter SmoothLimit

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The derivative of the components of `∇^m Rm`. -/
theorem fderiv_rmJet (hg : IsMetricOn g U) (hy : y ∈ U) (m : ℕ) :
    fderiv ℝ (rmJet g m) y = shiftMap n (4 + m) (rmJet g (m + 1) y) +
      christoffelMap n (4 + m) (gammaVal g y) (rmJet g m y) :=
  fderiv_components hg (contDiffOn_covIter hg (contDiffOn_rmComp hg) m) hy

/-- The Christoffel symbols in components are smooth. -/
theorem contDiffOn_gammaVal (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (gammaVal g) U :=
  contDiffOn_pi.2 fun k => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
    contDiffOn_gamma hg k i j

/-- A metric in normal coordinates with curvature bounds, close to the flat metric. -/
structure IsBoundedNormalMetricOn (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (U : Set (Space n)) (r : ℝ) (C : ℕ → ℝ) : Prop extends IsNormalMetricOn g U where
  /-- The domain has radius `r`. -/
  subset : U ⊆ Metric.closedBall 0 r
  /-- The derivatives of the curvature are bounded. -/
  derivSq_le : ∀ m, ∀ y ∈ U, derivSq g m y ≤ C m
  /-- The metric is close to the flat one. -/
  norm_sub_le : ∀ y ∈ U, ‖g y - g 0‖ ≤ 1 / 2
  /-- The radial operator is of second order at the centre. -/
  norm_radialOp_le : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ‖radialOp g (t • y)‖ ≤ t ^ 2

/-- Bounds up to order `k` for the quantities of the induction. -/
structure HasJetBounds (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)) (k : ℕ)
    (c : ℝ) (a : ℕ → ℝ) : Prop where
  /-- The metric. -/
  metric : ∀ y ∈ U, ∀ i ≤ k, ‖iteratedFDeriv ℝ i g y‖ ≤ c
  /-- The inverse metric. -/
  inverse : ∀ y ∈ U, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (ginvVal g) y‖ ≤ c
  /-- The curvature and its covariant derivatives. -/
  curv : ∀ m, ∀ y ∈ U, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (rmJet g m) y‖ ≤ a m
  /-- The rescaled radial operators. -/
  radial : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i ≤ k,
    ‖iteratedFDeriv ℝ i (fun z => radialOp g (t • z)) y‖ ≤ c * t ^ 2

/-- Derivatives up to order `k` of a bilinear expression, from those of its arguments. -/
theorem norm_iteratedFDeriv_bilin_le_of_le {E V W X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set E} (hU : IsOpen U)
    (B : V →L[ℝ] W →L[ℝ] X) {f : E → V} {g : E → W} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {y : E} (hy : y ∈ U) {k : ℕ} {a b : ℝ}
    (ha : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f y‖ ≤ a) (hb : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g y‖ ≤ b) :
    ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z => B (f z) (g z)) y‖ ≤ ‖B‖ * 2 ^ k * (a * b) :=
  fun i hi => (norm_iteratedFDeriv_bilin_le hU B hf hg hy (fun j hj => ha j (hj.trans hi))
    fun j hj => hb j (hj.trans hi)).trans <| by
      have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (Nat.zero_le _))
      have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (Nat.zero_le _))
      gcongr
      exact one_le_two

/-- The derivatives of order `k + 1` of the inverse metric and of the curvature are affine in that
of the metric. -/
theorem exists_top_le (n k : ℕ) (r : ℝ) (C : ℕ → ℝ) (c : ℝ) (a : ℕ → ℝ) :
    ∃ (c' : ℝ) (a' : ℕ → ℝ), ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
      (U : Set (Space n)), IsBoundedNormalMetricOn g U r C → HasJetBounds g U k c a → ∀ y ∈ U,
        ‖iteratedFDeriv ℝ (k + 1) (ginvVal g) y‖ ≤
            c' * (1 + ‖iteratedFDeriv ℝ (k + 1) g y‖) ∧
          ∀ m, ‖iteratedFDeriv ℝ (k + 1) (rmJet g m) y‖ ≤
            a' m * (1 + ‖iteratedFDeriv ℝ (k + 1) g y‖) := by
  set cΓ := ‖gammaJetMap n‖ * 2 ^ k * (c * (c + 1)) with hcΓ
  refine ⟨‖ginvMap n‖ * 2 ^ k * (cΓ * c), fun m => ‖shiftMap n (4 + m)‖ * a (m + 1) +
    ‖christoffelMap n (4 + m)‖ * 2 ^ k * (cΓ * a m), fun g U h J y hy => ?_⟩
  have hg := h.toIsMetricOn
  set u := ‖iteratedFDeriv ℝ (k + 1) g y‖ with hu
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (J.metric y hy 0 (Nat.zero_le _))
  have hDg : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.contDiffOn.fderiv_of_isOpen hg.isOpen (by simp)
  have hΓ : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (gammaVal g) y‖ ≤ cΓ * (1 + u) := by
    intro i hi
    rw [((show EqOn (gammaVal g)
      (fun z => gammaJetMap n (ginvVal g z) (fderiv ℝ g z)) U from
      fun z hz => gammaVal_eq hg hz).eventuallyEq_of_mem (hg.isOpen.mem_nhds hy)
        |>.iteratedFDeriv ℝ i).eq_of_nhds]
    refine (norm_iteratedFDeriv_bilin_le_of_le hg.isOpen _ (contDiffOn_ginvVal hg) hDg hy
      (J.inverse y hy) (b := c + u) (fun j hj => ?_) i hi).trans ?_
    · rw [norm_iteratedFDeriv_fderiv]
      rcases hj.eq_or_lt with rfl | hlt
      · exact le_add_of_nonneg_left hc0
      · exact (J.metric y hy (j + 1) hlt).trans (le_add_of_nonneg_right (norm_nonneg _))
    · have hu0 : 0 ≤ u := norm_nonneg _
      rw [hcΓ]
      calc ‖gammaJetMap n‖ * 2 ^ k * (c * (c + u))
          ≤ ‖gammaJetMap n‖ * 2 ^ k * (c * ((c + 1) * (1 + u))) := by
            gcongr
            linarith [mul_nonneg hc0 hu0]
        _ = _ := by ring
  constructor
  · rw [norm_iteratedFDeriv_succ_eq hg.isOpen (fun z hz => fderiv_ginvVal hg hz) hy k]
    refine (norm_iteratedFDeriv_bilin_le hg.isOpen _ (contDiffOn_gammaVal hg)
      (contDiffOn_ginvVal hg) hy hΓ (J.inverse y hy)).trans_eq ?_
    ring
  · intro m
    rw [norm_iteratedFDeriv_succ_eq hg.isOpen (fun z hz => fderiv_rmJet hg hz m) hy k]
    have h1 : ContDiffAt ℝ k (fun z => shiftMap n (4 + m) (rmJet g (m + 1) z)) y :=
      (((shiftMap n (4 + m)).contDiff.comp_contDiffOn (contDiffOn_rmJet hg (m + 1))).contDiffAt
        (hg.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
    have h2 : ContDiffAt ℝ k
        (fun z => christoffelMap n (4 + m) (gammaVal g z) (rmJet g m z)) y :=
      ((((christoffelMap n (4 + m)).contDiff.comp_contDiffOn (contDiffOn_gammaVal hg)).clm_apply
        (contDiffOn_rmJet hg m)).contDiffAt (hg.isOpen.mem_nhds hy)).of_le
          (WithTop.coe_le_coe.2 le_top)
    rw [fun_iteratedFDeriv_add_apply h1 h2]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖iteratedFDeriv ℝ k (fun z => shiftMap n (4 + m) (rmJet g (m + 1) z)) y‖ ≤
        ‖shiftMap n (4 + m)‖ * a (m + 1) * (1 + u) := by
      rw [show (fun z => shiftMap n (4 + m) (rmJet g (m + 1) z)) =
        shiftMap n (4 + m) ∘ rmJet g (m + 1) from rfl,
        (shiftMap n (4 + m)).iteratedFDeriv_comp_left (n := ∞)
          ((contDiffOn_rmJet hg (m + 1)).contDiffAt (hg.isOpen.mem_nhds hy))
          (WithTop.coe_le_coe.2 le_top)]
      refine ((ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul_of_nonneg_left (J.curv (m + 1) y hy k le_rfl) (norm_nonneg _))).trans ?_
      exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _)
        ((norm_nonneg _).trans (J.curv (m + 1) y hy k le_rfl)))
        (le_add_of_nonneg_right (norm_nonneg _))
    refine (add_le_add e1 (norm_iteratedFDeriv_bilin_le hg.isOpen _ (contDiffOn_gammaVal hg)
      (contDiffOn_rmJet hg m) hy hΓ (J.curv m y hy))).trans_eq ?_
    ring

/-- The derivative of order `k + 1` of the rescaled radial curvature is affine in that of the
rescaled metric, with a factor `t²`. -/
theorem exists_radialCurvature_le (n k : ℕ) (r : ℝ) (C : ℕ → ℝ) (c : ℝ) (a : ℕ → ℝ) :
    ∃ c' : ℝ, ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)),
      IsBoundedNormalMetricOn g U r C → HasJetBounds g U k c a → ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (k + 1) (fun z => radialCurvature g (t • z)) y‖ ≤
          c' * t ^ 2 * (1 + ‖iteratedFDeriv ℝ (k + 1) (fun z => g (t • z)) y‖) := by
  obtain ⟨c₁, a₁, htop⟩ := exists_top_le n k r C c a
  set R := max r 1 with hR
  set L₀ := radialSlots n
  set L₁ := dirCLM (n := n) (Fin n → Fin n → Fin n → ℝ)
  set L₂ := dirCLM (n := n) (Fin n → Fin n → ℝ)
  -- bounds up to order `k` and at order `k + 1` of the two contractions
  set b₁ := ‖L₁‖ * 2 ^ k * (‖L₀‖ * a 0 * R)
  set B₁ := ‖L₁‖ * 2 ^ (k + 1) * (2 * (‖L₀‖ * a 0) * R + ‖L₀‖ * a₁ 0 * R)
  set b₂ := ‖L₂‖ * 2 ^ k * (b₁ * R)
  set B₂ := ‖L₂‖ * 2 ^ (k + 1) * (2 * b₁ * R + B₁ * R)
  refine ⟨‖raiseMap n‖ * 2 ^ (k + 1) * (c * b₂ + c₁ * b₂ + c * B₂),
    fun g U h J y hy t ht => ?_⟩
  have hg := h.toIsMetricOn
  have hty : t • y ∈ U := h.smul_mem hy ht
  set u := ‖iteratedFDeriv ℝ (k + 1) (fun z => g (t • z)) y‖
  let W : Set (Space n) := {z | t • z ∈ U}
  have hW : IsOpen W := hg.isOpen.preimage (continuous_const_smul t)
  have hts : ContDiffOn ℝ ∞ (fun z : Space n => t • z) W := (contDiff_id.const_smul t).contDiffOn
  have hti : ∀ i : ℕ, |t| ^ i ≤ 1 := fun i =>
    pow_le_one₀ (abs_nonneg t) (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)
  have hlow : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : Space n → X) (b : ℝ),
      ContDiffOn ℝ ∞ f U → (∀ i ≤ k, ‖iteratedFDeriv ℝ i f (t • y)‖ ≤ b) →
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z => f (t • z)) y‖ ≤ b := fun f b hf hb i hi => by
    rw [norm_iteratedFDeriv_comp_smul hg.isOpen hf t hty]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hti i)).trans (hb i hi)
  have htopt : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : Space n → X) (b : ℝ),
      ContDiffOn ℝ ∞ f U →
      ‖iteratedFDeriv ℝ (k + 1) f (t • y)‖ ≤ b * (1 + ‖iteratedFDeriv ℝ (k + 1) g (t • y)‖) →
      ‖iteratedFDeriv ℝ (k + 1) (fun z => f (t • z)) y‖ ≤ b * (1 + u) := fun f b hf hb => by
    have hb0 : 0 ≤ b := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (by positivity)
    rw [norm_iteratedFDeriv_comp_smul hg.isOpen hf t hty,
      show u = _ from norm_iteratedFDeriv_comp_smul hg.isOpen hg.contDiffOn t hty (k + 1)]
    calc _ ≤ |t| ^ (k + 1) * (b * (1 + ‖iteratedFDeriv ℝ (k + 1) g (t • y)‖)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = b * (|t| ^ (k + 1) + |t| ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) g (t • y)‖) := by ring
      _ ≤ _ := by gcongr; exact hti _
  have hu : 0 ≤ u := norm_nonneg _
  have hG := (contDiffOn_ginvVal hg).comp hts fun z hz => hz
  have hA : ContDiffOn ℝ ∞ (fun z => L₀ (rmJet g 0 (t • z))) W :=
    L₀.contDiff.comp_contDiffOn ((contDiffOn_rmJet hg 0).comp hts fun z hz => hz)
  have hA₀ : ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun z => L₀ (rmJet g 0 (t • z))) y‖ ≤
      ‖L₀‖ * ‖iteratedFDeriv ℝ i (fun z => rmJet g 0 (t • z)) y‖ := fun i => by
    have h1 : ContDiffOn ℝ ∞ (fun z => rmJet g 0 (t • z)) W :=
      (contDiffOn_rmJet hg 0).comp hts fun z hz => hz
    rw [show (fun z => L₀ (rmJet g 0 (t • z))) = L₀ ∘ fun z => rmJet g 0 (t • z) from rfl,
      L₀.iteratedFDeriv_comp_left (n := ∞) (h1.contDiffAt (hW.mem_nhds hty))
        (WithTop.coe_le_coe.2 le_top)]
    exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
  have hA1 : ∀ i ≤ k, _ ≤ ‖L₀‖ * a 0 := fun i hi => (hA₀ i).trans
    (mul_le_mul_of_nonneg_left
      (hlow _ _ (contDiffOn_rmJet hg 0) (J.curv 0 _ hty) i hi) (norm_nonneg _))
  have hA2 : _ ≤ ‖L₀‖ * (a₁ 0 * (1 + u)) := (hA₀ (k + 1)).trans
    (mul_le_mul_of_nonneg_left
      (htopt _ _ (contDiffOn_rmJet hg 0) ((htop g U h J _ hty).2 0)) (norm_nonneg _))
  have hid : ∀ i, ‖iteratedFDeriv ℝ i (fun z : Space n => z) y‖ ≤ R :=
    norm_iteratedFDeriv_id_le (by simpa using h.subset hy)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hid 0)
  have hidW : ContDiffOn ℝ ∞ (fun z : Space n => z) W := contDiffOn_id
  have hP₁ : ContDiffOn ℝ ∞ (fun z => L₁ (L₀ (rmJet g 0 (t • z))) z) W :=
    (L₁.contDiff.comp_contDiffOn hA).clm_apply hidW
  have hP₂ : ContDiffOn ℝ ∞ (fun z => L₂ (L₁ (L₀ (rmJet g 0 (t • z))) z) z) W :=
    (L₂.contDiff.comp_contDiffOn hP₁).clm_apply hidW
  have hp₁ := norm_iteratedFDeriv_bilin_le_of_le hW L₁ hA hidW hty hA1 fun i _ => hid i
  have hq₁ := norm_iteratedFDeriv_bilin_le_top hW L₁ hA hidW hty hA1 (fun i _ => hid i) hA2
    (hid (k + 1))
  have ha0 : 0 ≤ ‖L₀‖ * a 0 := (norm_nonneg _).trans (hA1 0 (Nat.zero_le _))
  have hq₁' : _ ≤ B₁ * (1 + u) := hq₁.trans <| by
    have : 0 ≤ ‖L₁‖ * 2 ^ (k + 1) * (2 * (‖L₀‖ * a 0) * R) * u := by positivity
    calc _ ≤ _ + ‖L₁‖ * 2 ^ (k + 1) * (2 * (‖L₀‖ * a 0) * R) * u :=
          le_add_of_nonneg_right this
      _ = _ := by simp only [B₁]; ring
  have hp₂ := norm_iteratedFDeriv_bilin_le_of_le hW L₂ hP₁ hidW hty hp₁ fun i _ => hid i
  have hq₂ := norm_iteratedFDeriv_bilin_le_top hW L₂ hP₁ hidW hty hp₁ (fun i _ => hid i) hq₁'
    (hid (k + 1))
  have hb₁ : 0 ≤ b₁ := (norm_nonneg _).trans (hp₁ 0 (Nat.zero_le _))
  have hq₂' : _ ≤ B₂ * (1 + u) := hq₂.trans <| by
    have : 0 ≤ ‖L₂‖ * 2 ^ (k + 1) * (2 * b₁ * R) * u := by positivity
    calc _ ≤ _ + ‖L₂‖ * 2 ^ (k + 1) * (2 * b₁ * R) * u := le_add_of_nonneg_right this
      _ = _ := by simp only [B₂, b₁]; ring
  have hq₃ := norm_iteratedFDeriv_bilin_le_top hW (raiseMap n) hG hP₂ hty
    (hlow _ _ (contDiffOn_ginvVal hg) (J.inverse _ hty)) hp₂
    (htopt _ _ (contDiffOn_ginvVal hg) (htop g U h J _ hty).1) hq₂'
  have hP : ContDiffAt ℝ (k + 1 : ℕ) (fun z => raiseMap n (ginvVal g (t • z))
      (L₂ (L₁ (L₀ (rmJet g 0 (t • z))) z) z)) y :=
    ((((raiseMap n).contDiff.comp_contDiffOn hG).clm_apply hP₂).contDiffAt
      (hW.mem_nhds hty)).of_le (WithTop.coe_le_coe.2 le_top)
  have e : (fun z => radialCurvature g (t • z)) = fun z => (t ^ 2) • raiseMap n (ginvVal g (t • z))
      (L₂ (L₁ (L₀ (rmJet g 0 (t • z))) z) z) := by
    funext z
    simp only [radialCurvature, map_smul, smul_apply, smul_smul, sq, L₀, L₁, L₂]
  rw [e, iteratedFDeriv_const_smul_apply' hP, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg t), mul_comm (_ * _ * _) (t ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left (hq₃.trans ?_) (sq_nonneg t)
  have hb₂ : 0 ≤ b₂ := (norm_nonneg _).trans (hp₂ 0 (Nat.zero_le _))
  have hc : 0 ≤ c := (norm_nonneg _).trans (J.inverse _ hty 0 (Nat.zero_le _))
  have : 0 ≤ ‖raiseMap n‖ * 2 ^ (k + 1) * (c * b₂) * u := by positivity
  calc _ ≤ _ + ‖raiseMap n‖ * 2 ^ (k + 1) * (c * b₂) * u := le_add_of_nonneg_right this
    _ = _ := by simp only [b₂]; ring

/-- The right side of the Riccati equation at order `k + 1`. -/
theorem exists_riccatiRate_le (n k : ℕ) (r : ℝ) (C : ℕ → ℝ) (c : ℝ) (a : ℕ → ℝ) :
    ∃ K : ℝ, ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)),
      IsBoundedNormalMetricOn g U r C → HasJetBounds g U k c a → ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (k + 1) (fun z => -((radialOp g (t • z)).comp (radialOp g (t • z))) -
            radialCurvature g (t • z)) x‖ ≤
          K * (t * ‖iteratedFDeriv ℝ (k + 1) (fun z => radialOp g (t • z)) x‖) +
            K * t ^ 2 * (1 + ‖iteratedFDeriv ℝ (k + 1) (fun z => g (t • z)) x‖) := by
  obtain ⟨cQ, hQ⟩ := exists_radialCurvature_le n k r C c a
  let cL := ContinuousLinearMap.compL ℝ (Space n) (Space n) (Space n)
  set Kh := ‖cL‖ * 2 ^ (k + 1) * (c * c + 2 * c) + cQ
  refine ⟨Kh, fun g U h J x hx t ht => ?_⟩
  have hg := h.toIsMetricOn
  have hty : t • x ∈ U := h.smul_mem hx ht
  set W : Set (Space n) := {z | t • z ∈ U}
  have hW : IsOpen W := hg.isOpen.preimage (continuous_const_smul t)
  have hts : ContDiffOn ℝ ∞ (fun z : Space n => t • z) W := (contDiff_id.const_smul t).contDiffOn
  have hV : ContDiffOn ℝ ∞ (fun z => radialOp g (t • z)) W :=
    h.contDiffOn_radialOp.comp hts fun z hz => hz
  set w := ‖iteratedFDeriv ℝ (k + 1) (fun z => radialOp g (t • z)) x‖
  set u := ‖iteratedFDeriv ℝ (k + 1) (fun z => g (t • z)) x‖
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (J.metric x hx 0 (Nat.zero_le _))
  have hC1 : ContDiffAt ℝ (k + 1 : ℕ)
      (fun z => cL (radialOp g (t • z)) (radialOp g (t • z))) x :=
    (((cL.contDiff.comp_contDiffOn hV).clm_apply hV).contDiffAt (hW.mem_nhds hty)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hC2 : ContDiffAt ℝ (k + 1 : ℕ) (fun z => radialCurvature g (t • z)) x :=
    (((contDiffOn_radialCurvature hg).comp hts fun z hz => hz).contDiffAt
      (hW.mem_nhds hty)).of_le (WithTop.coe_le_coe.2 le_top)
  have hC1' : ContDiffAt ℝ (k + 1 : ℕ)
      (-fun z => cL (radialOp g (t • z)) (radialOp g (t • z))) x := hC1.neg
  rw [show (fun z => -((radialOp g (t • z)).comp (radialOp g (t • z))) -
      radialCurvature g (t • z)) = (-fun z => cL (radialOp g (t • z)) (radialOp g (t • z))) -
      fun z => radialCurvature g (t • z) from rfl,
    iteratedFDeriv_sub_apply hC1' hC2, iteratedFDeriv_neg_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  refine (add_le_add (norm_iteratedFDeriv_bilin_le_top hW cL hV hV hty
    (J.radial x hx t ht) (J.radial x hx t ht) le_rfl le_rfl) (hQ g U h J x hx t ht)).trans ?_
  have hN : 0 ≤ ‖cL‖ * 2 ^ (k + 1) := by positivity
  have hw : 0 ≤ w := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  have ht2 : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht.1 ht.2
  have hcQ : 0 ≤ cQ * t ^ 2 :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hQ g U h J x hx t ht)) (by positivity)
  rcases ht.1.eq_or_lt with rfl | hpos
  · simp
  have hcQ' : 0 ≤ cQ := nonneg_of_mul_nonneg_left hcQ (by positivity)
  have e1 : c * t ^ 2 * (c * t ^ 2) + w * (c * t ^ 2) + c * t ^ 2 * w ≤
      (c * c + 2 * c) * (t * w + t ^ 2 * (1 + u)) := by
    have h1 : c * t ^ 2 * (c * t ^ 2) ≤ c * c * (t ^ 2 * (1 + u)) := by
      calc c * t ^ 2 * (c * t ^ 2) = c * c * (t ^ 2 * t ^ 2) := by ring
        _ ≤ _ := by
          gcongr
          exact (pow_le_one₀ ht.1 ht.2).trans (le_add_of_nonneg_right hu)
    have h2 : w * (c * t ^ 2) ≤ c * (t * w) := by
      calc w * (c * t ^ 2) ≤ w * (c * t) := by gcongr
        _ = _ := by ring
    have h3 : 0 ≤ 2 * c * (t ^ 2 * (1 + u)) := by positivity
    have h4 : 0 ≤ c * c * (t * w) := by positivity
    linarith [show c * t ^ 2 * w = w * (c * t ^ 2) by ring]
  calc _ ≤ ‖cL‖ * 2 ^ (k + 1) * ((c * c + 2 * c) * (t * w + t ^ 2 * (1 + u))) +
        cQ * t ^ 2 * (1 + u) := by gcongr
    _ ≤ Kh * (t * w) + Kh * (t ^ 2 * (1 + u)) := by
        have : 0 ≤ cQ * (t * w) := by positivity
        simp only [Kh]
        linarith
    _ = _ := by ring

/-- The rate of the metric at order `k + 1`. -/
theorem exists_metricRate_le (n k : ℕ) (r : ℝ) (C : ℕ → ℝ) (c : ℝ) (a : ℕ → ℝ) :
    ∃ K : ℝ, ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)),
      IsBoundedNormalMetricOn g U r C → HasJetBounds g U k c a → ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        t * ‖iteratedFDeriv ℝ (k + 1) (fun z => fderiv ℝ g (t • z) z) x‖ ≤
          K * (t ^ 2 * (1 + ‖iteratedFDeriv ℝ (k + 1) (fun z => g (t • z)) x‖) +
            ‖iteratedFDeriv ℝ (k + 1) (fun z => radialOp g (t • z)) x‖) := by
  set Ku := ‖symComp n‖ * 2 ^ (k + 1) * (c * c + 2 * c)
  refine ⟨Ku, fun g U h J x hx t ht => ?_⟩
  have hg := h.toIsMetricOn
  have hty : t • x ∈ U := h.smul_mem hx ht
  set W : Set (Space n) := {z | t • z ∈ U}
  have hW : IsOpen W := hg.isOpen.preimage (continuous_const_smul t)
  have hts : ContDiffOn ℝ ∞ (fun z : Space n => t • z) W := (contDiff_id.const_smul t).contDiffOn
  have hV : ContDiffOn ℝ ∞ (fun z => radialOp g (t • z)) W :=
    h.contDiffOn_radialOp.comp hts fun z hz => hz
  set w := ‖iteratedFDeriv ℝ (k + 1) (fun z => radialOp g (t • z)) x‖
  set u := ‖iteratedFDeriv ℝ (k + 1) (fun z => g (t • z)) x‖
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (J.metric x hx 0 (Nat.zero_le _))
  have hgt : ContDiffOn ℝ ∞ (fun z => g (t • z)) W := hg.contDiffOn.comp hts fun z hz => hz
  have hcgt : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun z => g (t • z)) x‖ ≤ c := fun i hi => by
    rw [norm_iteratedFDeriv_comp_smul hg.isOpen hg.contDiffOn t hty]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg t)
      (abs_le.2 ⟨by linarith [ht.1], ht.2⟩))).trans (J.metric _ hty i hi)
  have e : EqOn (fun z => t • fderiv ℝ g (t • z) z)
      (fun z => symComp n (g (t • z)) (radialOp g (t • z))) W := fun z hz =>
    h.smul_fderiv_ray z hz
  have hsmd : ContDiffAt ℝ (k + 1 : ℕ) (fun z => fderiv ℝ g (t • z) z) x :=
    ((((hg.contDiffOn.fderiv_of_isOpen hg.isOpen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp hts
      fun z hz => hz).clm_apply contDiffOn_id).contDiffAt (hW.mem_nhds hty)).of_le
        (WithTop.coe_le_coe.2 le_top)
  rw [show t * ‖_‖ = ‖t • iteratedFDeriv ℝ (k + 1) (fun z => fderiv ℝ g (t • z) z) x‖ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1],
    ← iteratedFDeriv_const_smul_apply' hsmd,
    ((e.eventuallyEq_of_mem (hW.mem_nhds hty)).iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
  refine (norm_iteratedFDeriv_bilin_le_top hW (symComp n) hgt hV hty hcgt
    (J.radial x hx t ht) le_rfl le_rfl).trans ?_
  have hw : 0 ≤ w := norm_nonneg _
  have hu : 0 ≤ u := norm_nonneg _
  simp only [Ku]
  rw [mul_assoc (‖symComp n‖ * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h0 : 0 ≤ c * c * w + c * c * t ^ 2 * u + 2 * c * t ^ 2 + c * t ^ 2 * u + c * w := by
    positivity
  linarith

/-- One step of the induction on the order. -/
theorem exists_jetBounds_succ (n k : ℕ) (r : ℝ) (C : ℕ → ℝ) (c : ℝ) (a : ℕ → ℝ) :
    ∃ (c' : ℝ) (a' : ℕ → ℝ), ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
      (U : Set (Space n)), IsBoundedNormalMetricOn g U r C → HasJetBounds g U k c a →
        HasJetBounds g U (k + 1) c' a' := by
  obtain ⟨c₁, a₁, htop⟩ := exists_top_le n k r C c a
  obtain ⟨Kh, hKh⟩ := exists_riccatiRate_le n k r C c a
  obtain ⟨Ku, hKu⟩ := exists_metricRate_le n k r C c a
  set K := max 1 (max Kh Ku)
  obtain ⟨b, hb0, hb⟩ := exists_bound_radial_system
    (V := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Space n)
      (Space n →L[ℝ] Space n →L[ℝ] ℝ))
    (W := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Space n)
      (Space n →L[ℝ] Space n)) (K := K) (le_max_left _ _)
  refine ⟨max c (max b (|c₁| * (1 + b))), fun m => max (a m) (|a₁ m| * (1 + b)),
    fun g U h J => ?_⟩
  have hg := h.toIsMetricOn
  have main : ∀ x ∈ U, ‖iteratedFDeriv ℝ (k + 1) g x‖ ≤ b ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ (k + 1) (fun z => radialOp g (t • z)) x‖ ≤ b * t ^ 2 := by
    intro x hx
    have hO : IsOpen {p : ℝ × Space n | p.1 • p.2 ∈ U} :=
      hg.isOpen.preimage (continuous_fst.smul continuous_snd)
    obtain ⟨I, V, hI, hV, hIsub, hxV, hIV⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_singleton (x := x)) hO (fun p hp => by
        obtain ⟨hp1, rfl⟩ := hp
        exact h.smul_mem hx hp1)
    rw [singleton_subset_iff] at hxV
    have hmem : ∀ t ∈ I, ∀ z ∈ V, t • z ∈ U := fun t ht z hz =>
      hIV (mk_mem_prod ht hz)
    have hsm : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => p.1 • p.2) (I ×ˢ V) :=
      (contDiff_fst.smul contDiff_snd).contDiffOn
    obtain ⟨-, hGd⟩ := hasDerivAt_iteratedFDeriv (f := fun t z => g (t • z))
      (f' := fun t z => fderiv ℝ g (t • z) z) hI hV
      (hg.contDiffOn.comp hsm fun p hp => hIV hp)
      (fun t ht z hz => h.hasDerivAt_ray z (hmem t ht z hz)) (k + 1)
    obtain ⟨-, hHd⟩ := hasDerivAt_iteratedFDeriv (f := fun t z => t • radialOp g (t • z))
      (f' := fun t z => -((radialOp g (t • z)).comp (radialOp g (t • z))) -
        radialCurvature g (t • z)) hI hV
      (contDiff_fst.contDiffOn.smul (h.contDiffOn_radialOp.comp hsm fun p hp => hIV hp))
      (fun t ht z hz => h.hasDerivAt_ray_radialOp z (hmem t ht z hz)) (k + 1)
    have hVsm : ∀ t ∈ I, ContDiffOn ℝ ∞ (fun z => radialOp g (t • z)) V := fun t ht =>
      h.contDiffOn_radialOp.comp (contDiff_id.const_smul t).contDiffOn (hmem t ht)
    have hh_norm : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (k + 1) (fun z => t • radialOp g (t • z)) x‖ =
          t * ‖iteratedFDeriv ℝ (k + 1) (fun z => radialOp g (t • z)) x‖ := fun t ht => by
      rw [iteratedFDeriv_const_smul_apply' (((hVsm t (hIsub ht)).contDiffAt
          (hV.mem_nhds hxV)).of_le (WithTop.coe_le_coe.2 le_top)), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (J.metric x hx 0 (Nat.zero_le _))
    have hgoal := hb (fun t ht => hGd t (hIsub ht) x hxV) (fun t ht => hHd t (hIsub ht) x hxV)
      ?_ ?_ ?_ ?_ ?_
    · refine ⟨by simpa using (hgoal 1 ⟨zero_le_one, le_rfl⟩).1, fun t ht => ?_⟩
      rcases ht.1.eq_or_lt with rfl | hpos
      · simp [iteratedFDeriv_const_of_ne k.succ_ne_zero]
      · have := (hgoal t ht).2
        rw [hh_norm t ht] at this
        exact le_of_mul_le_mul_left (this.trans_eq (by ring)) hpos
    · simp [iteratedFDeriv_const_of_ne k.succ_ne_zero]
    · simp [iteratedFDeriv_const_of_ne k.succ_ne_zero]
    · simp [h.fderiv_metric_zero (h.zero_mem hx), iteratedFDeriv_const_of_ne k.succ_ne_zero]
    · intro t ht
      rw [hh_norm t ht]
      refine (hKh g U h J x hx t ht).trans ?_
      have : 0 ≤ t := ht.1
      gcongr <;> exact (le_max_left _ _).trans (le_max_right _ _)
    · intro t ht
      rw [hh_norm t ht]
      calc _ = t * (t * ‖iteratedFDeriv ℝ (k + 1) (fun z => fderiv ℝ g (t • z) z) x‖) := by ring
        _ ≤ t * (Ku * (t ^ 2 * (1 + ‖iteratedFDeriv ℝ (k + 1) (fun z => g (t • z)) x‖) +
            ‖iteratedFDeriv ℝ (k + 1) (fun z => radialOp g (t • z)) x‖)) :=
          mul_le_mul_of_nonneg_left (hKu g U h J x hx t ht) ht.1
        _ = Ku * (t ^ 3 * (1 + ‖iteratedFDeriv ℝ (k + 1) (fun z => g (t • z)) x‖) +
            t * ‖iteratedFDeriv ℝ (k + 1) (fun z => radialOp g (t • z)) x‖) := by ring
        _ ≤ _ := by
            have : 0 ≤ t := ht.1
            gcongr
            exact (le_max_right _ _).trans (le_max_right _ _)
  have hple : ∀ x ∈ U, ∀ d : ℝ, 0 ≤ d →
      d * (1 + ‖iteratedFDeriv ℝ (k + 1) g x‖) ≤ d * (1 + b) := fun x hx d hd => by
    gcongr
    exact (main x hx).1
  refine ⟨fun y hy i hi => ?_, fun y hy i hi => ?_, fun m y hy i hi => ?_,
    fun y hy t ht i hi => ?_⟩ <;> rcases Nat.le_succ_iff.1 hi with hi | rfl
  · exact (J.metric y hy i hi).trans (le_max_left _ _)
  · exact (main y hy).1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (J.inverse y hy i hi).trans (le_max_left _ _)
  · refine ((htop g U h J y hy).1.trans ((mul_le_mul_of_nonneg_right (le_abs_self c₁)
      (by positivity)).trans (hple y hy _ (abs_nonneg _)))).trans ?_
    exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (J.curv m y hy i hi).trans (le_max_left _ _)
  · exact (((htop g U h J y hy).2 m).trans ((mul_le_mul_of_nonneg_right (le_abs_self (a₁ m))
      (by positivity)).trans (hple y hy _ (abs_nonneg _)))).trans (le_max_right _ _)
  · exact (J.radial y hy t ht i hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t))
  · exact ((main y hy).2 t ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg t))

/-- The bounds of all orders. -/
theorem exists_jetBounds (n k : ℕ) (r : ℝ) (C : ℕ → ℝ) :
    ∃ (c : ℝ) (a : ℕ → ℝ), ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
      (U : Set (Space n)), IsBoundedNormalMetricOn g U r C → HasJetBounds g U k c a := by
  induction k with
  | zero =>
    refine ⟨2 * n + 2, fun m => 2 ^ (4 + m) * √(C m), fun g U h => ⟨?_, ?_, ?_, ?_⟩⟩
    · intro y hy i hi
      obtain rfl := Nat.le_zero.1 hi
      rw [norm_iteratedFDeriv_zero]
      have := norm_le_norm_add_norm_sub' (g y) (g 0)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith [h.norm_at_zero_le, h.norm_sub_le y hy]
    · intro y hy i hi
      obtain rfl := Nat.le_zero.1 hi
      rw [norm_iteratedFDeriv_zero]
      refine (norm_ginvVal_le h.toIsMetricOn hy fun v =>
        (h.le_apply_of_norm_sub_le (h.norm_sub_le y hy) v).1).trans ?_
      linarith
    · intro m y hy i hi
      obtain rfl := Nat.le_zero.1 hi
      rw [norm_iteratedFDeriv_zero]
      exact (norm_rmJet_le h.toIsMetricOn hy
        (fun v => (h.le_apply_of_norm_sub_le (h.norm_sub_le y hy) v).2) m).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.derivSq_le m y hy)) (by positivity))
    · intro y hy t ht i hi
      obtain rfl := Nat.le_zero.1 hi
      rw [norm_iteratedFDeriv_zero]
      refine (h.norm_radialOp_le y hy t ht).trans (le_mul_of_one_le_left (sq_nonneg t) ?_)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  | succ k ih =>
    obtain ⟨c, a, hJ⟩ := ih
    obtain ⟨c', a', h'⟩ := exists_jetBounds_succ n k r C c a
    exact ⟨c', a', fun g U h => h' g U h (hJ g U h)⟩

/-- **Bounded geometry in normal coordinates.** There is a constant `c₀` of the dimension such
that, if `|∇^m Rm|² ≤ C m` on a domain of normal coordinates of radius `r` and `C 0 · r⁴ ≤ c₀`,
then `|v|² / 2 ≤ g (v, v) ≤ 2 |v|²` there and the derivatives of every order of `g` and of `g⁻¹`
are bounded by constants depending only on the dimension, `r`, `C` and the order. -/
theorem exists_iteratedFDeriv_normal_le (n : ℕ) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ (r : ℝ) (C : ℕ → ℝ), C 0 * r ^ 4 ≤ c₀ → ∃ c : ℕ → ℝ,
      ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n)),
        IsNormalMetricOn g U → U ⊆ Metric.closedBall 0 r →
        (∀ m, ∀ y ∈ U, derivSq g m y ≤ C m) → ∀ y ∈ U,
          (∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ g y v v ∧ g y v v ≤ 2 * ‖v‖ ^ 2) ∧
          ∀ k, ‖iteratedFDeriv ℝ k g y‖ ≤ c k ∧ ‖iteratedFDeriv ℝ k (ginvVal g) y‖ ≤ c k := by
  obtain ⟨c₀, hc₀, hell⟩ := exists_norm_sub_le n
  refine ⟨c₀, hc₀, fun r C hC => ?_⟩
  choose c a hJ using fun k => exists_jetBounds n k r C
  refine ⟨c, fun g U hN hU hR y hy => ?_⟩
  have he := hell g U r (C 0) hN hU (hR 0) hC
  have hB : IsBoundedNormalMetricOn g U r C :=
    ⟨hN, hU, hR, fun z hz => (he z hz).1.trans (by norm_num), fun z hz => (he z hz).2⟩
  refine ⟨hN.le_apply_of_norm_sub_le (hB.norm_sub_le y hy), fun k => ?_⟩
  exact ⟨(hJ k g U hB).metric y hy k le_rfl, (hJ k g U hB).inverse y hy k le_rfl⟩

end Coord

end Riemannian
