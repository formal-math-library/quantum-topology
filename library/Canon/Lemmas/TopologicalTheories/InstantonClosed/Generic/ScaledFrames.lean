/-
Paths of frames scaled in time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyInverse
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.HomotopicFrame
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationDescent

/-!
# Scaled paths of frames

Multiplying the matrices of a path of frames by a positive function of the time, equal to one
outside `[0, 1]`, gives a path joined to it.  The equation of interpolating data on the scaled
path is that on the given one sped up by the function, and the form of the equation in the
components of the first frame pairs with itself to a fixed multiple of the square mean at least.

## Main results

* `FarTopology.InstantonClosed.exists_joined_scaled`: the scaled path.
* `FarTopology.InstantonClosed.matForm_symm_cofactor_of_scaled`: its inverse metric.
* `FarTopology.InstantonClosed.continuationField_of_scaled`: the field on the scaled path.
* `FarTopology.InstantonClosed.exists_metric_lower`: the pairing is bounded below.
* `FarTopology.InstantonClosed.exists_metric_upper`: the inverse metrics are bounded.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- **Scaled paths of frames** are joined to the given path. -/
theorem exists_joined_scaled {F : ℝ → OrientedFrame o}
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 a b)
    (hleft : ∀ t ≤ 0, F t = e) (hright : ∀ t, 1 ≤ t → F t = e') {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hpos : ∀ t, 0 < μ t) (hout : ∀ t, t ≤ 0 ∨ 1 ≤ t → μ t = 1) :
    ∃ G : ℝ → OrientedFrame o,
      (∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × M => e.transition (G p.1) p.2 a b) ∧
      (∀ t ≤ 0, G t = e) ∧ (∀ t, 1 ≤ t → G t = e') ∧ AreFramesJoined e e' G F ∧
      ∀ t x, e.transition (G t) x = μ t • e.transition (F t) x := by
  set ν : ℝ × ℝ → ℝ := fun p =>
    Real.smoothTransition p.1 + (1 - Real.smoothTransition p.1) * μ p.2
  have hν : ContDiff ℝ ∞ ν := (Real.smoothTransition.contDiff.comp contDiff_fst).add
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hμ.comp contDiff_snd))
  have hνpos : ∀ p, 0 < ν p := fun p => by
    have h0 := Real.smoothTransition.nonneg p.1
    rcases (Real.smoothTransition.le_one p.1).lt_or_eq with h1 | h1
    · exact add_pos_of_nonneg_of_pos h0 (mul_pos (sub_pos.2 h1) (hpos _))
    · simp [ν, h1]
  have hS : ∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => (ν p.1 • e.transition (F p.1.2) p.2) a b := fun a b => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hm : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : (ℝ × ℝ) × M => (q.1.2, q.2) :=
      (contDiff_snd.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd
    have hν' : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun q : (ℝ × ℝ) × M => ν q.1 := hν.comp_contMDiff contMDiff_fst
    have hT : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun q : (ℝ × ℝ) × M => e.transition (F q.1.2) q.2 a b :=
      by
      have key : ∀ {u : ℝ × M → ℝ}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ u →
          ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : (ℝ × ℝ) × M => u (q.1.2, q.2) :=
        fun hu => hu.comp hm
      exact key (hF a b)
    exact contDiff_mul.comp_contMDiff (hν'.prodMk_space hT)
  have hex : ∀ p : ℝ × ℝ, ∃ g : OrientedFrame o,
      e.transition g = fun x => ν p • e.transition (F p.2) x := fun p =>
    exists_orientedFrame_transition e
      (fun a b => (hS a b).comp (contMDiff_const.prodMk contMDiff_id)) fun x => by
      rw [Matrix.det_smul]
      exact mul_pos (pow_pos (hνpos p) _) (det_transition_pos e (F p.2) x)
  choose g hg using hex
  have hone : ∀ p, ν p = 1 → g p = F p.2 := fun p hp =>
    eq_of_transition_eq (by rw [hg p]; funext x; rw [hp, one_smul])
  have hν0 : ∀ t, ν (0, t) = μ t := fun t => by simp [ν]
  have hνout : ∀ r t, t ≤ 0 ∨ 1 ≤ t → ν (r, t) = 1 := fun r t h => by simp [ν, hout t h]
  refine ⟨fun t => g (0, t), fun a b => ?_,
    fun t ht => (hone _ (hνout 0 t (.inl ht))).trans (hleft t ht),
    fun t ht => (hone _ (hνout 0 t (.inr ht))).trans (hright t ht),
    ⟨fun r t => g (r, t), fun a b => ?_, fun r hr => funext fun t => ?_, fun r hr => funext fun t =>
      hone _ (by simp [ν, Real.smoothTransition.one_of_one_le hr]),
      fun r t ht => (hone _ (hνout r t (.inl ht))).trans (hleft t ht),
      fun r t ht => (hone _ (hνout r t (.inr ht))).trans (hright t ht)⟩, fun t x => ?_⟩
  · simp only [hg]
    exact (hS a b).comp (ContMDiff.prodMk
      (f := fun q : ℝ × M => ((0 : ℝ), q.1)) (g := Prod.snd)
      ((contDiff_const.prodMk contDiff_id).comp_contMDiff contMDiff_fst) contMDiff_snd)
  · simp only [Prod.mk.eta, hg]
    exact hS a b
  · refine eq_of_transition_eq (e := e) ?_
    rw [hg, hg, hν0, show ν (r, t) = μ t by simp [ν, Real.smoothTransition.zero_of_nonpos hr]]
  · rw [hg, hν0]

/-- **The inverse metric of a scaled path of frames** is that of the path, scaled. -/
theorem matForm_symm_cofactor_of_scaled {F G : ℝ → OrientedFrame o} {μ : ℝ → ℝ}
    (hμ : ∀ t, 0 < μ t) (hG : ∀ t x, e.transition (G t) x = μ t • e.transition (F t) x) (t : ℝ)
    (Z : Form M) : matForm (symmMatrix e G t) (matForm (cofactorField e (G t)) Z) =
      μ t • matForm (symmMatrix e F t) (matForm (cofactorField e (F t)) Z) := by
  have hsymm : ∀ x, symmMatrix e G t x = (μ t)⁻¹ • symmMatrix e F t x := fun x => by
    simp only [symmMatrix, ← inv_transition e, hG]
    exact Matrix.inv_smul' (e.transition (F t) x) (Units.mk0 (μ t) (hμ t).ne')
      (det_transition_pos e (F t) x).ne'.isUnit
  have hcof : ∀ x, cofactorField e (G t) x = μ t ^ 2 • cofactorField e (F t) x := fun x => by
    ext a b
    simp only [Matrix.smul_apply, cofactorField_apply, hG, smul_eq_mul]
    ring
  funext a x
  simp only [matForm, hsymm, hcof, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  field_simp [(hμ t).ne']

variable [MeasurableSpace M] [BorelSpace M]
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **The field on a scaled path of frames** is that on the path, sped up. -/
theorem continuationField_of_scaled (H K : Homotopy P π P' π') {μ : ℝ → ℝ} (hμ : ∀ t, 0 < μ t)
    (hG : ∀ t x, e.transition (K.frame t) x = μ t • e.transition (H.frame t) x) (t : ℝ)
    (B : Form M) : continuationField K t B = μ t • matForm (symmMatrix e H.frame t)
      (matForm (cofactorField e (H.frame t)) (starCurvature e B + K.baseGradient t B)) := by
  rw [continuationField, matForm_symm_cofactor_of_scaled hμ hG]

/-- **The pairing of the field is bounded below** by the square mean, for all times. -/
theorem exists_metric_lower [T2Space M] [CompactSpace M] (H : Homotopy P π P' π') :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (t : ℝ) (Z : Form M), (∀ a, Continuous (Z a)) →
      κ * l2Inner e Z Z ≤
        l2Inner e Z
          (matForm (symmMatrix e H.frame t) (matForm (cofactorField e (H.frame t)) Z)) := by
  obtain ⟨C, hC, hF⟩ := exists_isFramePathBounded_homotopy H
  set D : ℝ := 9 * C ^ 2 + 1
  set E : ℝ := 6 * C ^ 3 + 1
  refine ⟨(D * E)⁻¹, by positivity, fun t Z hZ => ?_⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set T := pathMatrix e H.frame t
  set w := matForm (cofactorField e (H.frame t)) Z
  set v := matForm (symmMatrix e H.frame t) w
  have hwc : ∀ a, Continuous (w a) := fun a => continuous_finsetSum _ fun b _ => by
    refine Continuous.smul (f := fun x => cofactorField e (H.frame t) x a b) ?_ (hZ b)
    simp only [cofactorField_apply]
    exact ((((contMDiff_transition e _ _ _).continuous).mul
      (contMDiff_transition e _ _ _).continuous).sub
        ((contMDiff_transition e _ _ _).continuous.mul (contMDiff_transition e _ _ _).continuous))
  have hvc : ∀ a, Continuous (v a) := fun a => continuous_finsetSum _ fun b _ =>
    ((contMDiff_transition (H.frame t) e a b).continuous).smul (hwc b)
  have hpt : ∀ x, (D * E)⁻¹ * (∑ a, ⟪Z a x, Z a x⟫) ≤ ∑ a, ⟪Z a x, v a x⟫ := fun x => by
    have hdet := det_transition_pos e (H.frame t) x
    have hTv : matForm T v = w := matForm_transition_symm (H.frame t) e w
    have hid := sum_inner_matForm_cofactor (T := T) v Z x hdet.ne'
    rw [show matForm (fun y => (T y).det • (T y)ᵀ⁻¹) Z = matForm T v from hTv.symm] at hid
    have hd : (T x).det ≤ E := by
      have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := T x)
        fun a b => (hF.entries t x a b).1
      norm_num [E, Nat.factorial] at h ⊢
      linarith [le_abs_self (T x).det]
    have hZw : velocityDensity Z x ≤ D * velocityDensity w x := by
      conv_lhs => rw [← matForm_cofactorField_symm e (H.frame t) Z]
      exact (velocityDensity_matForm_le (fun a b => (hF.entries t x a b).2.2.2.1) _).trans
        (mul_le_mul_of_nonneg_right (by simp [D]) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simp only [velocityDensity, ← real_inner_self_eq_norm_sq] at hZw
    rw [hTv] at hid
    simp only [real_inner_comm (Z _ x)] at hid ⊢
    rw [hid] at hZw
    rw [inv_mul_le_iff₀ (by positivity), mul_assoc]
    refine hZw.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine mul_le_mul_of_nonneg_right hd (nonneg_of_mul_nonneg_right ?_ hdet)
    rw [← hid]
    exact Finset.sum_nonneg fun a _ => real_inner_self_nonneg
  refine le_of_eq_of_le (integral_const_mul _ _).symm ?_
  exact integral_mono ((integrable_inner_forms e hZ hZ).const_mul _)
    (integrable_inner_forms e hZ hvc) hpt

/-- **The inverse metrics of a path of frames are bounded** in square mean, for all times. -/
theorem exists_metric_upper [T2Space M] [CompactSpace M] (H : Homotopy P π P' π') :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ (t : ℝ) (Z : Form M), (∀ a, Continuous (Z a)) →
      l2Inner e (matForm (symmMatrix e H.frame t) (matForm (cofactorField e (H.frame t)) Z))
        (matForm (symmMatrix e H.frame t) (matForm (cofactorField e (H.frame t)) Z)) ≤
          X * l2Inner e Z Z := by
  obtain ⟨C, hC, hF⟩ := exists_isFramePathBounded_homotopy H
  refine ⟨(9 * C ^ 2) ^ 2, sq_nonneg _, fun t Z hZ => ?_⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hcont : ∀ {T : M → Matrix (Fin 3) (Fin 3) ℝ}, (∀ a b, Continuous fun x => T x a b) →
      ∀ {Y : Form M}, (∀ a, Continuous (Y a)) → ∀ a, Continuous (matForm T Y a) :=
    fun hT _ hY a => continuous_finsetSum _ fun b _ => (hT a b).smul (hY b)
  have hW := hcont (fun a b => (contMDiff_transition (H.frame t) e a b).continuous)
    (hcont (T := cofactorField e (H.frame t)) (fun a b => by
      simp only [cofactorField_apply]
      exact ((contMDiff_transition e _ _ _).continuous.mul
        (contMDiff_transition e _ _ _).continuous).sub
          ((contMDiff_transition e _ _ _).continuous.mul
            (contMDiff_transition e _ _ _).continuous)) hZ)
  simp only [l2Inner, real_inner_self_eq_norm_sq]
  rw [← integral_const_mul]
  refine integral_mono ((continuous_finsetSum _ fun a _ => ((hW a).norm.pow 2))
    |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((continuous_finsetSum _ fun a _ => ((hZ a).norm.pow 2))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _) fun x => ?_
  refine (velocityDensity_matForm_le (fun a b => (hF.entries t x a b).2.1) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (velocityDensity_matForm_le
    (fun a b => (hF.entries t x a b).2.2.1) _) (by positivity)).trans_eq ?_
  simp only [velocityDensity]
  ring

end FarTopology.InstantonClosed

end
