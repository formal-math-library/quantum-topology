import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Band
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ArcPath

/-!
# The rates on the levels of the cups and caps

A level below the band of the letters between two cups is crossed by the strands of the outer cups
alone, at the nested real points of their circles. So the rates of the pairs there are the KZ form
of these points on their velocity; likewise above the band, the strands labelled by their positions
at the top.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.stagePlace`: the places of the outer cups on a level.
* `Canon.Kontsevich.ClosedBraid.stageConfig`: their points on a level.

## Main results

* `IsSmall.sum_pairRate_stage_bottom`, `IsSmall.sum_pairRate_stage_top`: the rates as KZ forms.
* `value_modelCurves`: the critical values are the radii and their negatives.
-/

noncomputable section

open Set Function Filter Topology

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree

variable {n k : ℕ} {w : BraidWord n} {ε : ℝ}

/-- The places of the `k` outer cups, from left to right. -/
def stagePlace (hk : k ≤ n) (a : Fin (2 * k)) : Fin (n + n) :=
  if h : (a : ℕ) < k then leftStrand ⟨a, h.trans_le hk⟩
  else rightStrand ⟨2 * k - 1 - a, lt_of_lt_of_le (by omega) hk⟩

/-- The points of the `k` outer circles on a level, from left to right. -/
def stageConfig (hk : k ≤ n) (ε t : ℝ) (a : Fin (2 * k)) : ℝ :=
  levelConfig n ε t (stagePlace hk a)

/-- The places are different. -/
theorem stagePlace_injective (hk : k ≤ n) : Injective (stagePlace hk) := by
  intro a b h
  unfold stagePlace at h
  split_ifs at h with ha hb hb <;>
    simp only [leftStrand, rightStrand, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h <;>
    exact Fin.ext (by omega)

/-- The outer places are those of positions below `k`. -/
theorem mem_range_stagePlace (hk : k ≤ n) (q : Fin n) :
    (leftStrand q ∈ range (stagePlace hk) ↔ (q : ℕ) < k) ∧
      (rightStrand q ∈ range (stagePlace hk) ↔ (q : ℕ) < k) := by
  constructor
  · refine ⟨?_, fun hq => ⟨⟨q, by omega⟩, by simp [stagePlace, hq]⟩⟩
    rintro ⟨a, ha⟩
    unfold stagePlace at ha
    split_ifs at ha with h <;>
      simp only [leftStrand, rightStrand, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at ha <;>
      omega
  · refine ⟨?_, fun hq => ⟨⟨2 * k - 1 - q, by omega⟩, ?_⟩⟩
    · rintro ⟨a, ha⟩
      unfold stagePlace at ha
      split_ifs at ha with h <;>
        simp only [leftStrand, rightStrand, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at ha <;>
        omega
    · rw [stagePlace, dif_neg (show ¬(2 * k - 1 - (q : ℕ) < k) by omega)]
      exact congrArg _ (Fin.ext (show 2 * k - 1 - (2 * k - 1 - (q : ℕ)) = q by omega))

/-- The circle of an outer place reaches beyond the level. -/
theorem sq_lt_stage {t : ℝ} (ht : ∀ q : Fin n, (q : ℕ) < k → |t| < radius ε q)
    (q : Fin n) (hq : (q : ℕ) < k) : 0 < radius ε q ^ 2 - t ^ 2 := by
  have := pow_lt_pow_left₀ (ht q hq) (abs_nonneg t) two_ne_zero
  rw [sq_abs] at this
  linarith

/-- The points of the outer circles increase. -/
theorem stageConfig_mem (hε : 0 < ε) (hk : k ≤ n) {t : ℝ}
    (ht : ∀ q : Fin n, (q : ℕ) < k → |t| < radius ε q) :
    stageConfig hk ε t ∈ orderedConfigs (2 * k) := by
  have hlt : ∀ {p q : Fin n}, (q : ℕ) < k → p < q →
      √(radius ε q ^ 2 - t ^ 2) < √(radius ε p ^ 2 - t ^ 2) := fun {p q} hq h =>
    Real.sqrt_lt_sqrt (sq_lt_stage ht q hq).le (sub_lt_sub_right
      (pow_lt_pow_left₀ (radius_strictAnti hε h) (radius_pos ε q).le two_ne_zero) _)
  intro a b hab
  have hab' : (a : ℕ) < b := hab
  simp only [stageConfig, stagePlace]
  split_ifs with ha hb hb
  · simp only [levelConfig, leftStrand, Fin.addCases_left]
    exact neg_lt_neg (hlt hb hab')
  · simp only [levelConfig, leftStrand, rightStrand, Fin.addCases_left, Fin.addCases_right]
    refine lt_trans (neg_neg_of_pos (Real.sqrt_pos.2 (sq_lt_stage ht _ ha)))
      (Real.sqrt_pos.2 (sq_lt_stage ht _ ?_))
    show 2 * k - 1 - (b : ℕ) < k
    omega
  · omega
  · simp only [levelConfig, rightStrand, Fin.addCases_right]
    refine hlt ?_ ?_
    · show 2 * k - 1 - (a : ℕ) < k
      omega
    · show 2 * k - 1 - (b : ℕ) < 2 * k - 1 - (a : ℕ)
      omega

/-- The points of the outer circles depend differentiably on the level. -/
theorem differentiableAt_stageConfig (hk : k ≤ n) {t : ℝ}
    (ht : ∀ q : Fin n, (q : ℕ) < k → |t| < radius ε q) :
    DifferentiableAt ℝ (stageConfig hk ε) t := by
  refine differentiableAt_pi.2 fun a => ?_
  have hsq : ∀ q : Fin n, (q : ℕ) < k →
      DifferentiableAt ℝ (fun u => √(radius ε q ^ 2 - u ^ 2)) t := fun q hq =>
    ((differentiableAt_id.pow 2).const_sub _).sqrt (sq_lt_stage ht q hq).ne'
  simp only [stageConfig, stagePlace]
  split_ifs with ha
  · simp only [levelConfig, leftStrand, Fin.addCases_left]
    exact (hsq _ ha).neg
  · simp only [levelConfig, rightStrand, Fin.addCases_right]
    exact hsq _ (show 2 * k - 1 - (a : ℕ) < k by omega)

/-- The velocity of the points of the outer circles. -/
theorem hasDerivAt_stageConfig (hk : k ≤ n) {t : ℝ}
    (ht : ∀ q : Fin n, (q : ℕ) < k → |t| < radius ε q) :
    HasDerivAt (stageConfig hk ε) (deriv (stageConfig hk ε) t) t :=
  (differentiableAt_stageConfig hk ht).hasDerivAt

/-- The critical values are the radii and their negatives. -/
theorem value_modelCurves (v : (modelMesh w).Arc) :
    ∃ q : Fin n, (modelMesh w).value (modelCurves w ε) v = radius ε q ∨
      (modelMesh w).value (modelCurves w ε) v = -radius ε q := by
  obtain ⟨a, rfl⟩ := (strandArc w).surjective v
  induction a using Fin.addCases with
  | left q =>
    exact ⟨q, Or.inl (by rw [show Fin.castAdd n q = leftStrand q from rfl, strandArc_leftStrand,
      Mesh.value, (height_ends_leftArc q).1])⟩
  | right p =>
    exact ⟨p, Or.inr (by rw [show Fin.natAdd n p = rightStrand p from rfl, strandArc_rightStrand,
      Mesh.value, (height_ends_rightArc p).1])⟩

variable {m : ℕ}

/-- The rates at a level crossed only by the arcs of `e ∘ stagePlace`, at whose points these arcs
are on a set with a unique tangent. -/
theorem IsSmall.sum_pairRate_stage (h : IsSmall w ε) (hk : k ≤ n)
    (e : Fin (n + n) ≃ (modelMesh w).Arc) (c : ℂ) {t : ℝ}
    (hpres : ∀ a, t ∈ Ioo ((modelMesh w).bottom (modelCurves w ε) (e a))
      ((modelMesh w).top (modelCurves w ε) (e a)) ↔ a ∈ range (stagePlace hk))
    (hr : ∀ q : Fin n, (q : ℕ) < k → |t| < radius ε q) {s : Set ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hts : t ∈ s)
    (hpos : ∀ a, ∀ᶠ u in 𝓝[s] t, positionAt (modelCurves w ε)
      ((modelMesh w).arcPoint (modelCurves w ε) (e (stagePlace hk a)) u) =
        ((stageConfig hk ε u a : ℝ) : ℂ)) :
    ∑ r, (c * (modelMesh w).pairRate (modelCurves w ε) r t) •
        ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).op r =
      configForm (fun a b => (modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m e
        c (stagePlace hk a) (stagePlace hk b)) (stageConfig hk ε t)
        (deriv (stageConfig hk ε) t) := by
  have hx := hasDerivAt_stageConfig hk hr
  have hval : ∀ a, positionAt (modelCurves w ε)
      ((modelMesh w).arcPoint (modelCurves w ε) (e (stagePlace hk a)) t) =
        ((stageConfig hk ε t a : ℝ) : ℂ) := fun a => (hpos a).self_of_nhdsWithin hts
  have hder : ∀ a, deriv (fun u => positionAt (modelCurves w ε)
      ((modelMesh w).arcPoint (modelCurves w ε) (e (stagePlace hk a)) u)) t =
        ((deriv (stageConfig hk ε) t a : ℝ) : ℂ) := fun a => by
    have h₁ := h.isCriticalMesh.hasDerivAt_positionAt_arcPoint
      ((hpres (stagePlace hk a)).2 (mem_range_self a))
    have h₂ := ((hasDerivAt_pi.1 hx a).ofReal_comp).hasDerivWithinAt (s := s)
    rw [h₁.deriv]
    exact hs.eq_deriv s h₁.hasDerivWithinAt (h₂.congr_of_eventuallyEq (hpos a) (hval a))
  rw [h.isCriticalMesh.sum_pairRate_smul_op_range (c := c) (f := e ∘ stagePlace hk)
      (e.injective.comp (stagePlace_injective hk)) (fun b => by
        obtain ⟨a, rfl⟩ := e.surjective b
        rw [hpres, range_comp, e.injective.mem_set_image]),
    configForm_apply, ← Complex.coe_smul]
  norm_num
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hder, hder, hval, hval, dlogSub, ← Complex.coe_smul, Mesh.scaledFamily]
  push_cast
  rfl

/-- Between two cups below the band the rates are the KZ form of the outer circles. -/
theorem IsSmall.sum_pairRate_stage_bottom (h : IsSmall w ε) (hk : k ≤ n) (c : ℂ) {t : ℝ}
    (ht : t ≤ -(3 / 4)) (hin : ∀ q : Fin n, (q : ℕ) < k → -radius ε q < t)
    (hout : ∀ q : Fin n, k ≤ (q : ℕ) → t < -radius ε q) :
    ∑ r, (c * (modelMesh w).pairRate (modelCurves w ε) r t) •
        ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).op r =
      configForm (fun a b => (modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m
        (strandArc w) c (stagePlace hk a) (stagePlace hk b)) (stageConfig hk ε t)
        (deriv (stageConfig hk ε) t) := by
  have hnn : ∀ q : Fin n, (q : ℕ) < k ↔ -radius ε q < t := fun q =>
    ⟨hin q, fun hq => lt_of_not_ge fun hkq => absurd (hout q hkq) hq.not_gt⟩
  refine h.sum_pairRate_stage hk (strandArc w) c (fun a => ?_)
    (fun q hq => abs_lt.2 ⟨hin q hq, by linarith [h.lt_radius q]⟩)
    (uniqueDiffWithinAt_Iic t) self_mem_Iic fun a => ?_
  · induction a using Fin.addCases with
    | left q =>
      rw [show Fin.castAdd n q = leftStrand q from rfl, strandArc_leftStrand,
        (levels_leftArc q).1, (levels_leftArc q).2, (mem_range_stagePlace hk q).1, hnn, mem_Ioo]
      exact and_iff_left (by linarith [h.lt_radius q])
    | right p =>
      rw [show Fin.natAdd n p = rightStrand p from rfl, strandArc_rightStrand,
        (levels_rightArc p).1, (levels_rightArc p).2, (mem_range_stagePlace hk p).2, hnn, mem_Ioo]
      exact and_iff_left (by linarith [h.lt_radius ((BraidWord.track w).perm p)])
  · simp only [stageConfig, stagePlace]
    split_ifs with ha
    · filter_upwards [Ioc_mem_nhdsLE (hin ⟨a, ha.trans_le hk⟩ ha)] with u hu
      rw [strandArc_leftStrand, h.position_leftArc _
        ⟨hu.1.le, by linarith [hu.2, h.lt_radius ⟨a, ha.trans_le hk⟩]⟩]
      simp only [levelConfig, leftStrand, Fin.addCases_left]
    · filter_upwards [Ioc_mem_nhdsLE (hin ⟨2 * k - 1 - a, lt_of_lt_of_le (by omega) hk⟩
        (show 2 * k - 1 - (a : ℕ) < k by omega))] with u hu
      rw [strandArc_rightStrand, h.position_rightArc_of_le _ hu.1.le (hu.2.trans ht)]
      simp only [levelConfig, rightStrand, Fin.addCases_right]

/-- Between two caps above the band the rates are the KZ form of the outer circles, the right
strands labelled by their positions at the top. -/
theorem IsSmall.sum_pairRate_stage_top (h : IsSmall w ε) (hk : k ≤ n) (c : ℂ) {t : ℝ}
    (ht : 3 / 4 ≤ t) (hin : ∀ q : Fin n, (q : ℕ) < k → t < radius ε q)
    (hout : ∀ q : Fin n, k ≤ (q : ℕ) → radius ε q < t) :
    ∑ r, (c * (modelMesh w).pairRate (modelCurves w ε) r t) •
        ((modelMesh w).pairMap ((modelMesh w).GoesUp (modelCurves w ε)) m).op r =
      configForm (fun a b => permFamily (BraidGroup.toPerm (BraidGroup.ofWord w))
        ((modelMesh w).scaledFamily ((modelMesh w).GoesUp (modelCurves w ε)) m (strandArc w) c)
        (stagePlace hk a) (stagePlace hk b)) (stageConfig hk ε t)
        (deriv (stageConfig hk ε) t) := by
  set π := BraidGroup.toPerm (BraidGroup.ofWord w)
  have hπ : ∀ p : Fin n, (BraidWord.track w).perm (π p) = p := fun p =>
    (BraidGroup.toPerm (BraidGroup.ofWord w)).symm_apply_apply p
  have hnn : ∀ q : Fin n, (q : ℕ) < k ↔ t < radius ε q := fun q =>
    ⟨hin q, fun hq => lt_of_not_ge fun hkq => absurd (hout q hkq) hq.not_gt⟩
  refine h.sum_pairRate_stage hk ((rightPerm π).trans (strandArc w)) c (fun a => ?_)
    (fun q hq => abs_lt.2 ⟨by linarith [h.lt_radius q], hin q hq⟩)
    (uniqueDiffWithinAt_Ici t) self_mem_Ici fun a => ?_
  · induction a using Fin.addCases with
    | left q =>
      rw [Equiv.trans_apply, show Fin.castAdd n q = leftStrand q from rfl, rightPerm_leftStrand,
        strandArc_leftStrand, (levels_leftArc q).1, (levels_leftArc q).2,
        (mem_range_stagePlace hk q).1, hnn, mem_Ioo]
      exact and_iff_right (by linarith [h.lt_radius q])
    | right p =>
      rw [Equiv.trans_apply, show Fin.natAdd n p = rightStrand p from rfl, rightPerm_rightStrand,
        strandArc_rightStrand, (levels_rightArc _).1, (levels_rightArc _).2, hπ,
        (mem_range_stagePlace hk p).2, hnn, mem_Ioo]
      exact and_iff_right (by linarith [h.lt_radius (π p)])
  · simp only [stageConfig, stagePlace, Equiv.trans_apply]
    split_ifs with ha
    · filter_upwards [Ico_mem_nhdsGE (hin ⟨a, ha.trans_le hk⟩ ha)] with u hu
      rw [rightPerm_leftStrand, strandArc_leftStrand, h.position_leftArc _
        ⟨by linarith [hu.1, h.lt_radius ⟨a, ha.trans_le hk⟩], hu.2.le⟩]
      simp only [levelConfig, leftStrand, Fin.addCases_left]
    · filter_upwards [Ico_mem_nhdsGE (hin ⟨2 * k - 1 - a, lt_of_lt_of_le (by omega) hk⟩
        (show 2 * k - 1 - (a : ℕ) < k by omega))] with u hu
      rw [rightPerm_rightStrand, strandArc_rightStrand,
        h.position_rightArc_of_ge _ (ht.trans hu.1) (by rw [hπ]; exact hu.2.le), hπ]
      simp only [levelConfig, rightStrand, Fin.addCases_right]

end Canon.Kontsevich.ClosedBraid
