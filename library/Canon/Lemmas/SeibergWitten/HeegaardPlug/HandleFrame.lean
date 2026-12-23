/-
A frame of three-space that is flat near a ray and makes a neck far away.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GivenLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckFrame

/-!
# The frame of a handle

The two-form of a handle has one zero. We give a frame that fits to it off a ball, is the standard
one near a ray from the zero, and makes the lines far away a neck.

## Main results

* `SeibergWitten.HeegaardPlug.exists_handleFrame`: the frame.
-/

open Complex Filter Manifold Matrix Metric Module Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The distance of a point from the origin. -/
theorem norm_spacePoint_sq (q : ℂ × ℝ) : ‖spacePoint q‖ ^ 2 = ‖q.1‖ ^ 2 + q.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← normSq_eq_norm_sq, normSq_apply]
  simp [spacePoint, sq]

/-- Near the ray the two-form is flat, and far away it is that of a flat zero. So there is a frame
that fits to it off a compact set, with the standard frame at the ray and a neck far away. -/
theorem exists_handleFrame {l : ℝ} (hl : 2 < l)
    {α : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ} {ρ : ℝ} (hα : IsSmoothForm (𝓡 3) α)
    (hu : ∀ p j, extDeriv (𝓡 3) α p ![EuclideanSpace.single (j + 1) (1 : ℝ),
      EuclideanSpace.single (j + 2) (1 : ℝ)] = u p j)
    (h1 : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 ∈ Ioo (l - 1) (l + 2) → |p 1| < 1 → |p 2| < 1 →
      u p = ![1, 0, 0])
    (h0 : ∀ p, u p = 0 → p = 0) (hρ : ∀ p, ρ ≤ ‖p‖ → u p = ![p 0 / 2, p 1 / 2, -p 2])
    {w : ℝ} (hw : 0 < w) {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr0 : ∀ t, 0 < r t) :
    ∃ (e : Fin 3 → (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p)
      (η : (p : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ) (R : ℝ),
      IsPositiveFrame (Manifold.Orientation.euclidean 3) e ∧ ρ ≤ R ∧ l + 1 ≤ R ∧
      (∀ q ∈ rayDomain (l + 1) (1 / 2), ∀ k, e k (spacePoint q) = EuclideanSpace.single k (1 : ℝ)) ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), l - 1 / 2 < p 0 ∨ R ≤ ‖p‖ → IsUnitAt α η e p) ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), R ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 →
        let s (p : EuclideanSpace ℝ (Fin 3)) : ℝ := r (Real.log (√(p 0 ^ 2 + p 1 ^ 2) / R))
        HasSameLengths e (neckFrame w s) p ∧ IsUnitAt α η (neckFrame w s) p ∧
          (fun k => η p fun _ => neckFrame w s k p) = ![0, 0, 1] := by
  have hp (k : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k :=
    contDiff_euclidean.1 contDiff_id k
  have hn (p : EuclideanSpace ℝ (Fin 3)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  obtain ⟨L, hρL, hL⟩ : ∃ L, ρ ≤ L ∧ l + 6 ≤ L := ⟨max ρ (l + 6), le_max_left _ _, le_max_right _ _⟩
  have hL0 : 0 < L := by linarith
  let A (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 ^ 2 + p 1 ^ 2
  have hA : ContDiff ℝ ∞ A := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hA0 (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ A p := by positivity
  have hAL (p : EuclideanSpace ℝ (Fin 3)) (h : L ^ 2 < A p) : L ≤ ‖p‖ := by
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg p)).2
    rw [hn]
    exact h.le.trans (le_add_of_nonneg_right (sq_nonneg _))
  have huA (p : EuclideanSpace ℝ (Fin 3)) (h : L ^ 2 < A p) : u p = ![p 0 / 2, p 1 / 2, -p 2] :=
    hρ p (hρL.trans (hAL p h))
  -- the one-form
  let χ (p : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.smoothTransition (A p - L ^ 2)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (hA.sub contDiff_const)
  have hχ0 (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ χ p := Real.smoothTransition.nonneg _
  have hχ1 (p : EuclideanSpace ℝ (Fin 3)) : χ p ≤ 1 := Real.smoothTransition.le_one _
  have hχL (p : EuclideanSpace ℝ (Fin 3)) (h : 0 < χ p) : L ^ 2 < A p := by
    by_contra h'
    exact h.ne' (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hχA (p : EuclideanSpace ℝ (Fin 3)) : 0 < A p + (1 - χ p) := by
    rcases (hχ1 p).lt_or_eq with h | h
    · linarith [hA0 p]
    · rw [h, sub_self, add_zero]
      exact (sq_nonneg L).trans_lt (hχL p (h ▸ one_pos))
  let h (p : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
    (1 - χ p) • u p + (χ p / (A p + (1 - χ p))) • ![p 0, p 1, 0]
  have hh : ContDiff ℝ ∞ h := by
    have h2 : ContDiff ℝ ∞ u := contDiff_pi.2 fun j => by
      simp only [← hu]
      exact contDiff_twoForm hα.extDeriv _ _
    have h3 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => ![p 0, p 1, 0] :=
      contDiff_pi.2 fun j => by
        fin_cases j
        exacts [hp 0, hp 1, contDiff_const]
    have h4 := contDiff_const (c := (1 : ℝ)).sub hχ
    exact (h4.smul h2).add ((hχ.div (hA.add h4) fun p => (hχA p).ne').smul h3)
  obtain ⟨η, hη, hηh⟩ := exists_oneForm hh
  have hhu (p : EuclideanSpace ℝ (Fin 3)) (hp : p ≠ 0) : 0 < h p ⬝ᵥ u p := by
    have h2 : 0 ≤ u p ⬝ᵥ u p := Finset.sum_nonneg fun k _ => mul_self_nonneg (u p k)
    simp only [h, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rcases (hχ0 p).lt_or_eq with h3 | h3
    · refine add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχ1 p)) h2)
        (mul_pos (div_pos h3 (hχA p)) ?_)
      have h4 : ![p 0, p 1, 0] ⬝ᵥ u p = A p / 2 := by
        rw [huA p (hχL p h3)]
        simp [A]
        ring
      rw [h4]
      exact half_pos ((sq_nonneg L).trans_lt (hχL p h3))
    · rw [← h3]
      simpa using h2.lt_of_ne fun h => hp (h0 p (dotProduct_self_eq_zero.1 h.symm))
  -- the flat part and the neck
  let U₁ : Set (EuclideanSpace ℝ (Fin 3)) := {p | ‖p‖ < 5 / 4} ∪
    {p | p 0 ∈ Ioo (-(1 / 2)) (l + 3 / 2) ∧ |p 1| < 3 / 4 ∧ |p 2| < 3 / 4}
  let U₂ : Set (EuclideanSpace ℝ (Fin 3)) := {p | L ^ 2 + 1 < A p}
  let s (p : EuclideanSpace ℝ (Fin 3)) : ℝ := r (Real.log (√(p 0 ^ 2 + p 1 ^ 2) / (L + 1)))
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1 ∪
    {p | p 0 ∈ Icc 0 (l + 1) ∧ |p 1| ≤ 1 / 2 ∧ |p 2| ≤ 1 / 2} ∪ {p | (L + 1) ^ 2 ≤ A p}
  let V : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ≤ l - 1 ∧ ‖p‖ ≤ L}
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ≤ l - 1 / 2 ∧ ‖p‖ ≤ L + 1 / 2}
  have hc (k : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k := (hp k).continuous
  have hU₁ : IsOpen U₁ := (isOpen_lt continuous_norm continuous_const).union
    ((isOpen_Ioo.preimage (hc 0)).inter ((isOpen_lt (hc 1).abs continuous_const).inter
      (isOpen_lt (hc 2).abs continuous_const)))
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const hA.continuous
  have hK : IsClosed K :=
    (isClosed_closedBall.union ((isClosed_Icc.preimage (hc 0)).inter
      ((isClosed_le (hc 1).abs continuous_const).inter
        (isClosed_le (hc 2).abs continuous_const)))).union
          (isClosed_le continuous_const hA.continuous)
  have hV : IsClosed V := (isClosed_le (hc 0) continuous_const).inter
    (isClosed_le continuous_norm continuous_const)
  have hVH : V ⊆ interior H := by
    have h2 : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p 0 < l - 1 / 2 ∧ ‖p‖ < L + 1 / 2} :=
      (isOpen_lt (hc 0) continuous_const).inter (isOpen_lt continuous_norm continuous_const)
    have h3 : {p : EuclideanSpace ℝ (Fin 3) | p 0 < l - 1 / 2 ∧ ‖p‖ < L + 1 / 2} ⊆ H :=
      fun p hp => ⟨hp.1.le, hp.2.le⟩
    exact fun p hp => interior_maximal h3 h2
      ⟨hp.1.trans_lt (by linarith), hp.2.trans_lt (by linarith)⟩
  have hU₁L (p : EuclideanSpace ℝ (Fin 3)) (h : p ∈ U₁) : ‖p‖ < L := by
    rcases h with h | ⟨h2, h3, h4⟩
    · exact h.trans (by linarith)
    · refine lt_of_pow_lt_pow_left₀ 2 hL0.le ?_
      rw [hn]
      have h5 := sq_lt_sq' (by linarith [h2.1]) h2.2
      have h6 := sq_lt_sq.2 (h3.trans_eq (abs_of_nonneg (by norm_num)).symm)
      have h7 := sq_lt_sq.2 (h4.trans_eq (abs_of_nonneg (by norm_num)).symm)
      nlinarith
  have hU₂L (p : EuclideanSpace ℝ (Fin 3)) (h : p ∈ U₂) : L < ‖p‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg p) ?_
    rw [hn]
    have h2 : L ^ 2 + 1 < p 0 ^ 2 + p 1 ^ 2 := h
    linarith [sq_nonneg (p 2)]
  have hU₁V (p : EuclideanSpace ℝ (Fin 3)) (h : p ∈ U₁) (hV : p ∉ V) : u p = ![1, 0, 0] := by
    have h2 : l - 1 < p 0 := by
      by_contra h2
      exact hV ⟨not_lt.1 h2, (hU₁L p h).le⟩
    rcases h with h | ⟨h3, h4, h5⟩
    · have h3 : ‖p‖ ^ 2 < (5 / 4) ^ 2 := pow_lt_pow_left₀ h (norm_nonneg p) two_ne_zero
      rw [hn] at h3
      refine h1 p ⟨h2, by nlinarith⟩ ?_ ?_
      · exact abs_lt_of_sq_lt_sq (by nlinarith) zero_le_one
      · exact abs_lt_of_sq_lt_sq (by nlinarith) zero_le_one
    · exact h1 p ⟨h2, by linarith [h3.2]⟩ (h4.trans (by norm_num)) (h5.trans (by norm_num))
  have hKU : K ⊆ ⋃ i, ![U₁, U₂] i := by
    rintro p ((h2 | ⟨h2, h3, h4⟩) | h2)
    · exact mem_iUnion.2 ⟨0, .inl ((mem_closedBall_zero_iff.1 h2).trans_lt (by norm_num))⟩
    · exact mem_iUnion.2 ⟨0, .inr ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩,
        h3.trans_lt (by norm_num), h4.trans_lt (by norm_num)⟩⟩
    · exact mem_iUnion.2 ⟨1, lt_of_lt_of_le (by nlinarith) (show (L + 1) ^ 2 ≤ A p from h2)⟩
  have hf (i : Fin 2) : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (V := TangentSpace (M := EuclideanSpace ℝ (Fin 3)) (𝓡 3))
      (![fun k _ => EuclideanSpace.single k (1 : ℝ), neckFrame w s] i) (![U₁, U₂] i) := by
    revert i
    refine Fin.forall_fin_two.2 ⟨isPositiveFrame_single.isFrame.mono (subset_univ _), ?_⟩
    have h2 (p : EuclideanSpace ℝ (Fin 3)) (h : p ∈ U₂) : 0 < A p :=
      (by positivity : 0 < L ^ 2 + 1).trans h
    refine isLocalFrameOn_neckFrame hw (hr.comp_contDiffOn ?_) (fun p _ => hr0 _) h2
    exact ((hA.contDiffOn.sqrt fun p h => (h2 p h).ne').div_const _).log fun p h =>
      (div_pos (Real.sqrt_pos.2 (h2 p h)) (by linarith)).ne'
  have hff (i j : Fin 2) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ![U₁, U₂] i ∩ ![U₁, U₂] j) :
      HasSameLengths (M := EuclideanSpace ℝ (Fin 3))
        (![fun k _ => EuclideanSpace.single k (1 : ℝ), neckFrame w s] i)
        (![fun k _ => EuclideanSpace.single k (1 : ℝ), neckFrame w s] j) p := by
    rcases eq_or_ne i j with rfl | hij
    · exact hasSameLengths_refl (hf i) hp.1
    · have h2 : p ∈ U₁ ∩ U₂ := by
        fin_cases i <;> fin_cases j
        exacts [(hij rfl).elim, hp, hp.symm, (hij rfl).elim]
      exact absurd (hU₁L p h2.1) (hU₂L p h2.2).not_gt
  have hηn (p : EuclideanSpace ℝ (Fin 3)) (h2 : L ^ 2 + 1 < A p) :
      (fun k => η p fun _ => neckFrame w s k p) = ![0, 0, 1] := by
    have h3 : χ p = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    refine oneForm_neckFrame ((by positivity : 0 < L ^ 2 + 1).trans h2) fun X => ?_
    rw [hηh]
    simp [h, h3, A]
  have huU (i : Fin 2) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ ![U₁, U₂] i) (hpV : p ∉ V) :
      IsUnitAt α η (![fun k _ => EuclideanSpace.single k (1 : ℝ), neckFrame w s] i) p := by
    revert i
    refine Fin.forall_fin_two.2 ⟨fun h2 => ?_, fun h2 => ?_⟩
    · refine isUnitAt_single (u := u p) (hu p) (fun X => ?_) ?_
      · have h3 : χ p = 0 := by
          by_contra h3
          exact (hAL p (hχL p ((hχ0 p).lt_of_ne' h3))).not_gt (hU₁L p h2)
        rw [hηh, show h p = u p by simp only [h, h3, sub_zero, one_smul, zero_div, zero_smul,
          add_zero]]
      · rw [hU₁V p h2 hpV]
        simp
    · exact isUnitAt_neckFrame hw (hr0 _) ((by positivity : 0 < L ^ 2 + 1).trans h2)
        ((funext (hu p)).trans (huA p ((lt_add_one _).trans h2))) (hηn p h2)
  obtain ⟨e, he, heK, heH, hee⟩ := isPositiveFrame_single.exists_frame hα hη
    (Fin.forall_fin_two.2 ⟨hU₁, hU₂⟩) hf hff hK hKU hV hVH huU fun p hpV => by
      have h2 : p ≠ 0 := by
        rintro rfl
        exact hpV ⟨by simpa using by linarith, by simpa using hL0.le⟩
      refine (hhu p h2).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
      rw [hηh, hu]
      simp
  refine ⟨e, η, L + 1, he, by linarith, by linarith, fun q hq => ?_, fun p h2 => ?_, fun p h2 => ?_⟩
  · refine hee _ (heK 0 _ ?_)
    rcases hq with h2 | ⟨h2, h3, h4⟩
    · have h3 : ‖spacePoint q‖ < 1 := by
        refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
        rwa [norm_spacePoint_sq, one_pow]
      exact ⟨.inl (.inl (mem_closedBall_zero_iff.2 h3.le)), .inl (h3.trans (by norm_num))⟩
    · exact ⟨.inl (.inr ⟨Ioo_subset_Icc_self h2, h3.le, h4.le⟩), .inr
        ⟨Ioo_subset_Ioo (by norm_num) (by linarith) h2, h3.trans (by norm_num),
          h4.trans (by norm_num)⟩⟩
  · refine heH p fun h3 => ?_
    rcases h2 with h2 | h2
    · exact h3.1.not_gt h2
    · linarith [h3.2]
  · have h3 : p ∈ U₂ := lt_of_lt_of_le (by nlinarith) (show (L + 1) ^ 2 ≤ A p from h2)
    exact ⟨heK 1 p ⟨.inr h2, h3⟩, huU 1 p h3 fun h4 => h4.2.not_gt (hU₂L p h3), hηn p h3⟩

end SeibergWitten.HeegaardPlug
