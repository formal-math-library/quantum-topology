/-
The Maslov index of the Whitney disks between the real axes and the punctured circles of two planes.
-/
import Canon.Lemmas.Supplements.HeegaardFloer.TwoPlanes.PairDisks
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.HS.ProductTriangleIndex
import Canon.Lemmas.HeegaardFloer.MaslovUnique
import Canon.Lemmas.HeegaardFloer.PlaneModel

/-!
# The index of a pair of bigons in opposite directions

In the two planes a bigon from `-1` to `1` has index one and one from `1` to `-1` index minus one.
A pair of the two has index zero.
-/

noncomputable section

open Set Metric Complex HeegaardFloer HeegaardFloer.ClassMaslov FloerAnalysis SymmetricProductSpace
open scoped Manifold ContDiff Real

namespace Supplements.TwoPlanes

/-- The frame by the charts inverts the derivative of the quotient map. -/
theorem productFrame_quotientDeriv (p v : Fin 2 → ℂ) :
    productFrame charts (tuple p) (quotientDeriv mk (tuple p) v) = v := by
  have hb := bijective_fderiv_boxChartMap charts_mem_maximalAtlas (tuple_mem_source p)
    (tuple_injective_apply p)
  set e := (LinearEquiv.ofBijective (fderiv ℂ (boxChartMap charts (mk (tuple p))) fun k =>
    charts k (tuple p k)).toLinearMap hb).toContinuousLinearEquiv with he
  have hs : ∀ k, deriv (charts k ∘ (chartAt ℂ (tuple p k)).symm)
      (chartAt ℂ (tuple p k) (tuple p k)) = 1 := fun k => by
    rw [chartAt_tuple]
    have h : charts k ∘ (charts k).symm =ᶠ[nhds (charts k (tuple p k))] id := by
      filter_upwards [(charts k).open_target.mem_nhds
        ((charts k).map_source (tuple_mem_source p k))] with z hz
      exact (charts k).right_inv hz
    rw [h.deriv_eq, deriv_id]
  rw [quotientDeriv_eq charts_mem_maximalAtlas (tuple_mem_source p), productFrame,
    show (fderiv ℂ (boxChartMap charts (mk (tuple p))) fun k => charts k (tuple p k)) =
      (e : (Fin 2 → ℂ) →L[ℂ] Fin 2 → ℂ) from ContinuousLinearMap.ext fun v => rfl,
    ContinuousLinearMap.inverse_equiv]
  refine (e.symm_apply_apply _).trans (funext fun k => ?_)
  simp [hs]

/-! ### Tangent vectors -/

variable {A : Set ℂ}

theorem isTangentVector_copies {p : Fin 2 → ℂ} {k : Fin 2} {τ : ℂ}
    (h : IsTangentVector A (p k) τ) : IsTangentVector (copies A k) (tuple p k) τ := by
  obtain ⟨γ, h0, hA, hc, hd⟩ := h
  refine ⟨fun t => tuple (fun _ => γ t) k, ?_, fun t => ?_, ?_, ?_⟩
  · fin_cases k <;> simp_all [tuple]
  · fin_cases k
    exacts [⟨_, hA t, rfl⟩, ⟨_, hA t, rfl⟩]
  · fin_cases k
    exacts [continuous_inl.continuousAt.comp hc, continuous_inr.continuousAt.comp hc]
  · rw [chartAt_tuple]
    simp only [charts_tuple]
    exact hd

theorem isTangentVector_of_iUnion {p : Fin 2 → ℂ} {k : Fin 2} {τ : ℂ}
    (h : IsTangentVector (⋃ j, copies A j) (tuple p k) τ) : IsTangentVector A (p k) τ := by
  obtain ⟨γ, h0, hA, hc, hd⟩ := h
  have hmem : ∀ t, γ t ∈ copies A k → charts k (γ t) ∈ A := fun t ht => by
    fin_cases k
    · obtain ⟨a, ha, h⟩ := ht
      rw [← h]
      exact (charts_tuple (fun _ => a) 0).symm ▸ ha
    · obtain ⟨a, ha, h⟩ := ht
      rw [← h]
      exact (charts_tuple (fun _ => a) 1).symm ▸ ha
  have hev : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ copies A k := by
    fin_cases k
    · filter_upwards [hc.eventually_mem (isOpen_range_inl.mem_nhds ⟨p 0, h0.symm⟩)] with t ht
      obtain ⟨b, hb⟩ := ht
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hA t)
      fin_cases j
      · exact hj
      · obtain ⟨a, -, ha⟩ := hj
        rw [← hb] at ha
        simp at ha
    · filter_upwards [hc.eventually_mem (isOpen_range_inr.mem_nhds ⟨p 1, h0.symm⟩)] with t ht
      obtain ⟨b, hb⟩ := ht
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hA t)
      fin_cases j
      · obtain ⟨a, -, ha⟩ := hj
        rw [← hb] at ha
        simp at ha
      · exact hj
  have hp : charts k (γ 0) = p k := by rw [h0, charts_tuple]
  have hpA : p k ∈ A := hp ▸ hmem 0 hev.self_of_nhds
  classical
  have hγ : (fun t => charts k (γ t)) =ᶠ[nhds 0]
      fun t => if γ t ∈ copies A k then charts k (γ t) else p k := by
    filter_upwards [hev] with t ht
    rw [if_pos ht]
  rw [chartAt_tuple] at hd
  refine ⟨fun t => if γ t ∈ copies A k then charts k (γ t) else p k, ?_, fun t => ?_, ?_, ?_⟩
  · exact hγ.self_of_nhds.symm.trans hp
  · dsimp only
    split_ifs with h
    exacts [hmem t h, hpA]
  · exact hd.continuousAt.congr hγ
  · exact hd.congr_of_eventuallyEq hγ.symm

/-! ### The index -/

variable {w : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ)}

theorem isTrivialization_pairDisk :
    IsTrivialization (pairDisk w) fun z => productFrame charts (tuple (values w z)) := by
  refine isTrivialization_productFrame (φ := fun _ => charts) (fun k => ?_)
    (fun z _ => diskExtension_pairDisk z) (fun _ _ => charts_mem_maximalAtlas)
    (fun _ _ => tuple_mem_source _)
    (fun z₀ _ => Filter.Eventually.of_forall fun z k =>
      ⟨tuple_mem_source _ k, rfl, Filter.EventuallyEq.rfl⟩) fun _ _ => tuple_injective_apply _
  fin_cases k
  exacts [continuous_inl.comp_continuousOn (PlaneModel.continuousOn_diskExtension (w 0)),
    continuous_inr.comp_continuousOn (PlaneModel.continuousOn_diskExtension (w 1))]

theorem isBoundaryAngle_pairDisk {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ} {τ : ℝ → Fin 2 → ℂ}
    (hϑ : ContinuousOn ϑ (Icc t₀ t₁))
    (hτ : ∀ t ∈ Icc t₀ t₁, ∀ k, values w (exp (t * I)) k ∈ A ∧
      IsTangentVector A (values w (exp (t * I)) k) (τ t k))
    (hn : ∀ t ∈ Icc t₀ t₁, τ t 0 * τ t 1 ≠ 0 ∧
      (τ t 0 * τ t 1) ^ 2 = (‖τ t 0 * τ t 1‖ ^ 2 : ℝ) * exp (ϑ t * I)) :
    IsBoundaryAngle mk (copies A) (pairDisk w)
      (fun z => productFrame charts (tuple (values w z))) t₀ t₁ ϑ := by
  refine ⟨hϑ, fun t => tuple (values w (exp (t * I))), τ, fun t => τ t 0 * τ t 1, fun t ht =>
    ⟨(diskExtension_pairDisk _).symm, fun k => ⟨?_, isTangentVector_copies (hτ t ht k).2⟩, ?_,
      (hn t ht).1, (hn t ht).2⟩⟩
  · fin_cases k
    exacts [⟨_, (hτ t ht 0).1, rfl⟩, ⟨_, (hτ t ht 1).1, rfl⟩]
  · have h : (Matrix.of fun i k : Fin 2 => productFrame charts (tuple (values w (exp (t * I))))
        (mfderiv (ModelWithCorners.pi fun _ : Fin 2 => 𝓘(ℂ)) 𝓘(ℂ, Fin 2 → ℂ)
          SymmetricProductSpace.mk (tuple (values w (exp (t * I)))) (Pi.single k (τ t k))) i) =
        Matrix.of fun i k : Fin 2 => (Pi.single k (τ t k) : Fin 2 → ℂ) i :=
      Matrix.ext fun i k => congrFun (productFrame_quotientDeriv _ _) i
    rw [h, Matrix.det_fin_two]
    simp

theorem isTangentVector_arc {p : ℂ} (hp : p ∈ arc) : IsTangentVector arc p (I * p) :=
  (PlaneModel.isTangentVector_arc_iff (B := arc) (δ := ‖p - -I‖) (fun w hw => by simpa using hw.1)
    (norm_pos_iff.2 (sub_ne_zero.2 hp.2)) (fun w hw h => ⟨hw, fun h' => by
      rw [h', norm_sub_rev] at h
      exact lt_irrefl _ h⟩) hp.1).2 ⟨1, by simp⟩

/-- The corners are right angles. -/
theorem isCornerAngle_place {x : Fin 2 → ℂ} (hx : ∀ k, x k = 1 ∨ x k = -1) :
    IsCornerAngle SymmetricProductSpace.mk (copies line) (copies arc) (place x) π := by
  have harc : ∀ k, x k ∈ arc := fun k => by
    rcases hx k with h | h <;> rw [h] <;> refine ⟨by simp, fun h' => ?_⟩ <;>
      have := congrArg Complex.re h' <;> simp at this
  have hline : ∀ k, x k ∈ line := fun k => by
    rcases hx k with h | h <;> simp [h, line]
  have hangle : ∀ k, lineAngle 1 (I * x k) = π / 2 := fun k => by
    rcases hx k with h | h <;> simp [h, lineAngle]
  refine ⟨tuple x, fun _ => 1, fun k => I * x k, rfl, fun k => ⟨?_,
    isTangentVector_copies ((PlaneModel.isTangentVector_real_iff (hline k)).2 (by simp)),
    one_ne_zero, MaslovUnique.isTangentVector_of_subset (subset_iUnion _ k)
      (isTangentVector_copies (isTangentVector_arc (harc k))), mul_ne_zero I_ne_zero fun h => ?_⟩,
    ?_⟩
  · fin_cases k
    exacts [⟨_, hline 0, rfl⟩, ⟨_, hline 1, rfl⟩]
  · have := (harc k).1
    simp [h] at this
  · simp only [hangle, Fin.sum_univ_two]
    ring

/-- A pair of bigons in opposite directions has index zero. -/
theorem hasMaslovIndex_pairDisk (h0 : IsWhitneyDisk line arc (-1) 1 (w 0))
    (h1 : IsWhitneyDisk line arc 1 (-1) (w 1)) :
    HasMaslovIndex SymmetricProductSpace.mk (copies line) (copies arc) (place ![-1, 1])
      (place ![1, -1]) (pairDisk w) 0 := by
  obtain ⟨hα0, hβ0, hm0, hp0⟩ := PlaneModel.boundary_of_isWhitneyDisk h0
  obtain ⟨hα1, hβ1, hm1, hp1⟩ := PlaneModel.boundary_of_isWhitneyDisk h1
  have hα : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k, values w (exp (t * I)) k ∈ line := fun t ht k => by
    have hre : 0 ≤ (exp (t * I)).re := by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
    fin_cases k
    exacts [hα0 _ (norm_exp_ofReal_mul_I t) hre, hα1 _ (norm_exp_ofReal_mul_I t) hre]
  have hβ : ∀ t ∈ Icc (π / 2) (3 * π / 2), ∀ k, values w (exp (t * I)) k ∈ arc := fun t ht k => by
    have hre : (exp (t * I)).re ≤ 0 := by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
    fin_cases k
    exacts [hβ0 _ (norm_exp_ofReal_mul_I t) hre, hβ1 _ (norm_exp_ofReal_mul_I t) hre]
  have hc : ∀ k, ContinuousOn (fun t : ℝ => angle (values w (exp (t * I)) k))
      (Icc (π / 2) (3 * π / 2)) := fun k =>
    continuousOn_angle.comp (((PlaneModel.continuousOn_diskExtension (w k)).comp_continuous
      (by fun_prop) fun t => by simp [norm_exp_ofReal_mul_I]).continuousOn) fun t ht => hβ t ht k
  refine ⟨_, fun _ => 0, fun t => 2 * (angle (values w (exp (t * I)) 0) +
    angle (values w (exp (t * I)) 1)), π, π, isTrivialization_pairDisk,
    isBoundaryAngle_pairDisk (τ := fun _ _ => 1) continuousOn_const (fun t ht k => ⟨hα t ht k,
      (PlaneModel.isTangentVector_real_iff (hα t ht k)).2 (by simp)⟩) (fun t _ => by simp),
    isBoundaryAngle_pairDisk (τ := fun t k => I * values w (exp (t * I)) k)
      (continuousOn_const.mul ((hc 0).add (hc 1))) (fun t ht k => ⟨hβ t ht k,
        isTangentVector_arc (hβ t ht k)⟩) (fun t ht => ?_),
    isCornerAngle_place fun k => ?_, isCornerAngle_place fun k => ?_, ?_⟩
  · have h : I * values w (exp (t * I)) 0 * (I * values w (exp (t * I)) 1) =
        exp ((angle (values w (exp (t * I)) 0) + angle (values w (exp (t * I)) 1) : ℝ) * I) := by
      conv_lhs => rw [← I_mul_exp_angle (hβ t ht 0), ← I_mul_exp_angle (hβ t ht 1)]
      rw [ofReal_add, add_mul, Complex.exp_add]
      linear_combination (exp (angle (values w (exp (t * I)) 0) * I) *
        exp (angle (values w (exp (t * I)) 1) * I)) * (I * I - 1) * I_mul_I
    rw [h, norm_exp_ofReal_mul_I, ← Complex.exp_nat_mul]
    refine ⟨exp_ne_zero _, ?_⟩
    push_cast
    rw [one_pow, one_mul, mul_assoc]
  · fin_cases k <;> simp
  · fin_cases k <;> simp
  · simp only [values, ModelDisk.exp_pi_div_two_mul_I', ModelDisk.exp_three_pi_div_two_mul_I, hm0,
      hp0, hm1, hp1]
    simp [add_comm]

theorem exists_eq_tuple {p : ℂ ⊕ ℂ} {k : Fin 2} (hp : p ∈ copies A k) :
    ∃ a ∈ A, p = tuple (fun _ => a) k := by
  fin_cases k
  · obtain ⟨a, ha, rfl⟩ := hp
    exact ⟨a, ha, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := hp
    exact ⟨a, ha, rfl⟩

theorem eq_of_tuple_eq {a a' : ℂ} {k k' : Fin 2}
    (h : tuple (fun _ => a) k = tuple (fun _ => a') k') : a = a' := by
  fin_cases k <;> fin_cases k'
  exacts [Sum.inl_injective h, (Sum.inl_ne_inr h).elim, (Sum.inr_ne_inl h).elim,
    Sum.inr_injective h]

theorem pairwise_disjoint_copies : Pairwise (Function.onFun Disjoint (copies A)) := by
  intro i j hij
  refine disjoint_left.2 fun p hi hj => ?_
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · obtain ⟨a, -, rfl⟩ := hi
    obtain ⟨b, -, hb⟩ := hj
    exact Sum.inr_ne_inl hb
  · obtain ⟨a, -, rfl⟩ := hi
    obtain ⟨b, -, hb⟩ := hj
    exact Sum.inl_ne_inr hb
  · exact hij rfl

theorem exists_eq_of_isTangentVector_line {k : Fin 2} {p : ℂ ⊕ ℂ} {τ : ℂ}
    (h : IsTangentVector (copies line k) p τ) :
    ∃ a ∈ line, p = tuple (fun _ => a) k ∧ ∃ r : ℝ, τ = r := by
  obtain ⟨γ, h0, hγ, -⟩ := id h
  obtain ⟨a, ha, rfl⟩ := exists_eq_tuple (h0 ▸ hγ 0)
  exact ⟨a, ha, rfl, τ.re, Complex.ext rfl ((PlaneModel.isTangentVector_real_iff ha).1
    (isTangentVector_of_iUnion (p := fun _ => a)
      (MaslovUnique.isTangentVector_of_subset (subset_iUnion _ k) h)))⟩

theorem exists_eq_of_isTangentVector_arc {p : ℂ ⊕ ℂ} {τ : ℂ}
    (h : IsTangentVector (⋃ j, copies arc j) p τ) :
    ∃ k, ∃ a ∈ arc, p = tuple (fun _ => a) k ∧ ∃ r : ℝ, τ = r * (I * a) := by
  obtain ⟨γ, h0, hγ, -⟩ := id h
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h0 ▸ hγ 0)
  obtain ⟨a, ha, rfl⟩ := exists_eq_tuple hk
  exact ⟨k, a, ha, rfl, (PlaneModel.isTangentVector_sphere_iff ha.1).1
    (MaslovUnique.isTangentVector_of_subset (fun w hw => by simpa using hw.1)
      (isTangentVector_of_iUnion (p := fun _ => a) h))⟩

/-- Every class of Whitney disks has zero as its one Maslov index. -/
theorem hasClassMaslovIndex_iff {μ : ℤ}
    (φ : WhitneyClass (torus (copies line)) (torus (copies arc)) (place ![-1, 1])
      (place ![1, -1])) :
    HasClassMaslovIndex SymmetricProductSpace.mk (copies line) (copies arc) φ μ ↔ μ = 0 := by
  have h : ∀ U, IsWhitneyDisk (torus (copies line)) (torus (copies arc)) (place ![-1, 1])
      (place ![1, -1]) U → HasMaslovIndex SymmetricProductSpace.mk (copies line) (copies arc)
        (place ![-1, 1]) (place ![1, -1]) U 0 := fun U hU => by
    obtain ⟨w, rfl⟩ := exists_eq_pairDisk hU
    have h := isWhitneyDisk_pairDisk.1 hU
    exact hasMaslovIndex_pairDisk (h 0) (h 1)
  constructor
  · rintro ⟨U, hU, -, hμ⟩
    refine MaslovUnique.hasMaslovIndex_unique_of_fibres (fun p p' hp => (mk_eq_mk_iff p p').1 hp)
      pairwise_disjoint_copies pairwise_disjoint_copies (fun k p τ τ' hτ hτ' h0 => ?_)
      (fun p τ τ' hτ hτ' h0 => ?_) (fun k p τ τ' hτ hτ' h0 h0' => ?_) hμ (h U hU)
    · obtain ⟨-, -, -, r, rfl⟩ := exists_eq_of_isTangentVector_line hτ
      obtain ⟨-, -, -, r', rfl⟩ := exists_eq_of_isTangentVector_line hτ'
      exact ⟨r' / r, by push_cast; exact (div_mul_cancel₀ _ h0).symm⟩
    · obtain ⟨k, a, -, rfl, r, rfl⟩ := exists_eq_of_isTangentVector_arc hτ
      obtain ⟨k', a', -, ha', r', rfl⟩ := exists_eq_of_isTangentVector_arc hτ'
      rw [← eq_of_tuple_eq ha']
      exact ⟨r' / r, by
        push_cast
        rw [← mul_assoc (r' / r : ℂ), div_mul_cancel₀ _ (left_ne_zero_of_mul h0)]⟩
    · obtain ⟨a, ha, rfl, r, rfl⟩ := exists_eq_of_isTangentVector_line hτ
      obtain ⟨k', a', -, ha', r', rfl⟩ := exists_eq_of_isTangentVector_arc hτ'
      rw [← eq_of_tuple_eq ha'] at h0' ⊢
      have har : a = (a.re : ℂ) := Complex.ext rfl ha
      have e : (r' * (I * a) / r : ℂ) = (r' * a.re / r : ℝ) * I := by
        conv_lhs => rw [har]
        push_cast
        ring
      rw [e, im_ofReal_mul, I_im, mul_one]
      refine div_ne_zero (mul_ne_zero (fun h => h0' (by simp [h])) fun h => h0' ?_)
        fun h => h0 (by simp [h])
      rw [har, h]
      simp
  · rintro rfl
    obtain ⟨⟨U, hU⟩, rfl⟩ := Quot.exists_rep φ
    exact ⟨U, hU, rfl, h U hU⟩

end Supplements.TwoPlanes
