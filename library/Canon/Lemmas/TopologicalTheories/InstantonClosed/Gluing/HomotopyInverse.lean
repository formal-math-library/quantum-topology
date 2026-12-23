/-
Interpolating data run backwards, for the inverse of a continuation map up to homotopy.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MatrixCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFrame

/-!
# The reversed interpolating data

Interpolating data from `(e, π)` to `(e', π')` have a reverse from `(e', π')` to `(e, π)`: the path
of frames run backwards, with no extra coefficients.  Data followed by any data whose path of
frames is joined to the reversed one have a loop of frames which contracts to the constant one, so
that the composite of the two continuation maps is homotopic to the identity.

* `FarTopology.InstantonClosed.AreFramesJoined`: paths of frames joined relative to their ends.
* `FarTopology.InstantonClosed.exists_reverse`: the reversed data exist.
* `FarTopology.InstantonClosed.exists_frameContraction`: the data followed by data joined to their
  reverse have a path of frames which contracts to the constant one.
* `FarTopology.InstantonClosed.exists_homotopy_of_counts`: a count with the boundary identity gives
  a chain homotopy of the composite to the identity.
* `FarTopology.InstantonClosed.rigid_flowLine_subset`: at the constant end of the contraction the
  rigid trajectories are the constant ones.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- The matrix of a frame in `e'` is its matrix in `e` times that of `e` in `e'`. -/
theorem transition_apply_eq_sum (e e' f : OrientedFrame o) (x : M) (a b : Fin 3) :
    e'.transition f x a b = ∑ c, e.transition f x a c * e'.transition e x c b := by
  simp only [OrientedFrame.transition, Matrix.of_apply]
  conv_lhs => rw [e.isFrame.coeff_sum_eq (f.toFun a) (mem_univ x)]
  simp [map_sum, map_smul]

/-- The paths of frames `A` and `B` from `e` to `e'` are joined by a smooth family of such paths,
each equal to `e` up to the time `0` and to `e'` from the time `1`, which does not move with the
parameter up to `0` and from `1` on. -/
def AreFramesJoined (e e' : OrientedFrame o) (A B : ℝ → OrientedFrame o) : Prop :=
  ∃ F : ℝ → ℝ → OrientedFrame o,
    (∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) ∧
    (∀ r ≤ 0, F r = A) ∧ (∀ r, 1 ≤ r → F r = B) ∧ (∀ r, ∀ t ≤ 0, F r t = e) ∧
    ∀ r t, 1 ≤ t → F r t = e'

/-- Joining paths of frames is symmetric. -/
theorem AreFramesJoined.symm {A B : ℝ → OrientedFrame o} (h : AreFramesJoined e e' A B) :
    AreFramesJoined e e' B A := by
  obtain ⟨F, hF, h0, h1, hl, hr⟩ := h
  refine ⟨fun r => F (1 - r), fun a b => ?_, fun r h => h1 _ (by linarith),
    fun r h => h0 _ (by linarith), fun r => hl _, fun r => hr _⟩
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact (hF a b).comp ((hm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Paths joined to each other are joined when run backwards. -/
theorem AreFramesJoined.reverse {A B : ℝ → OrientedFrame o} (h : AreFramesJoined e e' A B) :
    AreFramesJoined e' e (fun t => A (1 - t)) (fun t => B (1 - t)) := by
  obtain ⟨F, hF, h0, h1, hl, hr⟩ := h
  refine ⟨fun r t => F r (1 - t), fun a b => ?_, fun r h => funext fun t => by simp [h0 r h],
    fun r h => funext fun t => by simp [h1 r h], fun r t h => hr _ _ (by linarith),
    fun r t h => hl _ _ (by linarith)⟩
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 1 - p.2) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  refine ContMDiff.congr (contMDiff_finsetSum fun c _ => ?_)
    fun p => transition_apply_eq_sum e e' (F p.1.1 (1 - p.1.2)) p.2 a b
  exact contDiff_mul.comp_contMDiff (((hF a c).comp
    ((hm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk_space
      ((contMDiff_transition e' e c b).comp contMDiff_snd))

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element}

/-- **Interpolating data can be run backwards**: there are data from the second choice to the
first whose frame at the time `t` is that of the given data at the time `1 - t`. -/
theorem exists_reverse (H : Homotopy P π P' π') :
    ∃ H' : Homotopy P' π' P π, ∀ t, H'.frame t = H.frame (1 - t) :=
  ⟨{frame := fun t => H.frame (1 - t)
    coeff := fun _ _ => 0
    frame_left := fun t ht => H.frame_right _ (by linarith)
    frame_right := fun t ht => H.frame_left _ (by linarith)
    smooth_frame := fun a b => by
      refine ContMDiff.congr (contMDiff_finsetSum fun c _ => ?_)
        fun p => transition_apply_eq_sum e e' (H.frame (1 - p.1)) p.2 a b
      exact contDiff_mul.comp_contMDiff (((H.smooth_frame a c).comp
          (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
            contMDiff_snd)).prodMk_space ((contMDiff_transition e' e c b).comp contMDiff_snd))
    smooth_coeff := fun _ => contDiff_const
    coeff_support := fun _ _ => rfl
    coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩}, fun _ => rfl⟩

/-- **Data followed by data joined to their reverse contract**: the frames of `H` translated
back by `T`, followed by those of `K` translated forward by `T`, are joined to the constant frame
by smooth paths of frames which are constant outside `[-T - 1, T + 1]` and do not move with the
parameter up to `1/4` and from `3/4` on. -/
theorem exists_frameContraction (H : Homotopy P π P' π') (K : Homotopy P' π' P π)
    (hK : AreFramesJoined e' e K.frame fun t => H.frame (1 - t)) {T : ℝ} (hT : 1 ≤ T) :
    ∃ F : ℝ → ℝ → OrientedFrame o,
      (∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b) ∧
      (∀ t ≤ 0, F 0 t = H.frame (t + T)) ∧ (∀ t, 0 ≤ t → F 0 t = K.frame (t - T)) ∧
      (∀ t, F 1 t = e) ∧ (∀ r t, T + 1 ≤ |t| → F r t = e) ∧
      (∀ r ≤ 1 / 4, F r = F 0) ∧ ∀ r, 3 / 4 ≤ r → F r = F 1 := by
  obtain ⟨J, hJ, hJ0, hJ1, hJl, hJr⟩ := hK
  -- the time along `H`: up to `t + T` and back, turned round inside the times of the frame `e'`
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t =>
      (1 - Real.smoothTransition t) * (t + T) + Real.smoothTransition t * (1 + T - t) := ⟨_, rfl⟩
  have hφs : ContDiff ℝ ∞ φ := hφ ▸
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul
      (contDiff_id.add contDiff_const)).add
        (Real.smoothTransition.contDiff.mul (contDiff_const.sub contDiff_id))
  have hφ0 : ∀ t ≤ 0, φ t = t + T := fun t ht => by
    simp [hφ, Real.smoothTransition.zero_of_nonpos ht]
  have hφ1 : ∀ t, 1 ≤ t → φ t = 1 + T - t := fun t ht => by
    simp [hφ, Real.smoothTransition.one_of_one_le ht]
  have hφm : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ φ t := fun t ⟨h0, h1⟩ => by
    rw [hφ]
    nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun r => Real.smoothTransition (8 * r - 2) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun r => Real.smoothTransition (8 * r - 5) := ⟨_, rfl⟩
  have hu0 : ∀ r ≤ 1 / 4, u r = 0 := fun r hr =>
    hu ▸ Real.smoothTransition.zero_of_nonpos (by linarith)
  have hu1 : ∀ r, 3 / 8 ≤ r → u r = 1 := fun r hr =>
    hu ▸ Real.smoothTransition.one_of_one_le (by linarith)
  have hv0 : ∀ r ≤ 5 / 8, v r = 0 := fun r hr =>
    hv ▸ Real.smoothTransition.zero_of_nonpos (by linarith)
  have hv1 : ∀ r, 3 / 4 ≤ r → v r = 1 := fun r hr =>
    hv ▸ Real.smoothTransition.one_of_one_le (by linarith)
  -- until the parameter is `1/2` the second half turns into the reverse, then the loop shrinks
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → OrientedFrame o, F = fun r t =>
      if r ≤ 1 / 2 then (if t ≤ 0 then H.frame (t + T) else J (u r) (t - T))
      else H.frame ((1 - v r) * φ t) := ⟨_, rfl⟩
  have hF₁ : ∀ r ≤ 1 / 2, ∀ t ≤ 0, F r t = H.frame (t + T) := fun r hr t ht => by
    simp only [hF, if_pos hr, if_pos ht]
  have hF₂ : ∀ r ≤ 1 / 2, ∀ t > 0, F r t = J (u r) (t - T) := fun r hr t ht => by
    simp only [hF, if_pos hr, if_neg (not_le.2 ht)]
  have hF₃ : ∀ r, 1 / 2 < r → ∀ t, F r t = H.frame ((1 - v r) * φ t) := fun r hr t => by
    simp only [hF, if_neg (not_le.2 hr)]
  -- at the parameters between `3/8` and `5/8` the second half runs back along `H`
  have hback : ∀ r, 3 / 8 < r → ∀ t > 0, J (u r) (t - T) = H.frame (φ t) := fun r hr t ht => by
    rw [hJ1 _ (hu1 r hr.le).ge]
    simp only [show 1 - (t - T) = 1 + T - t by ring]
    rcases le_or_gt 1 t with h1 | h1
    · rw [hφ1 t h1]
    · rw [H.frame_right _ (hφm t ⟨ht.le, h1.le⟩), H.frame_right _ (by linarith)]
  have hleft : ∀ r < 5 / 8, ∀ t < 1, F r t = H.frame (t + T) := fun r hr t ht => by
    rcases le_or_gt r (1 / 2) with h | h
    · rcases le_or_gt t 0 with h0 | h0
      · rw [hF₁ r h t h0]
      · rw [hF₂ r h t h0, hJl _ _ (by linarith : t - T ≤ 0), H.frame_right _ (by linarith)]
    · rw [hF₃ r h, hv0 r hr.le, sub_zero, one_mul]
      rcases le_or_gt t 0 with h0 | h0
      · rw [hφ0 t h0]
      · rw [H.frame_right _ (hφm t ⟨h0.le, ht.le⟩), H.frame_right _ (by linarith)]
  have hright : ∀ r < 5 / 8, ∀ t > 0, F r t = J (u r) (t - T) := fun r hr t ht => by
    rcases le_or_gt r (1 / 2) with h | h
    · exact hF₂ r h t ht
    · rw [hF₃ r h, hv0 r hr.le, sub_zero, one_mul, hback r (by linarith) t ht]
  have hlate : ∀ r, 3 / 8 < r → ∀ t, F r t = H.frame ((1 - v r) * φ t) := fun r hr t => by
    rcases le_or_gt r (1 / 2) with h | h
    · rw [hv0 r (by linarith), sub_zero, one_mul]
      rcases le_or_gt t 0 with h0 | h0
      · rw [hF₁ r h t h0, hφ0 t h0]
      · rw [hF₂ r h t h0, hback r hr t h0]
    · exact hF₃ r h t
  refine ⟨F, fun a b p => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun r t ht => ?_,
    fun r hr => funext fun t => ?_, fun r hr => funext fun t => ?_⟩
  · have hfst : Continuous fun q : (ℝ × ℝ) × M => q.1.1 := continuous_fst.fst
    have hsnd : Continuous fun q : (ℝ × ℝ) × M => q.1.2 := continuous_fst.snd
    rcases lt_or_ge (3 / 8 : ℝ) p.1.1 with hr | hr
    · have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - v q.1) * φ q.2 :=
        (contDiff_const.sub (hv ▸ Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const))).mul (hφs.comp contDiff_snd)
      refine (((H.smooth_frame a b).comp (ContMDiff.prodMk
        (f := fun q : (ℝ × ℝ) × M => (1 - v q.1.1) * φ q.1.2) (g := Prod.snd)
        (hg.comp_contMDiff contMDiff_fst) contMDiff_snd)) p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hfst).mem_nhds hr] with q hq
      simp [hlate q.1.1 hq q.1.2]
    rcases lt_or_ge p.1.2 (1 : ℝ) with ht | ht
    · have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 + T := contDiff_snd.add contDiff_const
      refine (((H.smooth_frame a b).comp (ContMDiff.prodMk
        (f := fun q : (ℝ × ℝ) × M => q.1.2 + T) (g := Prod.snd)
        (hg.comp_contMDiff contMDiff_fst) contMDiff_snd)) p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hfst continuous_const).mem_nhds
        (show p.1.1 < 5 / 8 by linarith), (isOpen_lt hsnd continuous_const).mem_nhds ht]
        with q hq hq'
      rw [hleft q.1.1 hq q.1.2 hq']
      rfl
    · have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => (u q.1, q.2 - T) :=
        (show ContDiff ℝ ∞ fun q : ℝ × ℝ => u q.1 from hu ▸ Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
            (contDiff_snd.sub contDiff_const)
      have hs : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : (ℝ × ℝ) × M =>
          e.transition (J (u q.1.1) (q.1.2 - T)) q.2 a b := by
        refine ContMDiff.congr (contMDiff_finsetSum fun c _ => ?_)
          fun q => transition_apply_eq_sum e' e (J (u q.1.1) (q.1.2 - T)) q.2 a b
        exact contDiff_mul.comp_contMDiff (((hJ a c).comp
          ((hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk_space
            ((contMDiff_transition e e' c b).comp contMDiff_snd))
      refine (hs p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hfst continuous_const).mem_nhds
        (show p.1.1 < 5 / 8 by linarith), (isOpen_lt continuous_const hsnd).mem_nhds
          (show (0 : ℝ) < p.1.2 by linarith)] with q hq hq'
      rw [hright q.1.1 hq q.1.2 hq']
  · exact hF₁ 0 (by norm_num) t ht
  · rcases ht.eq_or_lt with rfl | ht'
    · rw [hF₁ 0 (by norm_num) 0 le_rfl, zero_add, zero_sub, H.frame_right _ hT,
        K.frame_left _ (by linarith : -T ≤ 0)]
    · rw [hright 0 (by norm_num) t ht', hu0 0 (by norm_num), hJ0 0 le_rfl]
  · simp [hlate 1 (by norm_num) t, hv1 1 (by norm_num), H.frame_left]
  · rcases le_or_gt r (3 / 8) with hr | hr
    · rcases le_abs.1 ht with h | h
      · rw [hright r (by linarith) t (by linarith), hJr _ _ (by linarith)]
      · rw [hF₁ r (by linarith) t (by linarith), H.frame_left _ (by linarith : t + T ≤ 0)]
    · rw [hlate r hr t, H.frame_left _ (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 (hv ▸ Real.smoothTransition.le_one _)) ?_)]
      rcases le_abs.1 ht with h | h
      · rw [hφ1 t (by linarith)]; linarith
      · rw [hφ0 t (by linarith)]; linarith
  · rcases le_or_gt t 0 with h0 | h0
    · rw [hF₁ r (by linarith) t h0, hF₁ 0 (by norm_num) t h0]
    · rw [hF₂ r (by linarith) t h0, hF₂ 0 (by norm_num) t h0, hu0 r hr, hu0 0 (by norm_num)]
  · rw [hlate r (by linarith) t, hlate 1 (by norm_num) t, hv1 r hr, hv1 1 (by norm_num)]

/-- **A count with the boundary identity is a chain homotopy**: if the product of the matrices `n`
and `m` differs from the unit matrix by `D N + N D`, the composite of their maps is homotopic to
the identity for the differential with the matrix `D`. -/
theorem exists_homotopy_of_counts {α β : Type*} [Finite α] [Finite β] [DecidableEq α]
    (D : α → α → ℤ) (n : α → β → ℤ) (m : β → α → ℤ) (N : α → α → ℤ)
    (h : ∀ a c, (∑ᶠ b, n a b * m b c) - (if a = c then 1 else 0) =
      (∑ᶠ b, N a b * D b c) + ∑ᶠ b, D a b * N b c) :
    ∃ k : (α →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ), matrixMap m ∘ₗ matrixMap n - LinearMap.id =
      matrixMap D ∘ₗ k + k ∘ₗ matrixMap D :=
  ⟨matrixMap N, by
    rw [id_eq_matrixMap, matrixMap_comp, matrixMap_comp, matrixMap_comp, matrixMap_sub,
      matrixMap_add]
    exact congrArg matrixMap (funext fun a => funext fun c => h a c)⟩

section Constant

variable [T2Space M] [CompactSpace M]

/-- **A trajectory whose linearised operator is injective is constant**: its velocity is in the
kernel and decays at both ends. -/
theorem eq_const_of_isFlowLine {α β : Form M} {A : ℝ → Form M} (h : IsFlowLine P π α β A)
    (hinj : ∀ u ∈ sections e, linearizedOperator P π A u = 0 → u = 0) :
    A = (fun _ => α) ∧ β = α := by
  have hA := isSmoothPath_of_isFlowLine h
  have hv : velocity A = 0 :=
    hinj _ (velocity_mem_sections h) (linearizedOperator_velocity h)
  have hc : ∀ a x t, A t a x = A 0 a x := fun a x t =>
    is_const_of_deriv_eq_zero ((contDiff_time (hA a) x).differentiable (by simp))
      (fun s => congrFun (congrFun (congrArg Prod.snd (congrFun hv s)) a) x) t 0
  have hend : ∀ a x, α a x = A 0 a x ∧ β a x = A 0 a x := fun a x =>
    ⟨tendsto_nhds_unique (tendsto_ends_of_isFlowLine h a x).1
      (Filter.Tendsto.congr (fun t => (hc a x t).symm) tendsto_const_nhds),
    tendsto_nhds_unique (tendsto_ends_of_isFlowLine h a x).2
      (Filter.Tendsto.congr (fun t => (hc a x t).symm) tendsto_const_nhds)⟩
  exact ⟨funext fun t => funext fun a => funext fun x => (hc a x t).trans (hend a x).1.symm,
    funext fun a => funext fun x => (hend a x).2.trans (hend a x).1.symm⟩

/-- **The rigid trajectories are constant**: one with injective linearised operator from the
representative of `a` to a connection of the class `b` is the constant one and `a = b`. -/
theorem rigid_flowLine_subset (d : OrientationData P π) {a b : IrreducibleCriticalClass P π}
    {A : ℝ → Form M} {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M)
    (h : IsFlowLine P π (d.rep a) (gaugeTransform e g (d.rep b)) A)
    (hinj : ∀ u ∈ sections e, linearizedOperator P π A u = 0 → u = 0) :
    a = b ∧ A = fun _ => d.rep a := by
  obtain ⟨hA, hends⟩ := eq_const_of_isFlowLine h hinj
  refine ⟨?_, hA⟩
  obtain ⟨B, hB, hBa⟩ := (d.representative a).2
  obtain ⟨C, hC, hCb⟩ := (d.representative b).2
  rw [← hBa, ← hCb]
  refine (Subtype.ext (Quot.sound ⟨g, hg, ?_⟩)).symm
  show B.1 = gaugeTransform e g C.1
  rw [hB, hC]
  exact hends.symm

end Constant

end FarTopology.InstantonClosed
