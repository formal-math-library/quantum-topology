/-
Functions that increase along the fields with turned handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleRise
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedNecks

/-!
# Fields with turned handles have saddles

On the way from the field of a plug to an aligned field the directions in the core of a handle are
positive combinations of both, and in the shell the lines lead away from the axis, or to the plane
of the zero. So one function increases along all these fields, and the planes of the zeros remain
invariant.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasTurnedHandles.mono`: fields in larger shells.
* `SeibergWitten.HeegaardPlug.AlignedField.HasTurnedHandles.hasSaddles`: these fields have saddles.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The shell of a handle is compact. -/
theorem Handle.isCompact_shell (H : Handle w d) (l C : ℝ) : IsCompact (H.shell l C) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) C).of_isClosed_subset ?_ fun p hp =>
    mem_closedBall_zero_iff.2 hp.1
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 2| := by fun_prop
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const h1).union (isClosed_le continuous_const h2))

private theorem Handle.one_lt_core (H : Handle w d) : 1 < H.core :=
  H.one_lt_tubeLength.trans_le (H.le_core (a := max 1 (H.tubeLength - 1)) (le_max_left _ _)
    (max_lt H.one_lt_tubeLength (sub_one_lt _)) le_rfl fun t ht =>
      (H.isRayProfile.eq_of_le t ((le_max_right _ _).trans ht.1)).1)

/-- The constant is not negative. -/
private theorem Handle.IsRise.nonneg {H : Handle w d} {h e : EuclideanSpace ℝ (Fin 3) → ℝ}
    {l C₀ r C : ℝ} (hH : H.IsRise l C₀ h e r C) (hr : r < 1) : 0 ≤ C := by
  have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  have h2 := hH.abs_form_sub_le _ (h1.symm ▸ hr.le) (h1.symm ▸ H.one_lt_core.le) _ (.inr rfl)
  have h3 := (hH.rise_pos (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (by simp)).2
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h2) h3

/-- Positive combinations of two directions. -/
private theorem abs_le_of_combination {E : Type*} [AddCommGroup E] [Module ℝ E] (D b : E →ₗ[ℝ] ℝ)
    {c α α' : ℝ} {y y' : E} (hα : 0 ≤ α) (hα' : 0 ≤ α') (h0 : 0 < α + α')
    (hy : 0 < D y ∧ |b y| ≤ c * D y) (hy' : 0 < D y' ∧ |b y'| ≤ c * D y') :
    0 < D (α • y + α' • y') ∧ |b (α • y + α' • y')| ≤ c * D (α • y + α' • y') := by
  simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · rcases hα.eq_or_lt with rfl | hα
    · rw [zero_add] at h0
      simpa using mul_pos h0 hy'.1
    · exact add_pos_of_pos_of_nonneg (mul_pos hα hy.1) (mul_nonneg hα' hy'.1.le)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hα']
    linarith [mul_le_mul_of_nonneg_left hy.2 hα, mul_le_mul_of_nonneg_left hy'.2 hα']

private theorem abs_zeroSign {g : ℕ} (j : Fin g ⊕ Fin g) : |zeroSign j| = 1 := by
  cases j <;> simp [zeroSign]

private theorem zeroSign_mul_self {g : ℕ} (j : Fin g ⊕ Fin g) :
    (zeroSign j * zeroSign j : ℝ) = 1 := by
  cases j <;> simp [zeroSign]

/-- The one-form of a field in the core of a handle, up to a differential. -/
private def Handle.restForm (H : Handle w d) (e : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
  let l (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm α
  let q (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  (t • (l (H.form p) - fderiv ℝ e p) -
    (1 - t) • ((p 2 / 2) • (p 0 • q 1 - p 1 • q 0))).toLinearMap

private theorem Handle.restForm_apply (H : Handle w d) (e : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (p y : EuclideanSpace ℝ (Fin 3)) : H.restForm e t p y =
      t * (H.form p (fun _ => y) - fderiv ℝ e p y) -
        (1 - t) * (p 2 / 2 * (p 0 * y 1 - p 1 * y 0)) :=
  rfl

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

namespace AlignedField

variable {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {l C₀ t : ℝ} {G : ExactField o}

/-- The cores do not meet the shells. -/
private theorem notMem_image_shell (N : AlignedField F A H P ν ε δ μ B) (hl : H.core < l)
    (hB : H.core < B) (hC : C₀ < B) (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ ≤ H.core) (i : Fin g ⊕ Fin g) : N.handle j p ∉ N.handle i '' H.shell l C₀ := by
  rintro ⟨q, hq, hqx⟩
  obtain ⟨-, rfl⟩ := N.eq_of_handle_eq_handle (mem_ball_zero_iff.2 (hq.1.trans_lt hC))
    (mem_ball_zero_iff.2 (hp.trans_lt hB)) hqx
  exact (H.core_lt_norm_of_mem_shell hl hq).not_ge hp

variable [T2Space M]

private theorem isClosed_iUnion_handle (N : AlignedField F A H P ν ε δ μ B)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsCompact Q) (hQB : Q ⊆ ball 0 B) :
    IsClosed (⋃ j, N.handle j '' Q) :=
  isClosed_iUnion_of_finite (N.isClosed_handle_image hQ hQB)

/-- Off the handles an aligned field has the two-form of the plug. -/
theorem eventually_form_eq (N : AlignedField F A H P ν ε δ μ B) (hB : H.core < B) {x : M}
    (hx : ∀ j, x ∉ N.handle j '' closedBall 0 H.core) : ∀ᶠ y in 𝓝 x, N.form y = F.form y := by
  filter_upwards [(N.isClosed_iUnion_handle (isCompact_closedBall 0 _)
    (closedBall_subset_ball hB)).isOpen_compl.mem_nhds (by simpa using hx)] with y hy
  exact N.form_eq y fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)

/-- Off the shells the one-form of a field with turned handles is that of a segment. -/
private theorem HasTurnedHandles.eventually_form_eq (hG : N.HasTurnedHandles l C₀ t G) (hC : C₀ < B)
    {x : M} (hx : ∀ j, x ∉ N.handle j '' H.shell l C₀) :
    ∀ᶠ y in 𝓝 x, G.form y = (1 - t) • F.form y + t • N.form y := by
  filter_upwards [(N.isClosed_iUnion_handle (H.isCompact_shell l C₀) fun p hp =>
    mem_ball_zero_iff.2 (hp.1.trans_lt hC)).isOpen_compl.mem_nhds (by simpa using hx)] with y hy
  exact hG.form_eq y fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)

/-- In the cores of the handles the two-form is that of a segment. -/
theorem HasTurnedHandles.extDeriv_form_eq (hG : N.HasTurnedHandles l C₀ t G) (hl : H.core < l)
    (hB : H.core < B) (hC : C₀ < B) (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ ≤ H.core) : extDeriv (𝓡 3) G.form (N.handle j p) =
      (1 - t) • extDeriv (𝓡 3) F.form (N.handle j p) +
        t • extDeriv (𝓡 3) N.form (N.handle j p) := by
  have h1 : ∀ᶠ y in 𝓝 (N.handle j p), G.form y = ((1 - t) • F.form + t • N.form) y :=
    hG.eventually_form_eq hC (N.notMem_image_shell hl hB hC j hp)
  rw [extDeriv_congr_of_eventuallyEq h1, extDeriv_add (F.isSmoothForm.const_smul _)
    (N.isSmoothForm.const_smul _), Manifold.extDeriv_smul, Manifold.extDeriv_smul]
  rfl

variable {F₀ : ExactField o} {ρ : ℝ} {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
  {h e : EuclideanSpace ℝ (Fin 3) → ℝ} {r C : ℝ}

/-- **Larger shells**: off the shells the lines are those of a linear zero. -/
theorem HasTurnedHandles.mono (hG : N.HasTurnedHandles l C₀ t G) (hl : H.core < l)
    (hF₀ : F₀.form = F.form) (hρ : 0 < ρ) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j))
    (hN : N.IsFlat ρ f) (hC₀ : C₀ ≤ C) (hC : 2 ≤ C) (hCB : C < B) :
    N.HasTurnedHandles l C t G := by
  have hc := H.one_lt_core
  have hR1 : 1 < H.radius 1 := hc.trans_le (H.le_radius 1 zero_le_one)
  -- off the smaller shells nothing has changed
  have key {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ H.shell l C)
      (hp' : p ∉ H.shell l C₀) : ∀ᶠ y in 𝓝 (N.handle j p), G.form y = N.form y ∧
        N.form y = F.form y := by
    have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.1.trans_lt hCB)
    have hpc := H.core_lt_norm_of_mem_shell hl hp
    have hB := hpc.trans (mem_ball_zero_iff.1 hpB)
    have hC₀B := hC₀.trans_lt hCB
    have h1 (i) : N.handle j p ∉ N.handle i '' closedBall 0 H.core := by
      rintro ⟨q, hq, hqp⟩
      obtain ⟨-, rfl⟩ := N.eq_of_handle_eq_handle (closedBall_subset_ball hB hq) hpB hqp
      exact hpc.not_ge (mem_closedBall_zero_iff.1 hq)
    have h2 (i) : N.handle j p ∉ N.handle i '' H.shell l C₀ := by
      rintro ⟨q, hq, hqp⟩
      obtain ⟨-, rfl⟩ := N.eq_of_handle_eq_handle (mem_ball_zero_iff.2 (hq.1.trans_lt hC₀B)) hpB hqp
      exact hp' hq
    filter_upwards [N.eventually_form_eq hB h1, hG.eventually_form_eq hC₀B h2] with y hy hy'
    exact ⟨by rw [hy', hy, ← add_smul, sub_add_cancel, one_smul], hy⟩
  have hsub : H.shell l C₀ ⊆ H.shell l C := fun p hp => ⟨hp.1.trans hC₀, hp.2⟩
  refine ⟨hG.frame_eq, fun x hx => hG.form_eq x fun j hj => hx j (image_mono hsub hj),
    fun j p hp => ?_, fun j p hp y => ?_⟩
  · by_cases hp' : p ∈ H.shell l C₀
    · obtain ⟨y, hy, h⟩ := hG.exists_vector_eq j p hp'
      have h0 : 0 ≤ C₀ := (norm_nonneg _).trans hy.norm_le
      refine ⟨y, ⟨hy.norm_le.trans hC₀, hy.apply_two_eq_zero, hy.nonneg, hy.nonpos, fun h =>
        (hy.one_le h).trans (mul_le_mul_of_nonneg_right hC₀ hy.nonneg), fun h h' => ?_⟩, h⟩
      have h1 := hy.one_le_neg h h'
      have h2 : 0 < -(p 2 * y 2) := pos_of_mul_pos_right (a := C₀) (by linarith) h0
      linarith [mul_le_mul_of_nonneg_right hC₀ h2.le]
    · have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.1.trans_lt hCB)
      obtain ⟨k, hk, h1⟩ := ExactField.exists_vector_eq_smul_vector (F := F₀) (N := G)
        (extDeriv_congr_of_eventuallyEq ((key (j := j) hp hp').mono fun y hy =>
          (hy.1.trans hy.2).trans (by rw [hF₀])))
      have h2 := hN.vector_field hf hρ j hpB
      have h3 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = ‖p‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      refine ⟨(2⁻¹ : ℝ) • !₂[p 0, p 1, -2 * p 2], ⟨?_, fun h => ?_, ?_, fun _ => ?_, fun h => ?_,
        fun _ h => ?_⟩, k / ρ, div_pos hk hρ, ?_⟩
      · have h4 : ‖!₂[p 0, p 1, -2 * p 2]‖ ≤ 2 * ‖p‖ := by
          refine le_of_sq_le_sq ?_ (by positivity)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, ← h3]
          simp
          linarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_abs (p 2)]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hp.1]
      · simp [h]
      · change 0 ≤ p 0 * (2⁻¹ * p 0) + p 1 * (2⁻¹ * p 1)
        linarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]
      · change p 2 * (2⁻¹ * (-2 * p 2)) ≤ 0
        linarith [mul_self_nonneg (p 2)]
      · change 1 ≤ C * (p 0 * (2⁻¹ * p 0) + p 1 * (2⁻¹ * p 1))
        have h4 := (Real.le_sqrt' (one_pos.trans hR1)).1 h
        nlinarith
      · change 1 ≤ -(C * (p 2 * (2⁻¹ * (-2 * p 2))))
        have h5 : 1 ≤ p 2 ^ 2 := by
          rw [← sq_abs]
          exact one_le_pow₀ (by linarith)
        nlinarith
      · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
        refine h1.trans (((congrArg (k • ·) h2).trans ?_).trans
          (congrArg ((zeroSign j * (k / ρ)) • ·) (map_smul D 2⁻¹ _)).symm)
        change k • (zeroSign j / (2 * ρ)) • D _ = (zeroSign j * (k / ρ)) • (2⁻¹ : ℝ) • D _
        rw [smul_smul, smul_smul]
        congr 1
        field_simp
  · intro x y'
    by_cases hp' : p ∈ H.shell l C₀
    · exact (hG.abs_form_sub_le j p hp' y).trans (by gcongr)
    · rw [(key hp hp').self_of_nhds.1, sub_self, abs_zero]
      positivity

/-- The direction of the field near a zero. -/
private theorem HasTurnedHandles.vector_ball (hG : N.HasTurnedHandles l C₀ t G) (hl : H.core < l)
    (hB : H.core < B) (hC : C₀ < B) (hF₀ : F₀.form = F.form)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hN : N.IsFlat ρ f) (hμ : 0 < μ)
    (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ < 1) :
    let x := N.handle j p
    let v : EuclideanSpace ℝ (Fin 3) := G.vector (G.field x) x
    let ζ : Fin 3 → ℝ := (1 - t) • ![p 0 / 2, p 1 / 2, -p 2] + t • H.field p
    v = zeroSign j • mfderiv (𝓡 3) (𝓡 3) (N.handle j) p (μ⁻¹ • WithLp.toLp 2 ζ) := by
  intro x v ζ
  have hpc : ‖p‖ ≤ H.core := (hp.trans H.one_lt_core).le
  have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hpc.trans_lt hB)
  have h1 : G.field x = zeroSign j • ζ := N.field_handle hμ hF₀ hf hN (s := t) hG.frame_eq
    ⟨mem_ball_zero_iff.2 hp, hpB⟩ (hG.extDeriv_form_eq hl hB hC j hpc)
  have h2 : H.vector ζ p = WithLp.toLp 2 ζ := by
    refine Eq.trans ?_ (sum_smul_single (WithLp.toLp 2 ζ))
    simp only [ExactField.vector, H.frame_eq_single (mem_ball_zero_iff.2 hp)]
    rfl
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
  let V (a : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := N.vector a x
  have h3 : D (WithLp.toLp 2 ζ) = μ • V ζ := h2 ▸ (N.isScaled j).mfderiv_vector hpB ζ
  have h4 : v = V (zeroSign j • ζ) := by
    simp only [v, V, ExactField.vector, hG.frame_eq, h1]
    rfl
  have h5 : V (zeroSign j • ζ) = zeroSign j • V ζ := by
    simp only [V, ← N.coord_symm_apply]
    exact map_smul _ _ _
  change v = zeroSign j • D (μ⁻¹ • WithLp.toLp 2 ζ)
  rw [h4, h5, map_smul, h3, inv_smul_smul₀ hμ.ne']

/-- The direction of the field in the core of a handle. -/
private theorem HasTurnedHandles.exists_direction (hG : N.HasTurnedHandles l C₀ t G)
    (hl : H.core < l) (hB : H.core < B) (hC : C₀ < B) (ht : t ∈ Icc 0 1) (hF₀ : F₀.form = F.form)
    (hρ : 0 < ρ) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hN : N.IsFlat ρ f)
    (hH : H.IsRise l C₀ h e r C) (hr : r < 1) (hμ : 0 < μ) (j : Fin g ⊕ Fin g)
    {p : EuclideanSpace ℝ (Fin 3)} (hp0 : p ≠ 0) (hp : ‖p‖ ≤ H.core) :
    let x := N.handle j p
    let v : EuclideanSpace ℝ (Fin 3) := G.vector (G.field x) x
    ∃ y : EuclideanSpace ℝ (Fin 3), v = zeroSign j • mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y ∧
      (0 < fderiv ℝ h p y ∧ |H.restForm e t p y| ≤ C * fderiv ℝ h p y) ∧
        (p 2 = 0 → y 2 = 0) := by
  intro x v
  have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.trans_lt hB)
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
  let W (a : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := H.vector a p
  set X : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, -2 * p 2] with hX
  have hH0 : 0 < fderiv ℝ h p (W (H.field p)) ∧ 0 < fderiv ℝ h p X := hH.rise_pos p hp0
  have hH2 : p 2 = 0 → W (H.field p) 2 = 0 := H.vector_apply_two p
  rcases le_or_gt ‖p‖ r with hpr | hpr
  · -- near the zero
    have hp1 : p ∈ ball 0 1 := mem_ball_zero_iff.2 (hpr.trans_lt hr)
    have hv : W (H.field p) = WithLp.toLp 2 (H.field p) := by
      refine Eq.trans ?_ (sum_smul_single (WithLp.toLp 2 (H.field p)))
      simp only [W, ExactField.vector, H.frame_eq_single hp1]
      rfl
    set ζ : Fin 3 → ℝ := (1 - t) • ![p 0 / 2, p 1 / 2, -p 2] + t • H.field p with hζ
    have h5 : WithLp.toLp 2 ζ = ((1 - t) / 2) • X + t • W (H.field p) := by
      rw [hζ, hv]
      ext i
      fin_cases i <;> simp [X] <;> ring
    have h6 : 0 < fderiv ℝ h p (μ⁻¹ • WithLp.toLp 2 ζ) := by
      rw [map_smul, h5, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      refine mul_pos (inv_pos.2 hμ) ?_
      rcases ht.1.eq_or_lt with rfl | ht0
      · simpa using hH0.2
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hH0.2.le)
          (mul_pos ht0 hH0.1)
    refine ⟨μ⁻¹ • WithLp.toLp 2 ζ, hG.vector_ball hl hB hC hF₀ hf hN hμ j (hpr.trans_lt hr),
      ⟨h6, ?_⟩, fun h7 => ?_⟩
    · have h7 : H.restForm e t p (μ⁻¹ • WithLp.toLp 2 ζ) = 0 := by
        rw [H.restForm_apply, hH.form_sub_eq p hpr]
        change t * -(p 2 * (H.field p 0 * (μ⁻¹ * ((1 - t) * (p 1 / 2) + t * H.field p 1)) -
          H.field p 1 * (μ⁻¹ * ((1 - t) * (p 0 / 2) + t * H.field p 0)))) -
            (1 - t) * (p 2 / 2 * (p 0 * (μ⁻¹ * ((1 - t) * (p 1 / 2) + t * H.field p 1)) -
              p 1 * (μ⁻¹ * ((1 - t) * (p 0 / 2) + t * H.field p 0)))) = 0
        ring
      rw [h7, abs_zero]
      exact mul_nonneg (hH.nonneg hr) h6.le
    · have h8 : H.field p 2 = 0 := by simpa [hv] using hH2 h7
      change μ⁻¹ * ((1 - t) * -p 2 + t * H.field p 2) = 0
      rw [h7, h8]
      ring
  · obtain ⟨k, hk, h1⟩ := ExactField.exists_vector_eq_add (F := F₀) (G := N.toExactField) (G' := G)
      (x := x) (s := t) hG.frame_eq.symm
        (by rw [hF₀]; exact hG.extDeriv_form_eq hl hB hC j hp)
    have h4 (y : EuclideanSpace ℝ (Fin 3)) (hy : y = W (H.field p) ∨ y = X) :
        |H.restForm e t p y| ≤ C * fderiv ℝ h p y := by
      have h5 (A q : ℝ) : |t * A - (1 - t) * (p 2 / 2 * q)| ≤ |A| + |p 2 * q| := by
        have h5 : (1 - t) * (p 2 / 2 * q) = (1 - t) / 2 * (p 2 * q) := by ring
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        · rw [h5, abs_mul, abs_of_nonneg (by linarith [ht.2])]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
      exact (h5 _ _).trans (hH.abs_form_sub_le p hpr.le hp y hy)
    refine ⟨((1 - t) * (k / (2 * ρ))) • X + (t / μ) • W (H.field p), ?_,
      abs_le_of_combination _ (H.restForm e t p) ?_ ?_ ?_ ⟨hH0.2, h4 _ (.inr rfl)⟩
        ⟨hH0.1, h4 _ (.inl rfl)⟩, fun h5 => ?_⟩
    · let V (a : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := N.vector a x
      have h5 : D (W (H.field p)) = μ • V (H.field p) := (N.isScaled j).mfderiv_vector hpB _
      have h6 : V (N.field x) = zeroSign j • V (H.field p) := by
        simp only [V, x]
        rw [(N.isScaled j).field_apply p hpB, ← N.coord_symm_apply, ← N.coord_symm_apply]
        exact map_smul _ _ _
      let v₀ : EuclideanSpace ℝ (Fin 3) := F₀.vector (F₀.field x) x
      have h7 : v₀ = (zeroSign j / (2 * ρ)) • D X := hN.vector_field hf hρ j hpB
      replace h1 : v = ((1 - t) * k) • v₀ + t • V (N.field x) := h1
      change v = zeroSign j • D _
      rw [h1, h6, h7, map_add, map_smul, map_smul, h5, smul_smul (t / μ), div_mul_cancel₀ _ hμ.ne']
      module
    · exact mul_nonneg (sub_nonneg.2 ht.2) (by positivity)
    · exact div_nonneg ht.1 hμ.le
    · rcases ht.1.eq_or_lt with rfl | ht0
      · rw [zero_div, add_zero, sub_zero, one_mul]
        positivity
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (by positivity))
          (div_pos ht0 hμ)
    · simp [X, h5, hH2 h5]

/-- Off the cores the second function is zero. -/
private theorem mfderiv_eq_zero (N : AlignedField F A H P ν ε δ μ B) (hB : H.core < B) {u' : M → ℝ}
    (hu' : ∀ x, (∀ j, x ∉ N.handle j '' closedBall 0 H.core) → u' x = 0) {x : M}
    (hx : ∀ j, x ∉ N.handle j '' closedBall 0 H.core) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' x = 0 := by
  have h1 : u' =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(N.isClosed_iUnion_handle (isCompact_closedBall 0 _)
      (closedBall_subset_ball hB)).isOpen_compl.mem_nhds (by simpa using hx)] with y hy
    exact hu' y fun j hj => hy (mem_iUnion.2 ⟨j, hj⟩)
  rw [h1.mfderiv_eq, mfderiv_const]
  rfl

/-- The growth of the functions in the handles. -/
private theorem HasTurnedHandles.exists_growth {thin' : Set (S × ℝ)}
    {F₀ : PlugField o ι a b c thin' T L} {K K' μ' : ℝ} {u u' v : M → ℝ}
    (hG : N.HasTurnedHandles l C₀ t G) (hl : H.core < l) (hB : H.core < B) (hC : C₀ < B)
    (ht : t ∈ Icc 0 1) (hF₀ : F.form = F₀.form)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) F₀.scale (f j)) (hN : N.IsFlat F₀.scale f)
    (hH : H.IsRise l C₀ h e r C) (hr : r < 1) (hμ : 0 < μ) (hK : C * μ ^ 2 < K) (hK0 : 0 < K')
    (hK' : C * μ ^ 2 ≤ μ' * K')
    (hh : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
      let x := N.handle j p
      let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
      F₀.form x (fun _ => y') + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y') =
        zeroSign j * (K * fderiv ℝ h p y - μ ^ 2 * (p 2 * (p 0 * y 1 - p 1 * y 0) / 2)) ∧
      T / (2 * π) * ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F₀.winding x y') / F₀.winding x).im +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x y') = zeroSign j * (K' * fderiv ℝ h p y))
    (hu'0 : ∀ x, (∀ j, x ∉ N.handle j '' closedBall 0 H.core) → u' x = 0)
    (hN' : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
      let x := N.handle j p
      let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
      N.form x (fun _ => y') + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' x y') =
        F.form x (fun _ => y') + zeroSign j * μ ^ 2 * (H.form p (fun _ => y) - fderiv ℝ e p y +
          p 2 * (p 0 * y 1 - p 1 * y 0) / 2)) {G' : ExactField o}
    (hG' : ∀ x, G'.vector (G'.field x) x = G.vector (G.field x) x)
    (hG'' : ∀ x, ∀ y : TangentSpace (𝓡 3) x, G'.form x (fun _ => y) = G.form x (fun _ => y) +
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y) + t * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' x y))
    (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp0 : p ≠ 0)
    (hp : p ∈ closedBall 0 H.core ∪ H.shell l C₀) :
    let x := N.handle j p
    0 < G'.density x ∧ 0 < F₀.timeSpeed G' x + G'.dirDeriv v x (G'.field x) ∧
      (p 2 = 0 → |G'.density x - F₀.form x (fun _ => G'.vector (G'.field x) x) -
          G'.dirDeriv u x (G'.field x)| ≤
            μ' * (F₀.timeSpeed G' x + G'.dirDeriv v x (G'.field x)) ∧
        ∃ y : EuclideanSpace ℝ (Fin 3), y 2 = 0 ∧
          mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y = G'.vector (G'.field x) x) := by
  intro x
  have hpB : p ∈ ball 0 B := hp.elim (fun h1 => closedBall_subset_ball hB h1) fun h1 =>
    mem_ball_zero_iff.2 (h1.1.trans_lt hC)
  have hσ := zeroSign_mul_self j
  let β (E : ExactField o) : ℝ := E.form x fun _ => G'.vector (G'.field x) x
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
  let q (y : EuclideanSpace ℝ (Fin 3)) : ℝ := p 2 * (p 0 * y 1 - p 1 * y 0)
  have hq (k : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : q (k • y) = k * q y := by
    simp only [PiLp.smul_apply, smul_eq_mul, q]
    ring
  have h5 : G'.density x = β G + G'.dirDeriv u x (G'.field x) + t * G'.dirDeriv u' x (G'.field x) :=
    hG'' x (G'.vector (G'.field x) x)
  obtain ⟨y, hy, hy0, hyb, hy2⟩ : ∃ y : EuclideanSpace ℝ (Fin 3),
      (G'.vector (G'.field x) x : EuclideanSpace ℝ (Fin 3)) = zeroSign j • D y ∧
      0 < fderiv ℝ h p y ∧ |G'.density x - β F₀.toExactField - G'.dirDeriv u x (G'.field x) -
        μ ^ 2 * q y / 2| ≤ C * μ ^ 2 * fderiv ℝ h p y ∧ (p 2 = 0 → y 2 = 0) := by
    rcases hp with hp | hp
    · -- the core
      rw [mem_closedBall_zero_iff] at hp
      obtain ⟨y, hy, ⟨hy0, hyb⟩, hy2⟩ := hG.exists_direction hl hB hC ht hF₀.symm F₀.scale_pos hf hN
        hH hr hμ j hp0 hp
      refine ⟨y, (hG' x).trans hy, hy0, ?_, hy2⟩
      have hv : mfderiv (𝓡 3) (𝓡 3) (N.handle j) p (zeroSign j • y) = G'.vector (G'.field x) x :=
        (map_smul D _ _).trans (hy.symm.trans (hG' x).symm)
      have h3 := hN' j p hpB (zeroSign j • y)
      have h4 := H.restForm_apply e t p (zeroSign j • y)
      simp only [hv] at h3
      rw [map_smul, smul_eq_mul] at h4
      let η : ℝ := H.form p (fun _ => zeroSign j • y) - fderiv ℝ e p (zeroSign j • y)
      replace h3 : β N.toExactField + G'.dirDeriv u' x (G'.field x) =
        β F.toExactField + zeroSign j * μ ^ 2 * (η + q (zeroSign j • y) / 2) := h3
      have h6 : p 2 / 2 * (p 0 * (zeroSign j • y) 1 - p 1 * (zeroSign j • y) 0) =
          q (zeroSign j • y) / 2 := by
        simp only [q]
        ring
      replace h4 : zeroSign j * H.restForm e t p y =
          t * η - (1 - t) * (q (zeroSign j • y) / 2) := h4.trans (by rw [h6])
      rw [hq] at h3 h4
      have h7 : β G = (1 - t) * β F.toExactField + t * β N.toExactField := by
        simp only [β]
        rw [hG.form_eq x (N.notMem_image_shell hl hB hC j hp)]
        rfl
      have h8 : β F₀.toExactField = β F.toExactField := by
        simp only [β, hF₀]
      have h9 : G'.density x - β F₀.toExactField - G'.dirDeriv u x (G'.field x) -
          μ ^ 2 * q y / 2 = μ ^ 2 * H.restForm e t p y := by
        linear_combination h5 + h7 - h8 + t * h3 - zeroSign j * μ ^ 2 * h4 +
          (μ ^ 2 * H.restForm e t p y + μ ^ 2 * q y / 2) * hσ
      rw [h9, abs_mul, abs_of_nonneg (sq_nonneg μ)]
      exact (mul_le_mul_of_nonneg_left hyb (sq_nonneg μ)).trans_eq (by ring)
    · -- the shell
      obtain ⟨y, hy, k, hk, h1⟩ := hG.exists_vector_eq j p hp
      obtain ⟨h2, h3⟩ := hH.shell_le p hp y hy
      have hx (i) : x ∉ N.handle i '' closedBall 0 H.core := by
        rintro ⟨p', hp', hpx⟩
        obtain ⟨-, rfl⟩ := N.eq_of_handle_eq_handle (closedBall_subset_ball hB hp') hpB hpx
        exact (H.core_lt_norm_of_mem_shell hl hp).not_ge (mem_closedBall_zero_iff.1 hp')
      have hv : D ((zeroSign j * k) • y) = G'.vector (G'.field x) x :=
        (map_smul D _ _).trans (h1.symm.trans (hG' x).symm)
      have h4 := hG.abs_form_sub_le j p hp ((zeroSign j * k) • y)
      replace h4 : |β G - β N.toExactField| ≤ C₀ * μ ^ 2 * ‖(zeroSign j * k) • y‖ := by
        simp only [β, ← hv]
        exact h4
      have h6 : β N.toExactField = β F₀.toExactField := by
        simp only [β]
        rw [N.form_eq x hx, hF₀]
      have h7 : G'.dirDeriv u' x (G'.field x) = 0 := by
        rw [ExactField.dirDeriv, N.mfderiv_eq_zero hB hu'0 hx]
        rfl
      refine ⟨k • y, ?_, ?_, ?_, fun h => ?_⟩
      · rw [← hv, map_smul, map_smul, smul_smul]
      · rw [map_smul]
        exact mul_pos hk h2
      · rw [hq, map_smul, smul_eq_mul]
        have h8 : G'.density x - β F₀.toExactField - G'.dirDeriv u x (G'.field x) -
            μ ^ 2 * (k * q y) / 2 = (β G - β N.toExactField) - μ ^ 2 * k / 2 * q y := by
          linear_combination h5 + h6 + t * h7
        rw [h8]
        refine (abs_sub _ _).trans ((add_le_add_left h4 _).trans ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_zeroSign, one_mul, abs_of_pos hk, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ μ ^ 2 * k / 2)]
        have h9 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ μ ^ 2 * k)
        have h10 : 0 ≤ μ ^ 2 * k * |q y| := by positivity
        simp only [q] at h10 ⊢
        linarith
      · simp [hy.apply_two_eq_zero h]
  have hv : mfderiv (𝓡 3) (𝓡 3) (N.handle j) p (zeroSign j • y) = G'.vector (G'.field x) x :=
    (map_smul D _ _).trans hy.symm
  obtain ⟨h1, h2⟩ := hh j p hpB (zeroSign j • y)
  simp only [hv] at h1 h2
  rw [map_smul] at h1 h2
  replace h1 : β F₀.toExactField + G'.dirDeriv u x (G'.field x) = zeroSign j *
    (K * (zeroSign j * fderiv ℝ h p y) - μ ^ 2 * (q (zeroSign j • y) / 2)) := h1
  replace h2 : F₀.timeSpeed G' x + G'.dirDeriv v x (G'.field x) =
    zeroSign j * (K' * (zeroSign j * fderiv ℝ h p y)) := h2
  rw [hq] at h1
  have h6 : F₀.timeSpeed G' x + G'.dirDeriv v x (G'.field x) = K' * fderiv ℝ h p y := by
    linear_combination h2 + K' * fderiv ℝ h p y * hσ
  have h7 : β F₀.toExactField + G'.dirDeriv u x (G'.field x) =
      K * fderiv ℝ h p y - μ ^ 2 * q y / 2 := by
    linear_combination h1 + (K * fderiv ℝ h p y - μ ^ 2 * q y / 2) * hσ
  refine ⟨?_, ?_, fun hp2 => ⟨?_, _, ?_, hv⟩⟩
  · linarith [(abs_le.1 hyb).1, mul_lt_mul_of_pos_right hK hy0]
  · rw [h6]
    exact mul_pos hK0 hy0
  · have hq0 : q y = 0 := by simp only [q, hp2, zero_mul]
    rw [hq0, mul_zero, zero_div, sub_zero] at hyb
    refine hyb.trans ?_
    rw [h6, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hK' hy0.le
  · simp [hy2 hp2]

/-- Near the zeros the lines come closer to the planes, or move away from them. -/
private theorem HasTurnedHandles.eventually_le (hG : N.HasTurnedHandles l C₀ t G) (hl : H.core < l)
    (hB : H.core < B) (hC : C₀ < B) (ht : t ∈ Icc 0 1) (hF₀ : F₀.form = F.form)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hN : N.IsFlat ρ f) (hμ : 0 < μ)
    (j : Fin g ⊕ Fin g) : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ), ∃ q : ℂ × ℝ,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) p q = G.vector (G.field (f j p)) (f j p) ∧
        zeroSign j * (p.2 * q.2) ≤ 0 := by
  obtain ⟨k, m, hm, hk, -, h1⟩ := hN.exists_eq hf j
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (pow_pos hm 2).ne (by simpa using hk)
  have h2 : Tendsto (fun p : ℂ × ℝ => spacePoint (p.1 / k, p.2 / m)) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun p : ℂ × ℝ => spacePoint (p.1 / k, p.2 / m) :=
      isBoundedLinearMap_spacePoint.continuous.comp (by fun_prop)
    have h3 : spacePoint ((0 : ℂ × ℝ).1 / k, (0 : ℂ × ℝ).2 / m) = 0 := by
      rw [Prod.fst_zero, Prod.snd_zero, zero_div, zero_div]
      exact isBoundedLinearMap_spacePoint.map_zero
    exact h3 ▸ h2.tendsto 0
  filter_upwards [h2 (ball_mem_nhds 0 one_pos)] with p hp
  obtain ⟨q, rfl⟩ : ∃ q : ℂ × ℝ, p = (k * q.1, m * q.2) :=
    ⟨(p.1 / k, p.2 / m), by simp [mul_div_cancel₀, hk0, hm.ne']⟩
  replace hp : ‖spacePoint q‖ < 1 := by simpa [hk0, hm.ne'] using hp
  obtain ⟨-, h3, h4⟩ := h1 q (mem_ball_zero_iff.2 (hp.trans (H.one_lt_core.trans hB)))
  have h5 := hG.vector_ball hl hB hC hF₀ hf hN hμ j hp
  set ζ : Fin 3 → ℝ := (1 - t) • ![spacePoint q 0 / 2, spacePoint q 1 / 2, -spacePoint q 2] +
    t • H.field (spacePoint q) with hζ
  let y : ℂ × ℝ := ((zeroSign j * μ⁻¹) • (ζ 0 + ζ 1 * I), (zeroSign j * μ⁻¹) * ζ 2)
  have h6 : zeroSign j • μ⁻¹ • WithLp.toLp 2 ζ = spacePoint y := by
    ext i
    fin_cases i <;> simp [y, spacePoint, mul_assoc]
  have h7 : G.vector (G.field (N.handle j (spacePoint q))) (N.handle j (spacePoint q)) =
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint q) (spacePoint y) := by
    rw [← h6]
    exact h5.trans (map_smul (mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint q)) _ _).symm
  refine ⟨(k * y.1, m * y.2), ?_, ?_⟩
  · rw [h4, h3] at h7
    exact h7.symm
  · have h8 : H.field (spacePoint q) 2 = -(H.rate q.1.re * q.2) := by
      rw [H.isFlatRay.field_apply q (.inl (by
        change ‖q.1‖ ^ 2 + q.2 ^ 2 < 1
        rw [← norm_spacePoint_sq]
        exact pow_lt_one₀ (norm_nonneg _) hp two_ne_zero)), one_smul]
      rfl
    have h9 : (1 - t) * -q.2 + t * H.field (spacePoint q) 2 =
        -((1 - t + t * H.rate q.1.re) * q.2) := by
      rw [h8]
      ring
    have h10 := H.isRayProfile.deriv_mem_Icc q.1.re
    have h11 : 0 ≤ 1 - t + t * H.rate q.1.re :=
      add_nonneg (sub_nonneg.2 ht.2) (mul_nonneg ht.1 (by linarith [h10.1, h10.2]))
    change zeroSign j * (m * q.2 * (m * (zeroSign j * μ⁻¹ *
      ((1 - t) * -q.2 + t * H.field (spacePoint q) 2)))) ≤ 0
    have h12 : zeroSign j * (m * q.2 * (m * (zeroSign j * μ⁻¹ *
        -((1 - t + t * H.rate q.1.re) * q.2)))) =
          -((m * q.2) ^ 2 * μ⁻¹ * (1 - t + t * H.rate q.1.re)) := by
      linear_combination -((m * q.2) ^ 2 * μ⁻¹ * (1 - t + t * H.rate q.1.re)) * zeroSign_mul_self j
    rw [h9, h12]
    exact neg_nonpos.2 (by positivity)

/-- Off the handles the fields have the lines of the plug. -/
private theorem HasTurnedHandles.form_vector_eq {u u' : M → ℝ} {G' : ExactField o}
    (hG : N.HasTurnedHandles l C₀ t G) (hB : H.core < B) (hC : C₀ < B) (hF₀ : F.form = F₀.form)
    (hu'0 : ∀ x, (∀ j, x ∉ N.handle j '' closedBall 0 H.core) → u' x = 0)
    (hG' : ∀ x, G'.vector (G'.field x) x = G.vector (G.field x) x)
    (hG'' : ∀ x, ∀ y : TangentSpace (𝓡 3) x, G'.form x (fun _ => y) = G.form x (fun _ => y) +
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y) + t * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' x y))
    {x : M} (hx : ∀ j, x ∉ N.handle j '' (closedBall 0 H.core ∪ H.shell l C₀)) :
    (∀ y : TangentSpace (𝓡 3) x, G'.form x (fun _ => y) =
      F₀.form x (fun _ => y) + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y)) ∧
    ∃ k : ℝ, 0 < k ∧ G'.vector (G'.field x) x = k • F₀.vector (F₀.field x) x := by
  have h1 (j) : x ∉ N.handle j '' closedBall 0 H.core := fun h =>
    hx j (image_mono subset_union_left h)
  have h2 : ∀ᶠ y in 𝓝 x, G.form y = F₀.form y := by
    filter_upwards [hG.eventually_form_eq hC fun j h => hx j (image_mono subset_union_right h),
      N.eventually_form_eq hB h1] with y hy hy'
    rw [hy, hy', ← add_smul, sub_add_cancel, one_smul, hF₀]
  constructor
  · intro y
    rw [hG'', h2.self_of_nhds, N.mfderiv_eq_zero hB hu'0 h1]
    change _ + t * (0 : ℝ) = _
    ring
  · obtain ⟨k, hk, h3⟩ := ExactField.exists_vector_eq_smul_vector (F := F₀) (N := G)
      (extDeriv_congr_of_eventuallyEq h2)
    exact ⟨k, hk, (hG' x).trans h3⟩

end AlignedField

/-- Fields with turned handles have the zeros and nearly the lines of the plug, after we add
differentials to their one-forms. -/
theorem AlignedField.HasTurnedHandles.hasSaddles [T2Space M] {thin' : Set (S × ℝ)}
    {F₀ : PlugField o ι a b c thin' T L} {F : PlugField o ι a b c thin T L} {A : Set M}
    {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {l C₀ t : ℝ} {G : ExactField o}
    (hG : N.HasTurnedHandles l C₀ t G) (hl : H.core < l) (ht : t ∈ Icc 0 1) (hF₀ : F.form = F₀.form)
    (hd : Pairwise fun i j => Disjoint (Sum.elim F₀.lower F₀.upper i).target
      (Sum.elim F₀.lower F₀.upper j).target)
    (hN : N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper)) {h e : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r r' C K K' μ' : ℝ} (hH : H.IsRise l C₀ h e r' C) (hr' : r' ∈ Ioo 0 1) (hμ : 0 < μ)
    (hB : H.core < B) (hC : C₀ < B)
    (hr : ∀ j, N.handle j '' ball 0 B ⊆ ⇑(Sum.elim F₀.lower F₀.upper j) '' closedBall 0 r)
    (hK : C * μ ^ 2 < K) (hK' : C * μ ^ 2 ≤ μ' * K') {u u' v : M → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u')
    (huv : ∀ j, u (Sum.elim F₀.lower F₀.upper j 0) = 0 ∧ v (Sum.elim F₀.lower F₀.upper j 0) = 0)
    (hF : ∀ x, F₀.field x ≠ 0 → 0 < F₀.density x + F₀.dirDeriv u x (F₀.field x) ∧
      (F₀.winding x ≠ 0 → 0 < F₀.timeSpeed F₀.toExactField x + F₀.dirDeriv v x (F₀.field x)))
    (hh : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
      let x := N.handle j p
      let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
      F₀.form x (fun _ => y') + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y') =
        zeroSign j * (K * fderiv ℝ h p y - μ ^ 2 * (p 2 * (p 0 * y 1 - p 1 * y 0) / 2)) ∧
      T / (2 * π) * ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F₀.winding x y') / F₀.winding x).im +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x y') = zeroSign j * (K' * fderiv ℝ h p y))
    (hu'0 : ∀ x, (∀ j, x ∉ N.handle j '' closedBall 0 H.core) → u' x = 0)
    (hN' : ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
      let x := N.handle j p
      let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
      N.form x (fun _ => y') + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' x y') =
        F.form x (fun _ => y') + zeroSign j * μ ^ 2 * (H.form p (fun _ => y) - fderiv ℝ e p y +
          p 2 * (p 0 * y 1 - p 1 * y 0) / 2)) {G' : ExactField o} (hG' : G'.frame = N.frame)
    (hG'' : G'.form = G.form + differential (𝓡 3) u + t • differential (𝓡 3) u') :
    F₀.HasSaddles (Sum.elim F₀.lower F₀.upper) G' u v r μ' := by
  set f := Sum.elim F₀.lower F₀.upper with hf0
  have hf (j) : F₀.IsFlatZero (zeroSign j) F₀.scale (f j) := by
    cases j
    exacts [F₀.isFlatZero_lower _, F₀.isFlatZero_upper _]
  have hB1 : 1 < B := H.one_lt_core.trans hB
  have hv' (x) : G'.vector (G'.field x) x = G.vector (G.field x) x := by
    have h1 : G'.field = G.field := funext₂ fun x i => by
      rw [G'.field_apply, G.field_apply, ExactField.extDeriv_form_eq hu hu' hG'', hG', hG.frame_eq]
    rw [h1, ExactField.vector, ExactField.vector, hG', hG.frame_eq]
  have hd' {u : M → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (x) (y : TangentSpace (𝓡 3) x) :
      differential (𝓡 3) u x (fun _ => y) = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y) := by
    have h1 := differential_apply (hu.mdifferentiable (by simp) x) y
    rwa [show ![y] = fun _ => y by ext i; fin_cases i; rfl] at h1
  have hG1 (x) (y : TangentSpace (𝓡 3) x) : G'.form x (fun _ => y) = G.form x (fun _ => y) +
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y) +
        t * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u' x y) := by
    rw [← hd' hu, ← hd' hu', hG'']
    rfl
  let Q : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 H.core ∪ H.shell l C₀
  have hQB {p} (hp : p ∈ Q) : p ∈ ball 0 B :=
    hp.elim (fun h => closedBall_subset_ball hB h) fun h => mem_ball_zero_iff.2 (h.1.trans_lt hC)
  have h0B : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 B := mem_ball_self (by linarith)
  -- the zeros
  have h0 (j) : N.handle j 0 = f j 0 := by
    obtain ⟨k, l, -, -, -, hq⟩ := hN.exists_eq hf j
    have h1 : spacePoint 0 = 0 := isBoundedLinearMap_spacePoint.map_zero
    simpa [h1, Prod.mk_zero_zero] using (hq 0 (h1 ▸ h0B)).2.1
  have hz {x} (hx : ∀ j, x ≠ f j 0) : F₀.field x ≠ 0 := fun h => by
    obtain ⟨i, h1 | h1⟩ := F₀.eq_of_field_eq_zero x h
    exacts [hx (.inl i) h1, hx (.inr i) h1]
  have hW {j x} (hx : x ∈ (f j).target) : F₀.winding x ≠ 0 := by
    obtain ⟨t, -, ht⟩ := F₀.winding_handles x (by
      cases j
      exacts [F₀.balls_subset _ (.inl hx), F₀.balls_subset _ (.inr hx)])
    exact ht ▸ exp_ne_zero _
  have hfN (j) {p} (hp : p ∈ ball 0 B) : N.handle j p ∈ (f j).target := by
    obtain ⟨q, rfl⟩ := exists_spacePoint p
    obtain ⟨k, l, -, -, -, hq⟩ := hN.exists_eq hf j
    rw [(hq q hp).2.1]
    exact (f j).map_source (hq q hp).1
  have hK0 (j : Fin g ⊕ Fin g) : 0 < K' := by
    let p := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have hp0 : p ≠ 0 := by simp [p]
    have hp : p ∈ ball 0 B := by simp [p, hB1]
    have h1 := (hF (N.handle j p) (hz fun i hi => hp0 (N.eq_of_handle_eq_handle hp h0B
      (hi.trans (h0 i).symm)).2)).2 (hW (hfN j hp))
    let y : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, -2 * p 2]
    have h2 : mfderiv (𝓡 3) (𝓡 3) (N.handle j) p ((zeroSign j / (2 * F₀.scale)) • y) =
        F₀.vector (F₀.field (N.handle j p)) (N.handle j p) :=
      (map_smul (mfderiv (𝓡 3) (𝓡 3) (N.handle j) p) _ _).trans
        (hN.vector_field hf F₀.scale_pos j hp).symm
    have h3 := (hh j p hp ((zeroSign j / (2 * F₀.scale)) • y)).2
    simp only [h2] at h3
    have h4 := h1.trans_eq h3
    have h5 : zeroSign j * (K' * fderiv ℝ h p ((zeroSign j / (2 * F₀.scale)) • y)) =
        K' * (fderiv ℝ h p y / (2 * F₀.scale)) := by
      rw [map_smul, smul_eq_mul]
      linear_combination K' * (fderiv ℝ h p y / (2 * F₀.scale)) * zeroSign_mul_self j
    exact pos_of_mul_pos_left (h5 ▸ h4) (div_nonneg (hH.rise_pos p hp0).2.le
      (by linarith [F₀.scale_pos]))
  have hgrow (j) {p} (hp0 : p ≠ 0) (hp : p ∈ Q) := hG.exists_growth hl hB hC ht hF₀ hf hN hH hr'.2
    hμ hK (hK0 j) hK' hh hu'0 hN' hv' hG1 j hp0 hp
  -- off the handles
  have hout {x} (hx : ∀ j, x ∉ N.handle j '' Q) :=
    hG.form_vector_eq (F₀ := F₀.toExactField) hB hC hF₀ hu'0 hv' hG1 hx
  have hpos {x} (hx : ∀ j, x ∉ N.handle j '' Q) : ∃ k : ℝ, 0 < k ∧
      G'.density x = k * (F₀.density x + F₀.dirDeriv u x (F₀.field x)) ∧
      F₀.timeSpeed G' x + G'.dirDeriv v x (G'.field x) =
        k * (F₀.timeSpeed F₀.toExactField x + F₀.dirDeriv v x (F₀.field x)) := by
    obtain ⟨h1, k, hk, h2⟩ := hout hx
    refine ⟨k, hk, ?_, ?_⟩
    · have h3 : F₀.form x (fun _ => k • F₀.vector (F₀.field x) x) = k * F₀.density x :=
        ((F₀.form x).toMultilinearMap.map_smul_univ (fun _ => k) _).trans
          (by rw [Fin.prod_univ_one]; rfl)
      refine (h1 _).trans ?_
      rw [h2, h3, map_smul, mul_add]
      rfl
    · have h3 (z w : ℂ) (t : ℝ) : T / (2 * π) * (k • z / w).im + k • t =
          k * (T / (2 * π) * (z / w).im + t) := by
        rw [smul_div_assoc, smul_im, smul_eq_mul, smul_eq_mul]
        ring
      simp only [PlugField.timeSpeed, ExactField.dirDeriv, h2, map_smul]
      exact h3 _ _ _
  have hcase {x} (hx : ∀ j, x ≠ f j 0) : (∃ j p, p ≠ 0 ∧ p ∈ Q ∧ N.handle j p = x) ∨
      ∀ j, x ∉ N.handle j '' Q := by
    by_cases h1 : ∀ j, x ∉ N.handle j '' Q
    · exact .inr h1
    · push Not at h1
      obtain ⟨j, p, hp, rfl⟩ := h1
      exact .inl ⟨j, p, fun h2 => hx j (h2 ▸ h0 j), hp, rfl⟩
  have hplane {j} {p : ℂ × ℝ} (hp : p ∈ (f j).source) (h : p.2 = 0) :
      (∃ q ∈ Q, q 2 = 0 ∧ N.handle j q = f j p ∧ ∀ y : EuclideanSpace ℝ (Fin 3), y 2 = 0 →
        ∃ z : ℂ, (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) p (z, (0 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv (𝓡 3) (𝓡 3) (N.handle j) q y) ∨ ∀ i, f j p ∉ N.handle i '' Q := by
    by_cases h1 : ∀ i, f j p ∉ N.handle i '' Q
    · exact .inr h1
    push Not at h1
    obtain ⟨i, q, hq, hqp⟩ := h1
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (hfN i (hQB hq)) (hqp ▸ (f j).map_source hp)
    obtain ⟨q', rfl⟩ := exists_spacePoint q
    obtain ⟨k, l, hl, -, -, h2⟩ := hN.exists_eq hf i
    obtain ⟨h3, h4, h5⟩ := h2 q' (hQB hq)
    obtain rfl : (k * q'.1, l * q'.2) = p := (f i).injOn h3 hp (h4.symm.trans hqp)
    refine .inl ⟨_, hq, (mul_eq_zero.1 h).resolve_left hl.ne', hqp, fun y hy => ?_⟩
    obtain ⟨⟨y, t⟩, rfl⟩ := exists_spacePoint y
    obtain rfl : t = 0 := hy
    refine ⟨k * y, ?_⟩
    rw [h5, mul_zero]
  have hv0 (j) : G'.vector (G'.field (f j 0)) (f j 0) = 0 := by
    have h1 := hG.vector_ball hl hB hC hF₀.symm hf hN hμ j (p := 0) (by simp)
    have h2 : (1 - t) • ![(0 : EuclideanSpace ℝ (Fin 3)) 0 / 2,
        (0 : EuclideanSpace ℝ (Fin 3)) 1 / 2, -(0 : EuclideanSpace ℝ (Fin 3)) 2] +
          t • H.field 0 = 0 := by
      rw [H.field_zero]
      ext i
      fin_cases i <;> simp
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) 0
    have h3 : zeroSign j • D (μ⁻¹ • WithLp.toLp 2 (0 : Fin 3 → ℝ)) = 0 := by simp
    rw [hv', ← h0 j]
    refine h1.trans ?_
    rw [h2]
    exact h3
  refine ⟨hu, hv, huv, fun x hx y => (hout fun j h1 => ?_).1 _, fun x hx => ?_, fun x hx hW => ?_,
    fun j p hp h => ?_, fun j => ?_, fun j p hp h => ?_⟩
  · exact hx j (hr j (image_mono (fun p => hQB) h1))
  · obtain ⟨j, p, hp0, hp, rfl⟩ | h1 := hcase hx
    · exact (hgrow j hp0 hp).1
    · obtain ⟨k, hk, h2, -⟩ := hpos h1
      exact h2 ▸ mul_pos hk (hF x (hz hx)).1
  · obtain ⟨j, p, hp0, hp, rfl⟩ | h1 := hcase hx
    · exact (hgrow j hp0 hp).2.1
    · obtain ⟨k, hk, -, h2⟩ := hpos h1
      exact h2 ▸ mul_pos hk ((hF x (hz hx)).2 hW)
  · obtain ⟨q, hq, hq2, hqp, h1⟩ | h1 := hplane hp h
    · by_cases hq0 : q = 0
      · subst hq0
        refine ⟨0, ?_⟩
        rw [← hqp, h0, hv0]
        exact map_zero (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) p)
      · obtain ⟨-, -, h2⟩ := hgrow j hq0 hq
        obtain ⟨-, y, hy, h3⟩ := h2 hq2
        obtain ⟨z, hz⟩ := h1 y hy
        exact ⟨z, by rw [← hqp, ← h3]; exact hz⟩
    · obtain ⟨-, k, hk, h2⟩ := hout h1
      have h3 : F₀.vector (F₀.field (f j p)) (f j p) = (zeroSign j / (2 * F₀.scale)) •
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) p (p.1, (0 : ℝ)) := by
        rw [(hf j).mfderiv_apply p hp, (hf j).field_apply p hp, ← F₀.coord_symm_apply,
          ← F₀.coord_symm_apply, ← map_smul]
        congr 1
        have h4 := F₀.scale_pos.ne'
        ext i
        fin_cases i <;> simp [h] <;> field_simp
      have h4 := map_smul (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) p) (k * (zeroSign j / (2 * F₀.scale)))
        (p.1, (0 : ℝ))
      rw [Prod.smul_mk, smul_zero] at h4
      exact ⟨_, by rw [h2, h3, smul_smul]; exact h4⟩
  · refine (hG.eventually_le hl hB hC ht hF₀.symm hf hN hμ j).mono fun p => ?_
    rintro ⟨q, hq, hq'⟩
    exact ⟨q, hq.trans (hv' _).symm, hq'⟩
  · intro x
    obtain ⟨q, hq, hq2, hqp, -⟩ | h1 := hplane hp h
    · by_cases hq0 : q = 0
      · subst hq0
        have h1 : G'.vector (G'.field x) x = 0 := by
          simp only [x]
          rw [← hqp, h0]
          exact hv0 j
        have h2 (E : ExactField o) : E.form x (fun _ => (0 : TangentSpace (𝓡 3) x)) = 0 :=
          (E.form x).map_coord_zero 0 rfl
        have h3 : |(0 : ℝ) - 0 - 0| ≤ μ' * (T / (2 * π) * ((0 : ℂ) / F₀.winding x).im + 0) := by
          simp
        simp only [ExactField.density, ExactField.dirDeriv, PlugField.timeSpeed, h1, h2, map_zero]
        exact h3
      · have h1 := ((hgrow j hq0 hq).2.2 hq2).1
        rwa [hqp] at h1
    · obtain ⟨k, hk, -, h2⟩ := hpos h1
      have h3 (i) : x ≠ f i 0 := fun h3 =>
        h1 i ⟨0, .inl (mem_closedBall_self (one_pos.trans H.one_lt_core).le), (h0 i).trans h3.symm⟩
      have h4 := (hF x (hz h3)).2 (hW ((f j).map_source hp))
      have h5 : G'.density x = _ := (hout h1).1 _
      have h6 : 0 ≤ μ' := nonneg_of_mul_nonneg_left
        ((by have := hH.nonneg hr'.2; positivity : 0 ≤ C * μ ^ 2).trans hK') (hK0 j)
      have h7 (a b : ℝ) : |a + b - a - b| = 0 := by ring_nf; exact abs_zero
      rw [h5, h2]
      exact (h7 _ _).le.trans (mul_nonneg h6 (mul_nonneg hk.le h4.le))

end SeibergWitten.HeegaardPlug
