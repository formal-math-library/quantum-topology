/-
The room around the exchange of two copies of a manifold.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeAngle

/-!
# The room around an exchange

Two copies of a manifold exchange the fields near the rays of the handles. There is room around the
boxes where they do: a function is one near them, and zero off boxes that are a little larger.

## Main definitions

* `SeibergWitten.HeegaardPlug.FineScale.roomBox`: the larger box in a handle.
* `SeibergWitten.HeegaardPlug.AlignedField.roomCutoff`: the function.
* `SeibergWitten.HeegaardPlug.AlignedField.exchangeRoom`: the interior of the set where it is one.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.tsupport_subset_exchangeRoom`: the exchange has room.
-/

open Filter Manifold Metric Real Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- A box in a handle, a little larger than the one of the exchange. -/
def FineScale.roomBox (s : FineScale w d) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc (-3 / 8) (s.right + 3 / 4 * s.room + 1 / 4) ∧ p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 32}

/-- A function in a handle that is one near the exchange, and zero off the larger box. -/
def FineScale.roomPart (s : FineScale w d) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  smoothTransition (2 - 8 * (p 0 - s.right - 3 / 4 * s.room)) * smoothTransition (16 * p 0 + 6) *
    smoothTransition (4 - 128 * (p 1 ^ 2 + p 2 ^ 2))

section Box

variable (s : FineScale w d)

/-- The larger box is in a ball. -/
theorem FineScale.roomBox_subset : s.roomBox ⊆ ball 0 (s.right + s.room) := by
  rintro p ⟨⟨h1, h2⟩, h3⟩
  have h4 := s.nine_le_room
  have h5 := s.right_pos
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg p) (by linarith), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  rcases le_total 0 (p 0) with h6 | h6 <;> nlinarith

theorem FineScale.contDiff_roomPart : ContDiff ℝ ∞ s.roomPart := by
  have h0 (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := by fun_prop
  exact ((smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    (((h0 0).sub contDiff_const).sub contDiff_const)))).mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul (h0 0)).add contDiff_const))).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (((h0 1).pow 2).add ((h0 2).pow 2)))))

theorem FineScale.roomPart_mem (p : EuclideanSpace ℝ (Fin 3)) : s.roomPart p ∈ Icc 0 1 := by
  have h0 (x : ℝ) := smoothTransition.nonneg x
  have h1 (x : ℝ) := smoothTransition.le_one x
  exact ⟨mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _),
    mul_le_one₀ (mul_le_one₀ (h1 _) (h0 _) (h1 _)) (h0 _) (h1 _)⟩

theorem FineScale.tsupport_roomPart_subset : tsupport s.roomPart ⊆ s.roomBox := by
  have h1 : IsClosed s.roomBox :=
    (isClosed_Icc.preimage (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0)).inter
      (isClosed_Iic.preimage
        (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 ^ 2 + p 2 ^ 2))
  refine closure_minimal (fun p hp => ?_) h1
  have h2 : smoothTransition (2 - 8 * (p 0 - s.right - 3 / 4 * s.room)) *
    smoothTransition (16 * p 0 + 6) * smoothTransition (4 - 128 * (p 1 ^ 2 + p 2 ^ 2)) ≠ 0 := hp
  have h3 {x : ℝ} (h : smoothTransition x ≠ 0) : 0 < x := by
    by_contra h'
    exact h (smoothTransition.zero_of_nonpos (not_lt.1 h'))
  have h4 := h3 (left_ne_zero_of_mul (left_ne_zero_of_mul h2))
  have h5 := h3 (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  have h6 := h3 (right_ne_zero_of_mul h2)
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- Near the box of the exchange the function is one. -/
theorem FineScale.eventually_roomPart_eq_one {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ Icc (-1 / 4) (s.right + 3 / 4 * s.room)) (hp' : p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64) :
    ∀ᶠ q in 𝓝 p, s.roomPart q = 1 := by
  obtain ⟨h1, h2⟩ := hp
  have h4 (i : Fin 3) : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := by fun_prop
  have h5 : ∀ᶠ q in 𝓝 p, q 0 < s.right + 3 / 4 * s.room + 1 / 8 :=
    (h4 0).continuousAt.eventually (gt_mem_nhds (by linarith))
  have h6 : ∀ᶠ q in 𝓝 p, -5 / 16 < q 0 :=
    (h4 0).continuousAt.eventually (lt_mem_nhds (by linarith))
  have h7 : ∀ᶠ q in 𝓝 p, q 1 ^ 2 + q 2 ^ 2 < 3 / 128 :=
    (((h4 1).pow 2).add ((h4 2).pow 2)).continuousAt.eventually (gt_mem_nhds (by
      simp only [Pi.add_apply, Pi.pow_apply]
      linarith))
  filter_upwards [h5, h6, h7] with q h5 h6 h7
  rw [roomPart, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith),
    one_mul, one_mul]

end Box

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)

namespace AlignedField

/-- **A function that is one near the exchange** of two copies, and zero off the handles. -/
def roomCutoff : M → ℝ :=
  N.coreFunction fun _ => s.roomPart

/-- **An open set around the exchange** of two copies. -/
def exchangeRoom : Set M :=
  interior {y | N.roomCutoff s y = 1}

theorem roomCutoff_handle (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
    N.roomCutoff s (N.handle j p) = s.roomPart p :=
  N.coreFunction_handle hp

/-- The points where the function is not zero are in the larger boxes. -/
theorem exists_of_roomCutoff_ne_zero {y : M} (hy : N.roomCutoff s y ≠ 0) :
    ∃ j, ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, s.roomPart p ≠ 0 ∧ N.handle j p = y := by
  by_cases h : ∃ j, y ∈ (N.handle j).target
  · obtain ⟨j, hj⟩ := h
    have h1 : (N.handle j).symm y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B :=
      (N.isScaled j).source_eq ▸ (N.handle j).map_target hj
    have h2 := (N.handle j).right_inv hj
    exact ⟨j, _, h1, by rwa [← N.roomCutoff_handle s j h1, h2], h2⟩
  · push Not at h
    exact (hy (N.coreFunction_eq_zero h)).elim

theorem roomCutoff_mem (y : M) : N.roomCutoff s y ∈ Icc 0 1 := by
  obtain h | h := eq_or_ne (N.roomCutoff s y) 0
  · simp [h]
  · obtain ⟨j, p, hp, -, rfl⟩ := N.exists_of_roomCutoff_ne_zero s h
    exact N.roomCutoff_handle s j hp ▸ s.roomPart_mem p

variable (hB : s.right + s.room ≤ B)
include hB

/-- Near the boxes of the exchange the function is one. -/
theorem eventually_roomCutoff_eq_one (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 0 ∈ Icc (-1 / 4) (s.right + 3 / 4 * s.room)) (hp' : p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64) :
    ∀ᶠ y in 𝓝 (N.handle j p), N.roomCutoff s y = 1 := by
  have h1 : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B := ball_subset_ball hB (s.roomBox_subset
    ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, hp'.trans (by norm_num)⟩)
  rw [← (N.handle j).map_nhds_eq ((N.isScaled j).source_eq ▸ h1), eventually_map]
  filter_upwards [s.eventually_roomPart_eq_one hp hp', isOpen_ball.mem_nhds h1] with q hq hq'
  exact (N.roomCutoff_handle s j hq').trans hq

variable [T2Space M]

theorem contMDiff_roomCutoff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (N.roomCutoff s) :=
  N.contMDiff_coreFunction hB (fun _ => s.tsupport_roomPart_subset.trans s.roomBox_subset)
    fun _ => s.contDiff_roomPart

/-- **The exchange has room.** -/
theorem tsupport_subset_exchangeRoom :
    tsupport (fun y => cos (N.exchangeAngle s y)) ⊆ N.exchangeRoom s := by
  have h0 : tsupport s.exchangeBox ⊆ ball 0 B :=
    s.tsupport_exchangeBox_subset.trans (ball_subset_ball hB)
  have h1 (j) : tsupport s.exchangeBox ⊆ (N.handle j).source := by rwa [(N.isScaled j).source_eq]
  have h2 : IsCompact (tsupport s.exchangeBox) :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) (isBounded_ball.subset h0)
  have h3 : IsClosed (⋃ j, N.handle j '' tsupport s.exchangeBox) := isClosed_iUnion_of_finite
    fun j => (h2.image_of_continuousOn ((N.handle j).continuousOn.mono (h1 j))).isClosed
  refine (closure_minimal (fun y hy => ?_) h3).trans (iUnion_subset fun j => ?_)
  · by_cases h : ∃ j, y ∈ (N.handle j).target
    · obtain ⟨j, hj⟩ := h
      have h4 : (N.handle j).symm y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B :=
        (N.isScaled j).source_eq ▸ (N.handle j).map_target hj
      refine mem_iUnion.2 ⟨j, _, subset_tsupport _ fun h5 => hy ?_, (N.handle j).right_inv hj⟩
      dsimp only
      rw [← (N.handle j).right_inv hj, N.exchangeAngle_handle s j h4, h5, sub_zero, mul_one,
        cos_pi_div_two]
    · push Not at h
      refine (hy ?_).elim
      dsimp only
      rw [exchangeAngle, N.coreFunction_eq_zero h, sub_zero, mul_one, cos_pi_div_two]
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (N.eventually_roomCutoff_eq_one s hB j
      (s.mem_of_mem_tsupport hp).1 (s.mem_of_mem_tsupport hp).2)

end AlignedField

end SeibergWitten.HeegaardPlug
