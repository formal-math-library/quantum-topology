/-
The directions of moving fields, cut off at the zeros of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeAngle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines

/-!
# The direction of a field off its zeros

Two copies of a manifold exchange their fields near the zeros of an aligned field. Elsewhere the
spinors are turned by the direction of the field. No unit field on the whole manifold has this
direction, so we cut it off at the zeros. The moving fields of the surfaces of discs have the same
zeros, and the same function cuts off their directions.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.zeroCutoff`: the function that cuts off the zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.exchangeUnit`: the direction of a field off the zeros.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.zeroCutoff_eq_one_of_exchangeAngle`: where the exchange
  is not complete, nothing is cut off.
* `SeibergWitten.HeegaardPlug.AlignedField.contMDiff_exchangeUnit`: the direction is smooth.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.isSteady_exchangeUnit`: the directions of
  the moving field of a surface come to rest, with all derivatives.
-/

open Filter Metric SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace SeibergWitten

private theorem dotProduct_self_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  Matrix.dotProduct_self_star_pos_iff.2 hv

/-- A smooth function that is `1 / √s` from `c` on. -/
private theorem exists_eq_inv_sqrt {c : ℝ} (hc : 0 < c) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ s, c ≤ s → h s = (√s)⁻¹ := by
  let τ (s : ℝ) : ℝ := Real.smoothTransition (2 * s / c - 1)
  have h0 (s : ℝ) : 0 < c + τ s * (s - c) := by
    have h1 : 0 ≤ τ s := Real.smoothTransition.nonneg _
    have h2 : τ s ≤ 1 := Real.smoothTransition.le_one _
    obtain hs | hs := le_or_gt s (c / 2)
    · have h3 : τ s = 0 := Real.smoothTransition.zero_of_nonpos
        (by rw [sub_nonpos, div_le_one hc]; linarith)
      simp [h3, hc]
    · nlinarith
  refine ⟨fun s => (√(c + τ s * (s - c)))⁻¹, ContDiff.inv ((contDiff_const.add
    ((Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const _).sub
      contDiff_const)).mul (contDiff_id.sub contDiff_const))).sqrt fun s => (h0 s).ne')
        fun s => (Real.sqrt_pos.2 (h0 s)).ne', fun s hs => ?_⟩
  have h3 : τ s = 1 := Real.smoothTransition.one_of_one_le
    (by rw [le_sub_iff_add_le, le_div_iff₀ hc]; linarith)
  simp [h3]

/-- **The directions of a moving field** that comes to rest, cut off where it may be small. -/
theorem VortexSurface.IsSteady.direction {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : ℝ → Y → Fin 3 → ℝ}
    (hf : IsSteady e f) {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) {c : ℝ} (hc : 0 < c)
    (h : ∀ t y, χ y ≠ 0 → c ≤ f t y ⬝ᵥ f t y) :
    IsSteady e fun t y => (χ y / √(f t y ⬝ᵥ f t y)) • f t y := by
  obtain ⟨g, hg, h1⟩ := exists_eq_inv_sqrt hc
  obtain ⟨C, hC⟩ := hf.exists_norm_le []
  have h2 : ContDiff ℝ ∞ fun v : Fin 3 → ℝ => g (v ⬝ᵥ v) • v :=
    (hg.comp (.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i))).smul contDiff_id
  have h3 := (IsSteady.const he hχ).smul he (hf.comp he isOpen_univ h2.contDiffOn
    (isCompact_closedBall 0 C) (subset_univ _) fun t y => mem_closedBall_zero_iff.2 (hC t y))
  refine (congrArg (IsSteady e) (funext₂ fun t y => ?_)).mp h3
  by_cases hy : χ y = 0
  · simp [hy]
  · rw [h1 _ (h t y hy), smul_smul, div_eq_mul_inv]

namespace HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  (N : AlignedField F A H P ν ε δ μ B)

/-- Zero near the zeros of `N`, and one off small balls about them. -/
def zeroCutoff (x : M) : ℝ :=
  1 - N.coreFunction (fun _ p => Real.smoothTransition (2 - 200 * ‖p‖ ^ 2)) x

/-- **The direction of the field `v`**, cut off at the zeros of `N`. -/
def exchangeUnit (v : M → Fin 3 → ℝ) (x : M) : Fin 3 → ℝ :=
  (N.zeroCutoff x / √(v x ⬝ᵥ v x)) • v x

theorem zeroCutoff_eq_one {x : M} (hx : ∀ j, x ∉ N.handle j '' ball 0 (1 / 10)) :
    N.zeroCutoff x = 1 := by
  refine sub_eq_self.2 ?_
  by_cases h : ∃ j, x ∈ (N.handle j).target
  · obtain ⟨j, h⟩ := h
    have h1 := (N.handle j).map_target h
    have h2 : (N.handle j).symm x ∉ ball 0 (1 / 10) := fun h2 =>
      hx j ⟨_, h2, (N.handle j).right_inv h⟩
    rw [← (N.handle j).right_inv h, N.coreFunction_handle ((N.isScaled j).source_eq ▸ h1)]
    rw [mem_ball_zero_iff, not_lt] at h2
    exact Real.smoothTransition.zero_of_nonpos (by nlinarith)
  · push Not at h
    exact N.coreFunction_eq_zero h

variable {N}

/-- Near the zeros the exchange of two copies is complete. -/
theorem zeroCutoff_eq_one_of_exchangeAngle {s : FineScale w d} (hB : s.right + s.room ≤ B) {x : M}
    (hx : N.exchangeAngle s x ≠ 0) : N.zeroCutoff x = 1 := by
  refine N.zeroCutoff_eq_one fun j h => hx ?_
  obtain ⟨p, hp, rfl⟩ := h
  have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 < (1 / 10) ^ 2 := by
    rw [← Fin.sum_univ_three (fun i => p i ^ 2), ← EuclideanSpace.real_norm_sq_eq]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hp) (norm_nonneg p) two_ne_zero
  have h2 := abs_lt_of_sq_lt_sq' (a := p 0) (b := 1 / 10) (by nlinarith) (by norm_num)
  exact (N.eventually_exchangeAngle_eq_zero s j hB ⟨by linarith, by
    linarith [s.right_pos, s.room_pos, s.nine_le_room]⟩ (by nlinarith)).self_of_nhds

/-- Where the cut-off is one, the direction is a unit vector. -/
theorem dotProduct_exchangeUnit {v : M → Fin 3 → ℝ} {x : M} (hx : N.zeroCutoff x = 1)
    (hv : v x ≠ 0) : N.exchangeUnit v x ⬝ᵥ N.exchangeUnit v x = 1 := by
  have h1 := dotProduct_self_pos hv
  rw [exchangeUnit, hx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    one_div, ← mul_inv, Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']

/-- Positive multiples have the same direction. -/
theorem exchangeUnit_congr {v v' : M → Fin 3 → ℝ} {x : M} {k : ℝ} (hk : 0 < k)
    (h : v' x = k • v x) : N.exchangeUnit v' x = N.exchangeUnit v x := by
  rw [exchangeUnit, exchangeUnit, h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.sqrt_mul (mul_self_nonneg k), Real.sqrt_mul_self hk.le, smul_smul]
  congr 1
  field_simp

/-- Near the zeros the direction is zero. -/
theorem zeroCutoff_handle {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    (h : ‖p‖ ≤ 1 / 20) : N.zeroCutoff (N.handle j p) = 0 := by
  rw [zeroCutoff, N.coreFunction_handle hp, sub_eq_zero, eq_comm]
  exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg p])

/-- The zeros are not in the support of the cut-off. -/
theorem notMem_tsupport_zeroCutoff (hB : 0 < B) (hH : H.core < B) {x : M} (hx : N.field x = 0) :
    x ∉ tsupport N.zeroCutoff := by
  obtain ⟨j, rfl⟩ := N.exists_handle_eq hH hx
  have h1 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ mem_ball_self hB
  rw [notMem_tsupport_iff_eventuallyEq, EventuallyEq, ← (N.handle j).map_nhds_eq h1, eventually_map]
  filter_upwards [ball_mem_nhds _ hB, closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 3))
    (by norm_num : (0 : ℝ) < 1 / 20)] with p hp h
  exact zeroCutoff_handle hp (mem_closedBall_zero_iff.1 h)

section

variable [T2Space M] (hB : 1 / 10 < B)
include hB

theorem contMDiff_zeroCutoff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ N.zeroCutoff := by
  refine contMDiff_const.sub (N.contMDiff_coreFunction le_rfl (fun _ p hp => ?_) fun _ =>
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
      (contDiff_norm_sq ℝ))))
  refine closedBall_subset_ball hB (closure_minimal (fun q hq => ?_) isClosed_closedBall hp)
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hq (Real.smoothTransition.zero_of_nonpos (by nlinarith))

variable (hH : H.core < B)
include hH

/-- **The direction is smooth**, if the zeros of the field are zeros of `N`. -/
theorem contMDiff_exchangeUnit {v : M → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (h0 : ∀ x, v x = 0 → N.field x = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit v) := by
  intro x
  by_cases hx : v x = 0
  · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1
      (notMem_tsupport_zeroCutoff (by linarith) hH (h0 x hx))] with y hy
    simp [exchangeUnit, hy]
  · have h1 := dotProduct_self_pos hx
    have h2 : ContDiff ℝ ∞ fun w : Fin 3 → ℝ => w ⬝ᵥ w :=
      .sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)
    have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun x => √(v x ⬝ᵥ v x)) x :=
      (h2.contDiffAt.sqrt h1.ne').contMDiffAt.comp x (hv x)
    exact ((contMDiff_zeroCutoff hB x).div₀ h3 (Real.sqrt_pos.2 h1).ne').smul (hv x)

end

/-! ### Moving fields -/

variable [MeasurableSpace M] [BorelSpace M] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
  (hu : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hu

/-- The zeros of the moving field are zeros of `N`. -/
theorem SolvableSurface.eq_zero {t : ℝ} {y : M} (h : (R.field t).field y = 0) : N.field y = 0 := by
  by_cases hy : y ∈ R.ends
  · have h1 : y ∈ R.still.domain :=
      (R.still.carrier_subset (interior_subset (R.hasSurface.subset_interior hy))).imp
        (fun h => interior_subset h) fun h => iUnion_mono (fun j => image_mono subset_closure) h
    exact R.field_eq_zero hu h1 ((R.field_eq t y (.inr h1)).symm.trans h)
  · have h1 := R.isFilled t
    have h2 := h1.dotProduct_self y
    rw [h1.field_eq y hy, smul_eq_zero] at h
    rw [h.resolve_left (h1.pos y).ne', zero_dotProduct] at h2
    exact (zero_ne_one h2).elim

/-- **The directions of the moving field come to rest**, with all derivatives. -/
theorem SolvableSurface.isSteady_exchangeUnit [T2Space M] [CompactSpace M] (hB : 1 / 10 < B)
    (hH : H.core < B) : IsSteady e fun t => N.exchangeUnit (R.field t).field := by
  obtain ⟨c, hc, h1⟩ := R.hasSurface.exists_pos
  have h2 : Continuous fun y => (R.field 0).field y ⬝ᵥ (R.field 0).field y :=
    (R.field 0).contMDiff.continuous.dotProduct (R.field 0).contMDiff.continuous
  obtain ⟨c', hc', h3⟩ := (R.hasSurface.isClosed.isCompact.inter_right
    (isClosed_tsupport N.zeroCutoff)).exists_forall_le' h2.continuousOn (a := 0) fun y hy =>
      dotProduct_self_pos fun h => notMem_tsupport_zeroCutoff (by linarith) hH (R.eq_zero hu h) hy.2
  refine VortexSurface.IsSteady.direction he (R.frame_first ▸ R.isMovingField.isSteady.1)
    (contMDiff_zeroCutoff hB) (lt_min (pow_pos hc 2) hc') fun t y hy => ?_
  by_cases hV : y ∈ R.ends
  · have h4 (t : ℝ) := R.field_eq t y (.inl (interior_subset (R.hasSurface.subset_interior hV)))
    rw [h4, ← h4 0]
    exact min_le_of_right_le (h3 y ⟨hV, subset_tsupport _ hy⟩)
  · rw [(R.isFilled t).field_eq y hV, smul_dotProduct, dotProduct_smul,
      (R.isFilled t).dotProduct_self, smul_eq_mul, smul_eq_mul, mul_one, ← pow_two]
    exact min_le_of_left_le (pow_le_pow_left₀ hc.le (h1 t y) 2)

end HeegaardPlug.AlignedField

end SeibergWitten
