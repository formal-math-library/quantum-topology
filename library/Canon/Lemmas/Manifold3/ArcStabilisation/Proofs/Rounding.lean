/-
Rounded corners of the union of two domains.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Ramp
import Canon.Lemmas.Manifold.CommonDirection

/-!
# Rounded corners

Two domains `u ≤ 0` and `v ≤ 0` of a closed manifold whose boundaries cross have a union with
corners.  A smooth domain that differs from the union only where `u`, `v` and its own function
increase in a common direction is a smoothing of the corners.  All smoothings are isotopic to
`u - h (u - v) ≤ 0` for a fixed rounding `h` of the positive part, when `u` and `v` are first
multiplied by large numbers.

## Main results

* `Manifold3.ArcStabilisation.isotopicSets_rounded`: smoothings of one union.
* `Manifold3.ArcStabilisation.isotopicSets_rounded_rounded`: rounded unions of one domain with two
  others.
-/

open Set Filter Function Topology
open Bridge.HeegaardStable Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.ArcStabilisation

/-! ### The rounding of a corner of the plane -/

section Plane

variable {h : ℝ → ℝ} (hh : IsRamp h) {a b : ℝ}
include hh

/-- The rounded union contains the union. -/
theorem sub_ramp_le : a - h (a - b) ≤ a ∧ a - h (a - b) ≤ b :=
  ⟨by linarith [hh.nonneg (a - b)], by linarith [hh.self_le (a - b)]⟩

/-- Away from the corner the rounded union is the union. -/
theorem sub_ramp_pos (ha : 0 < a) (hb : 0 < b) (h1 : 1 ≤ a ∨ 1 ≤ b) : 0 < a - h (a - b) := by
  rcases le_or_gt (1 / 16) (a - b) with h2 | h2
  · rw [hh.eq_self _ h2]
    linarith
  · rcases le_or_gt (a - b) (-(1 / 16)) with h3 | h3
    · rw [hh.eq_zero _ h3]
      linarith
    · have := hh.le_of_le h2.le
      rcases h1 with h1 | h1 <;> linarith

end Plane

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {h : ℝ → ℝ} (hh : IsRamp h) {f a b : M → ℝ} {x : M}

/-- The function of the rounded union of the domains `a ≤ 0` and `b ≤ 0`. -/
def rounded (h : ℝ → ℝ) (a b : M → ℝ) (x : M) : ℝ := a x - h (a x - b x)

include hh

/-- The function of the rounded union is smooth. -/
theorem contMDiff_rounded (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (rounded h a b) :=
  ha.sub (hh.contDiff.contMDiff.comp (ha.sub hb))

/-- The derivative of the function of the rounded union lies between those of `a` and `b`. -/
theorem rate_rounded (ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a x)
    (hb : MDifferentiableAt I 𝓘(ℝ, ℝ) b x) (v : TangentSpace I x) :
    rate I (rounded h a b) x v = (1 - deriv h (a x - b x)) * rate I a x v +
      deriv h (a x - b x) * rate I b x v := by
  let A : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) a x
  let B : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) b x
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => a y - b y) x (A - B : E →L[ℝ] ℝ) :=
    ha.hasMFDerivAt.sub hb.hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => h (a y - b y)) x
      ((deriv h (a x - b x)) • (A - B) : E →L[ℝ] ℝ) := by
    refine ((hh.hasDerivAt (a x - b x)).hasFDerivAt.hasMFDerivAt.comp x h1).congr_mfderiv ?_
    exact ContinuousLinearMap.ext fun w => mul_comm ((A - B) w) (deriv h (a x - b x))
  have h3 : HasMFDerivAt I 𝓘(ℝ, ℝ) (rounded h a b) x
      (A - deriv h (a x - b x) • (A - B) : E →L[ℝ] ℝ) := ha.hasMFDerivAt.sub h2
  rw [rate, h3.mfderiv]
  change A v - deriv h (a x - b x) * (A v - B v) =
    (1 - deriv h (a x - b x)) * A v + deriv h (a x - b x) * B v
  ring

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {u v : M → ℝ}

/-- **Smoothings of the corners of one union are isotopic.**  Let the smooth domain `f ≤ 0` agree
with the union of `u ≤ 0` and `v ≤ 0` off a closed set that contains the corners and at whose points
the three functions increase in a common direction.  Then the domain is isotopic to the rounded
union of large multiples of `u` and `v`. -/
theorem isotopicSets_rounded (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hu0 : ∀ x, u x = 0 → 0 ≤ v x → mfderiv I 𝓘(ℝ, ℝ) u x ≠ 0)
    (hv0 : ∀ x, v x = 0 → 0 ≤ u x → mfderiv I 𝓘(ℝ, ℝ) v x ≠ 0)
    (hf0 : ∀ x, f x = 0 → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) {C : Set M} (hC : IsClosed C)
    (hcorner : ∀ x, u x = 0 → v x = 0 → x ∈ C) (hin : ∀ x ∈ C, IncreaseTogether I {u, v, f} x)
    (hout : ∀ x ∉ C, f x ≤ 0 ↔ u x ≤ 0 ∨ v x ≤ 0) :
    ∃ N : ℝ, 0 < N ∧ ∀ Λ μ, N ≤ Λ → N ≤ μ →
      IsotopicSets I {x | f x ≤ 0} {x | rounded h (fun y => Λ * u y) (fun y => μ * v y) x ≤ 0} := by
  have hO : IsOpen {x | IncreaseTogether I {u, v, f} x} :=
    isOpen_increaseTogether (by simp) (by rintro k (rfl | rfl | rfl) <;> assumption)
  obtain ⟨ε, hε, hεO⟩ := hO.isClosed_compl.isCompact.exists_forall_le' (a := 0)
    (f := fun x => max |u x| |v x|) (hu.continuous.abs.max hv.continuous.abs).continuousOn
    fun x hx => by
      by_contra! hle
      exact hx (hin x (hcorner x (abs_nonpos_iff.1 ((le_max_left _ _).trans hle))
        (abs_nonpos_iff.1 ((le_max_right _ _).trans hle))))
  refine ⟨2 / ε, by positivity, fun Λ μ hΛ hμ => ?_⟩
  have hΛ0 : 0 < Λ := (div_pos two_pos hε).trans_le hΛ
  have hμ0 : 0 < μ := (div_pos two_pos hε).trans_le hμ
  have ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => Λ * u y := contMDiff_const.mul hu
  have hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => μ * v y := contMDiff_const.mul hv
  have hG := contMDiff_rounded hh ha hb
  have hrate : ∀ x (w : TangentSpace I x),
      rate I (rounded h (fun y => Λ * u y) (fun y => μ * v y)) x w =
        (1 - deriv h (Λ * u x - μ * v x)) * (Λ * rate I u x w) +
          deriv h (Λ * u x - μ * v x) * (μ * rate I v x w) := fun x w => by
    rw [rate_rounded hh (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp)),
      rate_const_mul (hu.mdifferentiableAt (by simp)),
      rate_const_mul (hv.mdifferentiableAt (by simp))]
  refine isotopicSets_of_increaseTogether hf hG fun x hx => ?_
  by_cases hxO : IncreaseTogether I {u, v, f} x
  · obtain ⟨w, hw⟩ := hxO
    refine ⟨w, ?_⟩
    rintro k (rfl | rfl)
    · exact hw k (by simp)
    · rw [hrate]
      have h1 := mul_pos hΛ0 (hw u (by simp))
      have h2 := mul_pos hμ0 (hw v (by simp))
      have h3 := hh.deriv_mem (Λ * u x - μ * v x)
      rcases h3.1.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · nlinarith [mul_pos h4 h2, mul_nonneg (sub_nonneg.2 h3.2) h1.le]
  have hxC : x ∉ C := fun h => hxO (hin x h)
  have hfar : 2 ≤ |Λ * u x| ∨ 2 ≤ |μ * v x| := by
    rw [abs_mul, abs_mul, abs_of_pos hΛ0, abs_of_pos hμ0]
    refine (le_max_iff.1 (hεO x hxO)).imp (fun h => ?_) fun h => ?_
    · calc (2 : ℝ) = 2 / ε * ε := by field_simp
        _ ≤ Λ * |u x| := mul_le_mul hΛ h hε.le hΛ0.le
    · calc (2 : ℝ) = 2 / ε * ε := by field_simp
        _ ≤ μ * |v x| := mul_le_mul hμ h hε.le hμ0.le
  have hnear : ∀ᶠ y in 𝓝 x, 1 ≤ |Λ * u y| ∨ 1 ≤ |μ * v y| := by
    rcases hfar with h | h
    · exact (ha.continuous.abs.continuousAt.eventually (lt_mem_nhds (one_lt_two.trans_le h))).mono
        fun y hy => .inl hy.le
    · exact (hb.continuous.abs.continuousAt.eventually (lt_mem_nhds (one_lt_two.trans_le h))).mono
        fun y hy => .inr hy.le
  refine increaseTogether_of_sign_eq (hf.mdifferentiableAt (by simp))
    (hG.mdifferentiableAt (by simp)) hx (hf0 x) (fun h0 => ?_) ?_
  · have h1 : 0 ≤ Λ * u x := h0.symm.le.trans (sub_ramp_le hh).1
    have h2 : 0 ≤ μ * v x := h0.symm.le.trans (sub_ramp_le hh).2
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at hfar
    rcases h1.eq_or_lt with h3 | h3
    · have h4 : 2 ≤ μ * v x := hfar.resolve_left (by linarith)
      obtain ⟨w, hw⟩ := mfderiv_ne_zero_iff.1 (hu0 x (by simpa [hΛ0.ne'] using h3.symm)
        (nonneg_of_mul_nonneg_right h2 hμ0))
      refine mfderiv_ne_zero_iff.2 ⟨w, ?_⟩
      rw [hrate, hh.deriv_eq_zero_of_eq_zero (hh.eq_zero _ (by linarith))]
      simpa using ⟨hΛ0.ne', hw⟩
    · rcases h2.eq_or_lt with h4 | h4
      · have h5 : 2 ≤ Λ * u x := hfar.resolve_right (by linarith)
        obtain ⟨w, hw⟩ := mfderiv_ne_zero_iff.1 (hv0 x (by simpa [hμ0.ne'] using h4.symm)
          (nonneg_of_mul_nonneg_right h1 hΛ0))
        refine mfderiv_ne_zero_iff.2 ⟨w, ?_⟩
        rw [hrate, hh.deriv_eq_one_of_eq_self (hh.eq_self _ (by linarith))]
        simpa using ⟨hμ0.ne', hw⟩
      · exact ((sub_ramp_pos hh h3 h4 (hfar.imp one_le_two.trans one_le_two.trans)).ne' h0).elim
  · filter_upwards [hnear, hC.isOpen_compl.mem_nhds hxC] with y hy hyC
    rw [hout y hyC]
    constructor
    · rintro (h | h)
      · exact (sub_ramp_le hh).1.trans (mul_nonpos_of_nonneg_of_nonpos hΛ0.le h)
      · exact (sub_ramp_le hh).2.trans (mul_nonpos_of_nonneg_of_nonpos hμ0.le h)
    · intro h
      by_contra! h1
      have h2 := mul_pos hΛ0 h1.1
      have h3 := mul_pos hμ0 h1.2
      rw [abs_of_pos h2, abs_of_pos h3] at hy
      exact (sub_ramp_pos hh h2 h3 hy).not_ge h

omit hh [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- A direction in which `v 0`, `v 1` increase and `u 0`, `u 1` do not decrease is turned a little
towards one in which `u 0`, `u 1` increase. -/
private theorem increaseTogether_of_le {u v : Fin 2 → M → ℝ}
    (hu : IncreaseTogether I (range u) x) {w : TangentSpace I x} (hv : ∀ i, 0 < rate I (v i) x w)
    (huw : ∀ i, 0 ≤ rate I (u i) x w) : IncreaseTogether I (range u ∪ range v) x := by
  obtain ⟨t, ht⟩ := hu
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, 0 < rate I (v i) x w + c * rate I (v i) x t :=
    eventually_all.2 fun i => nhdsWithin_le_nhds <|
      (show ContinuousAt (fun c : ℝ => rate I (v i) x w + c * rate I (v i) x t) 0 by
        fun_prop).eventually (lt_mem_nhds (by simpa using hv i))
  obtain ⟨c, hc, hc0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨w + c • t, ?_⟩
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [rate_add_smul]
    exact add_pos_of_nonneg_of_pos (huw i) (mul_pos hc0 (ht _ (mem_range_self i)))
  · rw [rate_add_smul]
    exact hc i

/-- **Rounded unions that increase together are isotopic.**  Let `u 0` and `u 1` cut out the same
smooth domain, and let `v 0` and `v 1` increase in a common direction, in which the boundary of this
domain is not left inwards, at all points outside the domain at which they do not have the same
sign.  Then for large multiples the two rounded unions are isotopic. -/
theorem isotopicSets_rounded_rounded {u v : Fin 2 → M → ℝ}
    (hu : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u i)) (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hsign : ∀ x, u 0 x ≤ 0 ↔ u 1 x ≤ 0)
    (hu0 : ∀ i x, u i x = 0 → mfderiv I 𝓘(ℝ, ℝ) (u i) x ≠ 0)
    (huv : ∀ x, 0 ≤ u 0 x → v 0 x * v 1 x ≤ 0 → ∃ w : TangentSpace I x,
      (∀ i, 0 < rate I (v i) x w) ∧ (u 0 x = 0 → ∀ i, 0 ≤ rate I (u i) x w)) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ, N ≤ μ → ∃ N' : ℝ, 0 < N' ∧ ∀ Λ, N' ≤ Λ →
      IsotopicSets I {x | rounded h (fun y => Λ * u 0 y) (fun y => μ * v 0 y) x ≤ 0}
        {x | rounded h (fun y => Λ * u 1 y) (fun y => μ * v 1 y) x ≤ 0} := by
  have hud : ∀ i x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) x := fun i x =>
    (hu i).mdifferentiableAt (by simp)
  have hvd : ∀ i x, MDifferentiableAt I 𝓘(ℝ, ℝ) (v i) x := fun i x =>
    (hv i).mdifferentiableAt (by simp)
  have hzero : ∀ i x, u i x = 0 ↔ u 0 x = 0 := fun i x => by
    fin_cases i
    · exact Iff.rfl
    · exact ⟨fun h => eq_zero_of_sign_eq (hud 1 x) (hud 0 x).continuousAt h (hu0 1 x h)
        (.of_forall fun y => (hsign y).symm),
        fun h => eq_zero_of_sign_eq (hud 0 x) (hud 1 x).continuousAt h (hu0 0 x h)
          (.of_forall hsign)⟩
  have hpos : ∀ i x, 0 < u i x ↔ 0 < u 0 x := fun i x => by
    fin_cases i
    · exact Iff.rfl
    · simpa using (hsign x).not.symm
  have huu : ∀ x, u 0 x = 0 → IncreaseTogether I (range u) x := fun x hx => by
    obtain ⟨w, hw⟩ := increaseTogether_of_sign_eq (hud 0 x) (hud 1 x) (by simp [hx]) (hu0 0 x)
      (hu0 1 x) (.of_forall hsign)
    refine ⟨w, ?_⟩
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> exact hw _ (by simp)
  -- near the corners all four functions increase together
  set O : Set M := {x | IncreaseTogether I (range u ∪ range v) x} with hOdef
  have hO : IsOpen O := isOpen_increaseTogether ((finite_range u).union (finite_range v))
    (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [hu i, hv i])
  have hcorner : ∀ x, u 0 x = 0 → v 0 x * v 1 x ≤ 0 → x ∈ O := fun x hx hx' => by
    obtain ⟨w, hw, hw'⟩ := huv x hx.ge hx'
    exact increaseTogether_of_le (huu x hx) hw (hw' hx)
  -- uniform bounds off this neighbourhood
  have hbound : ∀ {A : Set M}, IsClosed A → ∀ g : Fin 2 → M → ℝ, (∀ i, Continuous (g i)) →
      (∀ x ∈ A, x ∉ O → ∀ i, 0 < g i x) → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ A, x ∉ O → ∀ i, ε ≤ g i x :=
    fun {A} hA g hg h => by
      obtain ⟨ε, hε, hεg⟩ := (hA.inter hO.isClosed_compl).isCompact.exists_forall_le' (a := 0)
        (f := fun x => min (g 0 x) (g 1 x)) ((hg 0).min (hg 1)).continuousOn
        fun x hx => lt_min (h x hx.1 hx.2 0) (h x hx.1 hx.2 1)
      refine ⟨ε, hε, fun x hx hxO i => (hεg x ⟨hx, hxO⟩).trans ?_⟩
      fin_cases i
      exacts [min_le_left _ _, min_le_right _ _]
  have huc : ∀ i, Continuous (u i) := fun i => (hu i).continuous
  have hvc : ∀ i, Continuous (v i) := fun i => (hv i).continuous
  obtain ⟨ε₁, hε₁, h₁⟩ := hbound (isClosed_eq (huc 0) continuous_const) (fun i x => |v i x|)
    (fun i => (hvc i).abs) fun x hx hxO i => by
      have h1 : 0 < v 0 x * v 1 x := not_le.1 fun h => hxO (hcorner x hx h)
      have h2 := mul_ne_zero_iff.1 h1.ne'
      fin_cases i
      exacts [abs_pos.2 h2.1, abs_pos.2 h2.2]
  obtain ⟨ε₂, hε₂, h₂⟩ := hbound ((isClosed_le continuous_const (huc 0)).inter
      (isClosed_le ((hvc 0).mul (hvc 1)) continuous_const)) u huc fun x hx hxO i =>
    (hpos i x).2 (lt_of_le_of_ne hx.1 fun h => hxO (hcorner x h.symm hx.2))
  obtain ⟨ε₃, hε₃, h₃⟩ := hbound isClosed_univ (fun i x => max |u i x| |v i x|)
    (fun i => (huc i).abs.max (hvc i).abs) fun x _ hxO i => by
      by_contra! hle
      have h1 := abs_nonpos_iff.1 ((le_max_left _ _).trans hle)
      have h2 := abs_nonpos_iff.1 ((le_max_right _ _).trans hle)
      refine hxO (hcorner x ((hzero i x).1 h1) (le_of_eq ?_))
      fin_cases i
      exacts [mul_eq_zero_of_left h2 _, mul_eq_zero_of_right _ h2]
  obtain ⟨V, hV⟩ : ∃ V, ∀ i x, |v i x| ≤ V := by
    obtain ⟨V₀, h0⟩ := isCompact_univ.exists_bound_of_continuousOn (hvc 0).continuousOn
    obtain ⟨V₁, h1⟩ := isCompact_univ.exists_bound_of_continuousOn (hvc 1).continuousOn
    refine ⟨max V₀ V₁, fun i x => ?_⟩
    fin_cases i
    exacts [(h0 x (mem_univ x)).trans (le_max_left _ _),
      (h1 x (mem_univ x)).trans (le_max_right _ _)]
  have hmin : 0 < min ε₁ ε₃ := lt_min hε₁ hε₃
  refine ⟨2 / min ε₁ ε₃, by positivity, fun μ hμ => ⟨max (2 / ε₃) ((μ * V + 1) / ε₂),
    lt_max_of_lt_left (by positivity), fun Λ hΛ => ?_⟩⟩
  have hμ0 : 0 < μ := (div_pos two_pos hmin).trans_le hμ
  have hΛ0 : 0 < Λ := (lt_max_of_lt_left (div_pos two_pos hε₃)).trans_le hΛ
  rw [div_le_iff₀ hmin] at hμ
  have hμ₁ : 2 ≤ μ * ε₁ := hμ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hμ0.le)
  have hμ₃ : 2 ≤ μ * ε₃ := hμ.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hμ0.le)
  have hΛ₃ : 2 ≤ Λ * ε₃ := (div_le_iff₀ hε₃).1 ((le_max_left _ _).trans hΛ)
  have hΛ₂ : μ * V + 1 ≤ Λ * ε₂ := (div_le_iff₀ hε₂).1 ((le_max_right _ _).trans hΛ)
  have ha : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => Λ * u i y := fun i => contMDiff_const.mul (hu i)
  have hb : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => μ * v i y := fun i => contMDiff_const.mul (hv i)
  have hrate : ∀ i x (w : TangentSpace I x),
      rate I (rounded h (fun y => Λ * u i y) (fun y => μ * v i y)) x w =
        (1 - deriv h (Λ * u i x - μ * v i x)) * (Λ * rate I (u i) x w) +
          deriv h (Λ * u i x - μ * v i x) * (μ * rate I (v i) x w) := fun i x w => by
    rw [rate_rounded hh ((ha i).mdifferentiableAt (by simp)) ((hb i).mdifferentiableAt (by simp)),
      rate_const_mul (hud i x), rate_const_mul (hvd i x)]
  refine isotopicSets_of_increaseTogether (contMDiff_rounded hh (ha 0) (hb 0))
    (contMDiff_rounded hh (ha 1) (hb 1)) fun x hx => ?_
  have hdir : ∀ w : TangentSpace I x,
      (∀ i, 0 < rate I (rounded h (fun y => Λ * u i y) (fun y => μ * v i y)) x w) →
      IncreaseTogether I {rounded h (fun y => Λ * u 0 y) (fun y => μ * v 0 y),
        rounded h (fun y => Λ * u 1 y) (fun y => μ * v 1 y)} x := fun w hw => by
    refine ⟨w, ?_⟩
    rintro k (rfl | rfl)
    exacts [hw 0, hw 1]
  by_cases hxO : x ∈ O
  · obtain ⟨w, hw⟩ := hxO
    refine hdir w fun i => ?_
    rw [hrate]
    have h1 := mul_pos hΛ0 (hw (u i) (.inl (mem_range_self i)))
    have h2 := mul_pos hμ0 (hw (v i) (.inr (mem_range_self i)))
    have h3 := hh.deriv_mem (Λ * u i x - μ * v i x)
    rcases h3.1.eq_or_lt with h4 | h4
    · rw [← h4]
      linarith
    · nlinarith [mul_pos h4 h2, mul_nonneg (sub_nonneg.2 h3.2) h1.le]
  -- the two functions have different signs
  have hneg : ∀ i, (u i x < 0 ∨ v i x < 0) →
      rounded h (fun y => Λ * u i y) (fun y => μ * v i y) x < 0 := fun i hi => by
    rcases hi with hi | hi
    · exact (sub_ramp_le hh).1.trans_lt (mul_neg_of_pos_of_neg hΛ0 hi)
    · exact (sub_ramp_le hh).2.trans_lt (mul_neg_of_pos_of_neg hμ0 hi)
  have hpos' : ∀ i, 0 < u i x → 0 < v i x →
      0 < rounded h (fun y => Λ * u i y) (fun y => μ * v i y) x := fun i hi hi' => by
    refine sub_ramp_pos hh (mul_pos hΛ0 hi) (mul_pos hμ0 hi') ?_
    refine (le_max_iff.1 (h₃ x (mem_univ x) hxO i)).imp (fun h => ?_) fun h => ?_
    · rw [abs_of_pos hi] at h
      nlinarith [mul_le_mul_of_nonneg_left h hΛ0.le]
    · rw [abs_of_pos hi'] at h
      nlinarith [mul_le_mul_of_nonneg_left h hμ0.le]
  have hu0' : 0 ≤ u 0 x := by
    by_contra! hlt
    have h1 : u 1 x < 0 := lt_of_le_of_ne ((hsign x).1 hlt.le) fun h => hlt.ne ((hzero 1 x).1 h)
    exact (mul_pos_of_neg_of_neg (hneg 0 (.inl hlt)) (hneg 1 (.inl h1))).not_ge hx
  have hnn : ¬(v 0 x < 0 ∧ v 1 x < 0) := fun h =>
    (mul_pos_of_neg_of_neg (hneg 0 (.inr h.1)) (hneg 1 (.inr h.2))).not_ge hx
  rcases hu0'.eq_or_lt with h0 | h0
  · -- on the boundary of the first domain
    have h1 := (mul_pos_iff.1 (not_le.1 fun h => hxO (hcorner x h0.symm h))).resolve_right hnn
    have h2 : ∀ i, 0 < v i x := fun i => by fin_cases i; exacts [h1.1, h1.2]
    obtain ⟨w, hw⟩ := huu x h0.symm
    refine hdir w fun i => ?_
    have h3 := h₁ x h0.symm hxO i
    rw [abs_of_pos (h2 i)] at h3
    rw [hrate, hh.deriv_eq_zero_of_eq_zero (hh.eq_zero _ (by
      rw [(hzero i x).2 h0.symm]
      nlinarith [mul_le_mul_of_nonneg_left h3 hμ0.le]))]
    simpa using mul_pos hΛ0 (hw _ (mem_range_self i))
  · -- outside the first domain
    have h1 : v 0 x * v 1 x ≤ 0 := by
      by_contra! h
      have h2 := (mul_pos_iff.1 h).resolve_right hnn
      exact (mul_pos (hpos' 0 h0 h2.1) (hpos' 1 ((hpos 1 x).2 h0) h2.2)).not_ge hx
    obtain ⟨w, hw, -⟩ := huv x h0.le h1
    refine hdir w fun i => ?_
    have h3 := h₂ x ⟨h0.le, h1⟩ hxO i
    rw [hrate, hh.deriv_eq_one_of_eq_self (hh.eq_self _ (by
      nlinarith [mul_le_mul_of_nonneg_left h3 hΛ0.le,
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hV i x)) hμ0.le]))]
    simpa using mul_pos hμ0 (hw i)

end Manifold3.ArcStabilisation
