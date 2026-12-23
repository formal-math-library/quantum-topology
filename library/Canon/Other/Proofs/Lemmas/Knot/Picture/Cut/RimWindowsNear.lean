import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.DiscPerturbation
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FamilyParts

/-!
# Windows round the crossings of a rim near a time

A moving link that crosses a circle cleanly has, during every short part of its time near a given
one, windows round its crossings of the circle at the first time; and no component comes to the
disc or leaves it during such a part.

## Main results

* `Canon.CurveFamily.exists_hasRimWindows_near`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.CurveFamily

variable {F : CurveFamily} {c : ℝ × ℝ} {r σ : ℝ}

private theorem continuous_radialSpeed (F : CurveFamily) (c : ℝ × ℝ)
    (i : Fin F.numComponents) : Continuous (F.radialSpeed c i) := by
  have h := (F.contDiff_plane i).continuous
  have h' := (contDiff_partialParam (F.contDiff_plane i)).continuous
  unfold radialSpeed
  fun_prop

/-- A property of a time and a parameter that only depends on the parameter up to integers holds
for all parameters if it holds on a period. -/
private theorem forall_of_fract {P : ℝ → Prop} (hP : ∀ s (n : ℤ), P s → P (s + n))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, P s) (s : ℝ) : P s := by
  simpa [Int.fract_add_floor] using
    hP _ ⌊s⌋ (h (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩)

/-- Near the crossings at a time the speed keeps its sign and nothing is met. -/
private theorem exists_radius (hF : F.CrossesCleanly c r) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ i s₀, F.sqDist c i (σ, s₀) = r ^ 2 → ∀ τ s, |τ - σ| ≤ ρ → |s - s₀| ≤ ρ →
      0 < F.radialSpeed c i (σ, s₀) * F.radialSpeed c i (τ, s) ∧
        ∀ q : Fin F.numComponents × ℝ, F.plane i (τ, s) = F.plane q.1 (τ, q.2) →
          SameParam (i, s) q := by
  let P : Fin F.numComponents → (ℝ × ℝ) → ℝ → Prop := fun i w s₀ =>
    F.sqDist c i (σ, s₀) = r ^ 2 →
      0 < F.radialSpeed c i (σ, s₀) * F.radialSpeed c i (w.1, s₀ + w.2) ∧
      ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, F.plane i (w.1, s₀ + w.2) = F.plane j (w.1, u) →
        SameParam (i, s₀ + w.2) (j, u)
  have hev : ∀ᶠ w in 𝓝 ((σ, 0) : ℝ × ℝ), ∀ i, ∀ s₀ ∈ Icc (0 : ℝ) 1, P i w s₀ := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun x _ => ?_
    have hsq : Continuous fun z : (ℝ × ℝ) × ℝ => F.sqDist c i (σ, z.2) :=
      (F.continuous_sqDist c i).comp (continuous_const.prodMk continuous_snd)
    by_cases hx : F.sqDist c i (σ, x) = r ^ 2
    swap
    · exact ((hsq.continuousAt (x := ((σ, (0 : ℝ)), x))).eventually_ne hx).mono
        fun z hz h => absurd h hz
    have hcont : Continuous fun z : (ℝ × ℝ) × ℝ =>
        F.radialSpeed c i (σ, z.2) * F.radialSpeed c i (z.1.1, z.2 + z.1.2) :=
      ((F.continuous_radialSpeed c i).comp (continuous_const.prodMk continuous_snd)).mul
        ((F.continuous_radialSpeed c i).comp (by fun_prop))
    have hpos : ∀ᶠ z in 𝓝 (((σ, 0) : ℝ × ℝ), x),
        0 < F.radialSpeed c i (σ, z.2) * F.radialSpeed c i (z.1.1, z.2 + z.1.2) :=
      (hcont.continuousAt (x := ((σ, (0 : ℝ)), x))).eventually (lt_mem_nhds
        (by simpa using mul_self_pos.2 (hF.speed_ne σ hσ i x hx)))
    have halone : ∀ j, ∀ᶠ z in 𝓝 (((σ, 0) : ℝ × ℝ), x), ∀ u ∈ Icc (0 : ℝ) 1,
        F.plane i (z.1.1, z.2 + z.1.2) = F.plane j (z.1.1, u) →
          SameParam (i, z.2 + z.1.2) (j, u) := fun j =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => by
        by_cases he : F.plane i (σ, x) = F.plane j (σ, u)
        swap
        · have h : Continuous fun y : ((ℝ × ℝ) × ℝ) × ℝ =>
              F.plane i (y.1.1.1, y.1.2 + y.1.1.2) - F.plane j (y.1.1.1, y.2) :=
            ((F.contDiff_plane i).continuous.comp (by fun_prop)).sub
              ((F.contDiff_plane j).continuous.comp (by fun_prop))
          exact ((h.continuousAt (x := (((σ, (0 : ℝ)), x), u))).eventually_ne
            (by simpa [sub_eq_zero] using he)).mono fun y hy e => absurd (sub_eq_zero.2 e) hy
        obtain ⟨hij, n, hn⟩ := hF.alone σ hσ i x hx (j, u) he
        dsimp only at hij hn
        subst hij hn
        have hne : partialParam (F.plane i) (σ, x) ≠ 0 := fun h => hF.speed_ne σ hσ i x hx
          (by simp [radialSpeed, h])
        have hlim : Tendsto (fun y : ((ℝ × ℝ) × ℝ) × ℝ =>
            ((0 : F.Coefficients), y.1.1.1, y.1.2 + y.1.1.2, y.2)) (𝓝 (((σ, 0), x), x + n))
            (𝓝 (0, σ, x, x + n)) := by
          have h : Continuous fun y : ((ℝ × ℝ) × ℝ) × ℝ =>
              ((0 : F.Coefficients), y.1.1.1, y.1.2 + y.1.1.2, y.2) := by fun_prop
          simpa using h.tendsto (((σ, (0 : ℝ)), x), x + n)
        filter_upwards [hlim.eventually (F.eventually_eq_of_perturbedPlane_eq hne n)] with y hy e
        exact ⟨rfl, n, hy (by simpa [F.perturbedPlane_zero] using e)⟩
    filter_upwards [hpos, eventually_all.2 halone] with z hz hz' _
    exact ⟨hz, hz'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (half_pos hε) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one⟩, fun i s₀ h₀ τ s hτ hs => ?_⟩
  revert hs h₀
  revert s
  refine forall_of_fract (P := fun s₀ => ∀ s, F.sqDist c i (σ, s₀) = r ^ 2 →
    |s - s₀| ≤ min (ε / 2) (1 / 2) → 0 < F.radialSpeed c i (σ, s₀) * F.radialSpeed c i (τ, s) ∧
      ∀ q : Fin F.numComponents × ℝ, F.plane i (τ, s) = F.plane q.1 (τ, q.2) →
        SameParam (i, s) q) (fun s₀ n h s h₀ hs => ?_) (fun s₀ hs₀ s h₀ hs => ?_) s₀
  · rw [sqDist_add_int] at h₀
    obtain ⟨h₁, h₂⟩ := h (s - n) h₀ (by convert hs using 1; ring_nf)
    rw [sub_eq_add_neg, ← Int.cast_neg, radialSpeed_add_int] at h₁
    rw [radialSpeed_add_int]
    refine ⟨h₁, fun q hq => SameParam.trans (q := (i, s - n)) ⟨rfl, -n, by simp [sub_eq_add_neg]⟩
      (h₂ q ?_)⟩
    rwa [sub_eq_add_neg, ← Int.cast_neg, F.plane_add_int]
  · have hw : dist ((τ, s - s₀) : ℝ × ℝ) (σ, 0) < ε := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      constructor <;> linarith [min_le_left (ε / 2) (1 / 2)]
    obtain ⟨h₁, h₂⟩ := hball hw i s₀ hs₀ h₀
    simp only [add_sub_cancel] at h₁ h₂
    refine ⟨h₁, fun ⟨j, u⟩ hq => (h₂ j (Int.fract u) ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
      ?_).trans ⟨rfl, ⌊u⌋, (Int.fract_add_floor u).symm⟩⟩
    rw [hq, ← F.plane_add_int j τ (Int.fract u) ⌊u⌋, Int.fract_add_floor]

/-- Near a time every crossing is near one at the time, and every crossing at the time is near
one. -/
private theorem eventually_near (hF : F.CrossesCleanly c r) (hσ : σ ∈ Icc (0 : ℝ) 1) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ τ in 𝓝 σ, ∀ i,
      (∀ s, F.sqDist c i (τ, s) = r ^ 2 → ∃ s₀, F.sqDist c i (σ, s₀) = r ^ 2 ∧ |s - s₀| < η) ∧
        ∀ s₀, F.sqDist c i (σ, s₀) = r ^ 2 → ∃ s, F.sqDist c i (τ, s) = r ^ 2 ∧ |s - s₀| < η := by
  obtain ⟨ρ, hρ, hgood⟩ := exists_radius hF hσ
  set ζ := min η ρ / 2
  have hζ : 0 < ζ := half_pos (lt_min hη hρ.1)
  have hζη : ζ + ζ ≤ η := by linarith [min_le_left η ρ, show ζ + ζ = min η ρ by ring]
  have hζρ : ζ ≤ ρ := by linarith [min_le_right η ρ, show ζ + ζ = min η ρ by ring]
  refine eventually_all.2 fun i => ?_
  have hA : ∀ᶠ τ in 𝓝 σ, ∀ s ∈ Icc (0 : ℝ) 1, F.sqDist c i (τ, s) = r ^ 2 →
      ∃ s₀, F.sqDist c i (σ, s₀) = r ^ 2 ∧ |s - s₀| < η :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => by
      by_cases hx : ∃ s₀, F.sqDist c i (σ, s₀) = r ^ 2 ∧ |x - s₀| < η
      · obtain ⟨s₀, h₀, hlt⟩ := hx
        have h : Continuous fun z : ℝ × ℝ => |z.2 - s₀| := by fun_prop
        exact ((h.continuousAt (x := (σ, x))).eventually (gt_mem_nhds hlt)).mono
          fun z hz _ => ⟨s₀, h₀, hz⟩
      · have hne : F.sqDist c i (σ, x) ≠ r ^ 2 := fun h => hx ⟨x, h, by simpa using hη⟩
        exact ((F.continuous_sqDist c i).continuousAt.eventually_ne hne).mono
          fun z hz e => absurd e hz
  have hB : ∀ᶠ τ in 𝓝 σ, ∀ s₀ ∈ Icc (0 : ℝ) 1, F.sqDist c i (σ, s₀) = r ^ 2 →
      ∃ s, F.sqDist c i (τ, s) = r ^ 2 ∧ |s - s₀| < η :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => by
      by_cases hx : F.sqDist c i (σ, x) = r ^ 2
      swap
      · have h : Continuous fun z : ℝ × ℝ => F.sqDist c i (σ, z.2) :=
          (F.continuous_sqDist c i).comp (continuous_const.prodMk continuous_snd)
        exact ((h.continuousAt (x := (σ, x))).eventually_ne hx).mono fun z hz e => absurd e hz
      set v := F.radialSpeed c i (σ, x)
      have hmono : StrictMonoOn (fun s => v * F.sqDist c i (σ, s)) (Icc (x - ζ) (x + ζ)) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
          (fun s _ => ((F.hasDerivAt_sqDist c i σ s).const_mul v).continuousAt.continuousWithinAt)
          (fun s _ => ((F.hasDerivAt_sqDist c i σ s).const_mul v).hasDerivWithinAt)
          fun s hs => by
            have h := interior_subset hs
            nlinarith [(hgood i x hx σ s (by simpa using hρ.1.le)
              (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)).1]
      have hl := hmono (left_mem_Icc.2 (by linarith)) ⟨by linarith, by linarith⟩
        (show x - ζ < x by linarith)
      have hu := hmono ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith))
        (show x < x + ζ by linarith)
      simp only [hx] at hl hu
      have hcl : Continuous fun z : ℝ × ℝ => v * F.sqDist c i (z.1, x - ζ) :=
        continuous_const.mul ((F.continuous_sqDist c i).comp (by fun_prop))
      have hcu : Continuous fun z : ℝ × ℝ => v * F.sqDist c i (z.1, x + ζ) :=
        continuous_const.mul ((F.continuous_sqDist c i).comp (by fun_prop))
      filter_upwards [(hcl.continuousAt (x := (σ, x))).eventually (gt_mem_nhds hl),
        (hcu.continuousAt (x := (σ, x))).eventually (lt_mem_nhds hu),
        continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds x hζ)] with z h₁ h₂ h₃ _
      obtain ⟨s, hs, he⟩ := intermediate_value_Ioo (show x - ζ ≤ x + ζ by linarith)
        ((continuous_const.mul ((F.continuous_sqDist c i).comp
          (continuous_const.prodMk continuous_id))).continuousOn
            (s := Icc (x - ζ) (x + ζ))) (show v * r ^ 2 ∈ Ioo (v * F.sqDist c i (z.1, x - ζ))
          (v * F.sqDist c i (z.1, x + ζ)) from ⟨h₁, h₂⟩)
      refine ⟨s, mul_left_cancel₀ (hF.speed_ne σ hσ i x hx) he, ?_⟩
      simp only [Real.dist_eq, abs_lt] at h₃
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
  filter_upwards [hA, hB] with τ hA hB
  refine ⟨forall_of_fract (fun s n h hs => ?_) hA, forall_of_fract (fun s n h hs => ?_) hB⟩ <;>
    rw [sqDist_add_int] at hs <;> obtain ⟨x, hx, hlt⟩ := h hs <;>
    exact ⟨x + n, by rwa [sqDist_add_int], by rwa [add_sub_add_right_eq_sub]⟩

/-- Near a time the components over the disc are those at the time. -/
private theorem eventually_reach (hF : F.CrossesCleanly c r) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ τ in 𝓝 σ, ∀ i,
      (∃ s, F.sqDist c i (τ, s) ≤ r ^ 2) ↔ ∃ s, F.sqDist c i (σ, s) ≤ r ^ 2 := by
  refine eventually_all.2 fun i => ?_
  by_cases h : ∃ s, F.sqDist c i (σ, s) ≤ r ^ 2
  · obtain ⟨s, hs⟩ := h
    rcases hs.eq_or_lt with he | hlt
    · filter_upwards [eventually_near hF hσ one_pos] with τ hτ
      obtain ⟨x, hx, -⟩ := (hτ i).2 s he
      exact iff_of_true ⟨x, hx.le⟩ ⟨s, hs⟩
    · have hc : Continuous fun τ => F.sqDist c i (τ, s) :=
        (F.continuous_sqDist c i).comp (by fun_prop)
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with τ hτ
      exact iff_of_true ⟨s, hτ.le⟩ ⟨s, hs⟩
  · simp only [not_exists, not_le] at h
    have hall : ∀ᶠ τ in 𝓝 σ, ∀ s ∈ Icc (0 : ℝ) 1, r ^ 2 < F.sqDist c i (τ, s) :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
        (F.continuous_sqDist c i).continuousAt.eventually (lt_mem_nhds (h x))
    filter_upwards [hall] with τ hτ
    refine iff_of_false ?_ (by simpa using h)
    simpa using forall_of_fract (fun s n hs => by rwa [sqDist_add_int]) hτ

/-- **Windows near a time.** About each time of a moving link that crosses a circle cleanly and is
calm outside it there is an interval during whose parts the components over the disc stay the same
and there are windows round the numbered crossings at the first time of the part. -/
theorem exists_hasRimWindows_near (hr : 0 < r) (hF : F.CrossesCleanly c r)
    (hcalm : F.IsCalmOutside c r)
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0,
      (∀ τ, |τ - σ| < ε → ∀ i,
        (∃ s, F.sqDist c i (τ, s) ≤ r ^ 2) ↔ ∃ s, F.sqDist c i (σ, s) ≤ r ^ 2) ∧
      ∀ α β (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1), |α - σ| < ε → |β - σ| < ε →
        ∀ {k : ℕ} (e : Fin k → PictureEnd), (F.link hα).IsRimList c r e →
          ∃ (comp : Fin k → Fin F.numComponents) (t : Fin k → ℝ) (η : ℝ),
            (F.subFamily hα hβ).HasRimWindows c r comp t η (fun j => (e j).2) ∧
              ∀ j, (F.link hα).curve (comp j) (t j) = (e j).1 := by
  obtain ⟨ρ, hρ, hgood⟩ := exists_radius hF hσ
  set η := ρ / 8 with hηdef
  have hη : 0 < η := by linarith [hρ.1]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((eventually_near hF hσ hη).and (eventually_reach hF hσ))
  refine ⟨min ε ρ, lt_min hε hρ.1, fun τ hτ => (hball (hτ.trans_le (min_le_left _ _))).2,
    fun α β hα hβ hαε hβε k e he => ?_⟩
  have hex : ∀ j, ∃ (i : Fin F.numComponents) (s : ℝ), (F.link hα).curve i s = (e j).1 ∧
      F.radialSpeed c i (α, s) ≠ 0 ∧ ((e j).2 = true ↔ 0 < F.radialSpeed c i (α, s)) := fun j => by
    obtain ⟨i, s, h₁, h₂, h₃⟩ := he.1 j
    have h := F.radialSpeed_link (c := c) hα i s
    exact ⟨i, s, h₁, fun h0 => h₂ (h.trans h0), h₃.trans (iff_of_eq (congrArg _ h))⟩
  choose comp t hcurve hspeed hflag using hex
  have hnear : ∀ x ∈ Icc (0 : ℝ) 1, |α + x * (β - α) - σ| < min ε ρ := fun x hx => by
    rw [show α + x * (β - α) - σ = (1 - x) * (α - σ) + x * (β - σ) by ring, abs_lt]
    obtain ⟨a₁, a₂⟩ := abs_lt.1 hαε
    obtain ⟨b₁, b₂⟩ := abs_lt.1 hβε
    constructor <;> rcases eq_or_lt_of_le hx.1 with rfl | hx₀
    · simpa using a₁
    · nlinarith [mul_lt_mul_of_pos_left b₁ hx₀, mul_le_mul_of_nonneg_left a₁.le (sub_nonneg.2 hx.2)]
    · simpa using a₂
    · nlinarith [mul_lt_mul_of_pos_left b₂ hx₀, mul_le_mul_of_nonneg_left a₂.le (sub_nonneg.2 hx.2)]
  have hA : ∀ {τ}, |τ - σ| < min ε ρ → ∀ i s, F.sqDist c i (τ, s) = r ^ 2 →
      ∃ s₀, F.sqDist c i (σ, s₀) = r ^ 2 ∧ |s - s₀| < η :=
    fun h i => ((hball (h.trans_le (min_le_left _ _))).1 i).1
  have hB : ∀ {τ}, |τ - σ| < min ε ρ → ∀ i s₀, F.sqDist c i (σ, s₀) = r ^ 2 →
      ∃ s, F.sqDist c i (τ, s) = r ^ 2 ∧ |s - s₀| < η :=
    fun h i => ((hball (h.trans_le (min_le_left _ _))).1 i).2
  have hρle : ∀ {τ}, |τ - σ| < min ε ρ → |τ - σ| ≤ ρ :=
    fun h => h.le.trans (min_le_right _ _)
  have hon : ∀ j, F.sqDist c (comp j) (α, t j) = r ^ 2 := fun j => by
    have h := he.sq_add_sq j
    rw [← hcurve j] at h
    exact h
  choose t₀ ht₀ hclose using fun j => hA hαε _ _ (hon j)
  have hin : ∀ {j s}, s ∈ Icc (t j - 3 * η) (t j + 3 * η) → |s - t₀ j| ≤ ρ := fun {j s} hs => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (hclose j)
    exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsign : ∀ {τ}, |τ - σ| ≤ ρ → ∀ {j s}, |s - t₀ j| ≤ ρ →
      0 < flagSign (e j).2 * F.radialSpeed c (comp j) (τ, s) := fun {τ} hτ {j s} hs => by
    have h₁ := (hgood _ _ (ht₀ j) α (t j) (hρle hαε) (by linarith [hclose j])).1
    have h₂ := (hgood _ _ (ht₀ j) τ s hτ hs).1
    have hs₀ := And.intro (hspeed j) (hflag j)
    cases hf : (e j).2 <;> simp only [flagSign, Bool.false_eq_true, if_false, if_true]
    · have hneg : F.radialSpeed c (comp j) (α, t j) < 0 :=
        hs₀.1.lt_of_le (not_lt.1 fun h => by simpa [hf] using hs₀.2.2 h)
      nlinarith [pos_and_pos_or_neg_and_neg_of_mul_pos h₁ |>.resolve_left
        fun h => hneg.not_gt h.2, pos_and_pos_or_neg_and_neg_of_mul_pos h₂]
    · have hpos := hs₀.2.1 hf
      nlinarith [pos_and_pos_or_neg_and_neg_of_mul_pos h₁ |>.resolve_right
        fun h => hpos.not_gt h.2, pos_and_pos_or_neg_and_neg_of_mul_pos h₂]
  refine ⟨comp, t, 3 * η, ⟨by linarith, fun j => ?_, fun j j' s hs u hu hsame => ?_,
    fun x hx j s hs => ?_, fun x hx i s hoff => ?_, fun x hx j s hs q hq => ?_,
    hcalm.subFamily⟩, hcurve⟩
  · show F.sqDist c (comp j) (α + 0 * (β - α), t j) = r ^ 2
    rw [zero_mul, add_zero]
    exact hon j
  · obtain ⟨hcomp, n, hn⟩ := hsame
    dsimp only at hcomp hn
    have ht : t j + n = t j' := by
      have h₀ : |t j' - (t₀ j + n)| ≤ ρ := by
        obtain ⟨h₁, h₂⟩ := abs_lt.1 (hclose j)
        exact abs_le.2 ⟨by linarith [hs.1, hs.2, hu.1, hu.2], by linarith [hs.1, hs.2, hu.1, hu.2]⟩
      have hon₀ : F.sqDist c (comp j) (σ, t₀ j + n) = r ^ 2 := by
        rw [sqDist_add_int]
        exact ht₀ j
      have hmono : StrictMonoOn
          (fun s => F.radialSpeed c (comp j) (σ, t₀ j + n) * F.sqDist c (comp j) (α, s))
          (Icc (t₀ j + n - ρ) (t₀ j + n + ρ)) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
          (fun s _ => ((F.hasDerivAt_sqDist c _ α s).const_mul
            _).continuousAt.continuousWithinAt)
          (fun s _ => ((F.hasDerivAt_sqDist c _ α s).const_mul _).hasDerivWithinAt)
          fun s hs => by
            have h := interior_subset hs
            nlinarith [(hgood _ _ hon₀ α s (hρle hαε)
              (abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)).1]
      obtain ⟨h₁, h₂⟩ := abs_le.1 h₀
      obtain ⟨h₃, h₄⟩ := abs_lt.1 (hclose j)
      refine hmono.injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
      simp only [sqDist_add_int, hon j]
      rw [show F.sqDist c (comp j) (α, t j') = r ^ 2 by rw [hcomp]; exact hon j']
    obtain rfl : j = j' := he.injective_shadow hr (congrArg
      (fun P : EuclideanSpace ℝ (Fin 3) => (P 0, P 1)) (show (e j).1 = (e j').1 by
        rw [← hcurve j, ← hcurve j', ← hcomp, ← ht, (F.link hα).curve_add_int (comp j)]))
    have hn0 : n = 0 := by exact_mod_cast (show (n : ℝ) = 0 by linarith)
    subst hn0
    exact ⟨rfl, by simpa using hn.symm⟩
  · have hd := congrFun (F.partialParam_subFamily hα hβ (comp j)) (x, s)
    show 0 < _ * (_ + _)
    rw [hd]
    exact hsign (hρle (hnear x hx)) (hin hs)
  · -- no time of the part has a crossing at the parameter
    have hne : ∀ y ∈ Icc (0 : ℝ) 1, F.sqDist c i (α + y * (β - α), s) ≠ r ^ 2 := fun y hy h => by
      obtain ⟨s₀, hs₀, hlt⟩ := hA (hnear y hy) i s h
      obtain ⟨s', hs', hlt'⟩ := hB hαε i s₀ hs₀
      obtain ⟨j, hj⟩ := he.2.1 i s' ((congrArg (fun P : ℝ × ℝ => (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2)
        (congrFun (link_shadow (F := F) hα i) s')).trans hs')
      obtain ⟨hi, n, hn⟩ := (F.link hα).eq_imp (comp j) i (t j) s' ((hcurve j).trans hj)
      obtain ⟨h₁, h₂⟩ := abs_lt.1 hlt
      obtain ⟨h₃, h₄⟩ := abs_lt.1 hlt'
      exact hoff j (s - n) ⟨by linarith, by linarith⟩ ⟨hi, n, by simp⟩
    have hc : Continuous fun y => F.sqDist c i (α + y * (β - α), s) :=
      (F.continuous_sqDist c i).comp (by fun_prop)
    refine ⟨hne x hx, ?_⟩
    show F.sqDist c i (α + x * (β - α), s) < r ^ 2 ↔ F.sqDist c i (α + 0 * (β - α), s) < r ^ 2
    constructor <;> intro h <;> by_contra hge <;> rw [not_lt] at hge
    · obtain ⟨y, hy, e⟩ := intermediate_value_uIcc hc.continuousOn (a := x) (b := 0)
        (show r ^ 2 ∈ uIcc _ _ from Set.mem_uIcc.2 (.inl ⟨h.le, hge⟩))
      exact hne y ((Set.uIcc_subset_Icc hx ⟨le_rfl, zero_le_one⟩) hy) e
    · obtain ⟨y, hy, e⟩ := intermediate_value_uIcc hc.continuousOn (a := 0) (b := x)
        (show r ^ 2 ∈ uIcc _ _ from Set.mem_uIcc.2 (.inl ⟨h.le, hge⟩))
      exact hne y ((Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx) hy) e
  · exact (hgood _ _ (ht₀ j) _ s (hρle (hnear x hx)) (hin hs)).2 q hq

end Canon.CurveFamily

end
