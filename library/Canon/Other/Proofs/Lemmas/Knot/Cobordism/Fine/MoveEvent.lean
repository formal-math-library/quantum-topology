import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericStability
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.ImageFamily
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.LiftedField
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Retimed
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SlicePosition
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.WindowIsotopy

/-!
# Rest outside the disc of an event

Let the slices near a time be in general position outside one point of the plane. A change of time
that depends on the place makes them rest outside a small disc about the point. So the time has an
event move if every moving link that agrees with the slices at this time and near the point, and
rests outside the disc, makes a Reidemeister move there.

## Main results

* `LinkCobordism.IsFine.hasEventMove_of_moves`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

open LinkHomology

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A smooth cut-off of a space with finitely many dimensions has a bounded differential. -/
private theorem exists_fderiv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ C, 0 ≤ C ∧ ∀ x v, |fderiv ℝ g x v| ≤ C * ‖v‖ := by
  obtain ⟨C, hC⟩ := (hgc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hg.continuous_fderiv (by simp))
  exact ⟨|C|, abs_nonneg C, fun x v => ((fderiv ℝ g x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg v))⟩

/-- A cut-off of the plane: one on the disc of half the radius, zero off the disc. -/
private theorem exists_planeCutoff (x₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ y, ρ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ openRoundDisc x₀ (r / 2), ρ y = 1) ∧ ∀ y, y ∉ openRoundDisc x₀ r → ρ y = 0 := by
  let q : ℝ × ℝ → ℝ := fun y => (y.1 - x₀.1) ^ 2 + (y.2 - x₀.2) ^ 2
  let ρ : ℝ × ℝ → ℝ := fun y =>
    Real.smoothTransition ((r ^ 2 - q y) / (r ^ 2 - (r / 2) ^ 2))
  have hr2 : 0 < r ^ 2 - (r / 2) ^ 2 := by nlinarith
  have hρ₀ : ∀ y, y ∉ openRoundDisc x₀ r → ρ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [show r ^ 2 ≤ q y from not_lt.1 hy]) hr2.le)
  refine ⟨ρ, Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (((contDiff_fst.sub contDiff_const).pow 2).add
      ((contDiff_snd.sub contDiff_const).pow 2))).div_const _),
    HasCompactSupport.intro (isCompact_closedBall x₀ r) fun y hy => hρ₀ y fun hyB => hy ?_,
    fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun y hy =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hr2, one_mul]
      linarith [show q y < (r / 2) ^ 2 from hy]), hρ₀⟩
  have hyB' : q y < r ^ 2 := hyB
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  constructor <;> refine abs_le_of_sq_le_sq ?_ hr.le <;>
    nlinarith [sq_nonneg (y.1 - x₀.1), sq_nonneg (y.2 - x₀.2)]

/-- The factor of a change of time: one about the time, zero outside a window twice as wide. -/
private theorem exists_timeCutoff (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ τ, φ τ ∈ Icc (0 : ℝ) 1) ∧
      (∀ τ, φ τ ≠ 0 → τ ∈ Ioo (t - 2 * η) (t + 2 * η)) ∧ ∀ τ, |τ - t| ≤ η → φ τ = 1 := by
  refine ⟨fun τ => Real.smoothTransition ((4 - ((τ - t) / η) ^ 2) / 3),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub
      (((contDiff_id.sub contDiff_const).div_const η).pow 2)).div_const _),
    fun τ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have h : ((τ - t) / η) ^ 2 < 2 ^ 2 := by
      by_contra hle
      exact hτ (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hle]))
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq h two_pos.le)
    rw [lt_div_iff₀ hη] at h₁
    rw [div_lt_iff₀ hη] at h₂
    constructor <;> linarith
  · refine Real.smoothTransition.one_of_one_le ?_
    have h : |(τ - t) / η| ≤ 1 := by rwa [abs_div, abs_of_pos hη, div_le_one hη]
    linarith [(sq_le_one_iff_abs_le_one _).2 h]

/-- The size of a change of time supported in a window. -/
private theorem abs_mul_sub_le {t η : ℝ} (hη : 0 < η) {φ : ℝ → ℝ}
    (hφ01 : ∀ τ, φ τ ∈ Icc (0 : ℝ) 1)
    (hφ₀ : ∀ τ, φ τ ≠ 0 → τ ∈ Ioo (t - 2 * η) (t + 2 * η)) (τ : ℝ) :
    |φ τ * (t - τ)| ≤ 2 * η := by
  by_cases h0 : φ τ = 0
  · rw [h0, zero_mul, abs_zero]
    linarith
  · rw [abs_mul, abs_of_nonneg (hφ01 τ).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hφ01 τ).2).trans (abs_le.2 ?_)
    constructor <;> linarith [(hφ₀ τ h0).1, (hφ₀ τ h0).2]

/-- For all small `η` the inequality holds. -/
private theorem eventually_mul_lt (k : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η * k < c :=
  ((Continuous.tendsto' (f := fun η : ℝ => η * k) (by fun_prop) 0 0 (by simp)).eventually
    (eventually_lt_nhds hc)).filter_mono nhdsWithin_le_nhds

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- Times near an inner time of a fine surface, other than itself, are inner times of general
position. -/
theorem IsFine.eventually_isGenericOver (hT : T.IsFine) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ τ in 𝓝 t, τ ∈ Ioo (0 : ℝ) 1 ∧ (τ ≠ t → T.IsGenericOver τ univ) := by
  have hclosed : IsClosed (({τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ}) \ {t}) :=
    (hT.finite.subset sdiff_subset).isClosed
  filter_upwards [isOpen_Ioo.mem_nhds ht,
    hclosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with τ hτ hn
  exact ⟨hτ, fun hne => not_not.1 fun hg => hn ⟨⟨Ioo_subset_Icc_self hτ, hg⟩, hne⟩⟩

/-- Small changes of time by a factor that depends on the place are made by window isotopies,
which keep the slice at the time and every point where the factor vanishes. -/
theorem eventually_exists_retiming {t : ℝ}
    (hreg : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo (0 : ℝ) 1 ∧ ∀ p ∈ T.carrier, p.2 = τ → ¬ T.IsCriticalPoint p)
    {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ τ, φ τ ∈ Icc (0 : ℝ) 1) →
      (∀ τ, φ τ ≠ 0 → τ ∈ Ioo (t - 2 * η) (t + 2 * η)) →
      ∃ H : ℝ → SpaceTime ≃ SpaceTime, IsWindowIsotopy (t - 2 * η) (t + 2 * η) H ∧
        (∀ p, p.2 = t ∨ g p.1 = 0 → H 1 p = p) ∧
        H 1 '' T.carrier = {z | (z.1, z.2 + φ z.2 * g z.1 * (t - z.2)) ∈ T.carrier} := by
  obtain ⟨η₀, hη₀, hη₀T⟩ := Metric.eventually_nhds_iff.1 hreg
  have htime : ∀ τ ∈ Icc (t - η₀ / 2) (t + η₀ / 2),
      τ ∈ Ioo (0 : ℝ) 1 ∧ ∀ p ∈ T.carrier, p.2 = τ → ¬ T.IsCriticalPoint p := fun τ hτ =>
    hη₀T (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2])
  obtain ⟨V, hV, hVc, htan, hend, hunit⟩ := T.exists_liftedField
    (K := tsupport g ×ˢ Icc (t - η₀ / 2) (t + η₀ / 2))
    (hgc.isCompact.prod isCompact_Icc) (fun p hp => (htime p.2 hp.2).1)
    fun p hp hc => (htime p.2 hp.2).2 p hc.1 rfl hc
  obtain ⟨N, hN⟩ := hVc.exists_bound_of_continuous hV.continuous
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound hg hgc
  filter_upwards [show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin,
    eventually_mul_lt 2 (half_pos hη₀), eventually_mul_lt (2 * C * |N|) one_pos]
    with η hη hηη₀ hηN φ hφ hφ01 hφ₀
  let θ : SpaceTime → ℝ := fun z => φ z.2 * g z.1 * (t - z.2)
  have hθ : ContDiff ℝ ∞ θ :=
    ((hφ.comp contDiff_snd).mul (hg.comp contDiff_fst)).mul (contDiff_const.sub contDiff_snd)
  have hθ0 : ∀ z, θ z ≠ 0 → z.1 ∈ tsupport g ∧ z.2 ∈ Ioo (t - 2 * η) (t + 2 * η) :=
    fun z hz => by
      obtain ⟨⟨hφz, hgz⟩, -⟩ := (mul_ne_zero_iff.1 hz).imp_left mul_ne_zero_iff.1
      exact ⟨subset_tsupport _ hgz, hφ₀ _ hφz⟩
  have hθc : HasCompactSupport θ := HasCompactSupport.intro
    (hgc.isCompact.prod (isCompact_Icc (a := t - 2 * η) (b := t + 2 * η))) fun z hz => by
      by_contra hne
      exact hz ⟨(hθ0 z hne).1, Ioo_subset_Icc_self (hθ0 z hne).2⟩
  have hfac : ∀ z : SpaceTime, φ z.2 * g z.1 ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨mul_nonneg (hφ01 _).1 (hg01 _).1, mul_le_one₀ (hφ01 _).2 (hg01 _).1 (hg01 _).2⟩
  obtain ⟨H, hH, hH', hH0, hHsnd, hHfix, hHimg⟩ := T.exists_retimed hV hVc htan hend hθ hθc
    (fun z hz s hs => hunit (z.1, z.2 + s * θ z) ⟨(hθ0 z hz).1, by
      have h₁ : s * (φ z.2 * g z.1) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hs.1 (hfac z).1, mul_le_one₀ hs.2 (hfac z).1 (hfac z).2⟩
      obtain ⟨h₂, h₃⟩ := (hθ0 z hz).2
      have e : z.2 + s * θ z = (1 - s * (φ z.2 * g z.1)) * z.2 + s * (φ z.2 * g z.1) * t := by
        simp only [θ]
        ring
      show z.2 + s * θ z ∈ Icc _ _
      rw [e]
      constructor <;> nlinarith [h₁.1, h₁.2]⟩)
    (fun z s hs => by
      have hd₁ : HasFDerivAt (fun x : Space => θ (x, z.2))
          ((φ z.2 * (t - z.2)) • fderiv ℝ g z.1) z.1 :=
        (((hg.differentiable (by simp) z.1).hasFDerivAt).const_mul _).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp only [θ]; ring)
      have hd₀ : HasFDerivAt θ (fderiv ℝ θ z) (z.1, z.2) :=
        (hθ.differentiable (by simp) z).hasFDerivAt
      have hd₂ : HasFDerivAt (fun x : Space => θ (x, z.2))
          ((fderiv ℝ θ z).comp ((ContinuousLinearMap.id ℝ Space).prod 0)) z.1 :=
        hd₀.comp z.1 (f := fun x : Space => (x, z.2))
          ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
      set v := (V (z.1, z.2 + s * θ z)).1
      have hdv : fderiv ℝ θ z (v, 0) = φ z.2 * (t - z.2) * fderiv ℝ g z.1 v := by
        simpa using congrArg (fun L : Space →L[ℝ] ℝ => L v) (hd₂.unique hd₁)
      have hv : ‖v‖ ≤ |N| := (norm_fst_le _).trans ((hN _).trans (le_abs_self N))
      rw [hdv]
      calc s * (φ z.2 * (t - z.2) * fderiv ℝ g z.1 v)
          ≤ |s * (φ z.2 * (t - z.2) * fderiv ℝ g z.1 v)| := le_abs_self _
        _ ≤ 1 * (2 * η * (C * |N|)) := by
          rw [abs_mul, abs_mul]
          refine mul_le_mul (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
            (mul_le_mul (abs_mul_sub_le hη hφ01 hφ₀ _)
              ((hC _ _).trans (mul_le_mul_of_nonneg_left hv hC0)) (abs_nonneg _) (by positivity))
            (by positivity) zero_le_one
        _ < 1 := by linarith)
  refine ⟨H, ⟨hH, hH', hH0, hHsnd, fun s p hp =>
    hHfix s p (by_contra fun hne => hp (hθ0 p hne).2)⟩, fun p hp => hHfix 1 p ?_, hHimg⟩
  rcases hp with h | h <;> simp [θ, h]

/-- A small change of time by a factor that depends on the place keeps general position over a
closed set. -/
theorem eventually_isGenericOver_retiming {t : ℝ} {U : Set (ℝ × ℝ)} (hU : IsClosed U)
    (hgen : T.IsGenericOver t U) {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρ01 : ∀ y, ρ y ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ τ, φ τ ∈ Icc (0 : ℝ) 1) →
      (∀ τ, φ τ ≠ 0 → τ ∈ Ioo (t - 2 * η) (t + 2 * η)) →
      ∀ T' : LinkCobordism L₀ L₁, T'.carrier = {z : SpaceTime |
          (z.1, z.2 + φ z.2 * (1 - ρ (shadowPoint z)) * (t - z.2)) ∈ T.carrier} →
        ∀ τ ∈ Icc (t - 2 * η) (t + 2 * η), T'.IsGenericOver τ U := by
  obtain ⟨ηs, hηs, hstable⟩ := T.exists_isGenericOver_of_small hU hgen
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_bound hρ hρc
  filter_upwards [show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin,
    eventually_mul_lt 2 hηs, eventually_mul_lt (2 * C) hηs]
    with η hη hηs' hηC φ hφ hφ01 hφ₀ T' hT' τ hτ
  let Θ : (ℝ × ℝ) × ℝ → ℝ := fun q => φ q.2 * (1 - ρ q.1) * (t - q.2)
  have hΘ : Differentiable ℝ Θ := (((hφ.comp contDiff_snd).mul (contDiff_const.sub
    (hρ.comp contDiff_fst))).mul (contDiff_const.sub contDiff_snd)).differentiable (by simp)
  refine hstable T' Θ hΘ hT' τ fun y _ => ⟨?_, fun v => ?_⟩
  · have h₁ : φ τ * (1 - ρ y) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hφ01 _).1 (sub_nonneg.2 (hρ01 y).2),
        mul_le_one₀ (hφ01 _).2 (sub_nonneg.2 (hρ01 y).2) (sub_le_self _ (hρ01 y).1)⟩
    rw [show τ + Θ (y, τ) - t = (τ - t) * (1 - φ τ * (1 - ρ y)) by simp only [Θ]; ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.2 ⟨by linarith [h₁.2], by linarith [h₁.1]⟩)).trans
      (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  · have hd₁ : HasFDerivAt (fun y : ℝ × ℝ => Θ (y, τ))
        (-(φ τ * (t - τ)) • fderiv ℝ ρ y) y :=
      ((((hρ.differentiable (by simp) y).hasFDerivAt).const_mul _).const_add
        (φ τ * (t - τ))).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp only [Θ]; ring)
    have hd₂ : HasFDerivAt (fun y : ℝ × ℝ => Θ (y, τ))
        ((fderiv ℝ Θ (y, τ)).comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0)) y :=
      (hΘ (y, τ)).hasFDerivAt.comp y (f := fun y : ℝ × ℝ => (y, τ))
        ((hasFDerivAt_id y).prodMk (hasFDerivAt_const τ y))
    have hdv : fderiv ℝ Θ (y, τ) (v, 0) = -(φ τ * (t - τ)) * fderiv ℝ ρ y v := by
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (hd₂.unique hd₁)
    rw [hdv, abs_mul, abs_neg]
    calc |φ τ * (t - τ)| * |fderiv ℝ ρ y v| ≤ 2 * η * (C * ‖v‖) :=
          mul_le_mul (abs_mul_sub_le hη hφ01 hφ₀ τ) (hC y v) (abs_nonneg _) (by positivity)
      _ ≤ ηs * ‖v‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Outside a small disc about a point the slices near a time can be made to rest, in general
position, by an isotopy of a window. -/
theorem exists_restingIsotopy {t : ℝ}
    (hnear : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo (0 : ℝ) 1 ∧ (τ ≠ t → T.IsGenericOver τ univ))
    (hreg : ∀ p ∈ T.carrier, p.2 = t → ¬ T.IsCriticalPoint p) (x₀ : ℝ × ℝ)
    (hgen : T.IsGenericOver t {x₀}ᶜ) {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (H : ℝ → SpaceTime ≃ SpaceTime), 0 < η ∧ 2 * η < ε ∧
      IsWindowIsotopy (t - 2 * η) (t + 2 * η) H ∧
      Icc (t - 2 * η) (t + 2 * η) ⊆ Icc 0 1 ∧
      (∀ p, p.2 = t ∨ shadowPoint p ∈ openRoundDisc x₀ (r / 2) → H 1 p = p) ∧
      ∀ T' : LinkCobordism L₀ L₁, T'.carrier = H 1 '' T.carrier →
        (∀ τ, |τ - t| ≤ η → T'.slice τ \ cylinderOver (openRoundDisc x₀ r) =
          T.slice t \ cylinderOver (openRoundDisc x₀ r)) ∧
        ∀ τ ∈ Icc (t - 2 * η) (t + 2 * η), τ ≠ t → T'.IsGenericOver τ univ := by
  obtain ⟨ρ, hρ, hρc, hρ01, hρ₁, hρ₀⟩ := exists_planeCutoff x₀ hr
  obtain ⟨R, hR⟩ := T.isCompact.bddAbove_image
    (f := fun z : SpaceTime => ‖z.1‖ ^ 2) (by fun_prop)
  let κ : Space → ℝ := fun x => Real.smoothTransition (R + 1 - ‖x‖ ^ 2)
  have hκ : ∀ z ∈ T.carrier, κ z.1 = 1 := fun z hz => Real.smoothTransition.one_of_one_le
    (by linarith [hR (mem_image_of_mem (fun z : SpaceTime => ‖z.1‖ ^ 2) hz)])
  let g : Space → ℝ := fun x => κ x * (1 - ρ (x 0, x 1))
  have hg : ContDiff ℝ ∞ g := (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℝ))).mul (contDiff_const.sub (hρ.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)))
  have hgc : HasCompactSupport g := HasCompactSupport.intro
    (isCompact_closedBall 0 (Real.sqrt (|R| + 1))) fun x hx => by
      by_contra hne
      refine hx (mem_closedBall_zero_iff.2 ((Real.le_sqrt (norm_nonneg _) (by positivity)).2 ?_))
      by_contra hlt
      exact hne (by simp [g, κ, Real.smoothTransition.zero_of_nonpos
        (show R + 1 - ‖x‖ ^ 2 ≤ 0 by linarith [not_le.1 hlt, le_abs_self R])])
  have hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (hρ01 _).2),
      mul_le_one₀ (Real.smoothTransition.le_one _) (sub_nonneg.2 (hρ01 _).2)
        (sub_le_self _ (hρ01 _).1)⟩
  have hW : IsOpen (openRoundDisc x₀ (r / 2)) := isOpen_lt (by fun_prop) continuous_const
  have hx₀ : x₀ ∈ openRoundDisc x₀ (r / 2) := by
    show (x₀.1 - x₀.1) ^ 2 + (x₀.2 - x₀.2) ^ 2 < (r / 2) ^ 2
    rw [sub_self, sub_self]
    nlinarith
  obtain ⟨η₀, hη₀, hη₀T⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨η, hη, hηε, hηη₀, hret, hsta⟩ :=
    ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and ((eventually_mul_lt 2 hε).and
      ((eventually_mul_lt 2 hη₀).and ((eventually_exists_retiming (T := T) (t := t)
        (hnear.mono fun τ hτ => ⟨hτ.1, fun p hp hpτ => by
          rcases eq_or_ne τ t with rfl | hne
          exacts [hreg p hp hpτ, ((hτ.2 hne).1 p ⟨hp, hpτ, mem_univ _⟩).1]⟩)
        hg hgc hg01).and (eventually_isGenericOver_retiming hW.isClosed_compl
          (hgen.mono fun y hy hy0 => hy (mem_singleton_iff.1 hy0 ▸ hx₀)) hρ hρc hρ01))))).exists
  obtain ⟨φ, hφ, hφ01, hφ₀, hφ₁⟩ := exists_timeCutoff t hη
  obtain ⟨H, hwin, hfix, himg⟩ := hret φ hφ hφ01 hφ₀
  have htime : ∀ τ ∈ Icc (t - 2 * η) (t + 2 * η),
      τ ∈ Ioo (0 : ℝ) 1 ∧ (τ ≠ t → T.IsGenericOver τ univ) := fun τ hτ => hη₀T (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hτ.1, hτ.2])
  refine ⟨η, H, hη, by linarith, hwin, fun τ hτ => Ioo_subset_Icc_self (htime τ hτ).1,
    fun p hp => hfix p (hp.imp_right fun h => by
      show κ p.1 * (1 - ρ (shadowPoint p)) = 0
      rw [hρ₁ _ h, sub_self, mul_zero]), fun T' hT' => ?_⟩
  rw [himg] at hT'
  have hcar : T'.carrier = {z : SpaceTime |
      (z.1, z.2 + φ z.2 * (1 - ρ (shadowPoint z)) * (t - z.2)) ∈ T.carrier} := by
    have hval : ∀ z : SpaceTime, κ z.1 = 1 → g z.1 = 1 - ρ (shadowPoint z) := fun z hk => by
      show κ z.1 * (1 - ρ (shadowPoint z)) = _
      rw [hk, one_mul]
    rw [hT']
    ext z
    simp only [mem_ofPred_eq]
    exact ⟨fun h => by rwa [← hval z ((hκ _ h :) : κ z.1 = 1)],
      fun h => by rwa [hval z ((hκ _ h :) : κ z.1 = 1)]⟩
  refine ⟨fun τ hτ => ?_, fun τ hτ hne => ?_⟩
  · ext x
    simp only [Set.mem_sdiff, and_congr_left_iff]
    intro hxB
    show (x, τ) ∈ T'.carrier ↔ (x, t) ∈ T.carrier
    rw [hcar, mem_ofPred_eq]
    simp only [hφ₁ τ hτ, hρ₀ (shadowPoint (x, τ)) hxB, sub_zero, one_mul, add_sub_cancel]
  · rw [← union_compl_self (openRoundDisc x₀ (r / 2))]
    refine ((((htime τ hτ).2 hne).mono (subset_univ _)).congr hW fun z hz => ?_).union
      (hsta φ hφ hφ01 hφ₀ T' hcar τ hτ)
    rw [hcar]
    simp [hρ₁ _ hz]

/-- A time of the slices of a fine surface, in general position outside one point, has an event
move if every moving link that agrees with the slices at this time and near the point and rests
outside a small disc about it makes a Reidemeister move over the disc. -/
theorem IsFine.hasEventMove_of_moves (hT : T.IsFine) {a b : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a b F) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (ht : a + s₀ * (b - a) ∈ Ioo (0 : ℝ) 1) (x₀ : ℝ × ℝ)
    (hgen : T.IsGenericOver (a + s₀ * (b - a)) {x₀}ᶜ)
    (hout : ∀ i, ∃ u, F.plane i (s₀, u) ≠ x₀)
    (hmove : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (e : SpaceTime ≃ SpaceTime) (he : ContDiff ℝ ∞ e)
      (he' : Differentiable ℝ e.symm) (hsnd : ∀ p, (e p).2 = p.2),
      (∀ p : SpaceTime, p.2 = a + s₀ * (b - a) ∨ shadowPoint p ∈ openRoundDisc x₀ (r / 2) →
        e p = p) →
      (∀ᶠ s in 𝓝 s₀, ∀ hs : s ∈ Icc (0 : ℝ) 1,
        ((F.image a b he he' hsnd).link hs).image \ cylinderOver (openRoundDisc x₀ r) =
          (F.link (Ioo_subset_Icc_self hs₀)).image \ cylinderOver (openRoundDisc x₀ r)) →
      ∀ δ > 0, ∃ (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
        (D D' : LinkDiagram) (V : D.Drawing ((F.image a b he he' hsnd).link hs))
        (V' : D'.Drawing ((F.image a b he he' hsnd).link hs')),
        s₀ - δ < s ∧ s < s₀ ∧ s₀ < s' ∧ s' < s₀ + δ ∧
          ((∃ m : ReidemeisterMove D D', m.IsDrawnOver V V' (openRoundDisc x₀ r)) ∨
            ∃ m : ReidemeisterMove D' D, m.IsDrawnOver V' V (openRoundDisc x₀ r))) :
    T.HasEventMove (a + s₀ * (b - a)) := by
  intro ε hε
  have hab : 0 < b - a := sub_pos.2 hF.1
  choose u hu using hout
  -- the radius of the disc
  let q : ℝ × ℝ → ℝ := fun y => (y.1 - x₀.1) ^ 2 + (y.2 - x₀.2) ^ 2
  have hd : ∀ i, 0 < q (F.plane i (s₀, u i)) := fun i => by
    refine lt_of_le_of_ne (by positivity) fun h => hu i ?_
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    exact Prod.ext (sub_eq_zero.1 (by simpa using h₁)) (sub_eq_zero.1 (by simpa using h₂))
  obtain ⟨r, hr, hrd, hmove⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
      (((eventually_all.2 fun i => ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (eventually_lt_nhds (hd i))).filter_mono nhdsWithin_le_nhds).and hmove)).exists
  have hs₀' := Ioo_subset_Icc_self hs₀
  obtain ⟨η, H, hη, hηε, hwin, hsub, hfix, himg⟩ := exists_restingIsotopy
    (hT.eventually_isGenericOver ht) (fun p hp hpt hc => by
      obtain ⟨i, v, hv⟩ := mem_iUnion.1 ((hF.2 s₀ hs₀').1.subset
        (show (p.1, a + s₀ * (b - a)) ∈ T.carrier from hpt ▸ hp))
      obtain ⟨w, hw, hpos⟩ := (hF.2 s₀ hs₀').2 i v
      have hp' : p = ((F.link hs₀').curve i v, a + s₀ * (b - a)) := Prod.ext hv.symm hpt
      exact hw.ne' (hc.2 w (hp' ▸ (mem_tangentSpan_of_isPositiveFrame T hpos).1)))
    x₀ hgen hr hε
  refine ⟨_, _, H, by linarith, by linarith, by linarith, by linarith, hwin,
    fun T' hT' hfr => ?_⟩
  obtain ⟨hslice, hgen'⟩ := himg T' hT'
  have he := contDiff_apply_one hwin.contDiff
  have he' : Differentiable ℝ (H 1).symm :=
    (contDiff_symm_apply_one hwin.contDiff_symm).differentiable (by simp)
  set G := F.image a b he he' (hwin.snd_eq 1)
  have hGF : T'.IsSliceFamily a b G := hF.image he he' (hwin.snd_eq 1) hT' hfr
  have hnear : ∀ᶠ s in 𝓝 s₀, |a + s * (b - a) - (a + s₀ * (b - a))| < η :=
    ((Continuous.tendsto' (f := fun s : ℝ => |a + s * (b - a) - (a + s₀ * (b - a))|)
      (by fun_prop) s₀ 0 (by simp)).eventually (eventually_lt_nhds hη))
  have hconst : ∀ᶠ s in 𝓝 s₀, ∀ hs : s ∈ Icc (0 : ℝ) 1,
      (G.link hs).image \ cylinderOver (openRoundDisc x₀ r) =
        (F.link hs₀').image \ cylinderOver (openRoundDisc x₀ r) :=
    hnear.mono fun s hsη hs => by
      rw [← (hGF.2 s hs).1, ← (hF.2 s₀ hs₀').1]
      exact hslice _ hsη.le
  have houtG : ∀ᶠ s in 𝓝 s₀, ∀ i : Fin F.numComponents,
      G.plane i (s, u i) ∉ closure (openRoundDisc x₀ r) := by
    refine eventually_all.2 fun i => ?_
    have hc : Continuous fun s => q (G.plane i (s, u i)) := by
      have := (G.contDiff_plane i).continuous
      fun_prop
    have hval : r ^ 2 < q (G.plane i (s₀, u i)) := by
      rw [(F.image_apply_eq he he' (hwin.snd_eq 1) hfix i (q := (s₀, u i)) (Or.inl rfl)).1]
      exact hrd i
    exact (hc.continuousAt.eventually (eventually_gt_nhds hval)).mono fun s hs hB' =>
      not_le.2 hs (closure_minimal (t := roundDisc x₀ r) (fun y hy => show _ ≤ r ^ 2 from le_of_lt hy)
        (isClosed_le (by fun_prop) continuous_const) hB' : q (G.plane i (s, u i)) ≤ r ^ 2)
  obtain ⟨δ, hδ, hnbr⟩ := Metric.eventually_nhds_iff.1 (hconst.and (houtG.and hnear))
  obtain ⟨s, s', hs, hs', D, D', U, U', h₁, h₂, h₃, h₄, hm⟩ :=
    hmove (H 1) he he' (hwin.snd_eq 1) hfix hconst δ hδ
  have hball : ∀ σ ∈ Icc s s', dist σ s₀ < δ := fun σ hσ => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hσ.1, hσ.2]
  obtain ⟨hrest, houts, hA⟩ := hnbr (hball s ⟨le_rfl, (h₂.trans h₃).le⟩)
  have hA' := (hnbr (hball s' ⟨(h₂.trans h₃).le, le_rfl⟩)).2.2
  obtain ⟨γ, hγ⟩ := hGF.exists_sweep hs hs' (h₂.trans h₃).le
  have hpiece : T'.IsLocalIsotopyPiece (a + s * (b - a)) (a + s' * (b - a)) (G.link hs)
      (G.link hs') (openRoundDisc x₀ r) := by
    refine ⟨fun (i : Fin F.numComponents) => ⟨u i, ?_⟩, γ, fun τ hτ => ?_⟩
    · exact (congrFun (CurveFamily.link_shadow (F := G) hs i) (u i)) ▸ houts i
    · obtain ⟨σ, hσ, hσs, e⟩ := hγ τ hτ
      rw [e, (hnbr (hball σ hσs)).1 hσ, hrest hs]
  rw [abs_lt] at hA hA'
  have hlt : a + s * (b - a) < a + s₀ * (b - a) := by nlinarith
  have hgt : a + s₀ * (b - a) < a + s' * (b - a) := by nlinarith
  have hbefore : T'.MovieBetween (a + s₀ * (b - a) - 2 * η) (a + s * (b - a)) :=
    MovieBetween.of_isGenericOver (by linarith [hA.1])
      ((Icc_subset_Icc_right (by linarith)).trans hsub)
      fun τ hτ => hgen' τ ⟨hτ.1, by linarith [hτ.2]⟩ (by linarith [hτ.2] : τ < _).ne
  have hafter : T'.MovieBetween (a + s' * (b - a)) (a + s₀ * (b - a) + 2 * η) :=
    MovieBetween.of_isGenericOver (by linarith [hA'.2])
      ((Icc_subset_Icc_left (by linarith)).trans hsub)
      fun τ hτ => hgen' τ ⟨by linarith [hτ.1], hτ.2⟩ (by linarith [hτ.1] : _ < τ).ne'
  obtain ⟨step, hstep⟩ : ∃ step : MovieStep D D',
      step.IsSweptOut T' (a + s * (b - a)) (a + s' * (b - a)) U U' := by
    rcases hm with ⟨m, hm⟩ | ⟨m, hm⟩
    exacts [⟨.move m, x₀, r, hpiece, hm⟩, ⟨.unmove m, x₀, r, hpiece, hm⟩]
  exact hbefore.of_step hafter (hlt.trans hgt) (hGF.2 s hs) (hGF.2 s' hs') step hstep

end LinkCobordism

end Canon
