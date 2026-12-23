import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Loop
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# An arc of a curve closed up inside a band

A curve runs along two fibres of a band. Either of its arcs between them closes up, inside the
band, to a simple closed curve by a graph over the core between the two fibres. The graph stays
on one side of the core if the arc leaves both fibres to that side; otherwise it crosses the core
once, and near the crossing it is straight.

## Main results

* `Canon.exists_arcLoop`
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- Values of the transition near one half come from the middle half of the unit interval. -/
lemma exists_transition_window :
    ∃ ν > 0, ν ≤ 1 / 2 ∧ ∀ x, |smoothTransition x - 1 / 2| < ν → 1 / 4 < x ∧ x < 3 / 4 := by
  have h₁ : smoothTransition (1 / 4) < 1 / 2 := smoothTransition_lt_half (by norm_num)
  have h₂ : 1 / 2 < smoothTransition (3 / 4) := smoothTransition_half ▸
    smoothTransition_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  refine ⟨min (1 / 2 - smoothTransition (1 / 4)) (smoothTransition (3 / 4) - 1 / 2),
    lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans (by linarith [smoothTransition.nonneg (1 / 4 : ℝ)]), fun x hx => ?_⟩
  obtain ⟨hl, hr⟩ := abs_lt.1 hx
  constructor
  · by_contra h
    linarith [smoothTransition.monotone (not_lt.1 h),
      min_le_left (1 / 2 - smoothTransition (1 / 4)) (smoothTransition (3 / 4) - 1 / 2)]
  · by_contra h
    linarith [smoothTransition.monotone (not_lt.1 h),
      min_le_right (1 / 2 - smoothTransition (1 / 4)) (smoothTransition (3 / 4) - 1 / 2)]

/-- A height blended towards a small multiple of a bounded one stays small and keeps its sign. -/
private lemma blend {A k χ r : ℝ} (hr : 0 < r) (hχ : 0 ≤ χ) (hχ' : χ < 1) (hA : |A| ≤ r / 2)
    (hk : |k| ≤ 1) : |A * (1 - χ) + r / 4 * χ * k| ≤ r ∧
      (0 < A → 0 ≤ k → 0 < A * (1 - χ) + r / 4 * χ * k) ∧
      (A < 0 → k ≤ 0 → A * (1 - χ) + r / 4 * χ * k < 0) := by
  obtain ⟨hA₁, hA₂⟩ := abs_le.1 hA
  obtain ⟨hk₁, hk₂⟩ := abs_le.1 hk
  have h₁ := mul_le_mul_of_nonneg_right hA₁ (sub_nonneg.2 hχ'.le)
  have h₂ := mul_le_mul_of_nonneg_right hA₂ (sub_nonneg.2 hχ'.le)
  have h₃ := mul_le_mul_of_nonneg_left hk₁ (mul_nonneg hr.le hχ)
  have h₄ := mul_le_mul_of_nonneg_left hk₂ (mul_nonneg hr.le hχ)
  exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩,
    fun h h' => by nlinarith [mul_pos h (sub_pos.2 hχ'), mul_nonneg (mul_nonneg hr.le hχ) h'],
    fun h h' => by nlinarith [mul_neg_of_neg_of_pos h (sub_pos.2 hχ'),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le hχ) h']⟩

/-- The path closing an arc, in coordinates: the position `θ` between the fibres and the height. -/
private lemma exists_profile {φ φ' r σ σ' a b ν : ℝ} (hr : 0 < r) (hφ : φ' < φ + 1)
    (hσ : σ = 1 ∨ σ = -1)
    (hν : ∀ x, |smoothTransition x - 1 / 2| < ν → 1 / 4 < x ∧ x < 3 / 4) (hν2 : ν ≤ 1 / 2)
    (hab : σ' = -σ ∧ a = 0 ∧ b = 1 ∨ σ' = σ ∧ a = 1 ∧ |b + 1 / 2| < ν) :
    ∃ θ L : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ L ∧
      (∀ t ≤ φ' - r / 2, θ t = 0 ∧ L t = σ' * (t - φ')) ∧
      (∀ t, φ + 1 + r / 2 ≤ t → θ t = 1 ∧ L t = σ * (t - φ - 1)) ∧
      ∀ t ∈ Ioo (φ' - r / 2) (φ + 1 + r / 2), θ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < deriv θ t ∧ |L t| ≤ r ∧
        (0 < a * θ t + b → 0 < σ * L t) ∧ (a * θ t + b < 0 → σ * L t < 0) ∧
        (|θ t - 1 / 2| < ν → σ * L t = r / 4 * (a * θ t + b) ∧
          σ * deriv L t = r / 4 * a * deriv θ t) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set D := φ + 1 - φ' + r with hD
  have hDr : r < D := by linarith
  have hS : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  set θ : ℝ → ℝ := fun t => smoothTransition ((t - (φ' - r / 2)) / D) with hθ
  set χa : ℝ → ℝ := fun t => smoothTransition ((t - (φ' - r / 2)) / (r / 4)) with hχa
  set χb : ℝ → ℝ := fun t => smoothTransition ((t - (φ + 1 + r / 4)) / (r / 4)) with hχb
  set Λ : ℝ → ℝ := fun t => σ * σ' * (t - φ') * (1 - χa t) + (t - φ - 1) * χb t +
    r / 4 * (χa t * (1 - χb t)) * (a * θ t + b) with hΛ
  have hθs : ContDiff ℝ ∞ θ := hS.comp ((contDiff_id.sub contDiff_const).div_const _)
  have has : ContDiff ℝ ∞ χa := hS.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hbs : ContDiff ℝ ∞ χb := hS.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hΛs : ContDiff ℝ ∞ Λ := by fun_prop
  have hb0 : ∀ t ≤ φ + 1 + r / 4, χb t = 0 := fun t ht =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have ha1 : ∀ t, φ' - r / 4 ≤ t → χa t = 1 := fun t ht =>
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  refine ⟨θ, fun t => σ * Λ t, hθs, contDiff_const.mul hΛs, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · have h₁ : χa t = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    refine ⟨smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), ?_⟩
    simp only [hΛ, h₁, hb0 t (by linarith)]
    linear_combination σ' * (t - φ') * hσσ
  · have h₁ : χb t = 1 :=
      smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
    refine ⟨smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), ?_⟩
    simp only [hΛ, h₁, ha1 t (by linarith)]
    ring
  obtain ⟨ht₁, ht₂⟩ := ht
  set x := (t - (φ' - r / 2)) / D with hx
  have hx0 : 0 < x := div_pos (by linarith) (by linarith)
  have hx1 : x < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hθ' : HasDerivAt θ (deriv smoothTransition x * (1 / D)) t :=
    HasDerivAt.comp t (h₂ := smoothTransition) (hS.differentiable (by simp) x).hasDerivAt
      (by simpa using ((hasDerivAt_id t).sub_const (φ' - r / 2)).div_const D)
  have hθI : θ t ∈ Ioo (0 : ℝ) 1 :=
    ⟨smoothTransition.pos_of_pos hx0, smoothTransition.lt_one_of_lt_one hx1⟩
  set k := a * θ t + b with hk
  have hk2 : |k| ≤ 1 := by
    rw [abs_le]
    rcases hab with ⟨-, rfl, rfl⟩ | ⟨-, rfl, hb⟩
    · simp [hk]
    · constructor <;> linarith [(abs_lt.1 hb).1, (abs_lt.1 hb).2, hθI.1, hθI.2, hk]
  obtain ⟨hk2l, hk2r⟩ := abs_le.1 hk2
  refine ⟨hθI, hθ'.deriv ▸ mul_pos (deriv_smoothTransition_pos hx0 hx1) (by positivity), ?_⟩
  have hnw : ∀ c, c ≤ 1 / 4 ∨ 3 / 4 ≤ c → ν ≤ |smoothTransition c - 1 / 2| := fun c hc =>
    not_lt.1 fun h => by obtain ⟨h₁, h₂⟩ := hν c h; rcases hc with hc | hc <;> linarith
  have key : |Λ t| ≤ r ∧ (0 < k → 0 < Λ t) ∧ (k < 0 → Λ t < 0) ∧
      (|θ t - 1 / 2| < ν → Λ t = r / 4 * k ∧ φ' - r / 4 < t ∧ t < φ + 1 + r / 4) := by
    rcases lt_or_ge t (φ' - r / 4) with hA | hA
    · -- next to the arrival
      have hx4 : x < 1 / 4 := (div_lt_iff₀ (by linarith only [hr, hDr])).2
        (by linarith only [hA, hDr, hr])
      have hlt : θ t ≤ 1 / 2 - ν := by
        have h₁ : θ t < 1 / 2 := smoothTransition_lt_half (by linarith only [hx4])
        have h₂ : ν ≤ |θ t - 1 / 2| := hnw x (.inl hx4.le)
        rw [abs_of_neg (sub_neg.2 h₁)] at h₂
        linarith only [h₂]
      have hc : χa t < 1 := smoothTransition.lt_one_of_lt_one
        ((div_lt_one (by linarith only [hr])).2 (by linarith only [hA]))
      have e : Λ t = σ * σ' * (t - φ') * (1 - χa t) + r / 4 * χa t * k := by
        simp only [hΛ, hk, hb0 t (by linarith only [hA, hφ, hr])]
        ring
      have hA' : |σ * σ' * (t - φ')| ≤ r / 2 := by
        rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
          simp only [mul_neg, hσσ, neg_mul, one_mul, abs_neg, abs_le] <;>
          constructor <;> linarith only [ht₁, hA, hr]
      have hw : ¬ |θ t - 1 / 2| < ν := fun h => by linarith only [(abs_lt.1 h).1, hlt]
      obtain ⟨hbd, hpos, hneg⟩ := blend hr (smoothTransition.nonneg _) hc hA' hk2
      refine ⟨e ▸ hbd, ?_⟩
      rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hb⟩
      · have h₁ : k = 1 := by simp [hk]
        refine ⟨fun _ => e ▸ hpos ?_ (by linarith only [h₁]), fun h => ?_, fun h => absurd h hw⟩
        · rw [mul_neg, hσσ]
          linarith only [hA, hr]
        · linarith only [h₁, h]
      · have h₁ : k < 0 := by rw [hk]; linarith only [(abs_lt.1 hb).2, hlt]
        refine ⟨fun h => ?_, fun _ => e ▸ hneg ?_ h₁.le, fun h => absurd h hw⟩
        · linarith only [h, h₁]
        · rw [hσσ]
          linarith only [hA, hr]
    rcases lt_or_ge (φ + 1 + r / 4) t with hB | hB
    · -- next to the departure
      have hx4 : 3 / 4 < x := (lt_div_iff₀ (by linarith only [hr, hDr])).2
        (by linarith only [hB, hD, hDr, hr])
      have hgt : 1 / 2 + ν ≤ θ t := by
        have h₁ : 1 / 2 < θ t := smoothTransition_half ▸ smoothTransition_strictMonoOn
          (by norm_num) ⟨hx0.le, hx1.le⟩ (by linarith only [hx4])
        have h₂ : ν ≤ |θ t - 1 / 2| := hnw x (.inr hx4.le)
        rw [abs_of_pos (sub_pos.2 h₁)] at h₂
        linarith only [h₂]
      have hc : 0 < χb t := smoothTransition.pos_of_pos
        (div_pos (by linarith only [hB]) (by linarith only [hr]))
      have e : Λ t = (t - φ - 1) * (1 - (1 - χb t)) + r / 4 * (1 - χb t) * k := by
        simp only [hΛ, hk, ha1 t hA]
        ring
      have hkpos : 0 < k := by
        rcases hab with ⟨-, rfl, rfl⟩ | ⟨-, rfl, hb⟩
        · simp [hk]
        · rw [hk]; linarith only [(abs_lt.1 hb).1, hgt]
      obtain ⟨hbd, hpos, -⟩ := blend (A := t - φ - 1) hr
        (sub_nonneg.2 (smoothTransition.le_one _)) (sub_lt_self 1 hc)
        (abs_le.2 ⟨by linarith only [hB, hr], by linarith only [ht₂]⟩) hk2
      exact ⟨e ▸ hbd, fun _ => e ▸ hpos (by linarith only [hB, hr]) hkpos.le,
        fun h => absurd hkpos h.asymm, fun h => by linarith only [(abs_lt.1 h).2, hgt]⟩
    -- between
    have e : Λ t = r / 4 * k := by
      simp only [hΛ, hk, ha1 t hA, hb0 t hB]
      ring
    refine ⟨?_, fun h => e ▸ mul_pos (by linarith) h,
      fun h => e ▸ mul_neg_of_pos_of_neg (by linarith) h, fun h => ⟨e, ?_⟩⟩
    · rw [e, abs_mul, abs_of_pos (by linarith only [hr])]
      exact (mul_le_of_le_one_right (by linarith only [hr]) hk2).trans (by linarith only [hr])
    · obtain ⟨h₁, h₂⟩ := hν x h
      rw [lt_div_iff₀ (by linarith only [hr, hDr])] at h₁
      rw [div_lt_iff₀ (by linarith only [hr, hDr])] at h₂
      constructor <;> linarith only [h₁, h₂, hD, hDr, hr]
  obtain ⟨hb', hpos, hneg, hwin⟩ := key
  have hσΛ : σ * (σ * Λ t) = Λ t := by rw [← mul_assoc, hσσ, one_mul]
  refine ⟨by rwa [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul],
    hσΛ.symm ▸ hpos, hσΛ.symm ▸ hneg, fun h => ⟨hσΛ.trans (hwin h).1, ?_⟩⟩
  obtain ⟨-, hlo, hhi⟩ := hwin h
  have hev : Λ =ᶠ[𝓝 t] fun s => r / 4 * (a * θ s + b) :=
    mem_of_superset (Ioo_mem_nhds hlo hhi) fun s hs => by
      simp only [mem_ofPred_eq, hΛ, ha1 s hs.1.le, hb0 s hs.2.le]
      ring
  have hd : HasDerivAt Λ (r / 4 * (a * deriv θ t)) t :=
    (((hθ'.differentiableAt.hasDerivAt.const_mul a).add_const b).const_mul (r / 4)
      ).congr_of_eventuallyEq hev
  rw [(hd.const_mul σ).deriv, ← mul_assoc, hσσ, one_mul, mul_assoc]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The velocity of a path which is read in a band. -/
lemma IsBandOn.mfderiv_comp_path {e : ℝ × ℝ → F} {w : ℝ}
    (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w) {P : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hP : HasDerivAt P v t) (hPt : P t ∈ strip w) {c : ℝ → F} (hc : c =ᶠ[𝓝 t] e ∘ P) :
    (mfderiv 𝓘(ℝ) (𝓡 2) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (P t) v := by
  rw [hc.mfderiv_eq]
  show mfderiv 𝓘(ℝ) (𝓡 2) (e ∘ P) t (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (P t) v
  rw [mfderiv_comp t ((he.contMDiffAt _ hPt).mdifferentiableAt (by simp))
    hP.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hP.hasFDerivAt.fderiv]
  show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (P t) ((1 : ℝ) • v) = _
  rw [one_smul]

/-- An arc of a curve between two fibres of a band closes up along a graph over the core. -/
theorem exists_arcLoop {e : ℝ × ℝ → F} {w : ℝ} (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    {U : Set F} (heU : e '' strip w ⊆ U) {z : SimpleClosedCurve (𝓡 2) F} (hzU : z.range ⊆ U)
    {φ φ' u u' σ σ' r a b ν : ℝ} (hr : 0 < r) (hrw : 2 * r < w) (hrφ : 2 * r < φ' - φ)
    (hφ : φ' < φ + 1) (hu : u ≠ u') (hu1 : |u - u'| < 1) (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) (h₀ : ∀ l, |l| < w → z (φ + σ * l) = e (u, l))
    (h₁ : ∀ l, |l| < w → z (φ' + σ' * l) = e (u', l))
    (hfree : ∀ T ∈ uIoo u u', ∀ l, |l| < w → e (T, l) ∉ z.range)
    (hν : ∀ x, |smoothTransition x - 1 / 2| < ν → 1 / 4 < x ∧ x < 3 / 4) (hν2 : ν ≤ 1 / 2)
    (hab : σ' = -σ ∧ a = 0 ∧ b = 1 ∨ σ' = σ ∧ a = 1 ∧ |b + 1 / 2| < ν) :
    ∃ (δ : SimpleClosedCurve (𝓡 2) F) (g g' : ℝ → ℝ), δ.range ⊆ U ∧
      δ.range = z.toFun '' Icc (φ + r / 2) (φ' - r / 2) ∪ (fun T => e (T, g T)) '' uIoo u u' ∧
      (∀ T ∈ uIoo u u', |g T| < w ∧
        (0 < a * ((T - u') / (u - u')) + b → 0 < σ * g T) ∧
        (a * ((T - u') / (u - u')) + b < 0 → σ * g T < 0) ∧
        (|(T - u') / (u - u') - 1 / 2| < ν →
          σ * g T = r / 4 * (a * ((T - u') / (u - u')) + b) ∧
            σ * g' T = r / 4 * a / (u - u'))) ∧
      ∀ s, (∃ t ∈ Icc (φ + r / 2) (φ' - r / 2), δ s = z t ∧ δ.velocity s = z.velocity t) ∨
        ∃ T ∈ uIoo u u', ∃ k : ℝ, k ≠ 0 ∧ δ s = e (T, g T) ∧ δ.velocity s =
          (k • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (T, g T) (1, g' T) : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨θ, L, hθs, hLs, hleft, hright, hmid⟩ := exists_profile hr hφ hσ hν hν2 hab
  set M := Ioo (φ' - r / 2) (φ + 1 + r / 2) with hM
  have huu : u - u' ≠ 0 := sub_ne_zero.2 hu
  have hmono : StrictMonoOn θ M := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    hθs.continuous.continuousOn fun t ht => (hmid t (interior_subset ht)).2.1
  set T : ℝ → ℝ := fun t => u' + (u - u') * θ t with hT
  have hfrac : ∀ t, (T t - u') / (u - u') = θ t := fun t => by
    rw [hT, add_sub_cancel_left, mul_div_cancel_left₀ _ huu]
  have hIoo : ∀ y, y ∈ uIoo u u' ↔ (y - u') / (u - u') ∈ Ioo (0 : ℝ) 1 := fun y => by
    rcases lt_or_gt_of_ne hu with h | h
    · rw [uIoo_of_lt h, mem_Ioo, mem_Ioo, lt_div_iff_of_neg (sub_neg.2 h), zero_mul, sub_neg,
        div_lt_one_of_neg (sub_neg.2 h), sub_lt_sub_iff_right]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    · rw [uIoo_of_gt h, mem_Ioo, mem_Ioo, lt_div_iff₀ (sub_pos.2 h), zero_mul, sub_pos,
        div_lt_one (sub_pos.2 h), sub_lt_sub_iff_right]
  have hTI : ∀ t ∈ M, T t ∈ uIoo u u' := fun t ht => (hIoo _).2 ((hfrac t).symm ▸ (hmid t ht).1)
  -- the graph
  have hinv : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t ∈ M, θ t = x := fun x hx => by
    have := intermediate_value_Ioo (show φ' - r / 2 ≤ φ + 1 + r / 2 by linarith)
      hθs.continuous.continuousOn
    rw [(hleft _ le_rfl).1, (hright _ le_rfl).1] at this
    exact this hx
  choose! t' ht' hθt' using hinv
  set g : ℝ → ℝ := fun y => L (t' ((y - u') / (u - u'))) with hg
  set g' : ℝ → ℝ := fun y => deriv L (t' ((y - u') / (u - u'))) /
    (deriv θ (t' ((y - u') / (u - u'))) * (u - u')) with hg'
  have ht'θ : ∀ t ∈ M, t' ((T t - u') / (u - u')) = t := fun t ht => by
    have hI := (hfrac t).symm ▸ (hmid t ht).1
    exact hmono.injOn (ht' _ hI) ht ((hθt' _ hI).trans (hfrac t))
  have hgT : ∀ t ∈ M, g (T t) = L t := fun t ht => congrArg L (ht'θ t ht)
  have hsq : ∀ {s : ℝ}, s = 1 ∨ s = -1 → s * s = 1 := fun h => by
    rcases h with rfl | rfl <;> norm_num
  -- the path agrees with the curve off the middle
  set P : ℝ → ℝ × ℝ := fun t => (T t, L t) with hP
  have hPs : ContDiff ℝ ∞ P := (contDiff_const.add (contDiff_const.mul hθs)).prodMk hLs
  have habs : ∀ {s x : ℝ}, s = 1 ∨ s = -1 → |s * x| = |x| := fun h => by
    rcases h with rfl | rfl <;> simp
  have hPl : ∀ t ≤ φ' - r / 2, P t = (u', σ' * (t - φ')) := fun t ht => by
    simp [hP, hT, hleft t ht]
  have hPr : ∀ t, φ + 1 + r / 2 ≤ t → P t = (u, σ * (t - φ - 1)) := fun t ht => by
    simp [hP, hT, hright t ht]
  have hPw : ∀ t, φ' - r ≤ t → t ≤ φ + 1 + 5 / 4 * r → P t ∈ strip w := fun t h h' => by
    rcases le_or_gt t (φ' - r / 2) with hl | hl
    · rw [hPl t hl]
      change |σ' * (t - φ')| < w
      rw [habs hσ', abs_lt]
      constructor <;> linarith
    rcases le_or_gt (φ + 1 + r / 2) t with hr' | hr'
    · rw [hPr t hr']
      change |σ * (t - φ - 1)| < w
      rw [habs hσ, abs_lt]
      constructor <;> linarith
    · change |L t| < w
      linarith [(hmid t ⟨hl, hr'⟩).2.2.1]
  have hzl : ∀ t, |t - φ'| < w → z t = e (u', σ' * (t - φ')) := fun t ht => by
    rw [← h₁ _ (by rwa [habs hσ']), ← mul_assoc, hsq hσ', one_mul, add_sub_cancel]
  have hzr : ∀ t, |t - φ - 1| < w → z t = e (u, σ * (t - φ - 1)) := fun t ht => by
    rw [← h₀ _ (by rwa [habs hσ]), ← mul_assoc, hsq hσ, one_mul,
      show φ + (t - φ - 1) = t - 1 by ring]
    exact (z.periodic.sub_eq t).symm
  set c : ℝ → F := fun t => if t < φ' - 3 / 4 * r then z t else e (P t) with hc
  have hcz : ∀ t, t ≤ φ' - r / 2 ∨ φ + 1 + r / 2 ≤ t → t ≤ φ + 1 + 5 / 4 * r → c t = z t := by
    rintro t ht ht'
    by_cases h : t < φ' - 3 / 4 * r
    · rw [hc]; exact if_pos h
    refine (if_neg h).trans ?_
    rcases ht with ht | ht
    · rw [hPl t ht, hzl t (abs_lt.2 ⟨by linarith, by linarith⟩)]
    · rw [hPr t ht, hzr t (abs_lt.2 ⟨by linarith, by linarith⟩)]
  have hce : ∀ t, φ' - r < t → c t = e (P t) := fun t ht => by
    by_cases h : t < φ' - 3 / 4 * r
    · refine (if_pos h).trans ?_
      rw [hPl t (by linarith), hzl t (abs_lt.2 ⟨by linarith, by linarith⟩)]
    · exact if_neg h
  have hcs : ∀ t ∈ Ioo (φ + r - r / 8) (φ + r + 1 + r / 8), ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ c t := by
    intro t ht
    rcases lt_or_ge t (φ' - 3 / 4 * r) with h | h
    · exact z.contMDiff_toFun.contMDiffAt.congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun s hs => if_pos hs)
    · exact ((he.contMDiffAt _ (hPw t (by linarith) (by linarith [ht.2]))).comp t
        hPs.contMDiff.contMDiffAt).congr_of_eventuallyEq
          ((eventually_gt_nhds (by linarith)).mono fun s hs => hce s hs)
  -- velocities
  have hTd : ∀ t, HasDerivAt P ((u - u') * deriv θ t, deriv L t) t := fun t =>
    (((hθs.differentiable (by simp) t).hasDerivAt.const_mul (u - u')).const_add u').prodMk
      (hLs.differentiable (by simp) t).hasDerivAt
  have hvM : ∀ t ∈ M, mfderiv 𝓘(ℝ) (𝓡 2) c t (1 : ℝ) =
      (((u - u') * deriv θ t) • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (T t, g (T t)) (1, g' (T t)) :
        EuclideanSpace ℝ (Fin 2)) := fun t ht => by
    have hev : c =ᶠ[𝓝 t] e ∘ P :=
      (eventually_gt_nhds (show φ' - r < t by linarith [ht.1])).mono fun s hs => hce s hs
    have hne := (hmid t ht).2.1.ne'
    refine (he.mfderiv_comp_path (hTd t) (hPw t (by linarith [ht.1]) (by linarith [ht.2]))
      hev).trans ?_
    rw [show P t = (T t, g (T t)) by rw [hgT t ht]]
    refine Eq.trans (congrArg _ (show (((u - u') * deriv θ t, deriv L t) : ℝ × ℝ) =
      ((u - u') * deriv θ t) • ((1, g' (T t)) : ℝ × ℝ) from ?_)) (map_smul _ _ _)
    refine Prod.ext (by simp) ?_
    simp only [hg', ht'θ t ht, Prod.smul_mk, smul_eq_mul]
    field_simp
  have hvz : ∀ t, φ + r ≤ t → t ≤ φ + r + 1 → (t ≤ φ' - r / 2 ∨ φ + 1 + r / 2 ≤ t) →
      mfderiv 𝓘(ℝ) (𝓡 2) c t (1 : ℝ) = z.velocity t := fun t hlo hhi ht => by
    rcases lt_or_ge t (φ' - 3 / 4 * r) with h | h
    · have hev : c =ᶠ[𝓝 t] z.toFun := (eventually_lt_nhds h).mono fun s hs => if_pos hs
      rw [hev.mfderiv_eq]
      rfl
    have hev : c =ᶠ[𝓝 t] e ∘ P :=
      (eventually_gt_nhds (show φ' - r < t by linarith)).mono fun s hs => hce s hs
    have hin := hPw t (by linarith) (by linarith)
    have hkey : ∀ (s : Set ℝ) (u₀ σ₀ c₀ : ℝ), UniqueDiffWithinAt ℝ s t → t ∈ s →
        (∀ x ∈ s, P x = (u₀, σ₀ * (x - c₀))) →
        (∀ᶠ x in 𝓝 t, z x = e (u₀, σ₀ * (x - c₀))) →
        mfderiv 𝓘(ℝ) (𝓡 2) c t (1 : ℝ) = z.velocity t := fun s u₀ σ₀ c₀ hs hts hPe hze => by
      have hl : HasDerivAt (fun x => ((u₀, σ₀ * (x - c₀)) : ℝ × ℝ)) (0, σ₀) t :=
        (hasDerivAt_const t u₀).prodMk
          (by simpa using ((hasDerivAt_id t).sub_const c₀).const_mul σ₀)
      have heq : ((u - u') * deriv θ t, deriv L t) = ((0 : ℝ), σ₀) :=
        hs.eq_deriv s (hTd t).hasDerivWithinAt (hl.hasDerivWithinAt.congr hPe (hPe t hts))
      refine (he.mfderiv_comp_path (hTd t) hin hev).trans (.trans ?_
        (he.mfderiv_comp_path hl (hPe t hts ▸ hin) (c := z.toFun) hze).symm)
      rw [heq, hPe t hts]
    rcases ht with ht | ht
    · refine hkey (Iic t) u' σ' φ' (uniqueDiffOn_Iic t t self_mem_Iic) self_mem_Iic
        (fun x hx => hPl x (le_trans hx ht)) ?_
      filter_upwards [Ioo_mem_nhds (show φ' - w < t by linarith) (show t < φ' + w by linarith)]
        with x hx
      exact hzl x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    · refine hkey (Ici t) u σ (φ + 1) (uniqueDiffOn_Ici t t self_mem_Ici) self_mem_Ici
        (fun x hx => by rw [hPr x (le_trans ht hx), sub_sub]) ?_
      filter_upwards [Ioo_mem_nhds (show φ + 1 - w < t by linarith)
        (show t < φ + 1 + w by linarith)] with x hx
      rw [hzr x (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩), sub_sub]
  -- the loop
  have hcM : ∀ t ∈ M, c t = e (T t, g (T t)) := fun t ht => by
    rw [hce t (by linarith [ht.1]), hgT t ht]
  have hgw : ∀ t ∈ M, |g (T t)| < w := fun t ht => by
    rw [hgT t ht]
    linarith [(hmid t ht).2.2.1]
  have hout : ∀ t ∈ Ico (φ + r) (φ + r + 1), t ∉ M → t ≤ φ' - r / 2 ∨ φ + 1 + r / 2 ≤ t :=
    fun t _ ht => by
      rcases le_or_gt t (φ' - r / 2) with h | h
      · exact .inl h
      · exact .inr (not_lt.1 fun h' => ht ⟨h, h'⟩)
  have hinj : InjOn c (Ico (φ + r) (φ + r + 1)) := by
    intro s hs t ht hst
    by_cases hsM : s ∈ M <;> by_cases htM : t ∈ M
    · rw [hcM s hsM, hcM t htM] at hst
      obtain ⟨-, m, hm⟩ := he.injective_mod _ (hgw s hsM) _ (hgw t htM) hst
      dsimp only at hm
      obtain ⟨hs₀, hs₁⟩ := (hmid s hsM).1
      obtain ⟨ht₀, ht₁⟩ := (hmid t htM).1
      have h0 : m = 0 := int_eq_zero_of_abs_lt (by
        rw [show (m : ℝ) = (u - u') * (θ t - θ s) by simp only [hT] at hm; linarith, abs_mul]
        calc |u - u'| * |θ t - θ s| ≤ |u - u'| * 1 :=
              mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
          _ < 1 := by linarith)
      rw [h0, Int.cast_zero, add_zero] at hm
      exact hmono.injOn hsM htM (by rw [← hfrac s, ← hfrac t, hm])
    · rw [hcM s hsM, hcz t (hout t ht htM) (by linarith [ht.2])] at hst
      exact absurd ⟨t, hst.symm⟩ (hfree _ (hTI s hsM) _ (hgw s hsM))
    · rw [hcM t htM, hcz s (hout s hs hsM) (by linarith [hs.2])] at hst
      exact absurd ⟨s, hst⟩ (hfree _ (hTI t htM) _ (hgw t htM))
    · rw [hcz s (hout s hs hsM) (by linarith [hs.2]), hcz t (hout t ht htM) (by linarith [ht.2])]
        at hst
      exact z.injOn_Ico _ hs ht hst
  obtain ⟨δ, hδ⟩ := exists_periodicLoop (I := 𝓡 2) (lo := φ + r) (δ := r / 8) (by linarith) hcs
    (fun t ht => by
      rw [hcz (t + 1) (.inr (by linarith [ht.1])) (by linarith [ht.2]),
        hcz t (.inl (by linarith [ht.2])) (by linarith [ht.2])]
      exact z.periodic t)
    hinj fun t ht => by
      by_cases htM : t ∈ M
      · rw [hvM t htM]
        refine smul_ne_zero (M := EuclideanSpace ℝ (Fin 2))
          (mul_ne_zero huu (hmid t htM).2.1.ne') fun h => ?_
        have := (he.bijective_mfderiv _ (show ((T t, g (T t)) : ℝ × ℝ) ∈ strip w from hgw t htM)).1
          (h.trans (map_zero _).symm)
        exact one_ne_zero (congrArg Prod.fst this)
      · rw [hvz t ht.1 ht.2.le (hout t ht htM)]
        exact z.immersion t
  have hδc : ∀ t ∈ Icc (φ + r) (φ + r + 1), δ t = c t := fun t ht => (hδ t ht).self_of_nhds
  have hδv : ∀ t ∈ Icc (φ + r) (φ + r + 1), δ.velocity t = mfderiv 𝓘(ℝ) (𝓡 2) c t (1 : ℝ) :=
    fun t ht => by
      rw [SimpleClosedCurve.velocity, EventuallyEq.mfderiv_eq (f₁ := δ.toFun) (hδ t ht)]
      rfl
  have harc : ∀ t ∈ Ico (φ + r) (φ + r + 1), t ∉ M →
      ∃ t₁ ∈ Icc (φ + r / 2) (φ' - r / 2), z t₁ = z t ∧ z.velocity t₁ = z.velocity t :=
    fun t ht htM => by
      rcases hout t ht htM with h | h
      · exact ⟨t, ⟨by linarith [ht.1], h⟩, rfl, rfl⟩
      · refine ⟨t - 1, ⟨by linarith, by linarith [ht.2]⟩, z.periodic.sub_eq t, ?_⟩
        have := z.velocity_add_int (t - 1) 1
        rw [Int.cast_one, sub_add_cancel] at this
        exact this.symm
  have hrange : δ.range =
      z.toFun '' Icc (φ + r / 2) (φ' - r / 2) ∪ (fun T => e (T, g T)) '' uIoo u u' := by
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨s, rfl⟩
      obtain ⟨t, ht, hst⟩ := δ.periodic.exists_mem_Ico one_pos s (φ + r)
      rw [hst, hδc t (Ico_subset_Icc_self ht)]
      by_cases htM : t ∈ M
      · exact .inr ⟨T t, hTI t htM, (hcM t htM).symm⟩
      · obtain ⟨t₁, h, hz, -⟩ := harc t ht htM
        exact .inl ⟨t₁, h, hz.trans (hcz t (hout t ht htM) (by linarith [ht.2])).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases le_or_gt (φ + r) t with h | h
      · exact ⟨t, (hδc t ⟨h, by linarith [ht.2]⟩).trans (hcz t (.inl ht.2) (by linarith [ht.2]))⟩
      · refine ⟨t + 1, (hδc _ ⟨by linarith [ht.1], by linarith⟩).trans ?_⟩
        rw [hcz (t + 1) (.inr (by linarith [ht.1])) (by linarith), z.periodic]
    · rintro _ ⟨y, hy, rfl⟩
      have hI := (hIoo y).1 hy
      have htM := ht' _ hI
      refine ⟨t' ((y - u') / (u - u')),
        (hδc _ ⟨by linarith [htM.1], by linarith [htM.2]⟩).trans ?_⟩
      rw [hcM _ htM, show T (t' ((y - u') / (u - u'))) = y by
        rw [hT]; simp only [hθt' _ hI]; field_simp; ring]
  refine ⟨δ, g, g', ?_, hrange, fun y hy => ?_, fun s₀ => ?_⟩
  · rw [hrange]
    refine union_subset ((image_subset_range _ _).trans hzU) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hI := (hIoo y).1 hy
    refine heU ⟨(y, g y), ?_, rfl⟩
    change |L (t' _)| < w
    linarith [(hmid _ (ht' _ hI)).2.2.1]
  · have hI := (hIoo y).1 hy
    obtain ⟨-, hd, hb', hp, hn, hw'⟩ := hmid _ (ht' _ hI)
    rw [hθt' _ hI] at hp hn hw'
    refine ⟨by change |L _| < w; linarith, hp, hn, fun h => ⟨(hw' h).1, ?_⟩⟩
    simp only [hg']
    rw [mul_div, (hw' h).2]
    field_simp
  · obtain ⟨t, ht, hst⟩ := δ.periodic.exists_mem_Ico one_pos s₀ (φ + r)
    obtain ⟨m, rfl⟩ := δ.injective_mod t s₀ hst.symm
    rw [δ.velocity_add_int, hδv t (Ico_subset_Icc_self ht), hst, hδc t (Ico_subset_Icc_self ht)]
    by_cases htM : t ∈ M
    · exact .inr ⟨_, hTI t htM, _, mul_ne_zero huu (hmid t htM).2.1.ne', hcM t htM, hvM t htM⟩
    · obtain ⟨t₁, h, hzt, hv⟩ := harc t ht htM
      exact .inl ⟨t₁, h, (hcz t (hout t ht htM) (by linarith [ht.2])).trans hzt.symm,
        (hvz t ht.1 ht.2.le (hout t ht htM)).trans hv.symm⟩

end Canon

end
