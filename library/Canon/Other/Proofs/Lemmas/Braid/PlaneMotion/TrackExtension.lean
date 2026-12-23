import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.Placement
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Convex

/-!
# Homotopies of some tracks extend to all of them

Homotopies of tracks restrict to fewer points and are carried by injective maps of the plane. In
the whole plane a homotopy of some of the tracks extends to a homotopy of all, by small pushes
near the moving points.

## Main results

* `Canon.PlaneMotion.Homotopic.exists_extend`
* `Canon.PlaneMotion.exists_squeeze_map`
-/

noncomputable section

open Set Filter Function Metric Relation
open scoped ContDiff Topology NNReal

namespace Canon.PlaneMotion

variable {C C' S S' : Set ℂ} {γ δ : ℂ → ℝ → ℂ}

/-- Tracks of some of the points, in a larger set. -/
theorem IsTracks.restrict (h : IsTracks C S γ) (hS : S' ⊆ S) (hC : C ⊆ C') : IsTracks C' S' γ where
  contDiff q hq := h.contDiff q (hS hq)
  ends q hq := h.ends q (hS hq)
  mem q hq z := hC (h.mem q (hS hq) z)
  injective q hq q' hq' := h.injective q (hS hq) q' (hS hq')

/-- A homotopy of tracks is one of fewer points in a larger set. -/
theorem Homotopic.restrict (h : Homotopic C S γ δ) (hS : S' ⊆ S) (hC : C ⊆ C') :
    Homotopic C' S' γ δ := by
  refine TransGen.lift id (fun γ δ ⟨Γ, hsm, hΓ, h₀, h₁⟩ => ?_) _ _ h
  exact ⟨Γ, fun q hq => hsm q (hS hq), fun s => (hΓ s).restrict hS hC, fun q hq => h₀ q (hS hq),
    fun q hq => h₁ q (hS hq)⟩

/-- An injective smooth map that fixes the points carries a homotopy of their tracks. -/
theorem Homotopic.map (h : Homotopic C S γ δ) {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hinj : Injective φ) (hfix : ∀ q ∈ S, φ q = q) (hmaps : MapsTo φ C C') :
    Homotopic C' S (fun q z => φ (γ q z)) (fun q z => φ (δ q z)) := by
  refine TransGen.lift (fun γ q z => φ (γ q z)) (fun γ δ ⟨Γ, hsm, hΓ, h₀, h₁⟩ => ?_) _ _ h
  refine ⟨fun s q z => φ (Γ s q z), fun q hq => hφ.comp (hsm q hq), fun s => ?_,
    fun q hq => funext fun z => by simp [h₀ q hq], fun q hq => funext fun z => by simp [h₁ q hq]⟩
  exact ⟨fun q hq => hφ.comp ((hΓ s).contDiff q hq),
    fun q hq z hz => by simp [(hΓ s).ends q hq z hz, hfix q hq],
    fun q hq z => hmaps ((hΓ s).mem q hq z),
    fun q hq q' hq' z e => (hΓ s).injective q hq q' hq' z (hinj e)⟩

/-- A point outside the room of the tracks may be added, at rest. -/
theorem Homotopic.insert (h : Homotopic C S γ δ) {q₀ : ℂ} (hq₀ : q₀ ∉ C)
    (hγ : γ q₀ = fun _ => q₀) (hδ : δ q₀ = fun _ => q₀) :
    Homotopic univ (insert q₀ S) γ δ := by
  classical
  set F : (ℂ → ℝ → ℂ) → ℂ → ℝ → ℂ := fun γ q z => if q = q₀ then q₀ else γ q z
  have hS : ∀ {γ}, IsTracks C S γ → IsTracks univ (Insert.insert q₀ S) (F γ) := fun {γ} hγ => by
    have hF : ∀ q ∈ S, q ≠ q₀ → F γ q = γ q := fun q _ hne => funext fun z => if_neg hne
    have hF₀ : F γ q₀ = fun _ => q₀ := funext fun z => if_pos rfl
    refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun _ _ _ => trivial,
      fun q hq q' hq' z e => ?_⟩
    · by_cases h : q = q₀
      · subst h; rw [hF₀]; exact contDiff_const
      · rw [hF q (hq.resolve_left h) h]; exact hγ.contDiff q (hq.resolve_left h)
    · by_cases h : q = q₀
      · subst h; rw [hF₀]
      · rw [hF q (hq.resolve_left h) h]; exact hγ.ends q (hq.resolve_left h) z hz
    · by_cases h : q = q₀ <;> by_cases h' : q' = q₀
      · rw [h, h']
      · simp only [F, h, h', if_true, if_false] at e
        exact absurd (e ▸ hγ.mem q' (hq'.resolve_left h') z) hq₀
      · simp only [F, h, h', if_true, if_false] at e
        exact absurd (e ▸ hγ.mem q (hq.resolve_left h) z) hq₀
      · simp only [F, h, h', if_false] at e
        exact hγ.injective q (hq.resolve_left h) q' (hq'.resolve_left h') z e
  have heq : ∀ {γ}, γ q₀ = (fun _ => q₀) → ∀ q ∈ Insert.insert q₀ S, F γ q = γ q :=
    fun {γ} h₀ q _ => funext fun z => by
      by_cases h : q = q₀
      · subst h; simp [F, h₀]
      · simp [F, h]
  have key : Homotopic univ (Insert.insert q₀ S) (F γ) (F δ) := by
    refine TransGen.lift F (fun γ δ ⟨Γ, hsm, hΓ, h₀, h₁⟩ => ?_) _ _ h
    refine ⟨fun s => F (Γ s), fun q hq => ?_, fun s => hS (hΓ s),
      fun q hq => funext fun z => ?_, fun q hq => funext fun z => ?_⟩
    · by_cases h : q = q₀
      · simp only [F, h, if_true]; exact contDiff_const
      · simp only [F, h, if_false]; exact hsm q (hq.resolve_left h)
    all_goals
      by_cases h : q = q₀
      · simp [F, h]
      · simp [F, h, h₀ q (hq.resolve_left h), h₁ q (hq.resolve_left h)]
  exact ((Homotopic.of_eq key.left (heq hγ)).symm.trans key).trans
    (Homotopic.of_eq key.right (heq hδ))

/-- A short step of some of the tracks extends to a step of all. -/
private theorem exists_extend_short (hS' : S'.Finite) (hsub : S' ⊆ S) {r : ℝ} (hr : 0 < r) :
    ∃ η > (0 : ℝ), ∀ (a : ℂ → ℝ → ℂ) (Δ : ℝ → ℂ → ℝ → ℂ), IsTracks univ S a →
      (∀ q ∈ S', ContDiff ℝ ∞ fun x : ℝ × ℝ => Δ x.1 q x.2) →
      (∀ q ∈ S', ∀ s, ∀ z ∉ Ioo (0 : ℝ) 1, Δ s q z = q) →
      (∀ q ∈ S', ∀ q' ∈ S', q ≠ q' → ∀ z, r ≤ ‖a q z - a q' z‖) →
      (∀ q ∈ S', Δ 0 q = a q) → (∀ q ∈ S', ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ‖Δ s q z - a q z‖ ≤ η) →
      ∃ b, Homotopic univ S a b ∧ ∀ q ∈ S', b q = Δ 1 q := by
  classical
  let χ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  obtain ⟨L, hL⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hlip : ∀ v w, |χ v - χ w| ≤ L * ‖v - w‖ := fun v w => by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => hL x) (mem_univ w) (mem_univ v)
  refine ⟨1 / (2 * (L + 1) * (hS'.toFinset.card + 1)), by positivity, ?_⟩
  intro a Δ ha hΔ hΔe hsep hΔ0 hclose
  set X : ℝ → ℝ → ℂ → ℂ := fun s z v =>
    ∑ q ∈ hS'.toFinset, χ (v - a q z) • (Δ s q z - a q z) with hX
  have hXlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, Injective fun v => v + X s z v := fun s hs z v w e => by
    have hb : ‖X s z v - X s z w‖ ≤ 1 / 2 * ‖v - w‖ := by
      simp only [hX, ← Finset.sum_sub_distrib, ← sub_smul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
        (L * ‖v - w‖ * (1 / (2 * (L + 1) * (hS'.toFinset.card + 1)))) fun q hq => ?_).trans ?_)
      · rw [norm_smul]
        refine mul_le_mul ?_ (hclose q (hS'.mem_toFinset.1 hq) s hs z) (norm_nonneg _)
          (by positivity)
        simpa [Real.norm_eq_abs] using hlip (v - a q z) (w - a q z)
      · rw [nsmul_eq_mul]
        have h1 : L / (L + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        have h2 : (hS'.toFinset.card : ℝ) / (hS'.toFinset.card + 1) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith)
        calc (hS'.toFinset.card : ℝ) *
              (L * ‖v - w‖ * (1 / (2 * (L + 1) * (hS'.toFinset.card + 1))))
            = 1 / 2 * ‖v - w‖ * ((L / (L + 1)) *
                ((hS'.toFinset.card : ℝ) / (hS'.toFinset.card + 1))) := by field_simp
          _ ≤ 1 / 2 * ‖v - w‖ * 1 := mul_le_mul_of_nonneg_left
              (mul_le_one₀ h1 (by positivity) h2) (by positivity)
          _ = _ := mul_one _
    simp only at e
    rw [show X s z v - X s z w = -(v - w) by linear_combination e, norm_neg] at hb
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have hXq : ∀ s, ∀ q ∈ S', ∀ z, X s z (a q z) = Δ s q z - a q z := fun s q hq z => by
    simp only [hX]
    rw [Finset.sum_eq_single q (fun q' hq' hne => ?_)
      (fun h => absurd (hS'.mem_toFinset.2 hq) h)]
    · rw [sub_self, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), one_smul]
    · rw [χ.zero_of_le_dist, zero_smul]
      rw [dist_zero_right]
      exact hsep q hq q' (hS'.mem_toFinset.1 hq') hne.symm z
  have hX0 : ∀ s z, (∀ q ∈ S', Δ s q z = a q z) → ∀ v, X s z v = 0 := fun s z h v =>
    Finset.sum_eq_zero fun q hq => by
      rw [h q (hS'.mem_toFinset.1 hq), sub_self, smul_zero]
  refine ⟨fun q z => a q z + X 1 z (a q z), .single (IsHomotopyStep.of_family
    (Γ := fun s q z => a q z + X s z (a q z)) (fun q hq => ?_) (fun s hs => ?_)
    (fun q hq => funext fun z => ?_) fun q hq => rfl), fun q hq => funext fun z => ?_⟩
  · have hA : ∀ q ∈ S, ContDiff ℝ ∞ fun x : ℝ × ℝ => a q x.2 := fun q hq =>
      (ha.contDiff q hq).comp contDiff_snd
    refine (hA q hq).add (ContDiff.sum fun p hp => ?_)
    have hp' := hS'.mem_toFinset.1 hp
    exact (hχ.comp ((hA q hq).sub (hA p (hsub hp')))).smul ((hΔ p hp').sub (hA p (hsub hp')))
  · refine ⟨fun q hq => ?_, fun q hq z hz => ?_, fun _ _ _ => trivial,
      fun q hq q' hq' z e => ha.injective q hq q' hq' z (hXlip s hs z e)⟩
    · refine (ha.contDiff q hq).add (ContDiff.sum fun p hp => ?_)
      have hp' := hS'.mem_toFinset.1 hp
      exact (hχ.comp ((ha.contDiff q hq).sub (ha.contDiff p (hsub hp')))).smul
        (((hΔ p hp').comp (contDiff_const.prodMk contDiff_id)).sub (ha.contDiff p (hsub hp')))
    · rw [hX0 s z (fun p hp => by rw [hΔe p hp s z hz, ha.ends p (hsub hp) z hz]), add_zero,
        ha.ends q hq z hz]
  · simp [hX0 0 z fun p hp => by rw [hΔ0 p hp]]
  · simp [hXq 1 q hq z]

/-- In the plane a homotopy of some of the tracks extends to a homotopy of all. -/
theorem Homotopic.exists_extend (h : Homotopic univ S' γ δ) (hS' : S'.Finite) (hsub : S' ⊆ S)
    (hγ : IsTracks univ S γ) : ∃ a, Homotopic univ S γ a ∧ ∀ q ∈ S', a q = δ q := by
  have step : ∀ {γ δ a}, IsHomotopyStep univ S' γ δ → IsTracks univ S a →
      (∀ q ∈ S', a q = γ q) → ∃ b, Homotopic univ S a b ∧ ∀ q ∈ S', b q = δ q := by
    intro γ δ a ⟨Γ, hsm, hΓ, h₀, h₁⟩ ha hag
    have hproj : ∀ s, ∀ q ∈ S', ∀ z, Γ s q z = Γ s q (projIcc 0 1 zero_le_one z) :=
      fun s q hq z => by
        by_cases hz : z ∈ Icc (0 : ℝ) 1
        · rw [projIcc_of_mem _ hz]
        rcases not_and_or.1 hz with hz | hz <;> rw [not_le] at hz
        · rw [projIcc_of_le_left _ hz.le, (hΓ s).ends q hq z (fun h => by linarith [h.1]),
            (hΓ s).ends q hq _ (by simp)]
        · rw [projIcc_of_right_le _ hz.le, (hΓ s).ends q hq z (fun h => by linarith [h.2]),
            (hΓ s).ends q hq _ (by simp)]
    have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨r, hr, hsep⟩ : ∃ r > (0 : ℝ), ∀ q ∈ S', ∀ q' ∈ S', q ≠ q' →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, r ≤ ‖Γ s q z - Γ s q' z‖ := by
      have hev : ∀ p ∈ S' ×ˢ S', ∀ᶠ r in 𝓝 (0 : ℝ), p.1 ≠ p.2 →
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, r ≤ ‖Γ s p.1 z - Γ s p.2 z‖ := by
        rintro ⟨q, q'⟩ ⟨hq, hq'⟩
        by_cases hne : q = q'
        · exact .of_forall fun r h => absurd hne h
        obtain ⟨x, hx, hmin⟩ := hI.exists_isMinOn ⟨(0, 0), by simp⟩
          (((hsm q hq).continuous.sub (hsm q' hq').continuous).norm).continuousOn
        have hpos : 0 < ‖Γ x.1 q x.2 - Γ x.1 q' x.2‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun e => hne ((hΓ _).injective q hq q' hq' _ e))
        filter_upwards [eventually_le_nhds hpos] with r hr _ s hs z
        rw [hproj s q hq, hproj s q' hq']
        exact hr.trans (isMinOn_iff.1 hmin (s, _) ⟨hs, (projIcc 0 1 zero_le_one z).2⟩)
      obtain ⟨r, h, hr⟩ := ((((hS'.prod hS').eventually_all.2 hev).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and eventually_mem_nhdsWithin).exists
      exact ⟨r, hr, fun q hq q' hq' hne => h (q, q') ⟨hq, hq'⟩ hne⟩
    obtain ⟨η, hη, hshort⟩ := exists_extend_short (S := S) hS' hsub hr
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ q ∈ S', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        |s - s'| ≤ 1 / (M + 1 : ℝ) → ∀ z, ‖Γ s q z - Γ s' q z‖ ≤ η := by
      have hev : ∀ q ∈ S', ∀ᶠ M : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
          |s - s'| ≤ 1 / (M + 1 : ℝ) → ∀ z, ‖Γ s q z - Γ s' q z‖ ≤ η := fun q hq => by
        obtain ⟨ε, hε, huc⟩ := Metric.uniformContinuousOn_iff.1
          (hI.uniformContinuousOn_of_continuous (hsm q hq).continuous.continuousOn) η hη
        filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
          with M hM s hs s' hs' hd z
        rw [hproj s q hq, hproj s' q hq]
        have := huc (s, _) ⟨hs, (projIcc 0 1 zero_le_one z).2⟩ (s', _)
          ⟨hs', (projIcc 0 1 zero_le_one z).2⟩
          (by simpa [Prod.dist_eq, Real.dist_eq, hε] using hd.trans_lt hM)
        simpa [dist_eq_norm] using this.le
      exact (hS'.eventually_all.2 hev).exists
    set N : ℝ := (M : ℝ) + 1
    have hN : 0 < N := by positivity
    have key : ∀ k : ℕ, k ≤ M + 1 → ∃ b, Homotopic univ S a b ∧
        ∀ q ∈ S', b q = Γ (k / N) q := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨a, .of_eq ha fun _ _ => rfl,
          fun q hq => by simp [hag q hq, h₀ q hq]⟩
      | succ k ih =>
        intro hk
        obtain ⟨b, hb, hbe⟩ := ih (by omega)
        have hk' : (k : ℝ) + 1 ≤ N := by
          simp only [N]; exact_mod_cast hk
        have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (k + s) / N ∈ Icc (0 : ℝ) 1 := fun s hs =>
          ⟨div_nonneg (by linarith [hs.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hN.le,
            (div_le_one hN).2 (by linarith [hs.2])⟩
        have h00 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := by simpa using hmem 0 (by simp)
        obtain ⟨c, hc, hce⟩ := hshort b (fun s => Γ ((k + s) / N)) hb.right
          (fun q hq => (hsm q hq).comp
            (((contDiff_const.add contDiff_fst).div_const N).prodMk contDiff_snd))
          (fun q hq s => (hΓ _).ends q hq)
          (fun q hq q' hq' hne z => by
            rw [hbe q hq, hbe q' hq']
            exact hsep q hq q' hq' hne _ h00 z)
          (fun q hq => by rw [hbe q hq]; simp)
          fun q hq s hs z => by
            rw [hbe q hq]
            refine hM q hq _ (hmem s hs) _ h00 ?_ z
            rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_pos hN, abs_of_nonneg hs.1]
            exact div_le_div_of_nonneg_right hs.2 hN.le
        exact ⟨c, hb.trans hc, fun q hq => by rw [hce q hq]; push_cast; rfl⟩
    obtain ⟨b, hb, hbe⟩ := key (M + 1) le_rfl
    exact ⟨b, hb, fun q hq => by
      rw [hbe q hq, Nat.cast_succ, div_self hN.ne', h₁ q hq]⟩
  induction h with
  | single h => exact step h hγ fun _ _ => rfl
  | tail _ h ih =>
    obtain ⟨a, ha, hae⟩ := ih
    obtain ⟨b, hb, hbe⟩ := step h ha.right hae
    exact ⟨b, ha.trans hb, hbe⟩

/-- An increasing map of the line into an interval about `c` that fixes a smaller one. -/
private theorem exists_line_map (c : ℝ) {b B : ℝ} (hb : 0 ≤ b) (hB : b < B) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Injective f ∧ (∀ t, |f t - c| < B) ∧
      ∀ t, |t - c| ≤ b → f t = t := by
  refine ⟨fun t => c + ClaspModel.clamp b B (t - c),
    contDiff_const.add (ClaspModel.contDiff_clamp.comp (contDiff_id.sub contDiff_const)),
    fun s t e => sub_left_injective (ClaspModel.injective_clamp hb hB (add_left_cancel e)),
    fun t => by simpa using (ClaspModel.clamp_props hb hB (t - c)).2, fun t ht => ?_⟩
  show c + _ = t
  rw [(ClaspModel.clamp_props hb hB (t - c)).1 ht]
  ring

/-- A smooth injective map of the plane into a strip about `re = c` that fixes a narrower one. -/
theorem exists_strip_map (c : ℝ) {b B : ℝ} (hb : 0 ≤ b) (hB : b < B) :
    ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ Injective φ ∧ (∀ w, |(φ w).re - c| < B) ∧
      ∀ w : ℂ, |w.re - c| ≤ b → φ w = w := by
  obtain ⟨f, hf, hfi, hfB, hfb⟩ := exists_line_map c hb hB
  refine ⟨fun w => ⟨f w.re, w.im⟩, Complex.equivRealProdCLM.symm.contDiff.comp
    ((hf.comp Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff), fun v w e => ?_,
    fun w => hfB _, fun w hw => Complex.ext (hfb _ hw) rfl⟩
  simp only [Complex.mk.injEq] at e
  exact Complex.ext (hfi e.1) e.2

/-- The plane goes into a compact part of the open rectangle of the slots by an injective smooth
map that fixes a given compact part of it. -/
theorem exists_squeeze_map (m : ℕ) {K : Set ℂ} (hK : IsCompact K) (hKm : K ⊆ interior (rect m)) :
    ∃ (φ : ℂ → ℂ) (C : Set ℂ), ContDiff ℝ ∞ φ ∧ Injective φ ∧ IsCompact C ∧
      C ⊆ interior (rect m) ∧ (∀ w, φ w ∈ C) ∧ ∀ w ∈ K, φ w = w := by
  set c : ℝ := ((m : ℝ) + 1) / 2 with hc
  have hc0 : 0 < c := by positivity
  have hint : interior (rect m) = Ioo (0 : ℝ) (m + 1) ×ℂ Ioo (-1 : ℝ) 1 := by
    rw [show rect m = Icc (0 : ℝ) (m + 1) ×ℂ Icc (-1 : ℝ) 1 from rfl,
      Complex.interior_reProdIm, interior_Icc, interior_Icc]
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ w ∈ K, |w.re - c| ≤ r * c ∧ |w.im| ≤ r := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, fun w hw => hw.elim⟩
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne
      (f := fun w : ℂ => max (|w.re - c| / c) |w.im|) (by fun_prop)
    refine ⟨max (|x.re - c| / c) |x.im|, le_max_of_le_right (abs_nonneg _), ?_, fun w hw => ?_⟩
    · have := hKm hx
      rw [hint] at this
      obtain ⟨⟨a, a'⟩, h'⟩ := this
      refine max_lt ((div_lt_one hc0).2 (abs_lt.2 ⟨?_, ?_⟩)) (abs_lt.2 h') <;> rw [hc] <;>
        linarith
    · have := hmax hw
      simp only [mem_ofPred_eq] at this
      exact ⟨(div_le_iff₀ hc0).1 ((le_max_left _ _).trans this), (le_max_right _ _).trans this⟩
  obtain ⟨f, hf, hfi, hfB, hfb⟩ := exists_line_map c (b := r * c) (B := (r + 1) / 2 * c)
    (by positivity) (by nlinarith)
  obtain ⟨g, hg, hgi, hgB, hgb⟩ := exists_line_map 0 (b := r) (B := (r + 1) / 2) hr0 (by linarith)
  refine ⟨fun w => ⟨f w.re, g w.im⟩,
    Icc (c - (r + 1) / 2 * c) (c + (r + 1) / 2 * c) ×ℂ Icc (-((r + 1) / 2)) ((r + 1) / 2),
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((hf.comp Complex.reCLM.contDiff).prodMk (hg.comp Complex.imCLM.contDiff)), fun v w e => ?_,
    isCompact_Icc.reProdIm isCompact_Icc, ?_, fun w => ⟨?_, ?_⟩, fun w hw => Complex.ext
      (hfb _ (hr w hw).1) (hgb _ (by simpa using (hr w hw).2))⟩
  · simp only [Complex.mk.injEq] at e
    exact Complex.ext (hfi e.1) (hgi e.2)
  · rw [hint]
    refine fun w hw => ⟨?_, ?_⟩
    · obtain ⟨h, h'⟩ := hw.1
      constructor <;> nlinarith [hc]
    · obtain ⟨h, h'⟩ := hw.2
      constructor <;> linarith
  · have := abs_lt.1 (hfB w.re)
    constructor <;> linarith
  · have := abs_lt.1 (hgB w.im)
    constructor <;> linarith

end Canon.PlaneMotion
