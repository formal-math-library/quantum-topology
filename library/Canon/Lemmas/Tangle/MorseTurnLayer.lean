import Canon.Lemmas.Tangle.MorseCrossLayer
import Canon.Lemmas.Tangle.MorseWordBasic
import Canon.Lemmas.Tangle.EventBigon
import Canon.Lemmas.Reidemeister.Smooth.DividedDifference

/-!
# A turning-point layer of a tangle diagram persists

Let `G` be a smooth family of tangles and let the level `z₀` of the diagram of `G e` carry, in a
window of the plane, one turning point (a nondegenerate maximum or minimum of the height) and
regular points on its left and on its right. This file shows that the picture persists for the
times `u` near `e` (`TangleB.IsTurn.exists_eventually`): the turning point moves to a height
`ζ u` that depends continuously on `u`; the level `ζ u` of `G u` carries a turning point of the
same kind between the same words, the levels on the inner side of it carry two more regular
points, and the levels on the outer side none.

With the case of a crossing (`TangleB.IsLayerAt.exists_eventually_of_box`) this gives the
persistence of every layer, `TangleB.IsLayerAt.exists_eventually`: the level `ζ u` of `G u`
reads as the same slab, the levels just below it are regular and read as the source of the
slab, and the levels just above it as its target.

The height along the curve through the turning point is a family of real functions with a
nondegenerate extremum. Near it the derivative of each member vanishes exactly once and changes
sign there (`TangleB.exists_turn_window`), so the levels below a maximum are met twice, the
maximal level once and the levels above it not at all
(`TangleB.exists_eventually_turn_levels`). No other point of the tangle comes near the turning
point, by compactness (`TangleB.exists_eventually_jet_window`,
`TangleB.eventually_level_jets_mem`), and the level stays regular on both sides of it
(`TangleB.IsLevelWord.eventually`).
-/

open Set Filter Autonomous.WordCat Reidemeister.Smooth TangleB.EventBigon
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Real functions with a parameter near a nondegenerate maximum -/

section Real

variable {f : ℝ → ℝ → ℝ}

/-- A family of real functions whose member at `e` has a nondegenerate maximum at `t₀`: on
every small window round `t₀` the members at times close to `e` have exactly one critical point,
a nondegenerate maximum, before which they increase and after which they decrease. -/
theorem exists_turn_window (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) {e t₀ : ℝ}
    (hd : deriv (f e) t₀ = 0) (hdd : deriv (deriv (f e)) t₀ < 0) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ᶠ u in 𝓝 e, ∃ τ ∈ Ioo (t₀ - δ) (t₀ + δ),
      deriv (f u) τ = 0 ∧ deriv (deriv (f u)) τ < 0 ∧
      StrictMonoOn (f u) (Icc (t₀ - δ) τ) ∧ StrictAntiOn (f u) (Icc τ (t₀ + δ)) ∧
      (∀ t ∈ Ico (t₀ - δ) τ, 0 < deriv (f u) t) ∧ ∀ t ∈ Ioc τ (t₀ + δ), deriv (f u) t < 0 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (f p.1) p.2 := contDiff_deriv_snd hf
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (deriv (f p.1)) p.2 :=
    contDiff_deriv_snd (c := fun u => deriv (f u)) h1
  have hfu : ∀ u, ContDiff ℝ ∞ (f u) := contDiff_family_apply hf
  have hdu : ∀ u, ContDiff ℝ ∞ (deriv (f u)) :=
    contDiff_family_apply (c := fun u => deriv (f u)) h1
  have hneg : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, t₀), deriv (deriv (f p.1)) p.2 < 0 :=
    h2.continuous.continuousAt.eventually_lt continuousAt_const hdd
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hneg
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hneg
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨δ₀ / 2, half_pos hδ₀, fun δ hδ hδle => ?_⟩
  have hIcc : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), pb t := by
    intro t ht
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hanti : ∀ u, pa u → StrictAntiOn (deriv (f u)) (Icc (t₀ - δ) (t₀ + δ)) := by
    intro u hu
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hdu u).continuous.continuousOn ?_
    intro t ht
    exact hab hu (hIcc t (interior_subset ht))
  have hmem0 : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hmemL : t₀ - δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨le_refl _, by linarith⟩
  have hmemR : t₀ + δ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, le_refl _⟩
  have hL : 0 < deriv (f e) (t₀ - δ) := by
    have := hanti e hpa.self_of_nhds hmemL hmem0 (by linarith)
    rwa [hd] at this
  have hR : deriv (f e) (t₀ + δ) < 0 := by
    have := hanti e hpa.self_of_nhds hmem0 hmemR (by linarith)
    rwa [hd] at this
  have hcL : Continuous fun u : ℝ => deriv (f u) (t₀ - δ) :=
    h1.continuous.comp (continuous_id.prodMk continuous_const)
  have hcR : Continuous fun u : ℝ => deriv (f u) (t₀ + δ) :=
    h1.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [hpa, continuousAt_const.eventually_lt hcL.continuousAt hL,
    hcR.continuousAt.eventually_lt continuousAt_const hR] with u hu hLu hRu
  have hau := hanti u hu
  obtain ⟨τ, hτ, hτ0⟩ : (0 : ℝ) ∈ deriv (f u) '' Ioo (t₀ - δ) (t₀ + δ) :=
    intermediate_value_Ioo' (by linarith) (hdu u).continuous.continuousOn ⟨hRu, hLu⟩
  have hτI : τ ∈ Icc (t₀ - δ) (t₀ + δ) := Ioo_subset_Icc_self hτ
  have hpos : ∀ t ∈ Ico (t₀ - δ) τ, 0 < deriv (f u) t := by
    intro t ht
    have := hau ⟨ht.1, by linarith [ht.2, hτ.2]⟩ hτI ht.2
    rwa [hτ0] at this
  have hnegu : ∀ t ∈ Ioc τ (t₀ + δ), deriv (f u) t < 0 := by
    intro t ht
    have := hau hτI ⟨by linarith [ht.1, hτ.1], ht.2⟩ ht.1
    rwa [hτ0] at this
  refine ⟨τ, hτ, hτ0, hab hu (hIcc τ hτI), ?_, ?_, hpos, hnegu⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hfu u).continuous.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    exact hpos t ⟨ht.1.le, ht.2⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hfu u).continuous.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    exact hnegu t ⟨ht.1, ht.2.le⟩

/-- A function that increases up to `τ` and decreases after it is largest at `τ`, and only
there. -/
theorem le_of_strictMonoOn_of_strictAntiOn {φ : ℝ → ℝ} {lo τ hi : ℝ} (hlo : lo ≤ τ)
    (hhi : τ ≤ hi) (hmono : StrictMonoOn φ (Icc lo τ)) (hanti : StrictAntiOn φ (Icc τ hi))
    {t : ℝ} (ht : t ∈ Icc lo hi) : φ t ≤ φ τ ∧ (φ t = φ τ → t = τ) := by
  rcases lt_trichotomy t τ with h | h | h
  · have := hmono ⟨ht.1, h.le⟩ ⟨hlo, le_refl _⟩ h
    exact ⟨this.le, fun h' => absurd h' this.ne⟩
  · exact ⟨by rw [h], fun _ => h⟩
  · have := hanti ⟨le_refl _, hhi⟩ ⟨h.le, ht.2⟩ h
    exact ⟨this.le, fun h' => absurd h' this.ne⟩

/-- The levels of a family of real functions near a nondegenerate maximum `t₀` of the member at
`e`, on a small window round `t₀`: for times close to `e` and levels close to the maximal value
the level is attained only near `t₀`; the largest value on the window is attained at one point,
a nondegenerate maximum; every lower level is attained at exactly two points of the window, on
the way up and on the way down; and no higher level is attained. -/
theorem exists_eventually_turn_levels (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2)
    {e t₀ : ℝ} (hd : deriv (f e) t₀ = 0) (hdd : deriv (deriv (f e)) t₀ < 0) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      sSup (f e '' Icc (t₀ - δ) (t₀ + δ)) = f e t₀ ∧
      ∀ η, 0 < η → ∀ᶠ p : ℝ × ℝ in 𝓝 (e, f e t₀),
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f p.1 t = p.2 → |t - t₀| < η) ∧
        (p.2 = sSup (f p.1 '' Icc (t₀ - δ) (t₀ + δ)) → ∃ τ ∈ Ioo (t₀ - δ) (t₀ + δ),
          f p.1 τ = p.2 ∧ deriv (f p.1) τ = 0 ∧ deriv (deriv (f p.1)) τ < 0 ∧
          ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f p.1 t = p.2 → t = τ) ∧
        (p.2 < sSup (f p.1 '' Icc (t₀ - δ) (t₀ + δ)) → ∃ t₁ ∈ Ioo (t₀ - δ) (t₀ + δ),
          ∃ t₂ ∈ Ioo (t₀ - δ) (t₀ + δ), t₁ < t₂ ∧ f p.1 t₁ = p.2 ∧ f p.1 t₂ = p.2 ∧
          0 < deriv (f p.1) t₁ ∧ deriv (f p.1) t₂ < 0 ∧
          ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f p.1 t = p.2 → t = t₁ ∨ t = t₂) ∧
        (sSup (f p.1 '' Icc (t₀ - δ) (t₀ + δ)) < p.2 →
          ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f p.1 t ≠ p.2) := by
  obtain ⟨δ₀, hδ₀, hwin⟩ := exists_turn_window hf hd hdd
  refine ⟨δ₀, hδ₀, fun δ hδ hδle => ?_⟩
  have hfu : ∀ u, ContDiff ℝ ∞ (f u) := contDiff_family_apply hf
  have hev := hwin δ hδ hδle
  have hsup : ∀ u τ, τ ∈ Ioo (t₀ - δ) (t₀ + δ) → StrictMonoOn (f u) (Icc (t₀ - δ) τ) →
      StrictAntiOn (f u) (Icc τ (t₀ + δ)) → sSup (f u '' Icc (t₀ - δ) (t₀ + δ)) = f u τ := by
    intro u τ hτ hm ha
    refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hτ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (le_of_strictMonoOn_of_strictAntiOn hτ.1.le hτ.2.le hm ha ht).1
  -- the member at `e`
  obtain ⟨τe, hτe, hτe0, -, hme, hae, hpe, hne⟩ := hev.self_of_nhds
  have hτe_eq : τe = t₀ := by
    rcases lt_trichotomy t₀ τe with h | h | h
    · have := hpe t₀ ⟨by linarith, h⟩
      rw [hd] at this
      exact absurd this (lt_irrefl _)
    · exact h.symm
    · have := hne t₀ ⟨h, by linarith⟩
      rw [hd] at this
      exact absurd this (lt_irrefl _)
  subst hτe_eq
  refine ⟨hsup e τe hτe hme hae, fun η hη => ?_⟩
  have hmem0 : τe ∈ Icc (τe - δ) (τe + δ) := ⟨by linarith, by linarith⟩
  have hlt_e : ∀ t ∈ Icc (τe - δ) (τe + δ), t ≠ τe → f e t < f e τe := by
    intro t ht hne'
    have := le_of_strictMonoOn_of_strictAntiOn hτe.1.le hτe.2.le hme hae ht
    exact lt_of_le_of_ne this.1 fun h => hne' (this.2 h)
  have hcf : Continuous fun q : (ℝ × ℝ) × ℝ => f q.1.1 q.2 :=
    hf.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hc2 : Continuous fun q : (ℝ × ℝ) × ℝ => q.1.2 := continuous_snd.comp continuous_fst
  have hclose : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, f e τe),
      ∀ t ∈ Icc (τe - δ) (τe + δ) \ Ioo (τe - η) (τe + η), f p.1 t < p.2 := by
    refine (isCompact_Icc.diff isOpen_Ioo).eventually_forall_of_forall_eventually ?_
    intro t ht
    refine hcf.continuousAt.eventually_lt hc2.continuousAt ?_
    refine hlt_e t ht.1 fun h => ht.2 ?_
    rw [h]
    exact ⟨by linarith, by linarith⟩
  have hcL : Continuous fun p : ℝ × ℝ => f p.1 (τe - δ) :=
    hf.continuous.comp (continuous_fst.prodMk continuous_const)
  have hcR : Continuous fun p : ℝ × ℝ => f p.1 (τe + δ) :=
    hf.continuous.comp (continuous_fst.prodMk continuous_const)
  have hendL : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, f e τe), f p.1 (τe - δ) < p.2 :=
    hcL.continuousAt.eventually_lt continuousAt_snd
      (hlt_e _ ⟨le_refl _, by linarith⟩ (by linarith))
  have hendR : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, f e τe), f p.1 (τe + δ) < p.2 :=
    hcR.continuousAt.eventually_lt continuousAt_snd
      (hlt_e _ ⟨by linarith, le_refl _⟩ (by linarith))
  have hev' : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, f e τe), ∃ τ ∈ Ioo (τe - δ) (τe + δ),
      deriv (f p.1) τ = 0 ∧ deriv (deriv (f p.1)) τ < 0 ∧
      StrictMonoOn (f p.1) (Icc (τe - δ) τ) ∧ StrictAntiOn (f p.1) (Icc τ (τe + δ)) ∧
      (∀ t ∈ Ico (τe - δ) τ, 0 < deriv (f p.1) t) ∧ ∀ t ∈ Ioc τ (τe + δ), deriv (f p.1) t < 0 :=
    (continuousAt_fst (p := (e, f e τe))).eventually hev
  filter_upwards [hclose, hendL, hendR, hev'] with p hcl hL hR hτ
  obtain ⟨τ, hτ, hτ0, hτ2, hm, ha, hp, hn⟩ := hτ
  have hM := hsup p.1 τ hτ hm ha
  have hle : ∀ t ∈ Icc (τe - δ) (τe + δ), f p.1 t ≤ f p.1 τ ∧ (f p.1 t = f p.1 τ → t = τ) :=
    fun t ht => le_of_strictMonoOn_of_strictAntiOn hτ.1.le hτ.2.le hm ha ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht hz
    by_contra hcon
    have : t ∈ Icc (τe - δ) (τe + δ) \ Ioo (τe - η) (τe + η) := by
      refine ⟨ht, fun h => hcon ?_⟩
      rw [abs_lt]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    exact absurd hz (hcl t this).ne
  · intro hz
    rw [hM] at hz
    exact ⟨τ, hτ, hz.symm, hτ0, hτ2, fun t ht h => (hle t ht).2 (h.trans hz)⟩
  · intro hz
    rw [hM] at hz
    obtain ⟨t₁, ht₁, h₁⟩ : p.2 ∈ f p.1 '' Ioo (τe - δ) τ :=
      intermediate_value_Ioo hτ.1.le (hfu p.1).continuous.continuousOn ⟨hL, hz⟩
    obtain ⟨t₂, ht₂, h₂⟩ : p.2 ∈ f p.1 '' Ioo τ (τe + δ) :=
      intermediate_value_Ioo' hτ.2.le (hfu p.1).continuous.continuousOn ⟨hR, hz⟩
    refine ⟨t₁, ⟨ht₁.1, by linarith [ht₁.2, hτ.2]⟩, t₂, ⟨by linarith [ht₂.1, hτ.1], ht₂.2⟩,
      by linarith [ht₁.2, ht₂.1], h₁, h₂, hp t₁ ⟨ht₁.1.le, ht₁.2⟩, hn t₂ ⟨ht₂.1, ht₂.2.le⟩, ?_⟩
    intro t ht h
    rcases le_total t τ with hc | hc
    · exact Or.inl (hm.injOn ⟨ht.1, hc⟩ ⟨ht₁.1.le, ht₁.2.le⟩ (h.trans h₁.symm))
    · exact Or.inr (ha.injOn ⟨hc, ht.2⟩ ⟨ht₂.1.le, ht₂.2.le⟩ (h.trans h₂.symm))
  · intro hz t ht h
    rw [hM] at hz
    linarith [(hle t ht).1]

/-- The levels of a family of real functions near a nondegenerate critical point `t₀` of the
member at `e`, a maximum for `σ = 1` and a minimum for `σ = -1`, on a small window round `t₀`:
for times close to `e` and levels close to the critical value the level is attained only near
`t₀`; the extreme value on the window is attained at one point, a nondegenerate critical point
of the same kind; every level on the inner side of it is attained at exactly two points of the
window; and no level on the outer side is attained. -/
theorem exists_eventually_turn_levels_sign (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2)
    {e t₀ σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : deriv (f e) t₀ = 0)
    (hdd : σ * deriv (deriv (f e)) t₀ < 0) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      σ * sSup ((fun t => σ * f e t) '' Icc (t₀ - δ) (t₀ + δ)) = f e t₀ ∧
      ∀ η, 0 < η → ∀ᶠ p : ℝ × ℝ in 𝓝 (e, f e t₀),
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f p.1 t = p.2 → |t - t₀| < η) ∧
        (σ * p.2 = sSup ((fun t => σ * f p.1 t) '' Icc (t₀ - δ) (t₀ + δ)) →
          ∃ τ ∈ Ioo (t₀ - δ) (t₀ + δ),
          f p.1 τ = p.2 ∧ deriv (f p.1) τ = 0 ∧ σ * deriv (deriv (f p.1)) τ < 0 ∧
          ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f p.1 t = p.2 → t = τ) ∧
        (σ * p.2 < sSup ((fun t => σ * f p.1 t) '' Icc (t₀ - δ) (t₀ + δ)) →
          ∃ t₁ ∈ Ioo (t₀ - δ) (t₀ + δ),
          ∃ t₂ ∈ Ioo (t₀ - δ) (t₀ + δ), t₁ < t₂ ∧ f p.1 t₁ = p.2 ∧ f p.1 t₂ = p.2 ∧
          0 < σ * deriv (f p.1) t₁ ∧ σ * deriv (f p.1) t₂ < 0 ∧
          ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f p.1 t = p.2 → t = t₁ ∨ t = t₂) ∧
        (sSup ((fun t => σ * f p.1 t) '' Icc (t₀ - δ) (t₀ + δ)) < σ * p.2 →
          ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f p.1 t ≠ p.2) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ * f p.1 p.2 := contDiff_const.mul hf
  have hdg : ∀ u, deriv (fun t => σ * f u t) = fun t => σ * deriv (f u) t :=
    fun u => deriv_const_mul_field' σ
  have hddg : ∀ u t, deriv (deriv fun t => σ * f u t) t = σ * deriv (deriv (f u)) t := by
    intro u t
    rw [hdg u]
    exact deriv_const_mul_field σ
  have hd' : deriv (fun t => σ * f e t) t₀ = 0 := by
    rw [hdg e]
    show σ * deriv (f e) t₀ = 0
    rw [hd, mul_zero]
  have hdd' : deriv (deriv fun t => σ * f e t) t₀ < 0 := by rwa [hddg e t₀]
  obtain ⟨δ₀, hδ₀, hwin⟩ :=
    exists_eventually_turn_levels (f := fun u t => σ * f u t) hg hd' hdd'
  refine ⟨δ₀, hδ₀, fun δ hδ hδle => ?_⟩
  obtain ⟨hsup, hev⟩ := hwin δ hδ hδle
  refine ⟨?_, fun η hη => ?_⟩
  · rw [hsup, ← mul_assoc, hσσ, one_mul]
  have hΦ : Tendsto (fun p : ℝ × ℝ => (p.1, σ * p.2)) (𝓝 (e, f e t₀)) (𝓝 (e, σ * f e t₀)) :=
    (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousAt
  filter_upwards [hΦ.eventually (hev η hη)] with p hp
  obtain ⟨ha, hb, hc, hdn⟩ := hp
  have hcancel : ∀ t, σ * f p.1 t = σ * p.2 ↔ f p.1 t = p.2 :=
    fun t => ⟨fun h => mul_left_cancel₀ hσ0 h, fun h => by rw [h]⟩
  refine ⟨fun t ht h => ha t ht ((hcancel t).2 h), ?_, ?_, ?_⟩
  · intro hz
    obtain ⟨τ, hτ, h1, h2, h3, h4⟩ := hb hz
    refine ⟨τ, hτ, (hcancel τ).1 h1, ?_, ?_, fun t ht h => h4 t ht ((hcancel t).2 h)⟩
    · have h2' : σ * deriv (f p.1) τ = 0 := by
        have := h2
        rw [hdg p.1] at this
        exact this
      exact (mul_eq_zero.1 h2').resolve_left hσ0
    · rwa [hddg p.1 τ] at h3
  · intro hz
    obtain ⟨t₁, ht₁, t₂, ht₂, h12, h1, h2, h3, h4, h5⟩ := hc hz
    refine ⟨t₁, ht₁, t₂, ht₂, h12, (hcancel t₁).1 h1, (hcancel t₂).1 h2, ?_, ?_,
      fun t ht h => h5 t ht ((hcancel t).2 h)⟩
    · have := h3
      rw [hdg p.1] at this
      exact this
    · have := h4
      rw [hdg p.1] at this
      exact this
  · intro hz t ht h
    exact hdn hz t ht ((hcancel t).2 h)

end Real

/-! ### The points of a family of tangles with their velocities -/

section Jets

variable {G : ℝ → TangleB a c}

/-- The points with velocities of the components of a smooth family of tangles depend
continuously on the time and on the parameter. -/
theorem IsSmoothFamily.continuous_familyJet (hG : IsSmoothFamily G) (κ : Fin a ⊕ Fin c) :
    Continuous fun p : ℝ × ℝ =>
      (familyCurve G κ p.1 p.2, deriv (familyCurve G κ p.1) p.2) :=
  (hG.contDiff_familyCurve κ).continuous.prodMk
    (contDiff_deriv_snd (hG.contDiff_familyCurve κ)).continuous

/-- The coordinates of a point with velocity that matter for the word of a level change by at
most the distance: the `x`-coordinate and the height of the point, and the `x`-coordinate and
the height of the velocity. -/
theorem abs_coord_sub_le_dist (j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    |j.1.1 - j'.1.1| ≤ dist j j' ∧ |j.1.2.2 - j'.1.2.2| ≤ dist j j' ∧
      |j.2.1 - j'.2.1| ≤ dist j j' ∧ |j.2.2.2 - j'.2.2.2| ≤ dist j j' := by
  rw [← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq, Prod.dist_eq,
    Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- The parameters of a window inside the parameter interval of an arc, or of any window of a
closed curve, are parameters of the component. -/
theorem mem_familyDomain_of_mem_Ioo {κ : Fin a ⊕ Fin c} {t₁ δ t : ℝ}
    (hwin : κ.isLeft = true → 0 < t₁ - δ ∧ t₁ + δ < 1) (ht : t ∈ Ioo (t₁ - δ) (t₁ + δ)) :
    t ∈ familyDomain κ := by
  cases κ with
  | inl i => exact ⟨by linarith [(hwin rfl).1, ht.1], by linarith [(hwin rfl).2, ht.2]⟩
  | inr j => exact mem_univ t

/-- Localisation at a point of space: if the parameters of the member at time `e` at the point
`p₀` lie in open sets `W k`, then for all times close to `e` the parameters of the members at
the points of a small ball round `p₀` lie in the sets `W k`. -/
theorem exists_eventually_mem_of_dist_lt (hG : IsSmoothFamily G) {e : ℝ} {p₀ : ℝ × ℝ × ℝ}
    {W : Fin a ⊕ Fin c → Set ℝ} (hW : ∀ k, IsOpen (W k))
    (hover : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, familyCurve G k e τ = p₀ → τ ∈ W k) :
    ∃ r > 0, ∀ᶠ u in 𝓝 e, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (familyCurve G k u τ) p₀ < r → τ ∈ W k := by
  have key : ∀ k, ∃ m > 0, ∀ τ ∈ Icc (0 : ℝ) 1 \ W k, m ≤ dist (familyCurve G k e τ) p₀ := by
    intro k
    have hK : IsCompact (Icc (0 : ℝ) 1 \ W k) := isCompact_Icc.diff (hW k)
    have hcont : Continuous fun τ : ℝ => dist (familyCurve G k e τ) p₀ :=
      (((hG.contDiff_familyCurve k).continuous).comp
        (continuous_const.prodMk continuous_id)).dist continuous_const
    exact hK.exists_forall_le' hcont.continuousOn
      (fun τ hτ => dist_pos.2 fun h => hτ.2 (hover k τ hτ.1 h))
  choose m hm hle using key
  obtain ⟨r, hr, hrm⟩ : ∃ r > 0, ∀ k, 2 * r ≤ m k := by
    rcases isEmpty_or_nonempty (Fin a ⊕ Fin c) with h | h
    · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    · refine ⟨Finset.univ.inf' Finset.univ_nonempty m / 2, ?_, fun k => ?_⟩
      · exact half_pos ((Finset.lt_inf'_iff _).2 fun k _ => hm k)
      · have := Finset.inf'_le m (Finset.mem_univ k)
        linarith
  refine ⟨r, hr, ?_⟩
  have hcl : ∀ᶠ u in 𝓝 e, ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (familyCurve G k u τ) (familyCurve G k e τ) < r := by
    rw [Filter.eventually_all]
    exact fun k => eventually_dist_lt_of_isCompact hG k e isCompact_Icc hr
  filter_upwards [hcl] with u hu k τ hτ hd
  by_contra hnot
  have h1 := hle k τ ⟨hτ, hnot⟩
  have h2 := hu k τ hτ
  have h3 := dist_triangle (familyCurve G k e τ) (familyCurve G k u τ) p₀
  rw [dist_comm (familyCurve G k e τ) (familyCurve G k u τ)] at h3
  linarith [hrm k]

/-- The points of the members of a family near an interior point of a component of the member
at time `e` are points of that component at the parameters of a window: for all times close to
`e`, every point of the member in a small ball is the point of the component at a parameter of
the window, with its velocity. -/
theorem exists_eventually_jet_window (hG : IsSmoothFamily G) (e : ℝ) {κ : Fin a ⊕ Fin c}
    {t₁ δ : ℝ} (hδ : 0 < δ) (ht₁ : t₁ ∈ familyDomain κ)
    (hwin : κ.isLeft = true → 0 < t₁ - δ ∧ t₁ + δ < 1) :
    ∃ r > 0, ∀ᶠ u in 𝓝 e, ∀ j ∈ (G u).jets, dist j.1 (familyCurve G κ e t₁) < r →
      ∃ t ∈ Ioo (t₁ - δ) (t₁ + δ),
        j = (familyCurve G κ u t, deriv (familyCurve G κ u) t) := by
  have hopen : ∀ k : Fin a ⊕ Fin c, IsOpen {τ : ℝ | ∃ n : ℤ, k = κ ∧ |τ - n - t₁| < δ} := by
    intro k
    have hset : {τ : ℝ | ∃ n : ℤ, k = κ ∧ |τ - n - t₁| < δ} =
        ⋃ n : ℤ, {τ | k = κ ∧ |τ - n - t₁| < δ} := by
      ext τ
      simp
    rw [hset]
    exact isOpen_iUnion fun n => isOpen_const.and (isOpen_lt (by fun_prop) continuous_const)
  have hover : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, familyCurve G k e τ = familyCurve G κ e t₁ →
      τ ∈ {τ : ℝ | ∃ n : ℤ, k = κ ∧ |τ - n - t₁| < δ} := by
    intro k τ hτ hp
    obtain ⟨hk, n, hn⟩ := exists_int_of_familyCurve_eq G e (Icc_subset_familyDomain k hτ) ht₁ hp
    exact ⟨n, hk, by rw [hn, sub_self, abs_zero]; exact hδ⟩
  obtain ⟨r, hr, hev⟩ := exists_eventually_mem_of_dist_lt hG hopen hover
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with u hu j hj hd
  obtain ⟨k, τ, hτ, rfl⟩ := (mem_jets_iff_comp (G u)).1 hj
  rw [comp_eq_familyCurve] at hd
  obtain ⟨n, rfl, hn⟩ := hu k τ hτ hd
  have hmem : τ - n ∈ Ioo (t₁ - δ) (t₁ + δ) := by
    rw [abs_lt] at hn
    exact ⟨by linarith, by linarith⟩
  have hn0 : k.isLeft = true → n = 0 := by
    intro hk
    obtain ⟨h1, h2⟩ := hwin hk
    have h3 : (n : ℝ) < 1 := by linarith [hmem.1, hτ.2]
    have h4 : (-1 : ℝ) < n := by linarith [hmem.2, hτ.1]
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  obtain ⟨hc1, hc2⟩ := comp_sub_int (G u) k τ hn0
  refine ⟨τ - n, hmem, ?_⟩
  rw [← comp_eq_familyCurve, hc1, hc2]

/-- The level points of the members of a family stay near those of the member at time `e`: if
an open set contains the points with velocities of the member at time `e` at the height `z₀`
with `x`-coordinate in `[x₀, x₁]`, then it contains those of the members at times close to `e`
at heights close to `z₀`. -/
theorem eventually_level_jets_mem (hG : IsSmoothFamily G) {e z₀ x₀ x₁ : ℝ}
    {V : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} (hV : IsOpen V)
    (hsub : ∀ j ∈ (G e).jets, j.1.2.2 = z₀ → x₀ ≤ j.1.1 → j.1.1 ≤ x₁ → j ∈ V) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), ∀ j ∈ (G p.1).jets, j.1.2.2 = p.2 → x₀ ≤ j.1.1 →
      j.1.1 ≤ x₁ → j ∈ V := by
  have key : ∀ κ : Fin a ⊕ Fin c, ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), ∀ t ∈ Icc (0 : ℝ) 1,
      (familyCurve G κ p.1 t).2.2 = p.2 → x₀ ≤ (familyCurve G κ p.1 t).1 →
      (familyCurve G κ p.1 t).1 ≤ x₁ →
      (familyCurve G κ p.1 t, deriv (familyCurve G κ p.1) t) ∈ V := by
    intro κ
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hjc : Continuous fun q : (ℝ × ℝ) × ℝ =>
        (familyCurve G κ q.1.1 q.2, deriv (familyCurve G κ q.1.1) q.2) :=
      (hG.continuous_familyJet κ).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hc : Continuous fun q : (ℝ × ℝ) × ℝ => familyCurve G κ q.1.1 q.2 :=
      continuous_fst.comp hjc
    by_cases hlev : (familyCurve G κ e t).2.2 = z₀ ∧ x₀ ≤ (familyCurve G κ e t).1 ∧
        (familyCurve G κ e t).1 ≤ x₁
    · have hmem : (familyCurve G κ e t, deriv (familyCurve G κ e) t) ∈ V :=
        hsub _ ((mem_jets_iff_familyCurve G e).2 ⟨κ, t, Icc_subset_familyDomain κ ht, rfl⟩)
          hlev.1 hlev.2.1 hlev.2.2
      filter_upwards [hjc.continuousAt.preimage_mem_nhds (hV.mem_nhds hmem)] with q hq _ _ _
      exact hq
    · have hcl : IsClosed {q : (ℝ × ℝ) × ℝ | (familyCurve G κ q.1.1 q.2).2.2 = q.1.2 ∧
          x₀ ≤ (familyCurve G κ q.1.1 q.2).1 ∧ (familyCurve G κ q.1.1 q.2).1 ≤ x₁} :=
        (isClosed_eq (continuous_snd.comp (continuous_snd.comp hc))
          (continuous_snd.comp continuous_fst)).inter
          ((isClosed_le continuous_const (continuous_fst.comp hc)).inter
            (isClosed_le (continuous_fst.comp hc) continuous_const))
      filter_upwards [hcl.isOpen_compl.mem_nhds (show ((e, z₀), t) ∈ _ᶜ from hlev)]
        with q hq h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ hq
  filter_upwards [Filter.eventually_all.2 key] with p hp j hj hz h0 h1
  obtain ⟨κ, t, ht, rfl⟩ := (mem_jets_iff_comp (G p.1)).1 hj
  rw [comp_eq_familyCurve] at hz h0 h1 ⊢
  exact hp κ t ht hz h0 h1

/-- A window round an interior parameter of a component: a positive number smaller than a
given one, so small that for an arc the window lies inside the open parameter interval. -/
theorem exists_window_radius {κ : Fin a ⊕ Fin c} {t₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    (hint : κ.isLeft = true → 0 < t₁ ∧ t₁ < 1) :
    ∃ δ > 0, δ < δ₂ ∧ (κ.isLeft = true → 0 < t₁ - δ ∧ t₁ + δ < 1) := by
  by_cases hk : κ.isLeft = true
  · obtain ⟨h0, h1⟩ := hint hk
    refine ⟨min (δ₂ / 2) (min (t₁ / 2) ((1 - t₁) / 2)),
      lt_min (half_pos hδ₂) (lt_min (half_pos h0) (by linarith)), ?_, fun _ => ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have := (min_le_right (δ₂ / 2) (min (t₁ / 2) ((1 - t₁) / 2))).trans (min_le_left _ _)
      linarith
    · have := (min_le_right (δ₂ / 2) (min (t₁ / 2) ((1 - t₁) / 2))).trans (min_le_right _ _)
      linarith
  · exact ⟨δ₂ / 2, half_pos hδ₂, by linarith, fun h => absurd h hk⟩

/-- **A turning point persists.**  Let the component `κ` of the member at time `e` of a smooth
family have at the interior parameter `t₀` a nondegenerate critical point of the height, a
maximum if `top` holds and a minimum otherwise, with nonzero horizontal velocity. Then there is
a function `ζ`, continuous at `e`, with `ζ e` the critical height, such that for every small
radius, all times `u` close to `e` and all heights `z` close to the critical height, the points
of the member at time `u` at the height `z` in the ball of this radius round the critical point
with its velocity are: for `z = ζ u` one point, a critical point of the same kind; on the inner
side of `ζ u` (below a maximum, above a minimum) two regular points, the left one directed
downwards exactly when the turn is passed from left to right at a minimum or from right to left
at a maximum, the right one directed oppositely; and on the outer side none. -/
theorem exists_eventually_turn_jets (hG : IsSmoothFamily G) {e : ℝ} {κ : Fin a ⊕ Fin c}
    {t₀ : ℝ} (ht₀ : t₀ ∈ familyDomain κ) (hint : κ.isLeft = true → 0 < t₀ ∧ t₀ < 1)
    (hcrit : (deriv (familyCurve G κ e) t₀).2.2 = 0) (top : Bool)
    (hdd : if top then iteratedDeriv 2 (fun τ => (familyCurve G κ e τ).2.2) t₀ < 0
      else 0 < iteratedDeriv 2 (fun τ => (familyCurve G κ e τ).2.2) t₀)
    (hx : (deriv (familyCurve G κ e) t₀).1 ≠ 0) :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = (familyCurve G κ e t₀).2.2 ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℝ × ℝ in 𝓝 (e, (familyCurve G κ e t₀).2.2),
        (p.2 = ζ p.1 → ∃ t ∈ familyDomain κ,
          dist (familyCurve G κ p.1 t, deriv (familyCurve G κ p.1) t)
            (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ ∧
          (familyCurve G κ p.1 t).2.2 = p.2 ∧ (deriv (familyCurve G κ p.1) t).2.2 = 0 ∧
          (if top then iteratedDeriv 2 (fun τ => (familyCurve G κ p.1 τ).2.2) t < 0
            else 0 < iteratedDeriv 2 (fun τ => (familyCurve G κ p.1 τ).2.2) t) ∧
          ∀ j' ∈ (G p.1).jets,
            dist j' (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ →
            j'.1.2.2 = p.2 → j' = (familyCurve G κ p.1 t, deriv (familyCurve G κ p.1) t)) ∧
        ((if top then p.2 < ζ p.1 else ζ p.1 < p.2) →
          ∃ j₁ ∈ (G p.1).jets, ∃ j₂ ∈ (G p.1).jets,
          dist j₁ (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ ∧
          dist j₂ (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ ∧
          j₁.1.2.2 = p.2 ∧ j₂.1.2.2 = p.2 ∧ j₁.1.1 < j₂.1.1 ∧ j₁.2.2.2 ≠ 0 ∧ j₂.2.2.2 ≠ 0 ∧
          decide (j₁.2.2.2 < 0) = xor (decide (0 < (deriv (familyCurve G κ e) t₀).1)) top ∧
          decide (j₂.2.2.2 < 0) = !xor (decide (0 < (deriv (familyCurve G κ e) t₀).1)) top ∧
          ∀ j' ∈ (G p.1).jets,
            dist j' (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ →
            j'.1.2.2 = p.2 → j' = j₁ ∨ j' = j₂) ∧
        ((if top then ζ p.1 < p.2 else p.2 < ζ p.1) → ∀ j' ∈ (G p.1).jets,
          dist j' (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ →
          j'.1.2.2 ≠ p.2) := by
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => (familyCurve G κ p.1 p.2).2.2 :=
    (hG.contDiff_familyCurve κ).snd.snd
  have hcu : ∀ u, ContDiff ℝ ∞ (familyCurve G κ u) :=
    contDiff_family_apply (hG.contDiff_familyCurve κ)
  have hd1 : ∀ u t, deriv (fun s => (familyCurve G κ u s).2.2) t =
      (deriv (familyCurve G κ u) t).2.2 :=
    fun u t => (Curve.deriv_snd_snd ((hcu u).differentiable (by simp) t)).symm
  have hd2 : ∀ u t, iteratedDeriv 2 (fun s => (familyCurve G κ u s).2.2) t =
      deriv (deriv fun s => (familyCurve G κ u s).2.2) t := by
    intro u t
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hdx : ∀ u t, deriv (fun s => (familyCurve G κ u s).1) t =
      (deriv (familyCurve G κ u) t).1 :=
    fun u t => (Curve.deriv_fst ((hcu u).differentiable (by simp) t)).symm
  obtain ⟨σ, hσ, hσtop⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ = if top then 1 else -1 := by
    cases top
    · exact ⟨-1, Or.inr rfl, by simp⟩
    · exact ⟨1, Or.inl rfl, by simp⟩
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hcrit' : deriv (fun s => (familyCurve G κ e s).2.2) t₀ = 0 := by rw [hd1]; exact hcrit
  have hdd' : σ * deriv (deriv fun s => (familyCurve G κ e s).2.2) t₀ < 0 := by
    rw [← hd2, hσtop]
    cases top
    · simpa using hdd
    · simpa using hdd
  obtain ⟨δ₀, hδ₀, hwin⟩ := exists_eventually_turn_levels_sign
    (f := fun u t => (familyCurve G κ u t).2.2) hf hσ hcrit' hdd'
  have hjc := hG.continuous_familyJet κ
  have hxs : ∀ᶠ q : ℝ × ℝ in 𝓝 (e, t₀),
      0 < (deriv (familyCurve G κ q.1) q.2).1 * (deriv (familyCurve G κ e) t₀).1 := by
    have hc : Continuous fun q : ℝ × ℝ =>
        (deriv (familyCurve G κ q.1) q.2).1 * (deriv (familyCurve G κ e) t₀).1 :=
      (continuous_fst.comp (continuous_snd.comp hjc)).mul continuous_const
    exact continuousAt_const.eventually_lt hc.continuousAt (mul_self_pos.2 hx)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hxs
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hxs
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.eventually_nhds_iff.1 hpb
  obtain ⟨δ, hδ, hδlt, hwd⟩ := exists_window_radius (lt_min hδ₀ hδ₂) hint
  have hδle : δ ≤ δ₀ := (hδlt.trans_le (min_le_left _ _)).le
  have hδ2 : δ < δ₂ := hδlt.trans_le (min_le_right _ _)
  obtain ⟨hζe, hlev⟩ := hwin δ hδ hδle
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, ∀ u, S u =
      sSup ((fun t => σ * (familyCurve G κ u t).2.2) '' Icc (t₀ - δ) (t₀ + δ)) :=
    ⟨fun u => _, fun u => rfl⟩
  simp only [← hS] at hζe hlev
  have hSc : Continuous S := by
    have h : S = fun u =>
        sSup ((fun t => σ * (familyCurve G κ u t).2.2) '' Icc (t₀ - δ) (t₀ + δ)) := funext hS
    rw [h]
    exact isCompact_Icc.continuous_sSup (f := fun u t => σ * (familyCurve G κ u t).2.2)
      (continuous_const.mul hf.continuous)
  refine ⟨fun u => σ * S u, (continuous_const.mul hSc).continuousAt, hζe, ?_⟩
  obtain ⟨r, hr, hsep⟩ := exists_eventually_jet_window hG e hδ ht₀ hwd
  filter_upwards [Ioc_mem_nhdsGT hr] with ρ hρ
  have hcl : ∀ᶠ q : ℝ × ℝ in 𝓝 (e, t₀),
      dist (familyCurve G κ q.1 q.2, deriv (familyCurve G κ q.1) q.2)
        (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ := by
    refine (hjc.dist continuous_const).continuousAt.eventually_lt continuousAt_const ?_
    rw [dist_self]
    exact hρ.1
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hcl
  obtain ⟨pa', hpa', pb', hpb', hab'⟩ := hcl
  obtain ⟨η, hη, hball'⟩ := Metric.eventually_nhds_iff.1 hpb'
  filter_upwards [hlev η hη,
    (continuousAt_fst (p := (e, (familyCurve G κ e t₀).2.2))).eventually hpa,
    (continuousAt_fst (p := (e, (familyCurve G κ e t₀).2.2))).eventually hpa',
    (continuousAt_fst (p := (e, (familyCurve G κ e t₀).2.2))).eventually hsep]
    with p hp hpa_p hpa'_p hsep_p
  obtain ⟨ha, hb, hc, hdn⟩ := hp
  have hclose : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), (familyCurve G κ p.1 t).2.2 = p.2 →
      dist (familyCurve G κ p.1 t, deriv (familyCurve G κ p.1) t)
        (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ := by
    intro t ht h
    refine hab' hpa'_p (y := t) (hball' ?_)
    rw [Real.dist_eq]
    exact ha t ht h
  have hmem : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      (familyCurve G κ p.1 t, deriv (familyCurve G κ p.1) t) ∈ (G p.1).jets :=
    fun t ht => (mem_jets_iff_familyCurve G p.1).2
      ⟨κ, t, mem_familyDomain_of_mem_Ioo hwd ht, rfl⟩
  have hback : ∀ j' ∈ (G p.1).jets,
      dist j' (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ → j'.1.2.2 = p.2 →
      ∃ t ∈ Ioo (t₀ - δ) (t₀ + δ),
        j' = (familyCurve G κ p.1 t, deriv (familyCurve G κ p.1) t) ∧
        (familyCurve G κ p.1 t).2.2 = p.2 := by
    intro j' hj' hd hz
    have hd1' : dist j'.1 (familyCurve G κ e t₀) < r := by
      have h : dist j'.1 (familyCurve G κ e t₀) ≤
          dist j' (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      linarith [hρ.2]
    obtain ⟨t, ht, rfl⟩ := hsep_p j' hj' hd1'
    exact ⟨t, ht, rfl, hz⟩
  have hxpos : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      0 < (deriv (familyCurve G κ p.1) t).1 * (deriv (familyCurve G κ e) t₀).1 := by
    intro t ht
    refine hab hpa_p (y := t) (hball ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hz' : σ * p.2 = S p.1 := by
      have : p.2 = σ * S p.1 := hz
      rw [this, ← mul_assoc, hσσ, one_mul]
    obtain ⟨τ, hτ, h1, h2, h3, h4⟩ := hb hz'
    refine ⟨τ, mem_familyDomain_of_mem_Ioo hwd hτ, hclose τ (Ioo_subset_Icc_self hτ) h1, h1,
      ?_, ?_, ?_⟩
    · rw [← hd1]
      exact h2
    · rw [hd2]
      rw [hσtop] at h3
      cases top
      · simpa using h3
      · simpa using h3
    · intro j' hj' hd hz2
      obtain ⟨t, ht, rfl, htz⟩ := hback j' hj' hd hz2
      rw [h4 t (Ioo_subset_Icc_self ht) htz]
  · intro hz
    have hz' : σ * p.2 < S p.1 := by
      have hz1 : if top then p.2 < σ * S p.1 else σ * S p.1 < p.2 := hz
      rw [hσtop] at hz1 ⊢
      cases top
      · simp only [Bool.false_eq_true, if_false] at hz1 ⊢
        linarith
      · simp only [if_true] at hz1 ⊢
        linarith
    obtain ⟨t₁, ht₁, t₂, ht₂, h12, h1, h2, h3, h4, h5⟩ := hc hz'
    rw [hd1] at h3 h4
    have hall : ∀ j' ∈ (G p.1).jets,
        dist j' (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ → j'.1.2.2 = p.2 →
        j' = (familyCurve G κ p.1 t₁, deriv (familyCurve G κ p.1) t₁) ∨
          j' = (familyCurve G κ p.1 t₂, deriv (familyCurve G κ p.1) t₂) := by
      intro j' hj' hd hz2
      obtain ⟨t, ht, rfl, htz⟩ := hback j' hj' hd hz2
      rcases h5 t (Ioo_subset_Icc_self ht) htz with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    have hsgn : (0 < (deriv (familyCurve G κ p.1) t₁).2.2 ∧
        (deriv (familyCurve G κ p.1) t₂).2.2 < 0 ∧ top = true) ∨
        ((deriv (familyCurve G κ p.1) t₁).2.2 < 0 ∧
        0 < (deriv (familyCurve G κ p.1) t₂).2.2 ∧ top = false) := by
      rw [hσtop] at h3 h4
      cases top
      · right
        simp only [Bool.false_eq_true, if_false] at h3 h4
        exact ⟨by linarith, by linarith, rfl⟩
      · left
        simp only [if_true] at h3 h4
        exact ⟨by linarith, by linarith, rfl⟩
    have hcx : Continuous fun s => (familyCurve G κ p.1 s).1 := (hcu p.1).fst.continuous
    rcases lt_or_gt_of_ne hx with hxn | hxp
    · have hanti : StrictAntiOn (fun s => (familyCurve G κ p.1 s).1)
          (Icc (t₀ - δ) (t₀ + δ)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcx.continuousOn ?_
        intro t ht
        rw [hdx]
        have := hxpos t (interior_subset ht)
        nlinarith
      have hlt := hanti (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) h12
      refine ⟨_, hmem t₂ ht₂, _, hmem t₁ ht₁, hclose t₂ (Ioo_subset_Icc_self ht₂) h2,
        hclose t₁ (Ioo_subset_Icc_self ht₁) h1, h2, h1, hlt, ?_, ?_, ?_, ?_,
        fun j' hj' hd hz2 => (hall j' hj' hd hz2).symm⟩
      · rcases hsgn with ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact h.ne
        · exact h.ne'
      · rcases hsgn with ⟨h, -, -⟩ | ⟨h, -, -⟩
        · exact h.ne'
        · exact h.ne
      · rcases hsgn with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩
        · simp [h, not_lt.2 hxn.le]
        · simp [not_lt.2 h.le, not_lt.2 hxn.le]
      · rcases hsgn with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
        · simp [not_lt.2 h.le, not_lt.2 hxn.le]
        · simp [h, not_lt.2 hxn.le]
    · have hmono : StrictMonoOn (fun s => (familyCurve G κ p.1 s).1)
          (Icc (t₀ - δ) (t₀ + δ)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcx.continuousOn ?_
        intro t ht
        rw [hdx]
        have := hxpos t (interior_subset ht)
        nlinarith
      have hlt := hmono (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂) h12
      refine ⟨_, hmem t₁ ht₁, _, hmem t₂ ht₂, hclose t₁ (Ioo_subset_Icc_self ht₁) h1,
        hclose t₂ (Ioo_subset_Icc_self ht₂) h2, h1, h2, hlt, ?_, ?_, ?_, ?_, hall⟩
      · rcases hsgn with ⟨h, -, -⟩ | ⟨h, -, -⟩
        · exact h.ne'
        · exact h.ne
      · rcases hsgn with ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact h.ne
        · exact h.ne'
      · rcases hsgn with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
        · simp [not_lt.2 h.le, hxp]
        · simp [h, hxp]
      · rcases hsgn with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩
        · simp [h, hxp]
        · simp [not_lt.2 h.le, hxp]
  · intro hz j' hj' hd hz2
    have hz' : S p.1 < σ * p.2 := by
      have hz1 : if top then σ * S p.1 < p.2 else p.2 < σ * S p.1 := hz
      rw [hσtop] at hz1 ⊢
      cases top
      · simp only [Bool.false_eq_true, if_false] at hz1 ⊢
        linarith
      · simp only [if_true] at hz1 ⊢
        linarith
    obtain ⟨t, ht, rfl, htz⟩ := hback j' hj' hd hz2
    exact hdn hz' t (Ioo_subset_Icc_self ht) htz

end Jets

/-! ### The layer of a turning point -/

section Layer

variable {G : ℝ → TangleB a c}

/-- The strand word of a window without points of the level is empty. -/
private theorem isStrandWord_nil {T : TangleB a c} {x₀ x₁ z : ℝ}
    (h : ∀ jt, jt ∉ T.levelJets x₀ x₁ z) : T.IsStrandWord x₀ x₁ z [] :=
  ⟨[], fun jt => by simp [h jt], List.Pairwise.nil, fun jt hjt => absurd hjt List.not_mem_nil,
    rfl⟩

/-- A level with one special point over the abscissa `x` and regular points on both sides: a
small window round `x` contains no other point of the level, and the level is regular in the
two windows on its sides. -/
private theorem exists_side_windows {T : TangleB a c} {x₀ x x₁ z₀ : ℝ} {L R : List Bool}
    (hclear : T.IsClearLevel x₀ x₁ z₀) (hx₀ : x₀ < x) (hx₁ : x < x₁)
    (hleft : T.IsStrandWord x₀ x z₀ L) (hright : T.IsStrandWord x x₁ z₀ R) :
    ∃ δ > 0, x₀ < x - δ ∧ x + δ < x₁ ∧
      (∀ jt ∈ T.jets, jt.1.2.2 = z₀ → jt.1.1 ∈ Icc (x - δ) (x + δ) → jt.1.1 = x) ∧
      T.IsLevelWord x₀ (x - δ) z₀ L ∧ T.IsLevelWord (x + δ) x₁ z₀ R := by
  obtain ⟨jsL, hL1, hL2, hL3, hL4⟩ := hleft
  obtain ⟨jsR, hR1, hR2, hR3, hR4⟩ := hright
  obtain ⟨δ₁, hδ₁, hδL⟩ := exists_pos_forall_lt jsL (fun j => x - j.1.1)
    fun j hj => sub_pos.mpr ((hL1 j).mp hj).2.2.2
  obtain ⟨δ₂, hδ₂, hδR⟩ := exists_pos_forall_lt jsR (fun j => j.1.1 - x)
    fun j hj => sub_pos.mpr ((hR1 j).mp hj).2.2.1
  obtain ⟨δ, hδ, hδ1, hδ2, hδx₀, hδx₁⟩ :
      ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ x₀ < x - δ ∧ x + δ < x₁ := by
    refine ⟨min (min δ₁ δ₂) (min ((x - x₀) / 2) ((x₁ - x) / 2)),
      lt_min (lt_min hδ₁ hδ₂) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      ?_, ?_⟩
    · have := (min_le_right (min δ₁ δ₂) (min ((x - x₀) / 2) ((x₁ - x) / 2))).trans
        (min_le_left _ _)
      linarith
    · have := (min_le_right (min δ₁ δ₂) (min ((x - x₀) / 2) ((x₁ - x) / 2))).trans
        (min_le_right _ _)
      linarith
  have hmid : ∀ jt ∈ T.jets, jt.1.2.2 = z₀ → jt.1.1 ∈ Icc (x - δ) (x + δ) → jt.1.1 = x := by
    intro jt hjt hz' hx'
    rcases lt_trichotomy jt.1.1 x with h | h | h
    · have h1 := hδL jt ((hL1 jt).mpr ⟨hjt, hz', by linarith [hx'.1], h⟩)
      have h2 : δ < x - jt.1.1 := lt_of_le_of_lt hδ1 h1
      linarith [hx'.1]
    · exact h
    · have h1 := hδR jt ((hR1 jt).mpr ⟨hjt, hz', h, by linarith [hx'.2]⟩)
      have h2 : δ < jt.1.1 - x := lt_of_le_of_lt hδ2 h1
      linarith [hx'.2]
  refine ⟨δ, hδ, hδx₀, hδx₁, hmid, ?_, ?_⟩
  · refine ⟨fun jt hjt hz' => ⟨(hclear jt hjt hz').1, fun h => ?_⟩, jsL, fun jt => ?_,
      hL2, hL3, hL4⟩
    · have := hmid jt hjt hz' ⟨h.ge, by linarith⟩
      linarith
    · rw [hL1]
      constructor
      · rintro ⟨hjt, hz', ha, hb⟩
        have h1 := hδL jt ((hL1 jt).mpr ⟨hjt, hz', ha, hb⟩)
        have h2 : δ < x - jt.1.1 := lt_of_le_of_lt hδ1 h1
        exact ⟨hjt, hz', ha, by linarith⟩
      · rintro ⟨hjt, hz', ha, hb⟩
        exact ⟨hjt, hz', ha, by linarith⟩
  · refine ⟨fun jt hjt hz' => ⟨fun h => ?_, (hclear jt hjt hz').2⟩, jsR, fun jt => ?_,
      hR2, hR3, hR4⟩
    · have := hmid jt hjt hz' ⟨by linarith, h.le⟩
      linarith
    · rw [hR1]
      constructor
      · rintro ⟨hjt, hz', ha, hb⟩
        have h1 := hδR jt ((hR1 jt).mpr ⟨hjt, hz', ha, hb⟩)
        have h2 : δ < jt.1.1 - x := lt_of_le_of_lt hδ2 h1
        exact ⟨hjt, hz', by linarith, hb⟩
      · rintro ⟨hjt, hz', ha, hb⟩
        exact ⟨hjt, hz', by linarith, hb⟩

/-- **A turning point of a level persists.**  Let the level `z₀` of `G e`, strictly between the
faces of the box, carry in the window from `x₀` to `x₁` one turning point, a maximum if `top`
holds and a minimum otherwise, and regular points spelling `L` on its left and `R` on its
right. Then the turning point moves continuously: there is a height `ζ u`, continuous at `e`
with `ζ e = z₀`, such that for `(u, z)` near `(e, z₀)` the level `z` of `G u` carries a turning
point of the same kind between `L` and `R` if `z = ζ u`, is regular with two more points
between `L` and `R` on the inner side of `ζ u` (below a maximum, above a minimum), and is
regular with the word `L ++ R` on the outer side. -/
theorem IsTurn.exists_eventually (hG : IsSmoothFamily G) {e x₀ x₁ z₀ x : ℝ}
    {L R : List Bool} {top s' : Bool} (hclear : (G e).IsClearLevel x₀ x₁ z₀) (hx₀ : x₀ < x)
    (hx₁ : x < x₁) (hturn : (G e).IsTurn (x, z₀) top s')
    (hleft : (G e).IsStrandWord x₀ x z₀ L) (hright : (G e).IsStrandWord x x₁ z₀ R)
    (hz : 0 < z₀ ∧ z₀ < (G e).height) :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = z₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀),
      (p.2 = ζ p.1 → (G p.1).IsClearLevel x₀ x₁ p.2 ∧ ∃ x', x₀ < x' ∧ x' < x₁ ∧
        (G p.1).IsTurn (x', p.2) top s' ∧ (G p.1).IsStrandWord x₀ x' p.2 L ∧
        (G p.1).IsStrandWord x' x₁ p.2 R) ∧
      ((if top then p.2 < ζ p.1 else ζ p.1 < p.2) →
        (G p.1).IsLevelWord x₀ x₁ p.2 (L ++ ([xor s' top, !xor s' top] ++ R))) ∧
      ((if top then ζ p.1 < p.2 else p.2 < ζ p.1) →
        (G p.1).IsLevelWord x₀ x₁ p.2 (L ++ R)) := by
  obtain ⟨κ, t₀, ht₀, hproj, hcrit, hdd, hxne, hs, halone⟩ := hturn
  have hxq : ((G e).comp κ t₀).1 = x := congrArg Prod.fst hproj
  have hzq : ((G e).comp κ t₀).2.2 = z₀ := congrArg Prod.snd hproj
  have hint : κ.isLeft = true → 0 < t₀ ∧ t₀ < 1 := by
    intro hk
    cases κ with
    | inl i =>
      have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := ht₀
      have h0 : t₀ ≠ 0 := by
        rintro rfl
        have h : ((G e).arc i 0).2.2 = z₀ := hzq
        rcases ((G e).arc_zero_mem i).2.2.2 with h' | h'
        · linarith [hz.1]
        · linarith [hz.2]
      have h1 : t₀ ≠ 1 := by
        rintro rfl
        have h : ((G e).arc i 1).2.2 = z₀ := hzq
        rcases ((G e).arc_one_mem i).2.2.2 with h' | h'
        · linarith [hz.1]
        · linarith [hz.2]
      exact ⟨lt_of_le_of_ne ht₀'.1 (Ne.symm h0), lt_of_le_of_ne ht₀'.2 h1⟩
    | inr j => exact absurd hk (by simp)
  rw [comp_eq_familyCurve] at hcrit hdd hxne hs hxq hzq halone
  have hsd : s' = decide (0 < (deriv (familyCurve G κ e) t₀).1) := eq_decide_of_iff hs
  obtain ⟨ζ, hζc, hζe, hT⟩ := exists_eventually_turn_jets hG ht₀ hint hcrit top hdd hxne
  rw [hzq] at hζe hT
  obtain ⟨δ, hδ, hδx₀, hδx₁, hmid, hwL, hwR⟩ :=
    exists_side_windows hclear hx₀ hx₁ hleft hright
  have hzI : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), p.2 ∈ Icc 0 (G e).height :=
    (continuous_snd.tendsto (e, z₀)).eventually (Icc_mem_nhds hz.1 hz.2)
  have hρ1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < δ :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  have hρ2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < |(deriv (familyCurve G κ e) t₀).1| :=
    (eventually_lt_nhds (abs_pos.2 hxne)).filter_mono nhdsWithin_le_nhds
  have hρ3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := eventually_mem_nhdsWithin
  obtain ⟨ρ, hρT, hρδ, hρx, hρ0⟩ := (hT.and (hρ1.and (hρ2.and hρ3))).exists
  have hmem0 : (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) ∈ (G e).jets := by
    rw [← comp_eq_familyCurve]
    exact comp_mem_jets (G e) κ ht₀
  have hstray := eventually_level_jets_mem hG (z₀ := z₀) (x₀ := x - δ) (x₁ := x + δ)
    (V := Metric.ball (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) ρ)
    Metric.isOpen_ball (by
      intro jt hjt hz' h0 h1
      have hxx := hmid jt hjt hz' ⟨h0, h1⟩
      have : jt = (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) :=
        jets_ext (G e) hjt hmem0 (halone jt hjt (Prod.ext hxx hz'))
      rw [this]
      exact Metric.mem_ball_self hρ0)
  refine ⟨ζ, hζc, hζe, ?_⟩
  filter_upwards [hρT, hstray, IsLevelWord.eventually hG hwL, IsLevelWord.eventually hG hwR,
    hzI] with p hTp hstr hWL hWR hzp
  obtain ⟨hclL, hsL⟩ := hWL hzp
  obtain ⟨hclR, hsR⟩ := hWR hzp
  have hclear' : (G p.1).IsClearLevel x₀ x₁ p.2 := fun jt hjt hz' =>
    ⟨(hclL jt hjt hz').1, (hclR jt hjt hz').2⟩
  have hball : ∀ jt : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      dist jt (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀) < ρ →
      jt.1.1 ∈ Ioo (x - δ) (x + δ) ∧ jt.2.1 ≠ 0 ∧
        (0 < jt.2.1 ↔ 0 < (deriv (familyCurve G κ e) t₀).1) := by
    intro jt hd
    obtain ⟨h1, -, h3, -⟩ :=
      abs_coord_sub_le_dist jt (familyCurve G κ e t₀, deriv (familyCurve G κ e) t₀)
    have h1' : |jt.1.1 - x| < ρ := by
      rw [← hxq]
      exact lt_of_le_of_lt h1 hd
    have h3' : |jt.2.1 - (deriv (familyCurve G κ e) t₀).1| < ρ := lt_of_le_of_lt h3 hd
    rw [abs_lt] at h1' h3'
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hxne with h | h
      · rw [abs_of_neg h] at hρx
        exact (by linarith : jt.2.1 < 0).ne
      · rw [abs_of_pos h] at hρx
        exact (by linarith : 0 < jt.2.1).ne'
    · rcases lt_or_gt_of_ne hxne with h | h
      · rw [abs_of_neg h] at hρx
        exact ⟨fun h' => by linarith, fun h' => by linarith⟩
      · rw [abs_of_pos h] at hρx
        exact ⟨fun _ => h, fun _ => by linarith⟩
  obtain ⟨hT1, hT2, hT3⟩ := hTp
  refine ⟨fun hzζ => ?_, fun hzζ => ?_, fun hzζ => ?_⟩
  · obtain ⟨t, ht, hd, hzt, hcr, hdd', huniq⟩ := hT1 hzζ
    obtain ⟨hxin, hxne', hxs⟩ := hball _ hd
    have hxin' : (familyCurve G κ p.1 t).1 ∈ Ioo (x - δ) (x + δ) := hxin
    have hmid2 : ∀ jt ∈ (G p.1).jets, jt.1.2.2 = p.2 → jt.1.1 ∈ Icc (x - δ) (x + δ) →
        jt = (familyCurve G κ p.1 t, deriv (familyCurve G κ p.1) t) :=
      fun jt hjt hz' hx' => huniq jt hjt (hstr jt hjt hz' hx'.1 hx'.2) hz'
    refine ⟨hclear', (familyCurve G κ p.1 t).1, by linarith [hxin'.1], by linarith [hxin'.2],
      ?_, ?_, ?_⟩
    · refine ⟨κ, t, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [comp_eq_familyCurve]
        exact Prod.ext rfl hzt
      · rw [comp_eq_familyCurve]
        exact hcr
      · rw [comp_eq_familyCurve]
        exact hdd'
      · rw [comp_eq_familyCurve]
        exact hxne'
      · rw [comp_eq_familyCurve]
        exact hs.trans hxs.symm
      · intro jt hjt hq
        rw [comp_eq_familyCurve]
        have h1 : jt.1.1 = (familyCurve G κ p.1 t).1 :=
          (congrArg Prod.fst hq : (proj jt.1).1 = _)
        have h2 : jt.1.2.2 = p.2 :=
          (congrArg Prod.snd hq : (proj jt.1).2 = ((familyCurve G κ p.1 t).1, p.2).2)
        have := hmid2 jt hjt h2 ⟨by rw [h1]; exact hxin'.1.le, by rw [h1]; exact hxin'.2.le⟩
        rw [this]
    · refine isStrandWord_of_levelJets_eq hsL (Set.ext fun jt => ⟨?_, ?_⟩)
      · rintro ⟨hjt, hz', ha, hb⟩
        rcases lt_or_ge jt.1.1 (x - δ) with h | h
        · exact ⟨hjt, hz', ha, h⟩
        · have := hmid2 jt hjt hz' ⟨h, by linarith [hxin'.2]⟩
          rw [this] at hb
          exact absurd hb (lt_irrefl _)
      · rintro ⟨hjt, hz', ha, hb⟩
        exact ⟨hjt, hz', ha, by linarith [hxin'.1]⟩
    · refine isStrandWord_of_levelJets_eq hsR (Set.ext fun jt => ⟨?_, ?_⟩)
      · rintro ⟨hjt, hz', ha, hb⟩
        rcases lt_or_ge (x + δ) jt.1.1 with h | h
        · exact ⟨hjt, hz', h, hb⟩
        · have := hmid2 jt hjt hz' ⟨by linarith [hxin'.1], h⟩
          rw [this] at ha
          exact absurd ha (lt_irrefl _)
      · rintro ⟨hjt, hz', ha, hb⟩
        exact ⟨hjt, hz', by linarith [hxin'.2], hb⟩
  · obtain ⟨j₁, hj₁, j₂, hj₂, hd₁, hd₂, hz₁, hz₂, hlt, hne₁, hne₂, hb₁, hb₂, hall⟩ := hT2 hzζ
    rw [← hsd] at hb₁ hb₂
    have hmidset : ∀ jt, jt ∈ (G p.1).levelJets (x - δ) (x + δ) p.2 ↔ jt = j₁ ∨ jt = j₂ := by
      intro jt
      constructor
      · rintro ⟨hjt, hz', ha, hb⟩
        exact hall jt hjt (hstr jt hjt hz' ha.le hb.le) hz'
      · rintro (rfl | rfl)
        · exact ⟨hj₁, hz₁, (hball _ hd₁).1.1, (hball _ hd₁).1.2⟩
        · exact ⟨hj₂, hz₂, (hball _ hd₂).1.1, (hball _ hd₂).1.2⟩
    refine ⟨hclear', ?_⟩
    rw [← hb₂, ← hb₁]
    exact hsL.append ((isStrandWord_pair hmidset hlt hne₁ hne₂).append hsR (by linarith)
      (by linarith) fun jt hjt hz' => (hclR jt hjt hz').1) (by linarith) (by linarith)
      fun jt hjt hz' => (hclL jt hjt hz').2
  · have hnone : ∀ jt, jt ∉ (G p.1).levelJets (x - δ) (x + δ) p.2 := by
      rintro jt ⟨hjt, hz', ha, hb⟩
      exact hT3 hzζ jt hjt (hstr jt hjt hz' ha.le hb.le) hz'
    refine ⟨hclear', ?_⟩
    have := hsL.append ((isStrandWord_nil hnone).append hsR (by linarith) (by linarith)
      fun jt hjt hz' => (hclR jt hjt hz').1) (by linarith) (by linarith)
      fun jt hjt hz' => (hclL jt hjt hz').2
    simpa using this

/-- **A layer with a maximum persists.**  The case of `TangleB.IsLayerAt.exists_eventually` in
which the node of the layer is a maximum of the height. -/
theorem IsLayerAt.exists_eventually_of_cap (hG : IsSmoothFamily G) {e x₀ x₁ z₀ : ℝ}
    {s : Slab RibbonCat.sig} (h : (G e).IsLayerAt x₀ x₁ z₀ s)
    (hz : 0 < z₀ ∧ z₀ < (G e).height) {s' : Bool} (hg : s.gen = .cap s') :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = z₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀),
      (p.2 = ζ p.1 → (G p.1).IsLayerAt x₀ x₁ p.2 s) ∧
      (p.2 < ζ p.1 → (G p.1).IsLevelWord x₀ x₁ p.2 s.src) ∧
      (ζ p.1 < p.2 → (G p.1).IsLevelWord x₀ x₁ p.2 s.tgt) := by
  obtain ⟨hclear, x, hx₀, hx₁, hnode, hleft, hright⟩ := h
  rw [hg] at hnode
  obtain ⟨ζ, hζc, hζe, hev⟩ :=
    IsTurn.exists_eventually hG hclear hx₀ hx₁ (top := true) hnode hleft hright hz
  have hsrc : s.src = s.left ++ ([!s', s'] ++ s.right) := by
    rw [Slab.src, hg]
    rfl
  have htgt : s.tgt = s.left ++ s.right := by
    rw [Slab.tgt, hg]
    rfl
  refine ⟨ζ, hζc, hζe, ?_⟩
  filter_upwards [hev] with p hp
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨fun hzζ => ?_, fun hzζ => ?_, fun hzζ => ?_⟩
  · obtain ⟨hcl, x', hx0', hx1', hturn, hl, hr⟩ := h1 hzζ
    exact ⟨hcl, x', hx0', hx1', by rw [hg]; exact hturn, hl, hr⟩
  · rw [hsrc]
    have := h2 (by simpa using hzζ)
    simpa using this
  · rw [htgt]
    exact h3 (by simpa using hzζ)

/-- **A layer with a minimum persists.**  The case of `TangleB.IsLayerAt.exists_eventually` in
which the node of the layer is a minimum of the height. -/
theorem IsLayerAt.exists_eventually_of_cup (hG : IsSmoothFamily G) {e x₀ x₁ z₀ : ℝ}
    {s : Slab RibbonCat.sig} (h : (G e).IsLayerAt x₀ x₁ z₀ s)
    (hz : 0 < z₀ ∧ z₀ < (G e).height) {s' : Bool} (hg : s.gen = .cup s') :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = z₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀),
      (p.2 = ζ p.1 → (G p.1).IsLayerAt x₀ x₁ p.2 s) ∧
      (p.2 < ζ p.1 → (G p.1).IsLevelWord x₀ x₁ p.2 s.src) ∧
      (ζ p.1 < p.2 → (G p.1).IsLevelWord x₀ x₁ p.2 s.tgt) := by
  obtain ⟨hclear, x, hx₀, hx₁, hnode, hleft, hright⟩ := h
  rw [hg] at hnode
  obtain ⟨ζ, hζc, hζe, hev⟩ :=
    IsTurn.exists_eventually hG hclear hx₀ hx₁ (top := false) hnode hleft hright hz
  have hsrc : s.src = s.left ++ s.right := by
    rw [Slab.src, hg]
    rfl
  have htgt : s.tgt = s.left ++ ([s', !s'] ++ s.right) := by
    rw [Slab.tgt, hg]
    rfl
  refine ⟨ζ, hζc, hζe, ?_⟩
  filter_upwards [hev] with p hp
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨fun hzζ => ?_, fun hzζ => ?_, fun hzζ => ?_⟩
  · obtain ⟨hcl, x', hx0', hx1', hturn, hl, hr⟩ := h1 hzζ
    exact ⟨hcl, x', hx0', hx1', by rw [hg]; exact hturn, hl, hr⟩
  · rw [hsrc]
    exact h3 (by simpa using hzζ)
  · rw [htgt]
    have := h2 (by simpa using hzζ)
    simpa using this

/-- **A layer persists.**  Let the level `z₀` of `G e`, strictly between the faces of the box,
carry in the window from `x₀` to `x₁` exactly one node and read as the slab `s`. Then the node
moves continuously: there is a height `ζ u`, continuous at `e` with `ζ e = z₀`, such that for
`(u, z)` near `(e, z₀)` the level `z` of `G u` reads as the same slab if `z = ζ u`, is regular
and reads as the source of `s` if `z < ζ u`, and is regular and reads as the target of `s` if
`z > ζ u`. -/
theorem IsLayerAt.exists_eventually (hG : IsSmoothFamily G) {e x₀ x₁ z₀ : ℝ}
    {s : Slab RibbonCat.sig} (h : (G e).IsLayerAt x₀ x₁ z₀ s)
    (hz : 0 < z₀ ∧ z₀ < (G e).height) :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = z₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀),
      (p.2 = ζ p.1 → (G p.1).IsLayerAt x₀ x₁ p.2 s) ∧
      (p.2 < ζ p.1 → (G p.1).IsLevelWord x₀ x₁ p.2 s.src) ∧
      (ζ p.1 < p.2 → (G p.1).IsLevelWord x₀ x₁ p.2 s.tgt) := by
  rcases hgen : s.gen with g | s' | s'
  · exact IsLayerAt.exists_eventually_of_box hG h hz hgen
  · exact IsLayerAt.exists_eventually_of_cup hG h hz hgen
  · exact IsLayerAt.exists_eventually_of_cap hG h hz hgen

end Layer

end TangleB
