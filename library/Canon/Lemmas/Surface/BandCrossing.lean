/-
A path which crosses the core of a band passes from one side of the core to the other.
-/
import Canon.Lemmas.Skein.Cut.StraightDefs
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# Crossing the core of a band

Let `τ` be a band of a surface, `β = τ (·, 0)` its centre line, and `c` a subset of the surface
which `β` crosses at the parameter `s₀` (`Skein.IsCrossingAtB`: a local equation of `c` changes
its sign along `β`).  Let `w` be a path which parametrises `c` near the point `β s₀ = w u₀` and
meets `β` only there.  Then `w` passes from one side of `β` to the other at `u₀`: near `u₀` it
lifts to the coordinates of the band, and the height of the lift is positive before `u₀` and
negative after it, or the other way round (`exists_lift_of_isCrossingAtB`).

The band is a local homeomorphism, so the lift exists and its height vanishes only at `u₀`;
hence the sign of the height is constant on each side of `u₀`.  The level curves `τ (·, ± η)`
cross `c` near the point, by the intermediate value theorem for the local equation, in points
of `w`; so both signs occur.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Surface.AnnulusExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {τ : ℝ × ℝ → S}

/-- A band of a surface is a local diffeomorphism at the points of its strip. -/
theorem isLocalDiffeomorphAt_band (hE : Module.finrank ℝ E = 2)
    (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) {s t : ℝ} (ht : |t| ≤ 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ τ (s, t) := by
  have hinj := hτ.2.2.1 0 s t ht
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_self, hE]
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I τ (s, t)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : _ →ₗ[ℝ] _)) hdim).1 hinj
  exact isLocalDiffeomorphAt_of_isInteriorPoint (hτ.1 0)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ))) ⟨hinj, hsurj⟩

/-- **A path across the core of a band changes sides.**  Let the centre line of the band `τ`
cross the set `c` at the parameter `s₀`, and let `w` be a path through the point
`w u₀ = τ (s₀, 0)`, continuous near `u₀`, through which all points of `c` near this point pass
at parameters near `u₀`, and which meets the centre line near `u₀` only at `u₀`.  Then on a
segment round `u₀` the path lifts to a path `q` in the coordinates of the band, and the height
of `q` has one sign before `u₀` and the other sign after it. -/
theorem exists_lift_of_isCrossingAtB (hE : Module.finrank ℝ E = 2)
    (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) {c : Set S} {s₀ : ℝ}
    (hcr : Skein.IsCrossingAtB c (fun s => τ (s, 0)) s₀) {w : ℝ → S} {u₀ : ℝ}
    (hw : ∀ᶠ u in 𝓝 u₀, ContinuousAt w u) (h0 : w u₀ = τ (s₀, 0))
    (hcw : ∀ δ > 0, ∃ N ∈ 𝓝 (w u₀), ∀ z ∈ c ∩ N, ∃ u, |u - u₀| < δ ∧ w u = z)
    (hone : ∀ᶠ u in 𝓝 u₀, ∀ s, w u = τ (s, 0) → u = u₀) :
    ∃ δ > 0, ∃ q : ℝ → ℝ × ℝ, ContinuousOn q (Icc (u₀ - δ) (u₀ + δ)) ∧ q u₀ = (s₀, 0) ∧
      (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), w u = τ (q u) ∧ |(q u).2| < 1) ∧
      ∃ d : ℝ, (d = 1 ∨ d = -1) ∧
        ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), u ≠ u₀ → 0 < d * (q u).2 * (u - u₀) := by
  obtain ⟨Φ, hΦs, hΦ⟩ := isLocalDiffeomorphAt_band hE hτ (s := s₀) (t := 0) (by simp)
  set ψ : S → ℝ × ℝ := fun z => Φ.toPartialEquiv.symm z with hψ
  have hinvc : ContinuousOn ψ Φ.target := Φ.contMDiffOn_invFun.continuousOn
  have hleft : ∀ p ∈ Φ.source, ψ (τ p) = p := fun p hp =>
    (congrArg ψ (hΦ hp)).trans (Φ.toPartialEquiv.left_inv hp)
  have hright : ∀ z ∈ Φ.target, τ (ψ z) = z := fun z hz =>
    (hΦ (Φ.toPartialEquiv.map_target hz)).trans (Φ.toPartialEquiv.right_inv hz)
  -- the lift of the path
  set q : ℝ → ℝ × ℝ := fun u => ψ (w u) with hq
  have hwt : w u₀ ∈ Φ.target := by
    rw [h0, hΦ hΦs]
    exact Φ.toPartialEquiv.map_source hΦs
  have hq0 : q u₀ = (s₀, 0) := by
    simp only [hq]
    rw [h0]
    exact hleft _ hΦs
  have hwc : ContinuousAt w u₀ := hw.self_of_nhds
  have hqc : ContinuousAt q u₀ :=
    ContinuousAt.comp (hinvc.continuousAt (Φ.open_target.mem_nhds hwt)) hwc
  have hev1 : ∀ᶠ u in 𝓝 u₀, w u ∈ Φ.target := hwc (Φ.open_target.mem_nhds hwt)
  have hev2 : ∀ᶠ u in 𝓝 u₀, |(q u).2| < 1 := by
    have h1 : ContinuousAt (fun u => |(q u).2|) u₀ :=
      continuous_abs.continuousAt.comp (continuous_snd.continuousAt.comp hqc)
    have h2 : |(q u₀).2| < 1 := by rw [hq0]; simp
    exact h1.eventually_lt continuousAt_const h2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hw.and (hev1.and (hev2.and hone)))
  have hδ : 0 < r / 2 := half_pos hr
  have hwin : ∀ u ∈ Icc (u₀ - r / 2) (u₀ + r / 2), ContinuousAt w u ∧ w u ∈ Φ.target ∧
      |(q u).2| < 1 ∧ ∀ s, w u = τ (s, 0) → u = u₀ := fun u hu =>
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have hqcont : ContinuousOn q (Icc (u₀ - r / 2) (u₀ + r / 2)) := fun u hu =>
    (ContinuousAt.comp (hinvc.continuousAt (Φ.open_target.mem_nhds (hwin u hu).2.1))
      (hwin u hu).1).continuousWithinAt
  have hlift : ∀ u ∈ Icc (u₀ - r / 2) (u₀ + r / 2), w u = τ (q u) := fun u hu =>
    (hright _ (hwin u hu).2.1).symm
  -- the height vanishes only at `u₀`
  have hzero : ∀ u ∈ Icc (u₀ - r / 2) (u₀ + r / 2), (q u).2 = 0 → u = u₀ := fun u hu h => by
    refine (hwin u hu).2.2.2 (q u).1 ?_
    rw [hlift u hu]
    exact congrArg τ (Prod.ext rfl h)
  have hhc : ContinuousOn (fun u => (q u).2) (Icc (u₀ - r / 2) (u₀ + r / 2)) :=
    continuous_snd.comp_continuousOn hqcont
  -- the sign of the height is constant on each side
  have hsame : ∀ u₁ ∈ Icc (u₀ - r / 2) (u₀ + r / 2), ∀ u₂ ∈ Icc (u₀ - r / 2) (u₀ + r / 2),
      u₁ ≤ u₂ → u₀ ∉ Icc u₁ u₂ → 0 < (q u₁).2 * (q u₂).2 := by
    intro u₁ hu₁ u₂ hu₂ h12 hu₀
    have hsub : Icc u₁ u₂ ⊆ Icc (u₀ - r / 2) (u₀ + r / 2) := Icc_subset_Icc hu₁.1 hu₂.2
    have hne : ∀ u ∈ Icc u₁ u₂, (q u).2 ≠ 0 := fun u hu h =>
      hu₀ (hzero u (hsub hu) h ▸ hu)
    have h1 := hne u₁ (left_mem_Icc.2 h12)
    have h2 := hne u₂ (right_mem_Icc.2 h12)
    by_contra hcon
    have hcon' : (q u₁).2 * (q u₂).2 < 0 :=
      lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero h1 h2)
    rcases mul_neg_iff.1 hcon' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨u, hu, h⟩ := intermediate_value_Icc' h12 (hhc.mono hsub) ⟨hb.le, ha.le⟩
      exact hne u hu h
    · obtain ⟨u, hu, h⟩ := intermediate_value_Icc h12 (hhc.mono hsub) ⟨ha.le, hb.le⟩
      exact hne u hu h
  -- both signs occur
  have hkey : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∃ u ∈ Icc (u₀ - r / 2) (u₀ + r / 2), 0 < σ * (q u).2 := by
    intro σ hσ
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    obtain ⟨U, hU, φ, hφ, hc, hsign⟩ := hcr
    obtain ⟨N, hN, hNc⟩ := hcw (r / 2) hδ
    rw [h0] at hN
    -- a box round the crossing point on which everything is defined
    have hτc : Continuous τ := (hτ.1 0).continuous
    have hG : Φ.source ∩ τ ⁻¹' (interior U ∩ interior N) ∈ 𝓝 ((s₀, 0) : ℝ × ℝ) :=
      inter_mem (Φ.open_source.mem_nhds hΦs)
        (hτc.continuousAt.preimage_mem_nhds
          (inter_mem (interior_mem_nhds.2 hU) (interior_mem_nhds.2 hN)))
    obtain ⟨ε, hε, hεG⟩ := Metric.mem_nhds_iff.1 hG
    have hbox : ∀ s t : ℝ, |s - s₀| < ε → |t| < ε →
        (s, t) ∈ Φ.source ∩ τ ⁻¹' (interior U ∩ interior N) := fun s t hs ht =>
      hεG (by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt hs ht)
    have hgc : ∀ s t : ℝ, |s - s₀| < ε → |t| < ε →
        ContinuousAt (fun p : ℝ × ℝ => φ (τ p)) (s, t) := fun s t hs ht =>
      ContinuousAt.comp
        (hφ.continuousAt (mem_of_superset (isOpen_interior.mem_nhds (hbox s t hs ht).2.1)
          interior_subset)) hτc.continuousAt
    -- two points of the centre line on the two sides of `c`
    have hpts : ∃ s₁ s₂ : ℝ, |s₁ - s₀| < ε ∧ |s₂ - s₀| < ε ∧ s₁ < s₂ ∧
        φ (τ (s₁, 0)) * φ (τ (s₂, 0)) < 0 := by
      have hl : Ioo (s₀ - ε) s₀ ∈ 𝓝[<] s₀ := Ioo_mem_nhdsLT (by linarith)
      have hg : Ioo s₀ (s₀ + ε) ∈ 𝓝[>] s₀ := Ioo_mem_nhdsGT (by linarith)
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨s₁, hs₁, hs₁'⟩ := (h1.and hl).exists
        obtain ⟨s₂, hs₂, hs₂'⟩ := (h2.and hg).exists
        exact ⟨s₁, s₂, by rw [abs_lt]; constructor <;> linarith [hs₁'.1, hs₁'.2],
          by rw [abs_lt]; constructor <;> linarith [hs₂'.1, hs₂'.2],
          by linarith [hs₁'.2, hs₂'.1], mul_neg_of_neg_of_pos hs₁ hs₂⟩
      · obtain ⟨s₁, hs₁, hs₁'⟩ := (h1.and hl).exists
        obtain ⟨s₂, hs₂, hs₂'⟩ := (h2.and hg).exists
        exact ⟨s₁, s₂, by rw [abs_lt]; constructor <;> linarith [hs₁'.1, hs₁'.2],
          by rw [abs_lt]; constructor <;> linarith [hs₂'.1, hs₂'.2],
          by linarith [hs₁'.2, hs₂'.1], mul_neg_of_pos_of_neg hs₁ hs₂⟩
    obtain ⟨s₁, s₂, hs₁, hs₂, h12, hprod⟩ := hpts
    -- a level on which the two points are still on the two sides
    have hlev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε ∧ φ (τ (s₁, t)) * φ (τ (s₂, t)) < 0 := by
      have h1 : ContinuousAt (fun t : ℝ => φ (τ (s₁, t))) 0 :=
        ContinuousAt.comp (f := fun t : ℝ => (s₁, t)) (hgc s₁ 0 hs₁ (by simpa using hε))
          (by fun_prop)
      have h2 : ContinuousAt (fun t : ℝ => φ (τ (s₂, t))) 0 :=
        ContinuousAt.comp (f := fun t : ℝ => (s₂, t)) (hgc s₂ 0 hs₂ (by simpa using hε))
          (by fun_prop)
      have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
      exact h3.and ((h1.mul h2).eventually_lt continuousAt_const hprod)
    obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 hlev
    have hηh : |σ * (η / 2)| < η := by
      rw [abs_mul, hσa, one_mul, abs_of_pos (half_pos hη)]
      exact half_lt_self hη
    obtain ⟨htε, hprod'⟩ := hηball (y := σ * (η / 2)) (by rw [Real.dist_eq, sub_zero]; exact hηh)
    -- the level crosses `c`
    have hseg : ∀ s ∈ Icc s₁ s₂, |s - s₀| < ε := fun s hs => by
      rw [abs_lt] at hs₁ hs₂ ⊢
      constructor <;> linarith [hs.1, hs.2]
    have hlc : ContinuousOn (fun s : ℝ => φ (τ (s, σ * (η / 2)))) (Icc s₁ s₂) := fun s hs =>
      (ContinuousAt.comp (f := fun s : ℝ => (s, σ * (η / 2))) (hgc s _ (hseg s hs) htε)
        (by fun_prop)).continuousWithinAt
    have hzero' : ∃ s ∈ Icc s₁ s₂, φ (τ (s, σ * (η / 2))) = 0 := by
      rcases mul_neg_iff.1 hprod' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact intermediate_value_Icc' h12.le hlc ⟨hb.le, ha.le⟩
      · exact intermediate_value_Icc h12.le hlc ⟨ha.le, hb.le⟩
    obtain ⟨s, hs, hφ0⟩ := hzero'
    have hb := hbox s (σ * (η / 2)) (hseg s hs) htε
    have hzc : τ (s, σ * (η / 2)) ∈ c ∩ N := by
      have h1 : τ (s, σ * (η / 2)) ∈ c ∩ U := by
        rw [hc]
        exact ⟨interior_subset hb.2.1, hφ0⟩
      exact ⟨h1.1, interior_subset hb.2.2⟩
    obtain ⟨u, hu, hwu⟩ := hNc _ hzc
    have hu' : u ∈ Icc (u₀ - r / 2) (u₀ + r / 2) := by
      rw [abs_lt] at hu
      constructor <;> linarith [hu.1, hu.2]
    refine ⟨u, hu', ?_⟩
    have hqu : q u = (s, σ * (η / 2)) := by
      simp only [hq]
      rw [hwu]
      exact hleft _ hb.1
    rw [hqu]
    change 0 < σ * (σ * (η / 2))
    rw [← mul_assoc, hσ2, one_mul]
    exact half_pos hη
  -- the signs at the two ends of the segment
  have hL : u₀ - r / 2 ∈ Icc (u₀ - r / 2) (u₀ + r / 2) := ⟨le_rfl, by linarith⟩
  have hR : u₀ + r / 2 ∈ Icc (u₀ - r / 2) (u₀ + r / 2) := ⟨by linarith, le_rfl⟩
  have hleftside : ∀ u ∈ Icc (u₀ - r / 2) (u₀ + r / 2), u < u₀ →
      0 < (q (u₀ - r / 2)).2 * (q u).2 := fun u hu hlt =>
    hsame _ hL u hu hu.1 fun h => not_le.2 hlt h.2
  have hrightside : ∀ u ∈ Icc (u₀ - r / 2) (u₀ + r / 2), u₀ < u →
      0 < (q u).2 * (q (u₀ + r / 2)).2 := fun u hu hlt =>
    hsame u hu _ hR hu.2 fun h => not_le.2 hlt h.1
  have hLne : (q (u₀ - r / 2)).2 ≠ 0 := fun h => by
    have := hzero _ hL h
    linarith
  have hRne : (q (u₀ + r / 2)).2 ≠ 0 := fun h => by
    have := hzero _ hR h
    linarith
  have hopp : (q (u₀ - r / 2)).2 * (q (u₀ + r / 2)).2 < 0 := by
    by_contra hcon
    have hpos : 0 < (q (u₀ - r / 2)).2 * (q (u₀ + r / 2)).2 :=
      lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero hLne hRne).symm
    -- the height has the sign of its value at the left end on the whole segment
    have hall : ∀ u ∈ Icc (u₀ - r / 2) (u₀ + r / 2), 0 ≤ (q (u₀ - r / 2)).2 * (q u).2 := by
      intro u hu
      rcases lt_trichotomy u u₀ with h | h | h
      · exact (hleftside u hu h).le
      · rw [h, hq0, mul_zero]
      · have h1 := hrightside u hu h
        have h2 : 0 < ((q (u₀ - r / 2)).2 * (q u).2) *
            ((q (u₀ + r / 2)).2 * (q (u₀ + r / 2)).2) := by
          nlinarith
        have h3 : 0 < (q (u₀ + r / 2)).2 * (q (u₀ + r / 2)).2 := mul_self_pos.2 hRne
        exact (pos_of_mul_pos_left h2 h3.le).le
    rcases lt_or_gt_of_ne hLne with hneg | hpos'
    · obtain ⟨u, hu, h⟩ := hkey 1 (Or.inl rfl)
      have := hall u hu
      nlinarith
    · obtain ⟨u, hu, h⟩ := hkey (-1) (Or.inr rfl)
      have := hall u hu
      nlinarith
  refine ⟨r / 2, hδ, q, hqcont, hq0, fun u hu => ⟨hlift u hu, (hwin u hu).2.2.1⟩, ?_⟩
  rcases lt_or_gt_of_ne hRne with hneg | hpos
  · -- negative after `u₀`, positive before
    have hLpos : 0 < (q (u₀ - r / 2)).2 := by nlinarith
    refine ⟨-1, Or.inr rfl, fun u hu hne => ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hleftside u hu h
      have h2 : 0 < (q u).2 := pos_of_mul_pos_right h1 hLpos.le
      nlinarith
    · have h1 := hrightside u hu h
      have h2 : (q u).2 < 0 := by nlinarith
      nlinarith
  · have hLneg : (q (u₀ - r / 2)).2 < 0 := by nlinarith
    refine ⟨1, Or.inl rfl, fun u hu hne => ?_⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hleftside u hu h
      have h2 : (q u).2 < 0 := by nlinarith
      nlinarith
    · have h1 := hrightside u hu h
      have h2 : 0 < (q u).2 := pos_of_mul_pos_left h1 hpos.le
      nlinarith

/-- **A side across the core of a band changes sides.**  The form of
`exists_lift_of_isCrossingAtB` for a path `w` which is continuous on a segment `[a, b]`, covers
the set `c` there and meets the centre line only at the parameter `u₀` in the open segment: a
compact piece of the path off `u₀` stays away from the point `w u₀`, so the points of `c` near
this point are passed at parameters near `u₀`. -/
theorem exists_lift_of_isCrossingAtB_of_subset_image [T2Space S] (hE : Module.finrank ℝ E = 2)
    (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) {c : Set S} {s₀ : ℝ}
    (hcr : Skein.IsCrossingAtB c (fun s => τ (s, 0)) s₀) {w : ℝ → S} {a b u₀ : ℝ}
    (hu₀ : u₀ ∈ Ioo a b) (hw : ContinuousOn w (Icc a b)) (h0 : w u₀ = τ (s₀, 0))
    (hc : c ⊆ w '' Icc a b) (hone : ∀ u ∈ Icc a b, ∀ s, w u = τ (s, 0) → u = u₀) :
    ∃ δ > 0, Icc (u₀ - δ) (u₀ + δ) ⊆ Ioo a b ∧ ∃ q : ℝ → ℝ × ℝ,
      ContinuousOn q (Icc (u₀ - δ) (u₀ + δ)) ∧ q u₀ = (s₀, 0) ∧
      (∀ u ∈ Icc (u₀ - δ) (u₀ + δ), w u = τ (q u) ∧ |(q u).2| < 1) ∧
      ∃ d : ℝ, (d = 1 ∨ d = -1) ∧
        ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), u ≠ u₀ → 0 < d * (q u).2 * (u - u₀) := by
  have hev : ∀ᶠ u in 𝓝 u₀, u ∈ Ioo a b := isOpen_Ioo.mem_nhds hu₀
  have hw' : ∀ᶠ u in 𝓝 u₀, ContinuousAt w u :=
    hev.mono fun u hu => hw.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hone' : ∀ᶠ u in 𝓝 u₀, ∀ s, w u = τ (s, 0) → u = u₀ :=
    hev.mono fun u hu => hone u (Ioo_subset_Icc_self hu)
  have hcw : ∀ δ > 0, ∃ N ∈ 𝓝 (w u₀), ∀ z ∈ c ∩ N, ∃ u, |u - u₀| < δ ∧ w u = z := by
    intro δ hδ
    have hKc : IsCompact (Icc a b \ Ioo (u₀ - δ) (u₀ + δ)) := isCompact_Icc.diff isOpen_Ioo
    have hKim : IsClosed (w '' (Icc a b \ Ioo (u₀ - δ) (u₀ + δ))) :=
      (hKc.image_of_continuousOn (hw.mono sdiff_subset)).isClosed
    have hnot : w u₀ ∉ w '' (Icc a b \ Ioo (u₀ - δ) (u₀ + δ)) := by
      rintro ⟨u, hu, huw⟩
      have h1 := hone u hu.1 s₀ (huw.trans h0)
      exact hu.2 (h1 ▸ ⟨by linarith, by linarith⟩)
    refine ⟨(w '' (Icc a b \ Ioo (u₀ - δ) (u₀ + δ)))ᶜ, hKim.isOpen_compl.mem_nhds hnot,
      fun z hz => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hc hz.1
    have huK : u ∈ Ioo (u₀ - δ) (u₀ + δ) := by
      by_contra h
      exact hz.2 ⟨u, ⟨hu, h⟩, rfl⟩
    exact ⟨u, by rw [abs_lt]; constructor <;> linarith [huK.1, huK.2], rfl⟩
  obtain ⟨δ, hδ, q, hqc, hq0, hlift, d, hd, hsign⟩ :=
    exists_lift_of_isCrossingAtB hE hτ hcr hw' h0 hcw hone'
  have h1 : 0 < min (u₀ - a) (b - u₀) := lt_min (by linarith [hu₀.1]) (by linarith [hu₀.2])
  have h2 := min_le_left δ (min (u₀ - a) (b - u₀) / 2)
  have h3 := min_le_right δ (min (u₀ - a) (b - u₀) / 2)
  have h4 := min_le_left (u₀ - a) (b - u₀)
  have h5 := min_le_right (u₀ - a) (b - u₀)
  have hsub : Icc (u₀ - min δ (min (u₀ - a) (b - u₀) / 2))
      (u₀ + min δ (min (u₀ - a) (b - u₀) / 2)) ⊆ Icc (u₀ - δ) (u₀ + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨min δ (min (u₀ - a) (b - u₀) / 2), lt_min hδ (half_pos h1), fun u hu => ?_, q,
    hqc.mono hsub, hq0, fun u hu => hlift u (hsub hu), d, hd, fun u hu => hsign u (hsub hu)⟩
  constructor <;> linarith [hu.1, hu.2]

end Surface.AnnulusExtension
