/-
The sweep of the cabling annulus through the genus two levels.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Circles
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.CrossingFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Levels
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Setting
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Splitting
import Canon.Topology.IsotopyClasses

/-!
# The curve of the sweep

An annulus in a closed manifold has its rims below an interval of regular levels of a height,
each of which splits the complement of a set below the interval as a compression body and a
handlebody of genus two. If at the bottom the annulus misses an essential loop null below, at the
top one null above, and it is nowhere pushed below a level keeping an arc across, then some
circle about its hole goes by an isotopy of the manifold onto an embedded loop of a level that is
homotopic below to a rim and misses an essential one null above. The first loop is there a proper
power of a primitive element.

## Main results

* `Manifold3.SeifertIsotopy.exists_loop_homotopic_rim_off_null`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Metric Surface FundamentalGroup
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A time of a band flow is isotopic to the identity. -/
theorem exists_homeomorph_flow {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M}
    {t δ : ℝ} (hΘ : Thin.IsBandFlow h Θ t δ) (r : ℝ) :
    ∃ Φ : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ Φ 1 ∧ ∀ x, Φ x = Θ r x := by
  have hc : ∀ r, Continuous (Θ r) := fun r =>
    hΘ.continuous.comp (continuous_const.prodMk continuous_id)
  let φ : ℝ → M ≃ₜ M := fun r =>
    ⟨⟨Θ r, Θ (-r), fun x => by rw [← hΘ.map_add, neg_add_cancel, hΘ.map_zero],
      fun x => by rw [← hΘ.map_add, add_neg_cancel, hΘ.map_zero]⟩, hc r, hc (-r)⟩
  refine ⟨φ r, (Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => Θ (r * p.1) p.2,
    hΘ.continuous.comp (by fun_prop : Continuous fun p : unitInterval × M =>
      (r * (p.1 : ℝ), p.2))⟩, fun x => ?_, fun x => ?_,
    fun s => ⟨φ (r * s), Subgroup.mem_top _, fun x => rfl⟩⟩).symm, fun x => rfl⟩
  · simp [hΘ.map_zero]
  · simp [φ]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The closed annulus of the sweep. -/
abbrev sweepAnnulus : Set ℂ :=
  closedBall (0 : ℂ) 2 \ ball 0 1

/-- A circle of the annulus at the level `t`. -/
def IsLevelCircle (h : M → ℝ) (a : ℂ → M) (t : ℝ) (C : Set ℂ) : Prop :=
  Jordan.IsJordanCurve C ∧ C ⊆ ball 0 2 \ closedBall 0 1 ∧ ∀ z ∈ C, h (a z) = t

/-- **The loop of the sweep.** -/
theorem exists_loop_homotopic_rim_off_null {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {a : ℂ → M} {U : Set ℂ} (hU : IsOpen U) (hAU : sweepAnnulus ⊆ U)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a U) (hinj : InjOn a sweepAnnulus)
    {K : Set M} (hK : IsClosed K)
    (haK : ∀ z ∈ sweepAnnulus, a z ∉ K) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    (hKlow : ∀ x ∈ K, h x < t₀) (hrims : ∀ z ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2, h (a z) < t₀)
    (hreg : ∀ x, h x ∈ Icc t₀ t₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hcross : ∀ s ∈ Icc t₀ t₁, ∃ F : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ x ∈ a '' sweepAnnulus, F x = 0) ∧ ∀ x ∈ a '' sweepAnnulus, h x = s → ∀ c : ℝ, c ≤ 0 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ c • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x)
    (hD : ∀ u ∈ Icc t₀ t₁, Nonempty (SplitGroups {x | h x = u} ({x | h x ≤ u} \ K)
      {x | u ≤ h x} fun ζ => a ζ))
    (ht₀ : t₀ ∈ annulusRegular (h ∘ a)) (ht₁ : t₁ ∈ annulusRegular (h ∘ a))
    {d : C(Circle, {x | h x = t₀})} (hd : Injective d) (hdn : ¬d.Nullhomotopic)
    (hdlo : IsNullIn ({x | h x ≤ t₀} \ K) d) (hdA : ∀ ζ, (d ζ : M) ∉ a '' sweepAnnulus)
    {m : C(Circle, {x | h x = t₁})} (hm : Injective m) (hmn : ¬m.Nullhomotopic)
    (hmhi : IsNullIn {x | t₁ ≤ h x} m) (hmA : ∀ ζ, (m ζ : M) ∉ a '' sweepAnnulus)
    (hspan : ∀ t ∈ Icc t₀ t₁, IsNotSpanned ({x | h x ≤ t} \ K) a) :
    ∃ u ∈ Icc t₀ t₁, ∃ (δ : C(Circle, ℂ)) (Φ : M ≃ₜ M) (γ b : C(Circle, {x | h x = u})),
      Injective δ ∧ closedBall (0 : ℂ) 1 ⊆ Jordan.inside (range δ) ∧
      range δ ⊆ ball 0 2 \ closedBall 0 1 ∧ Homeomorph.IsotopicThrough ⊤ Φ 1 ∧
      (∀ ζ, (γ ζ : M) = Φ (a (δ ζ))) ∧ Injective γ ∧ Injective b ∧
      Disjoint (range b) (range γ) ∧ ¬ b.Nullhomotopic ∧ IsNullIn {x | u ≤ h x} b ∧
      IsHomotopicIn ({x | h x ≤ u} \ K) (fun ζ => a ζ) γ ∧
      ∀ D : SplitGroups {x | h x = u} ({x | h x ≤ u} \ K) {x | u ≤ h x} fun ζ => a ζ,
        ∃ g, RepresentsLoop g γ ∧ ∃ (φ : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2)) (i : Fin 2)
          (k : ℤ) (v : FreeGroup (Fin 2)),
          2 ≤ k.natAbs ∧ D.fF g = v⁻¹ * φ (.of i) ^ k * v := by
  have hac : ContinuousOn a sweepAnnulus := ha.continuousOn.mono hAU
  have hgs : ContDiffOn ℝ ∞ (h ∘ a) U :=
    contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn ha)
  have hA : IsCompact (a '' sweepAnnulus) :=
    ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn hac
  have hsph : sphere (0 : ℂ) 1 ∪ sphere 0 2 ⊆ sweepAnnulus := by
    rintro z (hz | hz) <;> rw [mem_sphere] at hz <;>
      exact ⟨mem_closedBall.2 (by linarith), fun hz' => by linarith [mem_ball.1 hz']⟩
  have hcirc : ∀ ζ : Circle, (ζ : ℂ) ∈ sphere (0 : ℂ) 1 ∪ sphere 0 2 := fun ζ =>
    Or.inl (mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ))
  -- a margin above the set and the rims
  set L : Set M := K ∪ a '' (sphere (0 : ℂ) 1 ∪ sphere 0 2)
  have hLc : IsCompact L := hK.isCompact.union
    (((isCompact_sphere _ _).union (isCompact_sphere _ _)).image_of_continuousOn (hac.mono hsph))
  have hLlow : ∀ x ∈ L, h x < t₀ := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    exacts [hKlow x hx, hrims z hz]
  obtain ⟨η, hη, hLη⟩ : ∃ η > 0, ∀ x ∈ L, h x < t₀ - η := by
    have hne : L.Nonempty := ⟨a ((1 : Circle) : ℂ), Or.inr ⟨_, hcirc 1, rfl⟩⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hLc.exists_isMaxOn hne hh.continuous.continuousOn
    exact ⟨(t₀ - h x₀) / 2, by linarith [hLlow x₀ hx₀],
      fun x hx => by linarith [(isMaxOn_iff.1 hmax x hx), hLlow x₀ hx₀]⟩
  -- related levels
  let P : ℝ → ℝ → Prop := fun t t' => ∃ (u : ℝ) (Θ : ℝ → M → M) (δ : ℝ), u ∈ Icc t₀ t₁ ∧
    Thin.IsBandFlow h Θ u δ ∧ |t - u| ≤ δ / 2 ∧ |t' - u| ≤ δ / 2 ∧
    (∀ x ∈ L, h x < u - δ) ∧
    ∀ x ∈ a '' sweepAnnulus, |h x - u| ≤ δ → ∀ s : ℝ, s ≠ 0 → |h x + s - u| ≤ δ →
        Θ s x ∉ a '' sweepAnnulus
  have hnear : ∀ s ∈ Icc t₀ t₁, ∃ ε > 0, ∀ t ∈ annulusRegular (h ∘ a) ∩ Icc t₀ t₁,
      ∀ t' ∈ annulusRegular (h ∘ a) ∩ Icc t₀ t₁, |t - s| < ε → |t' - s| < ε → P t t' := by
    intro s hs
    obtain ⟨F, hF, hF0, hFd⟩ := hcross s hs
    obtain ⟨Θ, δ₀, hΘ, -, -, honce⟩ := exists_isBandFlow_crossing_once hh hF hA.isClosed hF0
      (fun x hx => hreg x (hx ▸ hs)) hFd
    refine ⟨min δ₀ η / 2, half_pos (lt_min hΘ.pos hη), fun t _ t' _ ht ht' =>
      ⟨s, Θ, min δ₀ η, hs, ⟨lt_min hΘ.pos hη, hΘ.continuous, hΘ.map_zero, hΘ.map_add,
        fun r x h1 h2 => hΘ.height r x (h1.trans (min_le_left _ _)) (h2.trans (min_le_left _ _))⟩,
        ht.le, ht'.le, fun x hx => by linarith [hLη x hx, min_le_right δ₀ η, hs.1],
        fun x hx h1 r hr h2 => honce x hx (h1.trans (min_le_left _ _)) r hr
          (h2.trans (min_le_left _ _))⟩⟩
  -- two circles seen in one level
  have hseen : ∀ (u : ℝ) (Θ : ℝ → M → M) (δ : ℝ) (t t' : ℝ), Thin.IsBandFlow h Θ u δ →
      |t - u| ≤ δ / 2 → |t' - u| ≤ δ / 2 →
      (∀ x ∈ a '' sweepAnnulus, |h x - u| ≤ δ → ∀ s : ℝ, s ≠ 0 → |h x + s - u| ≤ δ →
        Θ s x ∉ a '' sweepAnnulus) →
      ∀ z ∈ sweepAnnulus, ∀ z' ∈ sweepAnnulus, h (a z) = t → Θ (u - t) (a z) = Θ (u - t') (a z') →
        z = z' ∧ t = t' := by
    intro u Θ δ t t' hΘ htu htu' honce z hz z' hz' hzt e
    have hδ := hΘ.pos
    have e' : Θ (t' - t) (a z) = a z' := by
      have := congrArg (Θ (t' - u)) e
      rwa [← hΘ.map_add, ← hΘ.map_add, show t' - u + (u - t) = t' - t by ring,
        show t' - u + (u - t') = 0 by ring, hΘ.map_zero] at this
    rcases eq_or_ne t t' with rfl | hne
    · rw [sub_self, hΘ.map_zero] at e'
      exact ⟨hinj hz hz' e', rfl⟩
    · refine absurd (mem_image_of_mem a hz') (e' ▸ honce _ (mem_image_of_mem a hz) ?_ _
        (sub_ne_zero.2 hne.symm) ?_)
      · rw [hzt]; linarith
      · rw [hzt, show t + (t' - t) - u = t' - u by ring]; linarith
  choose 𝒞 h𝒞f h𝒞J h𝒞d h𝒞in h𝒞cup using fun t : ↥(annulusRegular (h ∘ a) ∩ Icc t₀ t₁) =>
    exists_circles_of_regular hAU hgs t.2.1
      fun z hz => ((hrims z hz).trans_le t.2.2.1).ne
  classical
  let 𝒟 : ℝ → Set (Set ℂ) := fun t =>
    if ht : t ∈ annulusRegular (h ∘ a) ∩ Icc t₀ t₁ then 𝒞 ⟨t, ht⟩ else ∅
  have h𝒟 : ∀ t (ht : t ∈ annulusRegular (h ∘ a) ∩ Icc t₀ t₁), 𝒟 t = 𝒞 ⟨t, ht⟩ :=
    fun t ht => dif_pos ht
  have h𝒟C : ∀ t (ht : t ∈ annulusRegular (h ∘ a) ∩ Icc t₀ t₁), ∀ C ∈ 𝒟 t,
      IsLevelCircle h a t C := fun t ht C hC => by
    rw [h𝒟 t ht] at hC
    exact ⟨h𝒞J _ C hC, h𝒞in _ C hC, fun z hz => ((h𝒞cup _).subset ⟨C, hC, hz⟩).2⟩
  have hin : ∀ z ∈ ball (0 : ℂ) 2 \ closedBall 0 1, z ∈ sweepAnnulus := fun z hz =>
    ⟨ball_subset_closedBall hz.1, fun h' => hz.2 (ball_subset_closedBall h')⟩
  -- strong irreducibility
  have hirr : ∀ t ∈ annulusRegular (h ∘ a) ∩ Icc t₀ t₁,
      ∀ t' ∈ annulusRegular (h ∘ a) ∩ Icc t₀ t₁, P t t' → ∀ C ∈ 𝒟 t, ∀ C' ∈ 𝒟 t',
      ¬Jordan.HasFilling a C {x | h x = t} → Jordan.HasFilling a C ({x | h x ≤ t} \ K) →
      ¬Jordan.HasFilling a C' {x | h x = t'} → Jordan.HasFilling a C' {x | t' ≤ h x} → False := by
    rintro t ht t' ht' ⟨u, Θ, δ, hu, hΘ, htu, htu', hLu, honce⟩ C hC C' hC' hCS hClo hCS' hChi
    obtain ⟨⟨γ₀, hγ₀, hγi, rfl⟩, hCin, hCt⟩ := h𝒟C t ht C hC
    obtain ⟨⟨γ₁, hγ₁, hγi', rfl⟩, hCin', hCt'⟩ := h𝒟C t' ht' C' hC'
    obtain ⟨D⟩ := hD u hu
    obtain ⟨ρ, hρi, hρ, hρS, hρlo, -⟩ := exists_pushed_loop hh.continuous hΘ htu
      (K := K) (fun x hx => hLu x (Or.inl hx)) ⟨γ₀, hγ₀⟩ hγi
      (hac.mono fun z hz => hin z (hCin hz)) (hinj.mono fun z hz => hin z (hCin hz))
      (fun ζ => hCt _ (mem_range_self ζ)) fun ζ => haK _ (hin _ (hCin (mem_range_self ζ)))
    obtain ⟨ρ', hρ'i, hρ', hρ'S, -, hρ'hi⟩ := exists_pushed_loop hh.continuous hΘ htu'
      (K := K) (fun x hx => hLu x (Or.inl hx)) ⟨γ₁, hγ₁⟩ hγi'
      (hac.mono fun z hz => hin z (hCin' hz)) (hinj.mono fun z hz => hin z (hCin' hz))
      (fun ζ => hCt' _ (mem_range_self ζ)) fun ζ => haK _ (hin _ (hCin' (mem_range_self ζ)))
    by_cases hsame : t = t' ∧ range γ₀ = range γ₁
    · obtain ⟨rfl, he⟩ := hsame
      have hpush := (exists_pushed_loop hh.continuous hΘ htu
        (K := K) (fun x hx => hLu x (Or.inl hx)) ⟨γ₁, hγ₁⟩ hγi'
        (hac.mono fun z hz => hin z (hCin' hz)) (hinj.mono fun z hz => hin z (hCin' hz))
        (fun ζ => hCt' _ (mem_range_self ζ))
        fun ζ => haK _ (hin _ (hCin' (mem_range_self ζ))))
      obtain ⟨ρ'', hρ''i, hρ'', hρ''S, hρ''lo, hρ''hi⟩ := hpush
      exact D.false_of_null_both hρ''i (hρ''S hCS') (hρ''lo (he ▸ hClo)) (hρ''hi hChi)
    · refine D.false_of_null_disjoint hρi hρ'i ?_ (hρS hCS) (hρ'S hCS') (hρlo hClo) (hρ'hi hChi)
      refine disjoint_right.2 ?_
      rintro _ ⟨ζ, rfl⟩ ⟨ζ', e⟩
      have e' : Θ (u - t) (a (γ₀ ζ)) = Θ (u - t') (a (γ₁ ζ')) :=
        ((hρ ζ).symm.trans (congrArg Subtype.val e).symm).trans (hρ' ζ')
      obtain ⟨hz, rfl⟩ := hseen u Θ δ t t' hΘ htu htu' honce _ (hin _ (hCin (mem_range_self ζ))) _
        (hin _ (hCin' (mem_range_self ζ'))) (hCt _ (mem_range_self ζ)) e'
      refine hsame ⟨rfl, by_contra fun hne => ?_⟩
      rw [h𝒟 t ht] at hC hC'
      exact (h𝒞d _ hC hC' hne).le_bot ⟨mem_range_self ζ, hz ▸ mem_range_self ζ'⟩
  have hSK : ∀ t ∈ Icc t₀ t₁, {x | h x = t} \ K = {x | h x = t} := fun t ht =>
    sdiff_eq_left.2 (disjoint_left.2 fun x hx hxK =>
      (hKlow x hxK).not_ge (ht.1.trans (hx : h x = t).ge))
  -- a circle seen as a loop of its own level
  have hloop : ∀ (t : ℝ) (δ : C(Circle, ℂ)), Injective δ → (∀ ζ, δ ζ ∈ sweepAnnulus) →
      (∀ ζ, h (a (δ ζ)) = t) → ∃ ρ : C(Circle, {x | h x = t}), Injective ρ ∧
        (∀ ζ, (ρ ζ : M) = a (δ ζ)) ∧
        (¬Jordan.HasFilling a (range δ) {x | h x = t} → ¬ρ.Nullhomotopic) ∧
        ∀ T, Jordan.HasFilling a (range δ) T → IsNullIn T ρ := by
    intro t δ hδ hδA hδt
    refine ⟨⟨fun ζ => ⟨a (δ ζ), hδt ζ⟩, (hac.comp_continuous δ.continuous hδA).subtype_mk _⟩,
      fun x y e => hδ (hinj (hδA x) (hδA y) (congrArg Subtype.val e)), fun ζ => rfl,
      fun hno hnull => hno ((hasFilling_iff_nullhomotopic hδ _ fun ζ => rfl).2 hnull),
      fun T hT σ hσ => (hasFilling_iff_nullhomotopic hδ σ hσ).1 hT⟩
  have hI₀ := left_mem_Icc.2 h01.le
  have hI₁ := right_mem_Icc.2 h01.le
  obtain ⟨t, ht, -, J, hJ, hJin, ⟨F, hFc, hFlo, hFa⟩, hcase⟩ :=
    exists_core_below_null (g := h ∘ a) (R := annulusRegular (h ∘ a) ∩ Icc t₀ t₁) (𝒞 := 𝒟)
      (S := fun t => {x | h x = t} \ K) (lo := fun t => {x | h x ≤ t} \ K)
      (hi := fun t => {x | t ≤ h x}) (P := P) hac (hgs.continuousOn.mono hAU)
      (fun v w hv hvw hw => by
        obtain ⟨r, hr, hrI⟩ := exists_regular_mem_Ioo hU hAU hgs hvw
        exact ⟨r, ⟨hr, by linarith [hrI.1], by linarith [hrI.2]⟩, hrI⟩)
      ⟨ht₀, hI₀⟩ ⟨ht₁, hI₁⟩ h01
      (fun t ht => by rw [h𝒟 t ht]; exact h𝒞f _) (fun t ht C hC => (h𝒟C t ht C hC).1)
      (fun t ht => by rw [h𝒟 t ht]; exact h𝒞d _) (fun t ht C hC => (h𝒟C t ht C hC).2.1)
      (fun t ht z hz hzt => by
        rw [h𝒟 t ht]
        exact (h𝒞cup _).symm.subset ⟨hz, hzt⟩)
      (fun t ht C hC z hz => (h𝒟C t ht C hC).2.2 z hz) hrims
      (fun t z hz hzt => ⟨hzt, haK z hz⟩) (fun t z _ hzt => hzt)
      (fun t x hx => ⟨le_of_eq hx.1, hx.2⟩) (fun t x hx => ge_of_eq hx.1) hnear
      (fun t ht t' ht' hP C hC C' hC' h1 h2 h3 h4 => hirr t ht t' ht' hP C hC C' hC'
        (hSK t ht.2 ▸ h1) h2 (hSK t' ht'.2 ▸ h3) h4)
      (fun C hC h1 h2 => by
        obtain ⟨⟨γ₀, hγ₀, hγi, rfl⟩, hCin, hCt⟩ := h𝒟C t₀ ⟨ht₀, hI₀⟩ C hC
        obtain ⟨ρ, hρi, hρ, hρn, hρT⟩ := hloop t₀ ⟨γ₀, hγ₀⟩ hγi
          (fun ζ => hin _ (hCin (mem_range_self ζ))) fun ζ => hCt _ (mem_range_self ζ)
        obtain ⟨D⟩ := hD t₀ hI₀
        refine D.false_of_null_disjoint hd hρi (disjoint_left.2 ?_) hdn (hρn (hSK t₀ hI₀ ▸ h1))
          hdlo (hρT _ h2)
        rintro _ ⟨ζ, rfl⟩ ⟨ζ', e⟩
        refine hdA ζ' ⟨γ₀ ζ, hin _ (hCin (mem_range_self ζ)), ?_⟩
        exact (hρ ζ).symm.trans (congrArg Subtype.val e).symm)
      (fun C hC h1 h2 => by
        obtain ⟨⟨γ₀, hγ₀, hγi, rfl⟩, hCin, hCt⟩ := h𝒟C t₁ ⟨ht₁, hI₁⟩ C hC
        obtain ⟨ρ, hρi, hρ, hρn, hρT⟩ := hloop t₁ ⟨γ₀, hγ₀⟩ hγi
          (fun ζ => hin _ (hCin (mem_range_self ζ))) fun ζ => hCt _ (mem_range_self ζ)
        obtain ⟨D⟩ := hD t₁ hI₁
        refine D.false_of_null_disjoint hρi hm (disjoint_right.2 ?_) (hρn (hSK t₁ hI₁ ▸ h1)) hmn
          (hρT _ h2) hmhi
        rintro _ ⟨ζ, rfl⟩ ⟨ζ', e⟩
        refine hmA ζ' ⟨γ₀ ζ, hin _ (hCin (mem_range_self ζ)), ?_⟩
        exact (hρ ζ).symm.trans (congrArg Subtype.val e).symm)
      (fun t ht => hspan t ht.2)
  obtain ⟨hJJ, hJsub, hJt⟩ := h𝒟C t ht J hJ
  obtain ⟨γ, ρ₀, ρ₁, hγi, hγr, hρ₀, hρ₁, hhom⟩ :=
    exists_homotopic_of_annulus hJJ hJin hFc hFlo hFa
  subst hγr
  have hJA : ∀ ζ, γ ζ ∈ sweepAnnulus := fun ζ => hin _ (hJsub (mem_range_self ζ))
  rcases hcase with rfl | ⟨t', ht', -, ⟨u, Θ, δ, hu, hΘ, htu, htu', hLu, honce⟩, b, hb, hbS, hbhi⟩
  · -- the circle is at the top
    obtain ⟨ρ, hρi, hρ, -, -⟩ := hloop t γ hγi hJA fun ζ => hJt _ (mem_range_self ζ)
    have hdis : Disjoint (range m) (range ρ) := by
      refine disjoint_right.2 ?_
      rintro _ ⟨ζ, rfl⟩ ⟨ζ', e⟩
      exact hmA ζ' ⟨γ ζ, hJA ζ, (hρ ζ).symm.trans (congrArg Subtype.val e).symm⟩
    have hhom' : IsHomotopicIn ({x | h x ≤ t} \ K) (fun ζ => a ζ) ρ :=
      ⟨ρ₀, ρ₁, hρ₀, fun ζ => (hρ₁ ζ).trans (hρ ζ).symm, hhom⟩
    exact ⟨t, hI₁, γ, 1, ρ, m, hγi, hJin, hJsub,
      Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _), hρ, hρi, hm, hdis, hmn, hmhi, hhom',
      fun D => D.exists_proper_power hm hdis hmn hmhi hhom'⟩
  · replace hbS : ¬Jordan.HasFilling a b {x | h x = t'} := hSK t' ht'.2 ▸ hbS
    obtain ⟨⟨γ₁, hγ₁, hγi', rfl⟩, hbin, hbt⟩ := h𝒟C t' ht' b hb
    have hKu : ∀ x ∈ K, h x < u - δ := fun x hx => hLu x (Or.inl hx)
    obtain ⟨c, hci, hc, -, -, -⟩ := exists_pushed_loop hh.continuous hΘ htu hKu γ hγi
      (hac.mono (range_subset_iff.2 hJA)) (hinj.mono (range_subset_iff.2 hJA))
      (fun ζ => hJt _ (mem_range_self ζ)) fun ζ => haK _ (hJA ζ)
    obtain ⟨ρ, hρi, hρ, hρS, -, hρhi⟩ := exists_pushed_loop hh.continuous hΘ htu' hKu
      ⟨γ₁, hγ₁⟩ hγi' (hac.mono fun z hz => hin z (hbin hz))
      (hinj.mono fun z hz => hin z (hbin hz)) (fun ζ => hbt _ (mem_range_self ζ))
      fun ζ => haK _ (hin _ (hbin (mem_range_self ζ)))
    obtain ⟨G, hGlo, -, hGfix, hGlev⟩ := exists_push_to_middle hh.continuous hΘ htu hKu
    have hhom' : IsHomotopicIn ({x | h x ≤ u} \ K) (fun ζ => a ζ)
        (c : C(Circle, {x | h x = u})) := by
      let g : C(↥({x | h x ≤ t} \ K), ↥({x | h x ≤ u} \ K)) :=
        ⟨fun x => ⟨G x, hGlo x.2⟩, by fun_prop⟩
      refine ⟨g.comp ρ₀, g.comp ρ₁, fun ζ => ?_, fun ζ => ?_,
        (ContinuousMap.Homotopic.refl g).comp hhom⟩
      · show G (ρ₀ ζ : M) = a ζ
        rw [hρ₀]
        exact hGfix _ (hLu _ (Or.inr ⟨_, hcirc ζ, rfl⟩))
      · show G (ρ₁ ζ : M) = c ζ
        rw [hρ₁, hc]
        exact (hGlev _ (hJt _ (mem_range_self ζ))).2.1
    have hdis : Disjoint (range ρ) (range c) := by
      refine disjoint_right.2 ?_
      rintro _ ⟨ζ, rfl⟩ ⟨ζ', e⟩
      have e' : Θ (u - t) (a (γ ζ)) = Θ (u - t') (a (γ₁ ζ')) :=
        ((hc ζ).symm.trans (congrArg Subtype.val e).symm).trans (hρ ζ')
      obtain ⟨hz, rfl⟩ := hseen u Θ δ t t' hΘ htu htu' honce _ (hJA ζ) _
        (hin _ (hbin (mem_range_self ζ'))) (hJt _ (mem_range_self ζ)) e'
      obtain ⟨D⟩ := hD u hu
      have hne : range γ ≠ range γ₁ := fun he => by
        -- the circle would be null above and central below
        obtain ⟨c', hc'⟩ := D.exists_const_disjoint c hci
        let := D.group
        obtain ⟨q⟩ : Joined D.base (c 1) := by
          have : LocallyPathConnectedSpace {x | h x = u} := D.isOfType.locallyPathConnectedSpace
          have : ConnectedSpace {x | h x = u} := D.isOfType.connectedSpace
          have : PathConnectedSpace {x | h x = u} :=
            pathConnectedSpace_iff_connectedSpace.2 inferInstance
          exact PathConnectedSpace.joined _ _
        have hrep := representsLoop_transport q (representsLoop_circleClass (X := {x | h x = u}) c)
        obtain ⟨c₁, -, hc₁, -, -, hc₁hi⟩ := exists_pushed_loop hh.continuous hΘ htu hKu γ hγi
          (hac.mono (range_subset_iff.2 hJA)) (hinj.mono (range_subset_iff.2 hJA))
          (fun ζ => hJt _ (mem_range_self ζ)) fun ζ => haK _ (hJA ζ)
        have hcc : c₁ = c := ContinuousMap.ext fun ζ => Subtype.ext ((hc₁ ζ).trans (hc ζ).symm)
        subst hcc
        have hnull := D.null_hi _ _ hrep (hc₁hi (he ▸ hbhi))
        exact (D.core _ _ hrep hhom').1 (by rw [hnull, map_one])
      rw [h𝒟 t ht] at hJ hb
      exact (h𝒞d _ hJ hb hne).le_bot ⟨mem_range_self ζ, hz ▸ mem_range_self ζ'⟩
    obtain ⟨Φ, hΦ, hΦe⟩ := exists_homeomorph_flow hΘ (u - t)
    exact ⟨u, hu, γ, Φ, c, ρ, hγi, hJin, hJsub, hΦ,
      fun ζ => (hc ζ).trans (hΦe _).symm, hci, hρi, hdis, hρS hbS, hρhi hbhi, hhom',
      fun D => D.exists_proper_power hρi hdis (hρS hbS) (hρhi hbhi) hhom'⟩

end Manifold3.SeifertIsotopy
