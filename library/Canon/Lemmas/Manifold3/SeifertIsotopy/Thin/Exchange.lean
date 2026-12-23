/-
A low and a high disc on disjoint stretches of the knot make it thinner.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Replace
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.SideArc

/-!
# The exchange of a low and a high disc

At a regular level, a low and a high returning arc of the band with segments on disjoint
stretches of the knot let us replace the low stretch by one with a single minimum just above the
level and the high stretch by one with a single maximum just below it. This diffeomorphism,
isotopic to the identity, lowers the width.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_pairWidth_lt_of_disjoint`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {t : ℝ}

/-- **A low and a high disc on disjoint stretches make the knot thinner.** -/
theorem exists_pairWidth_lt_of_disjoint (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hfin : HasFiniteExtrema (h ∘ γ)) (hreg : IsRegularLevel (h ∘ a) t)
    {e e' μ μ' A₁ B₁ A₂ B₂ : ℝ} {w w' : ℝ → ℝ × ℝ}
    (hμ : ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) (hμ' : ∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u)
    (hlow : IsSideArc (h ∘ a) t e ((α : ℝ)⁻¹ * A₁ + μ) ((α : ℝ)⁻¹ * B₁ + μ) w)
    (hhigh : IsSideArc (fun z => -h (a z)) (-t) e'
      ((α : ℝ)⁻¹ * A₂ + μ') ((α : ℝ)⁻¹ * B₂ + μ') w')
    (hdisj : ∀ x ∈ Icc A₁ B₁, ∀ y ∈ Icc A₂ B₂, ∀ k : ℤ, x ≠ y + k)
    (hcrit : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → h (a z) ∈ range (h ∘ γ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (HasFiniteExtrema (h ∘ f ∘ γ) ∧ pairWidth (h ∘ f ∘ γ) < pairWidth (h ∘ γ)) ∧
        ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f (γ s)) ≠ 0 := by
  have hlam : 0 < (α : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by have := B.two_le; omega))
  have hAB₁ : A₁ < B₁ := by
    by_contra hcon
    linarith [hlow.lt, mul_le_mul_of_nonneg_left (not_lt.1 hcon) hlam.le]
  have hAB₂ : A₂ < B₂ := by
    by_contra hcon
    linarith [hhigh.lt, mul_le_mul_of_nonneg_left (not_lt.1 hcon) hlam.le]
  -- put the high stretch after the low one in one window
  obtain ⟨k, hk₁, hk₂⟩ : ∃ k : ℤ, B₁ < A₂ + k ∧ B₂ + k < A₁ + 1 := by
    set k : ℤ := ⌊B₁ - A₂⌋ + 1
    have h1 : B₁ < A₂ + k := by
      simp only [k, Int.cast_add, Int.cast_one]
      linarith [Int.lt_floor_add_one (B₁ - A₂)]
    have h2 : A₂ + k ≤ B₁ + 1 := by
      simp only [k, Int.cast_add, Int.cast_one]
      linarith [Int.floor_le (B₁ - A₂)]
    refine ⟨k, h1, ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    rcases le_or_gt (A₂ + k) (A₁ + 1) with h3 | h3
    · exact hdisj A₁ (left_mem_Icc.2 hAB₁.le) (A₁ + 1 - k) ⟨by linarith, by linarith⟩ (k - 1)
        (by push_cast; ring)
    · exact hdisj (A₂ + k - 1) ⟨by linarith, by linarith⟩ A₂ (left_mem_Icc.2 hAB₂.le) (k - 1)
        (by push_cast; ring)
  set A₂' := A₂ + k
  set B₂' := B₂ + k
  set μ'' := μ' - (α : ℝ)⁻¹ * k
  have hAB₂' : A₂' < B₂' := by simp only [A₂', B₂']; linarith
  have hμ'' : ∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ'') = γ u := fun u => by
    rw [show (α : ℝ)⁻¹ * u + μ'' = (α : ℝ)⁻¹ * (u - k) + μ' by simp only [μ'']; ring, hμ']
    simpa using B.knot_period.sub_int_mul_eq k (x := u)
  set ρ := min (A₂' - B₁) (A₁ + 1 - B₂') / 5 with hρdef
  have hρ : 0 < ρ := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hρ1 : 5 * ρ ≤ A₂' - B₁ := by linarith [min_le_left (A₂' - B₁) (A₁ + 1 - B₂'), hρdef]
  have hρ2 : 5 * ρ ≤ A₁ + 1 - B₂' := by linarith [min_le_right (A₂' - B₁) (A₁ + 1 - B₂'), hρdef]
  obtain ⟨c₁, p₁, q₁, η₁, m₁, hp₁, hpA₁, hBq₁, hq₁, hη₁, hη₁', hm₁, hc₁, hfix₁, hin₁, hd₁, hinj₁,
    hr₁, he₁⟩ := hlow.exists_replacement hreg hlam rfl rfl hρ
  obtain ⟨c₂, p₂, q₂, η₂, m₂, hp₂, hpA₂, hBq₂, hq₂, hη₂, hη₂', hm₂, hc₂, hfix₂, hin₂, hd₂, hinj₂,
    hr₂, he₂⟩ := hhigh.exists_replacement (A := A₂') (B := B₂') (μ := μ'') hreg.neg hlam
      (by simp only [μ'', A₂']; ring) (by simp only [μ'', B₂']; ring) hρ
  set u₀ := A₁ - 5 / 2 * ρ
  set cut := (q₁ + p₂) / 2
  set O₁ := Ioo (p₁ - η₁) (q₁ + η₁)
  set O₂ := Ioo (p₂ - η₂) (q₂ + η₂)
  set N := Ioo p₁ q₁ ∪ Ioo p₂ q₂
  set K := Icc p₁ q₁ ∪ Icc p₂ q₂
  have hcut₁ : ∀ u ∈ O₁, u < cut := fun u hu => by simp only [cut]; linarith [hu.2]
  have hcut₂ : ∀ u ∈ O₂, ¬u < cut := fun u hu => by simp only [cut]; linarith [hu.1]
  have hOw : O₁ ∪ O₂ ⊆ Ioo u₀ (u₀ + 1) := by
    rintro u (hu | hu) <;> constructor <;> simp only [u₀] <;> linarith [hu.1, hu.2]
  have hK₁ : Icc p₁ q₁ ⊆ O₁ := Icc_subset_Ioo (by linarith) (by linarith)
  have hK₂ : Icc p₂ q₂ ⊆ O₂ := Icc_subset_Ioo (by linarith) (by linarith)
  have hKO : K ⊆ O₁ ∪ O₂ := union_subset_union hK₁ hK₂
  have hKc : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hNK : closure N ⊆ K := closure_minimal
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self) hKc.isClosed
  set L : ℝ → ℝ × ℝ := fun u =>
    if u < cut then (e, (α : ℝ)⁻¹ * u + μ) else (e', (α : ℝ)⁻¹ * u + μ'')
  set c : ℝ → ℝ × ℝ := fun u => if u < cut then c₁ u else c₂ u
  have heq₁ : ∀ u ∈ O₁, c =ᶠ[𝓝 u] c₁ ∧ L =ᶠ[𝓝 u] fun u => (e, (α : ℝ)⁻¹ * u + μ) := fun u hu =>
    ⟨eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => if_pos (hcut₁ r hr),
      eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => if_pos (hcut₁ r hr)⟩
  have heq₂ : ∀ u ∈ O₂, c =ᶠ[𝓝 u] c₂ ∧ L =ᶠ[𝓝 u] fun u => (e', (α : ℝ)⁻¹ * u + μ'') := fun u hu =>
    ⟨eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => if_neg (hcut₂ r hr),
      eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => if_neg (hcut₂ r hr)⟩
  have hLs : ContDiffOn ℝ ∞ L (O₁ ∪ O₂) := by
    have hline : ∀ e' μ' : ℝ, ContDiff ℝ ∞ fun u : ℝ => ((e', (α : ℝ)⁻¹ * u + μ') : ℝ × ℝ) :=
      fun _ _ => contDiff_const.prodMk ((contDiff_const.mul contDiff_id).add contDiff_const)
    rintro u (hu | hu)
    · exact ((hline e μ).contDiffAt.congr_of_eventuallyEq (heq₁ u hu).2).contDiffWithinAt
    · exact ((hline e' μ'').contDiffAt.congr_of_eventuallyEq (heq₂ u hu).2).contDiffWithinAt
  have hcs : ContDiffOn ℝ ∞ c (O₁ ∪ O₂) := by
    rintro u (hu | hu)
    · exact (hc₁.contDiffAt.congr_of_eventuallyEq (heq₁ u hu).1).contDiffWithinAt
    · exact (hc₂.contDiffAt.congr_of_eventuallyEq (heq₂ u hu).1).contDiffWithinAt
  obtain ⟨f, hf, hfO, hfout⟩ := B.exists_isotopic_replace o (isOpen_Ioo.union isOpen_Ioo)
    (hKc.of_isClosed_subset isClosed_closure hNK) (hNK.trans hKO) hOw hLs hcs
    (L := L) (c := c)
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(heq₁ u hu).2.self_of_nhds]; exact hlow.edge_eq
      · rw [(heq₂ u hu).2.self_of_nhds]; exact hhigh.edge_eq)
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(heq₁ u hu).2.self_of_nhds]; exact hμ u
      · rw [(heq₂ u hu).2.self_of_nhds]; exact hμ'' u)
    (fun u hu hN => by
      rcases hu with hu | hu
      · rw [(heq₁ u hu).1.self_of_nhds, (heq₁ u hu).2.self_of_nhds]
        exact hfix₁ u hu fun hm => hN (Or.inl hm)
      · rw [(heq₂ u hu).1.self_of_nhds, (heq₂ u hu).2.self_of_nhds]
        exact hfix₂ u hu fun hm => hN (Or.inr hm))
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(heq₁ u (hK₁ (Ioo_subset_Icc_self hu))).1.self_of_nhds]; exact hin₁ u hu
      · rw [(heq₂ u (hK₂ (Ioo_subset_Icc_self hu))).1.self_of_nhds]; exact hin₂ u hu)
    (fun u hu r hr j he => by
      have hper : ∀ z, h (a (z + (0, (j : ℝ)))) = h (a z) := fun z =>
        congrArg h (by simpa using B.period.zsmul j z)
      rcases hu with hu | hu <;> rcases hr with hr | hr
      · rw [(heq₁ u (hK₁ (Ioo_subset_Icc_self hu))).1.self_of_nhds,
          (heq₁ r (hK₁ (Ioo_subset_Icc_self hr))).1.self_of_nhds] at he
        exact hinj₁ u hu r hr j he
      · rw [(heq₁ u (hK₁ (Ioo_subset_Icc_self hu))).1.self_of_nhds,
          (heq₂ r (hK₂ (Ioo_subset_Icc_self hr))).1.self_of_nhds] at he
        have h1 := (hr₁ u (Ioo_subset_Icc_self hu)).1
        rw [he, comp_apply, hper] at h1
        linarith [(hr₂ r (Ioo_subset_Icc_self hr)).1]
      · rw [(heq₂ u (hK₂ (Ioo_subset_Icc_self hu))).1.self_of_nhds,
          (heq₁ r (hK₁ (Ioo_subset_Icc_self hr))).1.self_of_nhds] at he
        have h1 := (hr₂ u (Ioo_subset_Icc_self hu)).1
        rw [he, hper] at h1
        linarith [(hr₁ r (Ioo_subset_Icc_self hr)).1, show (h ∘ a) (c₁ r) = h (a (c₁ r)) from rfl]
      · rw [(heq₂ u (hK₂ (Ioo_subset_Icc_self hu))).1.self_of_nhds,
          (heq₂ r (hK₂ (Ioo_subset_Icc_self hr))).1.self_of_nhds] at he
        exact hinj₂ u hu r hr j he)
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(heq₁ u hu).1.deriv_eq]; exact hd₁ u hu
      · rw [(heq₂ u hu).1.deriv_eq]; exact hd₂ u hu)
  refine ⟨f, hf, ?_⟩
  -- the new height
  have hgp : Periodic (h ∘ γ) 1 := B.knot_period.comp h
  have hg'p : Periodic (h ∘ f ∘ γ) 1 := (B.knot_period.comp f).comp h
  have hg₁ : ∀ u ∈ Icc p₁ q₁, (h ∘ f ∘ γ) =ᶠ[𝓝 u] fun r => (h ∘ a) (c₁ r) := fun u hu => by
    filter_upwards [isOpen_Ioo.mem_nhds (hK₁ hu)] with r hr
    show h (f (γ r)) = h (a (c₁ r))
    rw [hfO r (Or.inl hr), (heq₁ r hr).1.self_of_nhds]
  have hg₂ : ∀ u ∈ Icc p₂ q₂, (fun r => -(h ∘ f ∘ γ) r) =ᶠ[𝓝 u] fun r => -h (a (c₂ r)) :=
    fun u hu => by
      filter_upwards [isOpen_Ioo.mem_nhds (hK₂ hu)] with r hr
      show -h (f (γ r)) = -h (a (c₂ r))
      rw [hfO r (Or.inr hr), (heq₂ r hr).1.self_of_nhds]
  obtain ⟨x, hx, hxt, hxmin⟩ := hlow.exists_minimum hreg.smooth hlam rfl rfl
  obtain ⟨y, hy, hyt, hymax⟩ := hhigh.exists_minimum (A := A₂') (B := B₂') (μ := μ'')
    hreg.smooth.neg hlam (by simp only [μ'', A₂']; ring) (by simp only [μ'', B₂']; ring)
  simp only [comp_apply, hμ] at hxt hxmin
  simp only [hμ''] at hyt hymax
  have hxK : x ∈ Icc p₁ q₁ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hyK : y ∈ Icc p₂ q₂ := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hymax' : IsLocalMax (h ∘ γ) y := by
    have h1 := hymax.neg
    simp only [neg_neg] at h1
    exact h1
  have hv₁ : ∀ u ∈ Icc p₁ q₁, t < (h ∘ f ∘ γ) u := fun u hu => by
    rw [(hg₁ u hu).self_of_nhds]
    exact (hr₁ u hu).1
  have hv₂ : ∀ u ∈ Icc p₂ q₂, (h ∘ f ∘ γ) u < t := fun u hu => by
    have h1 := (hg₂ u hu).self_of_nhds
    have h2 := (hr₂ u hu).1
    linarith
  refine ⟨?_, fun s => ?_⟩
  swap
  · -- the knot stays at its heights on the band
    set u := inWindow u₀ s with hu
    have huI : u ∈ Ico u₀ (u₀ + 1) := inWindow_mem u₀ s
    rw [← apply_inWindow B.knot_period u₀ s, ← hu]
    have hedge : ∀ r, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ r) ≠ 0 := fun r => by
      rw [← hμ r]
      exact hcrit _ ((abs_eq zero_le_one).2 hlow.edge_eq).le ⟨r, (congrArg h (hμ r)).symm⟩
    have hconn : OrdConnected (range (h ∘ γ)) :=
      (isPreconnected_range ((hreg.smooth.continuous.comp ((continuous_const (y := e)).prodMk
        ((continuous_const.mul continuous_id).add (continuous_const (y := μ))))).congr
          fun r => congrArg h (hμ r))).ordConnected
    have hstretch : ∀ (g : ℝ → ℝ) (p q : ℝ), Continuous g → p ≤ q → g p ∈ range (h ∘ γ) →
        g q ∈ range (h ∘ γ) → (∀ r ∈ Icc p q, ¬IsLocalMax g r) → ∀ r ∈ Icc p q,
          ∀ t' ∈ range (h ∘ γ), t' ≤ g r → g r ∈ range (h ∘ γ) := by
      intro g p q hg hpq hp hq hno r hr t' ht' htr
      obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hpq) hg.continuousOn
      refine hconn.out ht' ?_ ⟨htr, hxmax hr⟩
      rcases hx.1.eq_or_lt with h1 | h1
      · exact h1 ▸ hp
      rcases hx.2.eq_or_lt with h2 | h2
      · exact h2.symm ▸ hq
      · exact absurd (hxmax.isLocalMax (Icc_mem_nhds h1 h2)) (hno x hx)
    have hga : (h ∘ a) (e, (α : ℝ)⁻¹ * A₁ + μ) ∈ range (h ∘ γ) :=
      ⟨A₁, (congrArg h (hμ A₁)).symm⟩
    have htmem : t ∈ range (h ∘ γ) := hlow.apply_ends.1 ▸ hga
    have hback : ∀ r, (h ∘ γ) r = h (a (e', (α : ℝ)⁻¹ * r + μ'')) := fun r =>
      (congrArg h (hμ'' r)).symm
    by_cases huO : u ∈ O₁ ∪ O₂
    swap
    · rw [hfout u huI huO]
      exact hedge u
    rw [hfO u huO]
    rcases huO with hu₁ | hu₂
    · rw [(heq₁ u hu₁).1.self_of_nhds]
      by_cases hK : u ∈ Icc p₁ q₁
      · refine hcrit _ ?_ (hstretch (fun r => h (a (c₁ r))) p₁ q₁
          (hreg.smooth.continuous.comp hc₁.continuous) (by linarith) ?_ ?_
          (fun r hr => (he₁ r hr).2) u hK t htmem (hr₁ u hK).1.le)
        · rcases hK.1.eq_or_lt with h1 | h1
          · rw [hfix₁ u hu₁ fun hm => hm.1.ne h1]; exact ((abs_eq zero_le_one).2 hlow.edge_eq).le
          rcases hK.2.eq_or_lt with h2 | h2
          · rw [hfix₁ u hu₁ fun hm => hm.2.ne h2]; exact ((abs_eq zero_le_one).2 hlow.edge_eq).le
          · exact (hin₁ u ⟨h1, h2⟩).le
        · show h (a (c₁ p₁)) ∈ _
          rw [hfix₁ p₁ (hK₁ (left_mem_Icc.2 (by linarith))) fun hm => lt_irrefl _ hm.1, hμ]
          exact mem_range_self p₁
        · show h (a (c₁ q₁)) ∈ _
          rw [hfix₁ q₁ (hK₁ (right_mem_Icc.2 (by linarith))) fun hm => lt_irrefl _ hm.2, hμ]
          exact mem_range_self q₁
      · rw [hfix₁ u hu₁ fun hm => hK (Ioo_subset_Icc_self hm), hμ]
        exact hedge u
    · rw [(heq₂ u hu₂).1.self_of_nhds]
      by_cases hK : u ∈ Icc p₂ q₂
      · refine hcrit _ ?_ ?_
        · rcases hK.1.eq_or_lt with h1 | h1
          · rw [hfix₂ u hu₂ fun hm => hm.1.ne h1]; exact ((abs_eq zero_le_one).2 hhigh.edge_eq).le
          rcases hK.2.eq_or_lt with h2 | h2
          · rw [hfix₂ u hu₂ fun hm => hm.2.ne h2]; exact ((abs_eq zero_le_one).2 hhigh.edge_eq).le
          · exact (hin₂ u ⟨h1, h2⟩).le
        obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn
          (nonempty_Icc.2 (show p₂ ≤ q₂ by linarith))
          (f := fun r => -h (a (c₂ r)))
          (hreg.smooth.neg.continuous.comp hc₂.continuous).continuousOn
        have hxr : h (a (c₂ x)) ∈ range (h ∘ γ) := by
          rcases hx.1.eq_or_lt with h1 | h1
          · rw [← h1, hfix₂ p₂ (hK₂ (left_mem_Icc.2 (by linarith))) fun hm => lt_irrefl _ hm.1,
              ← hback]
            exact mem_range_self p₂
          rcases hx.2.eq_or_lt with h2 | h2
          · rw [h2, hfix₂ q₂ (hK₂ (right_mem_Icc.2 (by linarith))) fun hm => lt_irrefl _ hm.2,
              ← hback]
            exact mem_range_self q₂
          · exact absurd (hxmax.isLocalMax (Icc_mem_nhds h1 h2)) (he₂ x hx).2
        exact hconn.out hxr htmem
          ⟨neg_le_neg_iff.1 (hxmax hK), (neg_lt_neg_iff.1 (hr₂ u hK).1).le⟩
      · rw [hfix₂ u hu₂ fun hm => hK (Ioo_subset_Icc_self hm), hμ'']
        exact hedge u
  refine pairWidth_lt_of_eq_off hfin hgp hg'p hKc ((hKO.trans hOw).trans Ioo_subset_Ico_self)
    (fun u hu huK => ?_) (Or.inl hxK) (Or.inr hyK) hxmin hymax'
    (show h (γ x) ≤ h (γ y) by linarith) (m := m₁) (n := m₂) ?_ ?_ fun _ _ => ?_
  · by_cases huO : u ∈ O₁ ∪ O₂
    · show h (f (γ u)) = h (γ u)
      rw [hfO u huO]
      refine congrArg h ?_
      rcases huO with huO | huO
      · rw [(heq₁ u huO).1.self_of_nhds,
          hfix₁ u huO fun hm => huK (Or.inl (Ioo_subset_Icc_self hm))]
        exact hμ u
      · rw [(heq₂ u huO).1.self_of_nhds,
          hfix₂ u huO fun hm => huK (Or.inr (Ioo_subset_Icc_self hm))]
        exact hμ'' u
    · exact congrArg h (hfout u hu huO)
  · rintro u (hu | hu) hl
    · exact ⟨(he₁ u hu).1 (hl.congr (hg₁ u hu)), by
        show h (γ x) ≤ _; linarith [hv₁ u hu]⟩
    · exact absurd (hl.neg.congr (hg₂ u hu)) (he₂ u hu).2
  · rintro u (hu | hu) hl
    · exact absurd (hl.congr (hg₁ u hu)) (he₁ u hu).2
    · exact ⟨(he₂ u hu).1 (hl.neg.congr (hg₂ u hu)), by
        show _ ≤ h (γ y); linarith [hv₂ u hu]⟩
  · linarith [hv₁ m₁ (Ioo_subset_Icc_self hm₁), hv₂ m₂ (Ioo_subset_Icc_self hm₂)]

end Manifold3.SeifertIsotopy.Thin
