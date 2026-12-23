/-
Chords of a level over short paths inside a band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelHalves

/-!
# Chords beside a band

Near a point inside a band at which the height is regular in the manifold, a path in the band
below a level with its ends on the level has a chord: a path in the level with the same ends, on
one side of the band wherever the path is below, and homotopic to it off the knot. The side is
the same for all these paths, and the levels are on the other side wherever they are below the
band. At a saddle of the band this joins two neighbouring arcs of the levels just above it in one
face.

## Main results

* `Manifold3.SeifertIsotopy.exists_sideChord`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}
  {U U' : Set M}

/-- **Chords above a band.** Near `z₀` a path of the strip on which the height is at most `c`, with
the value `c` at its ends, is homotopic off the knot to a path in the level `c` with the same
ends, which is in the side `V` wherever the height is less. In the coordinates `E` the levels are
in `V` above the band and in `V'` below it. -/
theorem exists_sideChord (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
    {z₀ : ℝ × ℝ} (hz₀ : |z₀.1| < 1) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z₀) ≠ 0)
    (hU : IsOpen U) (hU' : IsOpen U') (hUU : Disjoint U U')
    (hcompl : U ∪ U' = (a '' strip)ᶜ) (hcl : a z₀ ∈ closure U) (hcl' : a z₀ ∈ closure U') :
    ∃ E : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) M, (∀ p ∈ E.source, h (E p) = p.2) ∧
      (∀ p ∈ E.source, p.2 = h (a p.1) → E p = a p.1) ∧
      ∃ W ∈ 𝓝 z₀, ∃ η > 0, ∃ V V', ((V = U ∧ V' = U') ∨ (V = U' ∧ V' = U)) ∧
      (∀ z ∈ W, ∀ c, |c - h (a z₀)| < η → (z, c) ∈ E.source ∧
        (h (a z) < c → E (z, c) ∈ V) ∧ (c < h (a z) → E (z, c) ∈ V')) ∧
      ∀ (c : ℝ) {zl zr : ℝ × ℝ} (z : Path zl zr), |c - h (a z₀)| < η → (∀ s, z s ∈ W) →
        (∀ s, h (a (z s)) ≤ c) → h (a zl) = c → h (a zr) = c →
        ∃ H : C(I × I, M), (∀ q, H q ∉ range γ) ∧ (∀ s, h (H (0, s)) = c) ∧
          (∀ s, h (a (z s)) < c → H (0, s) ∈ V) ∧ (∀ s, H (1, s) = a (z s)) ∧
          (∀ r, H (r, 0) = a zl ∧ H (r, 1) = a zr) ∧
          (∀ r s, h (H (r, s)) ∈ Icc (h (a (z s))) c) ∧
          ∀ r s, H (r, s) ∈ V ∨ H (r, s) = a (z s) := by
  classical
  obtain ⟨E, hE₀, hEh, hEa, hEb, hEγ⟩ := exists_levelHalves hh B hz₀ hreg
  set g := h ∘ a
  have hg : Continuous g := hh.continuous.comp B.smooth.continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 E.open_source _ hE₀
  obtain ⟨ρ', hρ', hgball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (hg.continuousAt.preimage_mem_nhds (ball_mem_nhds (g z₀) (half_pos hρ)))
    ((isOpen_lt continuous_fst.abs continuous_const).mem_nhds hz₀))
  set R := min ρ ρ'
  set N := ball z₀ R
  have hNin : ∀ z ∈ N, ∀ c, |c - g z₀| < ρ → (z, c) ∈ E.source := fun z hz c hc =>
    hball (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
      exact ⟨(mem_ball.1 hz).trans_le (min_le_left _ _), hc⟩)
  have hgN : ∀ z ∈ N, |g z - g z₀| < ρ / 2 := fun z hz => by
    have := (hgball (ball_subset_ball (min_le_right ρ ρ') hz)).1
    rwa [mem_preimage, mem_ball, Real.dist_eq] at this
  have hNband : ∀ z ∈ N, |z.1| < 1 := fun z hz =>
    (hgball (ball_subset_ball (min_le_right ρ ρ') hz)).2
  -- what is between the band and a height near the point is in one side
  have hhalf : ∀ w, |w - g z₀| = ρ → ∃ V, (V = U ∨ V = U') ∧ ∀ z ∈ N, ∀ r ∈ Ioo (0 : ℝ) 1,
      E (z, g z + r * (w - g z)) ∈ V := by
    intro w hw
    let P : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q => (q.1, g q.1 + q.2 * (w - g q.1))
    set Q := P '' (N ×ˢ Ioo (0 : ℝ) 1)
    have hQs : Q ⊆ E.source ∩ {p | g p.1 ≠ p.2} := by
      rintro _ ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩
      have h1 := hgN z hz
      refine ⟨hNin z hz _ ?_, fun he => ?_⟩
      · calc |g z + r * (w - g z) - g z₀|
            = |(1 - r) * (g z - g z₀) + r * (w - g z₀)| := by ring_nf
          _ ≤ (1 - r) * |g z - g z₀| + r * |w - g z₀| := by
              refine (abs_add_le _ _).trans (le_of_eq ?_)
              rw [abs_mul, abs_mul, abs_of_pos hr.1, abs_of_pos (sub_pos.2 hr.2)]
          _ < ρ := by nlinarith [hr.1, hr.2, hw]
      · have h2 : r * (w - g z) = 0 := by
          have he' : g z = g z + r * (w - g z) := he
          linarith
        have h3 : w = g z := by linarith [(mul_eq_zero.1 h2).resolve_left hr.1.ne']
        rw [h3] at hw
        linarith
    have hQc : IsPreconnected (E '' Q) :=
      (((convex_ball z₀ R).isPreconnected.prod isPreconnected_Ioo).image P
        (by fun_prop)).image E (E.continuousOn.mono fun p hp => (hQs hp).1)
    have hsub : E '' Q ⊆ U ∪ U' := by
      rw [hcompl]
      rintro _ ⟨p, hp, rfl⟩ hpb
      exact (hQs hp).2 (hEb p (hQs hp).1 hpb).symm
    have hmem : ∀ z ∈ N, ∀ r ∈ Ioo (0 : ℝ) 1, E (z, g z + r * (w - g z)) ∈ E '' Q :=
      fun z hz r hr => mem_image_of_mem E ⟨(z, r), ⟨hz, hr⟩, rfl⟩
    by_cases h1 : (E '' Q ∩ U).Nonempty
    · exact ⟨U, Or.inl rfl, fun z hz r hr =>
        hQc.subset_left_of_subset_union hU hU' hUU hsub h1 (hmem z hz r hr)⟩
    · exact ⟨U', Or.inr rfl, fun z hz r hr =>
        (hsub (hmem z hz r hr)).resolve_left fun h2 => h1 ⟨_, hmem z hz r hr, h2⟩⟩
  obtain ⟨V, hV, hQV⟩ := hhalf (g z₀ + ρ) (by simp [abs_of_pos hρ])
  obtain ⟨V', hV', hQV'⟩ := hhalf (g z₀ - ρ) (by simp [abs_of_pos hρ])
  have hbox : ∀ z ∈ N, ∀ c, |c - g z₀| < ρ / 2 → (z, c) ∈ E.source ∧
      (g z < c → E (z, c) ∈ V) ∧ (c < g z → E (z, c) ∈ V') := fun z hz c hc => by
    have h1 := abs_lt.1 (hgN z hz)
    have h2 := abs_lt.1 hc
    refine ⟨hNin z hz c (hc.trans (half_lt_self hρ)), fun hlt => ?_, fun hlt => ?_⟩
    · have hpos : 0 < g z₀ + ρ - g z := by linarith
      have := hQV z hz ((c - g z) / (g z₀ + ρ - g z))
        ⟨div_pos (by linarith) hpos, (div_lt_one hpos).2 (by linarith)⟩
      rwa [div_mul_cancel₀ _ hpos.ne', add_sub_cancel] at this
    · have hneg : g z₀ - ρ - g z < 0 := by linarith
      have := hQV' z hz ((c - g z) / (g z₀ - ρ - g z))
        ⟨div_pos_of_neg_of_neg (by linarith) hneg, (div_lt_one_of_neg hneg).2 (by linarith)⟩
      rwa [div_mul_cancel₀ _ hneg.ne, add_sub_cancel] at this
  -- the halves are on different sides
  have hne : V' ≠ V := by
    rintro rfl
    set O := N ×ˢ ball (g z₀) (ρ / 2)
    have hOs : O ⊆ E.source := fun p hp => hNin p.1 hp.1 p.2
      (((Real.dist_eq _ _).symm.trans_lt (mem_ball.1 hp.2)).trans (half_lt_self hρ))
    obtain ⟨W₁, hW₁, hW₁o⟩ : ∃ W₁, (W₁ = U ∨ W₁ = U') ∧ Disjoint W₁ V' := by
      rcases hV with rfl | rfl
      exacts [⟨U', Or.inr rfl, hUU.symm⟩, ⟨U, Or.inl rfl, hUU⟩]
    have hclW : a z₀ ∈ closure W₁ := by rcases hW₁ with rfl | rfl <;> assumption
    obtain ⟨y, ⟨p, hp, rfl⟩, hy⟩ := mem_closure_iff.1 hclW _
      (E.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) hOs)
      ⟨(z₀, g z₀), ⟨mem_ball_self (lt_min hρ hρ'), mem_ball_self (half_pos hρ)⟩, hEa _ hE₀ rfl⟩
    obtain ⟨-, h1, h2⟩ := hbox p.1 hp.1 p.2 (by rw [← Real.dist_eq]; exact hp.2)
    rcases lt_trichotomy (g p.1) p.2 with hlt | he | hgt
    · exact disjoint_left.1 hW₁o hy (h1 hlt)
    · rw [hEa p (hOs hp) he.symm] at hy
      refine (hcompl.subset ?_) ⟨p.1, (?_ : |p.1.1| ≤ 1), rfl⟩
      · rcases hW₁ with rfl | rfl
        exacts [Or.inl hy, Or.inr hy]
      · exact (hNband p.1 hp.1).le
    · exact disjoint_left.1 hW₁o hy (h2 hgt)
  refine ⟨E, hEh, hEa, N, ball_mem_nhds z₀ (lt_min hρ hρ'), ρ / 2, half_pos hρ, V, V', ?_, hbox, ?_⟩
  · rcases hV with rfl | rfl <;> rcases hV' with rfl | rfl
    exacts [absurd rfl hne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl hne]
  intro c zl zr z hc hz hle hl hr
  have hin : ∀ q : I × I, (z q.2, (1 - (q.1 : ℝ)) * c + q.1 * g (z q.2)) ∈ E.source := fun q => by
    refine hNin _ (hz _) _ ?_
    have h1 := abs_lt.1 (hgN _ (hz q.2))
    have hc' := abs_lt.1 (show |c - g z₀| < ρ / 2 from hc)
    have := q.1.2.1
    have := q.1.2.2
    rw [abs_lt]
    constructor <;> nlinarith
  let H : C(I × I, M) := ⟨fun q => E (z q.2, (1 - (q.1 : ℝ)) * c + q.1 * g (z q.2)),
    E.continuousOn.comp_continuous (by fun_prop) hin⟩
  have hend : ∀ (r : I) (s : I), g (z s) = c → H (r, s) = a (z s) := fun r s hs =>
    hEa _ (hin (r, s)) (show (1 - (r : ℝ)) * c + r * g (z s) = g (z s) by rw [hs]; ring)
  have hval : ∀ r s : I, g (z s) ≤ (1 - (r : ℝ)) * c + r * g (z s) ∧
      (1 - (r : ℝ)) * c + r * g (z s) ≤ c := fun r s => by
    have hgc : g (z s) ≤ c := hle s
    constructor <;> nlinarith [r.2.1, r.2.2]
  refine ⟨H, fun q => hEγ _ (hin q), fun s => ?_, fun s hs => ?_, fun s => ?_, fun r => ?_,
    fun r s => ?_, fun r s => ?_⟩
  · show h (E _) = c
    rw [hEh _ (hin (0, s))]
    simp
  · show E (z s, (1 - ((0 : I) : ℝ)) * c + ((0 : I) : ℝ) * g (z s)) ∈ V
    simpa using (hbox _ (hz s) c hc).2.1 hs
  · exact hEa _ (hin (1, s)) (by simp [g])
  · exact ⟨by simpa using hend r 0 (by simpa [g] using hl),
      by simpa using hend r 1 (by simpa [g] using hr)⟩
  · show h (E _) ∈ _
    rw [hEh _ (hin (r, s))]
    exact hval r s
  · rcases (hval r s).1.eq_or_lt with he | hlt
    · exact Or.inr (hEa _ (hin (r, s)) he.symm)
    · refine Or.inl ((hbox _ (hz s) _ ?_).2.1 hlt)
      have h1 := abs_lt.1 (hgN _ (hz s))
      have h2 := abs_lt.1 (show |c - g z₀| < ρ / 2 from hc)
      rw [abs_lt]
      constructor <;> linarith [(hval r s).1, (hval r s).2]

end Manifold3.SeifertIsotopy

end
