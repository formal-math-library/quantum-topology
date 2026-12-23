/-
Moving a pair of bands about the axis in a chart.
-/
import Canon.Lemmas.Skein.PairPicture
import Canon.Lemmas.Skein.TwoStrand.PairData

/-!
# Moving a pair of bands in a chart

A family of bands which crosses a chart in a pair of strips about the axis
(`Skein.StripTube.IsPairPicture` with the data `Skein.TwoStrand.pairCentre`,
`Skein.TwoStrand.pairWidth`) is moved, by the chart map of `Skein.StripTube.stripMap`, to a
family which crosses the chart in the pair with a new distance from the axis and a new angle;
the straight-line homotopy of the data is an isotopy of bands.

## Main result

* `Skein.TwoStrand.exists_pairMove`: the moved family, its picture, where it agrees with the
  old one, and the isotopy.
-/

open Set Function
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwoStrand

open StripTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : EuclideanSpace ℝ (Fin 3) → M} {c' : M → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))} {n : ℕ} {δ ρ : ℝ} {b : Fin n → ℝ × ℝ → M}
  {ι : Fin 2 → Fin n} {τ κ e : Fin 2 → ℝ}

/-- **Moving a pair of bands in a chart.**  Let the family of bands `b` cross the chart `c` in
the pair of strips with the data `R₀`, `η`, `Θ₀`, and let `R`, `Θ` be new data which satisfy the
conditions of `Skein.TwoStrand.isStripMove_pair` and agree with the old ones, the angles up to
full turns, outside the heights `|y| ≤ δ'`.  Then there is a family of bands `b₁` which crosses
the chart in the pair with the data `R`, `η`, `Θ`, with the same windows, and agrees with `b`
outside the image of the cylinder of half-length `δ'`, and whose points outside the image of
the cylinder of half-length `δ` are not moved; if the angles agree outside these
heights, the framed links swept out by `b` and by `b₁` are joined by an isotopy of bands. -/
theorem exists_pairMove [T2Space M] {R₀ η Θ₀ R Θ : ℝ → ℝ}
    (P : IsPairPicture c δ ρ b ι τ κ e (pairCentre R₀ Θ₀) (pairWidth η Θ₀))
    (hb : IsBandFamily IM b) (hc : IsChartOn IM c c' Z) (hZ : cyl (Icc (-δ) δ) ρ ⊆ Z)
    (hR₀s : ContDiff ℝ ∞ R₀) (hΘ₀s : ContDiff ℝ ∞ Θ₀) (hRs : ContDiff ℝ ∞ R)
    (hΘs : ContDiff ℝ ∞ Θ) {w₁ w₂ : ℝ} (h1 : 0 < w₁) (h12 : w₁ < w₂)
    (hη : ∀ y ∈ Icc (-δ) δ, 0 ≤ η y ∧ η y < w₁) (hR₀ : ∀ y ∈ Icc (-δ) δ, w₂ ≤ R₀ y)
    (hR₀ρ : ∀ y ∈ Icc (-δ) δ, R₀ y + w₂ ≤ ρ) (hR : ∀ y ∈ Icc (-δ) δ, η y < R y)
    (hRρ : ∀ y ∈ Icc (-δ) δ, R y + w₂ ≤ ρ) {δ' : ℝ} (hδ' : δ' ≤ δ)
    (hends : ∀ y, y ∉ Icc (-δ') δ' → R y = R₀ y ∧ exp ((Θ y - Θ₀ y : ℝ) * I) = 1) :
    ∃ b₁ : Fin n → ℝ × ℝ → M, IsBandFamily IM b₁ ∧
      IsPairPicture c δ ρ b₁ ι τ κ e (pairCentre R Θ) (pairWidth η Θ) ∧
      (∀ i p, b i p ∉ c '' cyl (Icc (-δ') δ') ρ → b₁ i p = b i p) ∧
      bandSet b₁ \ c '' cyl (Icc (-δ) δ) ρ = bandSet b \ c '' cyl (Icc (-δ) δ) ρ ∧
      (∀ i p, b₁ i p ∉ c '' cyl (Icc (-δ) δ) ρ → b₁ i p = b i p) ∧
      ((∀ y, y ∉ Icc (-δ') δ' → Θ y = Θ₀ y) → ∀ L L₁ : FramedLink IM M,
        (L : Set M) = bandSet b → (L₁ : Set M) = bandSet b₁ → L.BandIsotopic L₁) := by
  have hsub : Icc (-δ') δ' ⊆ Icc (-δ) δ := Icc_subset_Icc (by linarith) hδ'
  -- the move over the heights `|y| ≤ δ` and over the heights `|y| ≤ δ'`
  have hm : IsStripMove (Icc (-δ) δ) ρ w₁ w₂ (pairCentre R₀ Θ₀) (pairWidth η Θ₀)
      (pairCentre R Θ) fun _ y => Θ y - Θ₀ y :=
    isStripMove_pair h1 h12 hη hR₀ hR₀ρ hR hRρ fun y hy => hends y fun hy' => hy (hsub hy')
  have hm' : IsStripMove (Icc (-δ') δ') ρ w₁ w₂ (pairCentre R₀ Θ₀) (pairWidth η Θ₀)
      (pairCentre R Θ) fun _ y => Θ y - Θ₀ y :=
    isStripMove_pair h1 h12 (fun y hy => hη y (hsub hy)) (fun y hy => hR₀ y (hsub hy))
      (fun y hy => hR₀ρ y (hsub hy)) (fun y hy => hR y (hsub hy)) (fun y hy => hRρ y (hsub hy))
      hends
  have hq₀ : ∀ k, ContDiff ℝ ∞ (pairCentre R₀ Θ₀ k) := contDiff_pairCentre_single hR₀s hΘ₀s
  obtain ⟨hb₁, P₁⟩ := P.chartMap_stripMap hb hc hZ hm hq₀ (contDiff_pairCentre_single hRs hΘs)
    fun _ => hΘs.sub hΘ₀s
  rw [exp_mul_pairWidth η Θ₀ Θ] at P₁
  refine ⟨_, hb₁, P₁, fun i p hp => IsPairPicture.chartMap_stripMap_of_notMem hm' hc hp,
    IsPairPicture.bandSet_chartMap_stripMap_diff hm hc hZ b, fun i p hp =>
      IsPairPicture.chartMap_stripMap_of_notMem hm hc fun ⟨q, hq, hqe⟩ =>
        hp ⟨_, hm.stripMap_mem_cyl hq, by rw [← hqe, hc.chartMap_apply _ (hZ hq)]⟩,
    fun hΘ L L₁ hL hL₁ => ?_⟩
  -- the straight-line homotopy of the data
  set Ru : ℝ → ℝ → ℝ := fun u y => (1 - u) * R₀ y + u * R y with hRu
  set Θu : ℝ → ℝ → ℝ := fun u y => (1 - u) * Θ₀ y + u * Θ y with hΘu
  have hRus : ContDiff ℝ ∞ fun p : ℝ × ℝ => Ru p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hR₀s.comp contDiff_snd)).add
      (contDiff_fst.mul (hRs.comp contDiff_snd))
  have hΘus : ContDiff ℝ ∞ fun p : ℝ × ℝ => Θu p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hΘ₀s.comp contDiff_snd)).add
      (contDiff_fst.mul (hΘs.comp contDiff_snd))
  have hmu : ∀ u ∈ Icc (0 : ℝ) 1, IsStripMove (Icc (-δ) δ) ρ w₁ w₂ (pairCentre R₀ Θ₀)
      (pairWidth η Θ₀) (pairCentre (Ru u) (Θu u)) fun _ y => Θu u y - Θ₀ y := by
    intro u hu
    have hu0 : 0 ≤ 1 - u := by linarith [hu.2]
    refine isStripMove_pair h1 h12 hη hR₀ hR₀ρ (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
    · have e1 : (1 - u) * η y ≤ (1 - u) * R₀ y :=
        mul_le_mul_of_nonneg_left (by linarith [(hη y hy).2, hR₀ y hy]) hu0
      have e2 : u * η y ≤ u * R y := mul_le_mul_of_nonneg_left (hR y hy).le hu.1
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [hRu, ← h0]
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        linarith [(hη y hy).2, hR₀ y hy]
      · have e3 : u * η y < u * R y := mul_lt_mul_of_pos_left (hR y hy) h0
        show η y < (1 - u) * R₀ y + u * R y
        nlinarith
    · have e1 : (1 - u) * (R₀ y + w₂) ≤ (1 - u) * ρ :=
        mul_le_mul_of_nonneg_left (hR₀ρ y hy) hu0
      have e2 : u * (R y + w₂) ≤ u * ρ := mul_le_mul_of_nonneg_left (hRρ y hy) hu.1
      show (1 - u) * R₀ y + u * R y + w₂ ≤ ρ
      nlinarith
    · have hy' : y ∉ Icc (-δ') δ' := fun hy' => hy (hsub hy')
      refine ⟨?_, ?_⟩
      · show (1 - u) * R₀ y + u * R y = R₀ y
        rw [(hends y hy').1]
        ring
      · rw [show Θu u y - Θ₀ y = 0 by
          show (1 - u) * Θ₀ y + u * Θ y - Θ₀ y = 0
          rw [hΘ y hy']
          ring]
        simp
  haveI := L.isManifold
  haveI := L.t2Space
  have h0 : (L : Set M) = bandSet fun i p => chartMap c c' Z (stripMap w₁ w₂ (pairCentre R₀ Θ₀)
      (pairCentre (Ru 0) (Θu 0)) fun _ y => Θu 0 y - Θ₀ y) (b i p) := by
    rw [hL]
    congr 1
    funext i p
    refine (IsPairPicture.chartMap_stripMap_self hc (fun k y => ?_) (fun k y => ?_) _).symm
    · simp [hRu, hΘu, pairCentre]
    · simp [hΘu]
  have h1' : (L₁ : Set M) = bandSet fun i p => chartMap c c' Z (stripMap w₁ w₂
      (pairCentre R₀ Θ₀) (pairCentre (Ru 1) (Θu 1)) fun _ y => Θu 1 y - Θ₀ y) (b i p) := by
    rw [hL₁]
    have e1 : Ru 1 = R := by
      funext y
      simp [hRu]
    have e2 : Θu 1 = Θ := by
      funext y
      simp [hΘu]
    rw [e1, e2]
  exact P.bandIsotopic_stripMap hb hc hZ (q := fun u => pairCentre (Ru u) (Θu u))
    (φ := fun u _ y => Θu u y - Θ₀ y) hq₀ (fun k => contDiff_pairCentre hRus hΘus k)
    (fun _ => hΘus.sub (hΘ₀s.comp contDiff_snd)) hmu h0 h1'

end Skein.TwoStrand
