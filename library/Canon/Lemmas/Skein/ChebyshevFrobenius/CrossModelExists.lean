/-
Existence of the model of a crossing of two components of a framed link.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.AdaptedTubeSecond
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossModelAssembly
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Pictures

/-!
# Existence of the model of a crossing of two components

Two different bands of a family of bands in an oriented three-manifold which cross in an oriented
ball as the two strands of the standard crossing, the family meeting the ball only in the
crossing, have a cross model (`Skein.KCF.IsCrossModel`): tubes around the two bands adapted to the
ball, and the embedding of the thickened once-punctured torus that they carry.

## Main results

* `Skein.KCF.exists_isCrossModel`: the cross model exists.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A point of a band of a family which lies in the ball of a standard crossing of the family
lies on the upper or on the lower band, within the strip which passes the ball. -/
theorem eq_and_exists_of_mem_image_standardBall {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * t, e₁ * s) = φ (overStrip (t, s)))
    (hunder : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * t, e₂ * s) = φ (underStrip (t, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {k : Fin n} {p : ℝ × ℝ} (hp : |p.2| ≤ 1) (h : b k p ∈ φ '' standardBall) :
    (k = i₁ ∧ ∃ t ∈ Icc (-3 : ℝ) 3, ∃ m : ℤ, t₁ + c₁ * t = p.1 + m) ∨
      k = i₂ ∧ ∃ t ∈ Icc (-3 : ℝ) 3, ∃ m : ℤ, t₂ + c₂ * t = p.1 + m := by
  have hmem : b k p ∈ bandSet b ∩ φ '' standardBall := ⟨⟨k, p.1, p.2, hp, rfl⟩, h⟩
  rw [hinter, crossingTangle_inter_standardBall, image_union] at hmem
  rcases hmem with ⟨-, ⟨q, ⟨hq1, hq2⟩, rfl⟩, hq⟩ | ⟨-, ⟨q, ⟨hq1, hq2⟩, rfl⟩, hq⟩
  · left
    have habs : |e₁ * q.2| ≤ 1 := by
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hq2
    obtain ⟨hk, -, hm⟩ := hb.2.2.2.1 k i₁ p.1 p.2 (t₁ + c₁ * q.1) (e₁ * q.2) hp habs
      (hq.symm.trans (hover q.1 hq1 q.2 hq2).symm)
    exact ⟨hk, q.1, hq1, hm⟩
  · right
    have habs : |e₂ * q.2| ≤ 1 := by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hq2
    obtain ⟨hk, -, hm⟩ := hb.2.2.2.1 k i₂ p.1 p.2 (t₂ + c₂ * q.1) (e₂ * q.2) hp habs
      (hq.symm.trans (hunder q.1 hq1 q.2 hq2).symm)
    exact ⟨hk, q.1, hq1, hm⟩

omit [IsManifold I ∞ M] in
/-- In a Hausdorff manifold a band of a family and the union of the other bands have disjoint
open neighbourhoods. -/
theorem exists_isOpen_band_subset [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i : Fin n) :
    ∃ U W : Set M, IsOpen U ∧ IsOpen W ∧ band b i ⊆ U ∧ (∀ k, k ≠ i → band b k ⊆ W) ∧
      Disjoint U W := by
  have hC : IsCompact (⋃ k ∈ {k : Fin n | k ≠ i}, band b k) :=
    (Set.toFinite _).isCompact_biUnion fun k _ => hb.isCompact_band k
  have hdisj : Disjoint (band b i) (⋃ k ∈ {k : Fin n | k ≠ i}, band b k) :=
    disjoint_iUnion₂_right.2 fun k hk => hb.pairwise_disjoint_band (Ne.symm hk)
  obtain ⟨U, W, hU, hW, hiU, hCW, hUW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hb.isCompact_band i) hC hdisj
  exact ⟨U, W, hU, hW, hiU, fun k hk => (subset_biUnion_of_mem (u := band b) hk).trans hCW, hUW⟩

/-- **The model of a crossing of two components exists.**  Two different bands of a family which
cross in the ball `φ` as the two strands of the standard crossing, the family meeting the ball
only in the crossing, have a cross model: tubes around the two bands, adapted to the ball, with
disjoint ranges off the other bands, and the embedding of the thickened once-punctured torus
carried by them.  On the window of the crossing the two reparametrisations are the affine ones of
the two strips, and the embedding is the one carried by the model map of the data. -/
theorem exists_isCrossModel [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1)
    (hover : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * t, e₁ * s) = φ (overStrip (t, s)))
    (hc₂ : c₂ ≠ 0) (he₂ : |e₂| = 1)
    (hunder : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * t, e₂ * s) = φ (underStrip (t, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    ∃ (S₁ S₂ : ℝ → ℝ) (r : ℝ) (π₁ π₂ : EuclideanSpace ℝ (Fin 3) → M)
      (j : Surface.puncturedTorus × ℝ → M), IsCrossModel o φ b i₁ i₂ S₁ S₂ e₁ e₂ r π₁ π₂ j ∧
        (∀ x, |x - 1 / 2| ≤ 5 / 16 → S₁ x = t₁ + c₁ * (8 * (x - 1 / 2))) ∧
        (∀ y, |y - 1 / 2| ≤ 5 / 16 → S₂ y = t₂ + c₂ * (8 * (y - 1 / 2))) ∧
        IsCrossData o φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ r π₁ π₂ ∧ j = crossEmbedding φ π₁ π₂ r := by
  have hstrand := fun {k : Fin n} {p : ℝ × ℝ} (hp : |p.2| ≤ 1) (h : b k p ∈ φ '' standardBall) =>
    eq_and_exists_of_mem_image_standardBall hb he₁ he₂ hover hunder hinter hp h
  -- each of the two cores meets the ball only along its strip
  have hout₁ : ∀ s, b i₁ (s, 0) ∈ φ '' standardBall → ∃ k : ℤ, |s - t₁ - k| ≤ 3 * |c₁| := by
    intro s hs
    rcases hstrand (p := (s, 0)) (by simp) hs with ⟨-, t, ht, m, hm⟩ | ⟨h, -⟩
    · refine ⟨-m, ?_⟩
      have : s - t₁ - ((-m : ℤ) : ℝ) = c₁ * t := by
        push_cast
        linarith
      rw [this, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) (abs_nonneg _)
    · exact absurd h hne
  have hout₂ : ∀ s, b i₂ (s, 0) ∈ φ '' standardBall → ∃ k : ℤ, |s - t₂ - k| ≤ 3 * |c₂| := by
    intro s hs
    rcases hstrand (p := (s, 0)) (by simp) hs with ⟨h, -⟩ | ⟨-, t, ht, m, hm⟩
    · exact absurd h.symm hne
    · refine ⟨-m, ?_⟩
      have : s - t₂ - ((-m : ℤ) : ℝ) = c₂ * t := by
        push_cast
        linarith
      rw [this, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) (abs_nonneg _)
  -- disjoint neighbourhoods of the two bands, off the other bands
  obtain ⟨U₁, W₁, hU₁, hW₁, hiU₁, hkW₁, hUW₁⟩ := exists_isOpen_band_subset hb i₁
  obtain ⟨U₂, W₂, hU₂, hW₂, hiU₂, hkW₂, hUW₂⟩ := exists_isOpen_band_subset hb i₂
  have hcore : ∀ (i : Fin n) (s : ℝ), b i (s, 0) ∈ band b i := fun i s =>
    ⟨(s, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  have hmemband : ∀ (k : Fin n) (p : ℝ × ℝ), |p.2| ≤ 1 → b k p ∈ band b k := fun k p hp =>
    ⟨p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩
  have hhill : ∀ t, |hill t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [hill_nonneg t], hill_le_one t⟩
  -- the two adapted tubes
  obtain ⟨S₁, r₁, π₁, hT₁, hπ₁, hS₁⟩ := exists_isAdaptedTube_alongFirst o hE hφ (hb.1 i₁)
    (hb.2.1 i₁) (fun s => hb.2.2.1 i₁ s 0 (by simp))
    (fun s s' h => (hb.2.2.2.1 i₁ i₁ s 0 s' 0 (by simp) (by simp) h).2.2)
    (fun s => hb.2.2.2.2 i₁ s 0 (by simp)) hc₁ he₁ contDiff_hill hhill hover hout₁
    (hU₁.inter hW₂) fun s => ⟨hiU₁ (hcore i₁ s), hkW₂ i₁ hne (hcore i₁ s)⟩
  obtain ⟨S₂, r₂, π₂, hT₂, hπ₂, hS₂⟩ := exists_isAdaptedTube_alongSecond o hE hφ (hb.1 i₂)
    (hb.2.1 i₂) (fun s => hb.2.2.1 i₂ s 0 (by simp))
    (fun s s' h => (hb.2.2.2.1 i₂ i₂ s 0 s' 0 (by simp) (by simp) h).2.2)
    (fun s => hb.2.2.2.2 i₂ s 0 (by simp)) hc₂ he₂ (h := fun t => -hill t) contDiff_hill.neg
    (fun t => by rw [abs_neg]; exact hhill t) hunder hout₂
    (hU₂.inter hW₁) fun s => ⟨hiU₂ (hcore i₂ s), hkW₁ i₂ hne.symm (hcore i₂ s)⟩
  -- a common radius
  have hr₁ := hT₁.radius_pos
  have hr₂ := hT₂.radius_pos
  have hr : 0 < min r₁ r₂ / 6 := by positivity
  have h6 : 6 * (min r₁ r₂ / 6) = min r₁ r₂ := by ring
  have hdata : IsCrossData o φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (min r₁ r₂ / 6) π₁ π₂ :=
    { ball := hφ
      tube₁ := hT₁.mono (by positivity) (by rw [h6]; exact min_le_left _ _)
      tube₂ := hT₂.mono (by positivity) (by rw [h6]; exact min_le_right _ _)
      side₁ := he₁
      side₂ := he₂
      disjoint_tubes := disjoint_of_subset hπ₁ hπ₂ <|
        disjoint_of_subset inter_subset_left inter_subset_right hUW₁ }
  refine ⟨S₁, S₂, min r₁ r₂ / 6, π₁, π₂, crossEmbedding φ π₁ π₂ (min r₁ r₂ / 6),
    hdata.isCrossModel ?_ ?_ ?_, hS₁, hS₂, hdata, rfl⟩
  · intro k hk p hp hmem
    exact disjoint_left.1 hUW₁ (hπ₁ hmem).1 (hkW₁ k hk (hmemband k p hp))
  · intro k hk p hp hmem
    exact disjoint_left.1 hUW₂ (hπ₂ hmem).1 (hkW₂ k hk (hmemband k p hp))
  · intro k hk₁ hk₂ p hp hmem
    rcases hstrand hp hmem with ⟨h, -⟩ | ⟨h, -⟩
    · exact hk₁ h
    · exact hk₂ h

end Skein.KCF
