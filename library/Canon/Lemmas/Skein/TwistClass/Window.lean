/-
The window in which a component of a framed oriented link is twisted.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Homfly.FramedSkein.Reversal
import Canon.Lemmas.Skein.TwistCount
import Canon.Lemmas.Skein.TwistSurgery
import Canon.Skein.FramingTwistAt

/-!
# The window of a twist

Let the annulus `a` be the twist of the component `k` of a framed oriented link `b`.  The component
is also swept out by a band which runs through a coordinate ball as the flat strip, and `a` sweeps
out the same band with the flat strip replaced by the twisted one.

## Main results

* `Skein.StripSurgery.IsWide.comp_reverse`: a flat strip of a band run backwards.
* `Skein.StripSurgery.IsWide.isBandFamily_twistedStrip`: the twisted strip in its place.
* `Skein.IsFramingTwistAt.exists_window`: the window of a twist.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open StripSurgery

/-- The twisted strip has turned by half a turn at the middle only. -/
theorem twistAngle_lt_pi {t : ℝ} (ht : t < 0) : twistAngle t < Real.pi := by
  have h := Real.smoothTransition_lt_half (x := (t + 1) / 2) (by linarith)
  unfold twistAngle
  nlinarith [Real.pi_pos]

/-- The twisted strip has turned by more than half a turn after the middle. -/
theorem pi_lt_twistAngle {t : ℝ} (ht : 0 < t) : Real.pi < twistAngle t := by
  have h := Real.half_lt_smoothTransition (x := (t + 1) / 2) (by linarith)
  unfold twistAngle
  nlinarith [Real.pi_pos]

/-- The turn of the twisted strip has begun after `-1`. -/
theorem twistAngle_pos {t : ℝ} (ht : -1 < t) : 0 < twistAngle t :=
  mul_pos (by positivity) (Real.smoothTransition.pos_of_pos (by linarith))

/-- The turn of the twisted strip is not complete before `1`. -/
theorem twistAngle_lt_two_pi {t : ℝ} (ht : t < 1) : twistAngle t < 2 * Real.pi := by
  have h := Real.smoothTransition.lt_one_of_lt_one (x := (t + 1) / 2) (by linarith)
  unfold twistAngle
  nlinarith [Real.pi_pos]

/-- Where the twisted strip turns, it is in the plane of the flat strip at the middle only. -/
theorem sin_twistAngle_ne_zero {t : ℝ} (ht : |t| < 1) (h0 : t ≠ 0) :
    Real.sin (twistAngle t) ≠ 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rcases h0.lt_or_gt with h | h
  · exact (Real.sin_pos_of_pos_of_lt_pi (twistAngle_pos h1) (twistAngle_lt_pi h)).ne'
  · rw [← Real.sin_sub_two_pi]
    exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [twistAngle_lt_two_pi h2])
      (by linarith [pi_lt_twistAngle h])).ne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n m : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n}
  {a : ℝ × ℝ → M}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Bands run backwards sweep out the same set. -/
theorem bandSet_comp_reverse (b : Fin n → ℝ × ℝ → M) :
    bandSet (fun i p => b i (-p.1, p.2)) = bandSet b := by
  ext x
  exact ⟨fun ⟨i, s, t, ht, hx⟩ => ⟨i, -s, t, ht, hx⟩,
    fun ⟨i, s, t, ht, hx⟩ => ⟨i, -s, t, ht, by simpa using hx⟩⟩

/-- A wide flat strip of a band is one of the band run backwards. -/
theorem StripSurgery.IsWide.comp_reverse {φ : EuclideanSpace ℝ (Fin 3) → M} {t₀ l e : ℝ}
    (h : IsWide I o b φ k t₀ l e) :
    IsWide I o (fun i p => b i (-p.1, p.2)) φ k (-t₀) (-l) e := by
  have e1 : ∀ t, -(-t₀ + -l * t) = t₀ + l * t := fun t => by ring
  refine ⟨h.isBandFamily.comp_reverse, h.isOrientedBall, neg_ne_zero.2 h.c_ne, h.abs_e,
    fun t ht s hs => ?_, fun t ht s hs => ?_, ?_⟩
  · rw [← h.wide t ht s hs]
    simp only [e1]
  · rw [← h.strip t ht s hs]
    simp only [e1]
  · rw [bandSet_comp_reverse, h.inter]

/-- The bands with the flat strip replaced by the twisted one are a family of bands. -/
theorem StripSurgery.IsWide.isBandFamily_twistedStrip {φ : EuclideanSpace ℝ (Fin 3) → M}
    {t₀ l e : ℝ} (h : IsWide I o b φ k t₀ l e) :
    IsBandFamily I (StripSurgery.strip b φ k t₀ l e twistedStrip) := by
  have h1 := (isBandFamily_surgery h (isStripOn_twistedStrip Fin.elim0)).reindex
    (Fin.castAdd_injective n 0)
  simpa only [surgery_castAdd] using h1

/-- **The window of a twist.**  If `a` is the twist of the component `k` of a framed oriented link,
this component is also swept out by a band `c i₀` which runs forwards through a coordinate ball as
the flat strip, and `a` sweeps out the same band with the twisted strip in the place of the flat
one. -/
theorem IsFramingTwistAt.exists_window [T2Space M] (h : IsFramingTwistAt o b k a) :
    ∃ (m : ℕ) (c : Fin m → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (i₀ : Fin m)
      (t₀ l e : ℝ), IsWide I o c φ i₀ t₀ l e ∧ 0 < l ∧ band b k = band c i₀ ∧
        band (Function.update b k a) k =
          band (StripSurgery.strip c φ i₀ t₀ l e twistedStrip) i₀ := by
  obtain ⟨hb, hba, -, L, L', hL, hL', φ, hφ, ⟨m, c₀, hc₀, hLc, hstrip⟩, hin, hin', hout⟩ := h
  -- the flat strip run forwards
  obtain ⟨c, i₀, t₀, l, e, hw, hl, hset⟩ : ∃ (c : Fin m → ℝ × ℝ → M) (i₀ : Fin m) (t₀ l e : ℝ),
      IsWide I o c φ i₀ t₀ l e ∧ 0 < l ∧ bandSet c = bandSet c₀ := by
    obtain ⟨c, i₀, t₀, l, e, hw, hset⟩ := exists_isWide hc₀ hφ hstrip (hLc ▸ hin)
    rcases hw.c_ne.lt_or_gt with hl | hl
    · exact ⟨_, i₀, _, _, e, hw.comp_reverse, neg_pos.2 hl, (bandSet_comp_reverse c).trans hset⟩
    · exact ⟨c, i₀, t₀, l, e, hw, hl, hset⟩
  -- points of each of the two links which are not on the other
  have hs : Real.sin (twistAngle (1 / 2)) ≠ 0 :=
    sin_twistAngle_ne_zero (by norm_num [abs_of_pos]) (by norm_num)
  have hball : ∀ S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsStripOn 1 S (Fin.elim0 : Fin 0 → _) →
      S (1 / 2, 1) ∈ standardBall := fun S hS => hS.mem _ (by norm_num) _ (by norm_num)
  have hP : φ (flatStrip (1 / 2, 1)) ∉ (L' : Set M) := fun hmem => by
    have h1 := hball flatStrip (isStripOn_flat _)
    obtain ⟨_, ⟨⟨⟨t, s⟩, -, rfl⟩, h2⟩, h3⟩ := hin'.subset ⟨hmem, mem_image_of_mem φ h1⟩
    have h4 := hφ.2.2 h2 h1 h3
    have e0 : t = 1 / 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h4
    have e1 : s / 4 * Real.cos (twistAngle t) = 1 / 4 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h4
    have e2 : s / 4 * Real.sin (twistAngle t) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h4
    rw [(mul_eq_zero.1 e2).resolve_right (e0 ▸ hs)] at e1
    norm_num at e1
  have hP' : φ (twistedStrip (1 / 2, 1)) ∉ (L : Set M) := fun hmem => by
    have h1 := hball twistedStrip (isStripOn_twistedStrip _)
    obtain ⟨_, ⟨⟨⟨t, s⟩, -, rfl⟩, h2⟩, h3⟩ := hin.subset ⟨hmem, mem_image_of_mem φ h1⟩
    have e2 : 0 = 1 / 4 * Real.sin (twistAngle (1 / 2)) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) (hφ.2.2 h2 h1 h3)
    exact hs (by linarith)
  -- the bands of the two links
  have hT := hw.isBandFamily_twistedStrip
  have hLT : bandSet (Function.update b k a) =
      bandSet (StripSurgery.strip c φ i₀ t₀ l e twistedStrip) := by
    have h1 := bandSet_surgery hw (isStripOn_twistedStrip Fin.elim0)
    rw [stripSet, iUnion_of_empty, union_empty, ← twistedStrip_image_inter, ← hin', hset, ← hLc,
      hout, sdiff_union_inter, hL'] at h1
    rw [← h1]
    ext x
    exact ⟨fun ⟨i, s, t, ht, hx⟩ => ⟨i, s, t, ht, by rwa [← surgery_castAdd (m := 0)]⟩,
      fun ⟨i, s, t, ht, hx⟩ => ⟨Fin.castAdd 0 i, s, t, ht, by rwa [surgery_castAdd]⟩⟩
  have key : ∀ {d : Fin n → ℝ × ℝ → M} {d' : Fin m → ℝ × ℝ → M}, IsBandFamily I d →
      IsBandFamily I d' → bandSet d = bandSet d' → ∀ P ∈ band d' i₀, (∀ i, i ≠ k → P ∉ band d i) →
        band d k = band d' i₀ := fun hd hd' h P hP hk => by
    rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
    obtain ⟨σ, hσ⟩ := FinitePieces.exists_equiv hd.isConnected_band
      (fun i => (hd.isCompact_band i).isClosed) hd.pairwise_disjoint_band hd'.isConnected_band
      (fun i => (hd'.isCompact_band i).isClosed) hd'.pairwise_disjoint_band h
    have h1 : σ.symm i₀ = k := by
      by_contra hne
      refine hk _ hne ?_
      rwa [hσ, σ.apply_symm_apply]
    rw [hσ, ← h1, σ.apply_symm_apply]
  have hne : ∀ i, i ≠ k → band (Function.update b k a) i = band b i := fun i hi => by
    rw [band, band, Function.update_of_ne hi]
  have hsub : ∀ {p : ℕ} (d : Fin p → ℝ × ℝ → M) i, band d i ⊆ bandSet d := fun d i =>
    (bandSet_eq_iUnion d).symm ▸ subset_iUnion _ i
  have he : e * e = 1 := hw.e_mul_e
  have hlt : |l * (1 / 2)| < 1 / 2 := by
    have := hw.abs_c_lt
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hes : e ∈ Icc (-1 : ℝ) 1 := abs_le.1 hw.abs_e.le
  refine ⟨m, c, φ, i₀, t₀, l, e, hw, hl, key hb hw.isBandFamily
    (hL.symm.trans (hLc.trans hset.symm)) (φ (flatStrip (1 / 2, 1)))
    ⟨(t₀ + l * (1 / 2), e), ⟨mem_univ _, hes⟩, ?_⟩ fun i hi hPi => hP ?_, key hba hT hLT
    (φ (twistedStrip (1 / 2, 1))) ⟨(t₀ + l * (1 / 2), e), ⟨mem_univ _, hes⟩, ?_⟩
      fun i hi hPi => hP' ?_⟩
  · have := hw.strip (1 / 2) (by norm_num) 1 (by norm_num)
    rwa [mul_one] at this
  · rw [← hne i hi] at hPi
    exact hL' ▸ hsub _ i hPi
  · have h1 := coord_apply hw.c_ne t₀ hlt 0
    rw [Int.cast_zero, add_zero] at h1
    rw [strip_eq_of_le hw (isStripOn_twistedStrip Fin.elim0).flat
      (by rw [h1]; norm_num [abs_of_pos]) hw.abs_e.le, h1, he]
  · rw [hne i hi] at hPi
    exact hL ▸ hsub _ i hPi

end Skein
