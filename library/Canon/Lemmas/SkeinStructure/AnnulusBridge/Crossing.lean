/-
The crossing relation of the skein of a plane region for bands in space.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.SmoothBands
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Value
import Canon.Lemmas.Skein.SameSideManifold

/-!
# The crossing relation

A skein triple of bands over a plane region, in an oriented cube over the region, gives the
crossing relation between the elements of the three families in the framed Homfly skein.

## Main results

* `SkeinStructure.BandBridge.bandValue_triple_upright`: for an upright crossing.
* `SkeinStructure.BandBridge.bandValue_triple`: for every triple.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] {F : Set ℂ} {v : Rˣ} {z : R} {n m : ℕ} {J φ : R3 → R3}
  {bp bm : Fin n → ℝ × ℝ → R3} {bz : Fin m → ℝ × ℝ → R3}

/-- The arcs of the crossing are injective together. -/
theorem injective_crossArcs : Injective fun p : Fin 2 × ℝ => crossArcs p.1 p.2 := by
  rintro ⟨r, x⟩ ⟨r', y⟩ e
  have h0 := congrArg (fun p : R3 => p 0) e
  have h1 := congrArg (fun p : R3 => p 1) e
  have h2 := congrArg (fun p : R3 => p 2) e
  fin_cases r <;> fin_cases r' <;>
    simp [crossArcs, Knot.overArc, Knot.underArc] at h0 h1 h2
  · simp [h0]
  · subst h0 h1
    linarith [hill_zero]
  · subst h0 h1
    linarith [hill_zero]
  · simp [h1]

/-- The arcs of the smoothing are injective together. -/
theorem injective_smoothArcs : Injective fun p : Fin 2 × ℝ => smoothArcs p.1 p.2 := by
  rintro ⟨r, x⟩ ⟨r', y⟩ e
  have h0 := congrArg (fun p : R3 => p 0) e
  have h1 := congrArg (fun p : R3 => p 1) e
  fin_cases r <;> fin_cases r' <;>
    simp [smoothArcs, Homfly.smoothingArc] at h0 h1
  all_goals
    obtain rfl : x = y := by linarith
  · rfl
  · linarith [smoothAbs_pos x]
  · linarith [smoothAbs_pos x]
  · rfl

/-- The elements of three classes related by a crossing relator. -/
theorem classValue_sub {Tp Tm Tz : ClosedLink F} (hφ : IsChartIn (thickening F) φ)
    (hp : ShowsPicture φ positiveCrossing Tp) (hm : ShowsPicture φ negativeCrossing Tm)
    (hz : ShowsPicture φ orientedSmoothing Tz) (hpm : AgreeOff φ Tp Tm) (hpz : AgreeOff φ Tp Tz) :
    ClosedSkein.mk 1 v z Tp - ClosedSkein.mk 1 v z Tm = z • ClosedSkein.mk 1 v z Tz := by
  have h : Finsupp.single (Quot.mk _ Tp) (1 : R) - Finsupp.single (Quot.mk _ Tm) 1 -
      z • Finsupp.single (Quot.mk _ Tz) 1 ∈ Submodule.span R
        (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) 1 v z ∪ circleRelators F v z) :=
    Submodule.subset_span <| Or.inl <| Or.inl
      ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, by simp⟩
  have := (ClosedSkein.proj_eq_proj_iff (x := 1) (v := v) (z := z)).2 h
  rwa [map_sub, map_smul] at this

/-- **The crossing relation of an upright crossing.** -/
theorem bandValue_triple_upright {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}
    (h : IsCubeCrossing J φ bp i₁ i₂ t₁ c₁ t₂ c₂)
    (hφ : IsChartIn (thickening F) φ) (hp : IsBandsIn F bp) (hm : IsBandsIn F bm)
    (hz : IsBandsIn F bz) (hover : IsPiece φ oppositeUnderStrip bm i₁ t₁ c₁ 1)
    (hunder : IsPiece φ oppositeOverStrip bm i₂ t₂ c₂ (-1))
    (hout : ∀ i s t, |t| ≤ 1 → bp i (s, t) ∉ φ '' standardBall → bm i (s, t) = bp i (s, t))
    (hzin : bandSet bz ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hzout : bandSet bz \ φ '' standardBall = bandSet bp \ φ '' standardBall)
    (hruns : RunsAlong (φ '' standardBall) bz bp) :
    bandValue F v z bp hp - bandValue F v z bm hm = z • bandValue F v z bz hz := by
  have hC := h.chart
  obtain ⟨hmF, hmon, hmcore⟩ := h.core_data_mirror hp hm hover hunder hout
  obtain ⟨l, b, hbI, hbset, hbF, hbruns, hbcore, hbon, hball, hbout⟩ :=
    h.exists_smoothing hp hφ.2
  obtain ⟨χ, hχ⟩ := exists_bump hC.contDiff_inv hp hC.isClosed_cube (h.standsUp hp)
  have hclass : bandClass F b hbI = bandClass F bz hz := by
    refine bandClass_eq_of_runsAlong hbI hz hp.1 hC.isClosed_cube ?_ ?_
      (fun j x t ht hmem => h.mid_mem hp ht hmem) hbruns hruns hbout
    · rw [hbset, ← hzout, ← hzin, sdiff_union_inter]
    · rw [hbset, union_sdiff_distrib, union_subset_iff]
      exact ⟨sdiff_subset.trans sdiff_subset, fun x hx => absurd
          (image_mono inter_subset_right hx.1) hx.2⟩
  rw [bandValue_congr (h' := hz) (h := hbI) hclass |>.symm,
    bandValue_eq_mk (bandClass_eq_mixField hC.contDiff_inv hp hp hχ follows_self),
    bandValue_eq_mk (bandClass_eq_mixField hC.contDiff_inv hp hm hχ hmF),
    bandValue_eq_mk (bandClass_eq_mixField hC.contDiff_inv hp hbI hχ hbF)]
  refine classValue_sub hφ ?_ ?_ ?_ ?_ ?_
  · refine showsPicture_of_arcs hC.injOn hC.det_pos hC.fderiv_left_inv hχ.2.1
      injective_crossArcs (fun i s hs => ?_) fun r x hx => ?_
    · obtain ⟨r, x, h1, h2, h3, -⟩ := h.core_data hp hs
      exact ⟨r, x, h1, h2, h3⟩
    · fin_cases r
      · refine ⟨i₁, t₁ + c₁ * x, ?_⟩
        have hx' : x ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by simpa [crossArcs, Knot.overArc] using hx 0)
        simpa [crossArcs, Knot.overArc, overStrip] using h.overPiece x hx' 0 (by norm_num)
      · refine ⟨i₂, t₂ + c₂ * x, ?_⟩
        have hx' : x ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by simpa [crossArcs, Knot.underArc] using hx 1)
        simpa [crossArcs, Knot.underArc, underStrip] using h.underPiece x hx' 0 (by norm_num)
  · refine showsPicture_of_arcs (α := fun r t => Knot.mirrorMap (crossArcs r t)) hC.injOn
      hC.det_pos hC.fderiv_left_inv hχ.2.1 (fun p q e => ?_) hmon fun r x hx => ?_
    · exact injective_crossArcs (Knot.mirrorMap.injective e)
    · fin_cases r
      · refine ⟨i₁, t₁ + c₁ * x, ?_⟩
        have hx' : x ∈ Icc (-3 : ℝ) 3 :=
          abs_le.1 (by simpa [crossArcs, Knot.overArc, Knot.mirrorMap_apply] using hx 0)
        simpa [crossArcs, Knot.overArc, oppositeUnderStrip, Knot.mirrorMap_apply] using
          hover x hx' 0 (by norm_num)
      · refine ⟨i₂, t₂ + c₂ * x, ?_⟩
        have hx' : x ∈ Icc (-3 : ℝ) 3 :=
          abs_le.1 (by simpa [crossArcs, Knot.underArc, Knot.mirrorMap_apply] using hx 1)
        simpa [crossArcs, Knot.underArc, oppositeOverStrip, Knot.mirrorMap_apply] using
          hunder x hx' 0 (by norm_num)
  · exact showsPicture_of_arcs hC.injOn hC.det_pos hC.fderiv_left_inv hχ.2.1
      injective_smoothArcs hbon hball
  · exact agreeOff_of_follows hp hm hmF fun j s hs => ⟨j, s, hmcore j s hs⟩
  · exact agreeOff_of_follows hp hbI hbF hbcore

/-- **The crossing relation** of a skein triple in a cube over the region. -/
theorem bandValue_triple (hφ : IsChartIn (thickening F) φ) (hp : IsBandsIn F bp)
    (hm : IsBandsIn F bm) (hz : IsBandsIn F bz) {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (hc₁ : 0 < c₁) (he₁ : |e₁| = 1) (hc₂ : 0 < c₂) (he₂ : |e₂| = 1)
    (hov : IsPiece φ overStrip bp i₁ t₁ c₁ e₁)
    (hmov : IsPiece φ oppositeUnderStrip bm i₁ t₁ c₁ e₁)
    (hun : IsPiece φ underStrip bp i₂ t₂ c₂ e₂)
    (hmun : IsPiece φ oppositeOverStrip bm i₂ t₂ c₂ e₂)
    (hinter : bandSet bp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hout : ∀ i s t, |t| ≤ 1 → bp i (s, t) ∉ φ '' standardBall → bm i (s, t) = bp i (s, t))
    (hzin : bandSet bz ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hzout : bandSet bz \ φ '' standardBall = bandSet bp \ φ '' standardBall)
    (hruns : RunsAlong (φ '' standardBall) bz bp) :
    bandValue F v z bp hp - bandValue F v z bm hm = z • bandValue F v z bz hz := by
  obtain ⟨J, hJ⟩ := exists_isCubeChart hφ.1
  set ε : Fin n → ℝ := fun i => if i = i₁ then e₁ else if i = i₂ then -e₂ else 1 with hεdef
  have hε₁ : ε i₁ = e₁ := if_pos rfl
  have hε₂ : ε i₂ = -e₂ := by
    by_cases hii : i₂ = i₁
    · subst hii
      rw [hε₁]
      have he := mul_eq_neg_one_of_crossing_of_eq hp.1 (contMDiff_iff_contDiff.2 hJ.contDiff)
        hJ.injOn (mul_pos hc₁ hc₂) he₁ he₂ hov hun hinter hz.1 hzin hzout.symm
      linear_combination e₂ * he - e₁ * (mul_self_eq_one_iff.2 ((abs_eq zero_le_one).1 he₂))
    · simp [hεdef, hii]
  have hε : ∀ i, |ε i| = 1 := fun i => by
    simp only [hεdef]
    split_ifs <;> simp [he₁, he₂]
  have hεsq : ∀ i, ε i * ε i = 1 := fun i => by rw [← abs_mul_abs_self, hε, one_mul]
  have hI : ∀ {b : Fin n → ℝ × ℝ → R3}, IsBandsIn F b →
      IsBandsIn F fun i q => b i (q.1, ε i * q.2) := by
    intro b hb
    refine ⟨hb.1.comp_sign fun i => (abs_eq zero_le_one).1 (hε i), ?_⟩
    rintro x ⟨i, s, t, ht, rfl⟩
    exact hb.2 ⟨i, s, ε i * t, by rw [abs_mul, hε, one_mul]; exact ht, rfl⟩
  have hset : bandSet (fun i q => bp i (q.1, ε i * q.2)) = bandSet bp := by
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, ε i * t, by rw [abs_mul, hε, one_mul]; exact ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, ε i * t, by rw [abs_mul, hε, one_mul]; exact ht,
        by simp only [← mul_assoc, hεsq, one_mul]⟩
  have he1 : ∀ s : ℝ, ε i₁ * (1 * s) = e₁ * s := fun s => by rw [hε₁, one_mul]
  have he2 : ∀ s : ℝ, ε i₂ * (-1 * s) = e₂ * s := fun s => by rw [hε₂]; ring
  have hcross : IsCubeCrossing J φ (fun i q => bp i (q.1, ε i * q.2)) i₁ i₂ t₁ c₁ t₂ c₂ :=
    ⟨hJ, hc₁, hc₂, fun x hx s hs => by simp only [he1]; exact hov x hx s hs,
      fun x hx s hs => by simp only [he2]; exact hun x hx s hs, by rw [hset]; exact hinter⟩
  have key := bandValue_triple_upright (v := v) (z := z) hcross hφ (hI hp) (hI hm) hz
    (fun x hx s hs => by simp only [he1]; exact hmov x hx s hs)
    (fun x hx s hs => by simp only [he2]; exact hmun x hx s hs)
    (fun i s t ht hn => hout i s _ (by rw [abs_mul, hε, one_mul]; exact ht) hn) hzin
    (by rw [hset]; exact hzout)
    (fun i s hs => by
      obtain ⟨j, d, ρ, hd, hρ, he⟩ := hruns i s hs
      exact ⟨j, d, ρ, hd, hρ, fun u hu => by simpa using he u hu⟩)
  rwa [bandValue_congr (bandClass_comp_sign hp hε (hI hp)),
    bandValue_congr (bandClass_comp_sign hm hε (hI hm))] at key

end SkeinStructure.BandBridge
