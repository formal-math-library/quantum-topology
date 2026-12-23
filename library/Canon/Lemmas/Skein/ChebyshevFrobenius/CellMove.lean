import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.StripBands
import Canon.Lemmas.Skein.AffineWindow
import Canon.Lemmas.Skein.PieceReparam

/-!
# One-strand moves in a cell

A *cell* of a family of bands is an oriented coordinate ball which the family meets in one
piece of one band, entering and leaving as the flat strip of the ball (`Skein.KCF.IsCell`);
nothing is assumed on the parametrisation of the band inside the cell.  Since a framed link is
the set swept out by its bands, this is enough for strip surgery:

* `Skein.KCF.IsCell.exists_isWide`: the band can be run through the cell as the flat strip, the
  family staying the same outside the cell;
* `Skein.KCF.IsCell.exists_move`: if the family meets the cell in the image of a strip `S₀`
  which is joined to a strip `S₁` by a family of germs of strips, then replacing the one by the
  other gives an isotopic framed link, with the new strip as a lengthwise piece of a band.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

/-- **Change of speed through a cell.**  A smooth function with derivative of one sign which is
`p₀ + c₀ (t + 3)` for `t ≤ -2` and `p₁ + c₁ (t - 3)` for `2 ≤ t`. -/
theorem exists_cell_speed {p₀ c₀ p₁ c₁ : ℝ} (h0 : 0 < c₀ * (p₁ - p₀)) (h1 : 0 < c₁ * (p₁ - p₀))
    (hadd : |c₀| + |c₁| < |p₁ - p₀|) :
    ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ ((∀ y, 0 < deriv S y) ∨ ∀ y, deriv S y < 0) ∧
      (∀ t, t ≤ -2 → S t = p₀ + c₀ * (t + 3)) ∧ ∀ t, 2 ≤ t → S t = p₁ + c₁ * (t - 3) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = p₁ - p₀ - c₀ - c₁ := ⟨_, rfl⟩
  have hD0 : D ≠ 0 ∧ 0 < c₀ / D ∧ 0 < c₁ / D := by
    rcases lt_trichotomy (p₁ - p₀) 0 with hL | hL | hL
    · have hc0 : c₀ < 0 := by nlinarith
      have hc1 : c₁ < 0 := by nlinarith
      rw [abs_of_neg hc0, abs_of_neg hc1, abs_of_neg hL] at hadd
      have hDneg : D < 0 := by rw [hD]; linarith
      exact ⟨hDneg.ne, div_pos_of_neg_of_neg hc0 hDneg, div_pos_of_neg_of_neg hc1 hDneg⟩
    · rw [hL, mul_zero] at h0
      exact absurd h0 (lt_irrefl _)
    · have hc0 : 0 < c₀ := by nlinarith
      have hc1 : 0 < c₁ := by nlinarith
      rw [abs_of_pos hc0, abs_of_pos hc1, abs_of_pos hL] at hadd
      have hDpos : 0 < D := by rw [hD]; linarith
      exact ⟨hDpos.ne', div_pos hc0 hDpos, div_pos hc1 hDpos⟩
  obtain ⟨hDne, hl0, hl1⟩ := hD0
  obtain ⟨ε, τ, hε, -, hτ, hτpos, hτ0, hτ1, -⟩ :=
    PieceLink.exists_reparam (l₀ := 4 * (c₀ / D)) (l₁ := 4 * (c₁ / D)) (by positivity)
      (by positivity)
  have hτd : Differentiable ℝ τ := hτ.differentiable (by simp)
  refine ⟨fun t => p₀ + c₀ + D * τ ((t + 2) / 4), ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (hτ.comp (by fun_prop)))
  · have hder : ∀ y, deriv (fun t => p₀ + c₀ + D * τ ((t + 2) / 4)) y =
        D * (deriv τ ((y + 2) / 4) * (1 / 4)) := fun y => by
      have h1 : HasDerivAt (fun t : ℝ => (t + 2) / 4) (1 / 4) y := by
        have := ((hasDerivAt_id y).add_const 2).div_const 4
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => τ ((t + 2) / 4)) (deriv τ ((y + 2) / 4) * (1 / 4)) y :=
        (hτd _).hasDerivAt.comp y h1
      exact ((h2.const_mul D).const_add (p₀ + c₀)).deriv
    rcases lt_or_gt_of_ne hDne with hneg | hpos
    · refine Or.inr fun y => ?_
      rw [hder]
      have := hτpos ((y + 2) / 4)
      nlinarith
    · refine Or.inl fun y => ?_
      rw [hder]
      have := hτpos ((y + 2) / 4)
      positivity
  · show p₀ + c₀ + D * τ ((t + 2) / 4) = p₀ + c₀ * (t + 3)
    rw [hτ0 _ (by linarith)]
    field_simp
    ring
  · show p₀ + c₀ + D * τ ((t + 2) / 4) = p₁ + c₁ * (t - 3)
    rw [hτ1 _ (by linarith)]
    field_simp
    rw [hD]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **Replacing a window of a band by the flat strip of a ball.**  Let the band `b i₀` of a
family of bands be, near the two ends of the window `t₀ + c t`, `|t| ≤ 3`, the flat strip of the
oriented coordinate ball `γ`, and let the family meet the ball only along this window.  Then the
band can be replaced on the window by the flat strip: the new family has the same bands
elsewhere. -/
theorem exists_isBandFamily_flat_window {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) {γ : EuclideanSpace ℝ (Fin 3) → M} (hγ : IsOrientedBall o γ)
    {i₀ : Fin n} {t₀ c e : ℝ}
    (hc : c ≠ 0) (hc6 : |c| < 1 / 6) (he : |e| = 1)
    (hends : ∀ t, 2 ≤ |t| → |t| ≤ 3 → ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (t₀ + c * t, e * s) = γ !₂[t, s / 4, 0])
    (hmeet : ∀ i τ s, |s| ≤ 1 → b i (τ, s) ∈ γ '' standardBall →
      i = i₀ ∧ |coord t₀ c τ| ≤ 3) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsBandFamily I b' ∧
      (∀ i, i ≠ i₀ → ∀ τ s, |s| ≤ 1 → b' i (τ, s) = b i (τ, s)) ∧
      (∀ τ s, |s| ≤ 1 → 5 / 2 < |coord t₀ c τ| → b' i₀ (τ, s) = b i₀ (τ, s)) ∧
      ∀ τ s, |s| ≤ 1 → |coord t₀ c τ| ≤ 3 →
        b' i₀ (τ, s) = γ !₂[coord t₀ c τ, e * s / 4, 0] := by
  classical
  have hee : e * e = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 he with h | h <;> rw [h] <;> norm_num
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have hes : ∀ s : ℝ, |s| ≤ 1 → |e * s| ≤ 1 := fun s hs => by rwa [abs_mul, he, one_mul]
  -- the old band near the ends of the window
  have hold : ∀ τ s, |s| ≤ 1 → 2 ≤ |coord t₀ c τ| → |coord t₀ c τ| ≤ 3 →
      b i₀ (τ, s) = γ !₂[coord t₀ c τ, e * s / 4, 0] := by
    intro τ s hs h2 h3
    have e1 := hends (coord t₀ c τ) h2 h3 (e * s) (abs_le.1 (hes s hs))
    rw [← mul_assoc, hee, one_mul] at e1
    rw [← e1]
    have e2 := apply_add_int_of_periodic (hb.2.1 i₀) (round (τ - t₀)) (t₀ + c * coord t₀ c τ) s
    rw [mul_coord hc] at e2
    exact e2
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℝ × ℝ → M, F = fun i p =>
      if i = i₀ ∧ |coord t₀ c p.1| ≤ 5 / 2 then γ !₂[coord t₀ c p.1, e * p.2 / 4, 0]
      else b i p := ⟨_, rfl⟩
  have hFflat : ∀ τ s, |coord t₀ c τ| ≤ 5 / 2 →
      F i₀ (τ, s) = γ !₂[coord t₀ c τ, e * s / 4, 0] := fun τ s h => by
    rw [hF]
    exact if_pos ⟨rfl, h⟩
  have hFold : ∀ i τ s, ¬(i = i₀ ∧ |coord t₀ c τ| ≤ 5 / 2) → F i (τ, s) = b i (τ, s) :=
    fun i τ s h => by
      rw [hF]
      exact if_neg h
  -- the new band on the whole window
  have hFwin : ∀ τ s, |s| ≤ 1 → |coord t₀ c τ| ≤ 3 →
      F i₀ (τ, s) = γ !₂[coord t₀ c τ, e * s / 4, 0] := by
    intro τ s hs h3
    by_cases h : |coord t₀ c τ| ≤ 5 / 2
    · exact hFflat τ s h
    · rw [hFold i₀ τ s fun h' => h h'.2]
      exact hold τ s hs (by linarith [not_le.1 h]) h3
  have hmemball : ∀ τ s, |s| ≤ 1 → |coord t₀ c τ| ≤ 3 →
      (!₂[coord t₀ c τ, e * s / 4, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun τ s hs h3 =>
    StripSurgery.flat_mem_standardBall h3 (hes s hs)
  -- the points of the new bands in the ball
  have hrep : ∀ i τ s, |s| ≤ 1 → F i (τ, s) ∈ γ '' standardBall →
      i = i₀ ∧ |coord t₀ c τ| ≤ 3 := by
    intro i τ s hs hmem
    by_cases h : i = i₀ ∧ |coord t₀ c τ| ≤ 5 / 2
    · exact ⟨h.1, by linarith [h.2]⟩
    · rw [hFold i τ s h] at hmem
      exact hmeet i τ s hs hmem
  have hrep' : ∀ i τ s, |s| ≤ 1 → F i (τ, s) ∉ γ '' standardBall → F i (τ, s) = b i (τ, s) := by
    intro i τ s hs hmem
    by_cases h : i = i₀ ∧ |coord t₀ c τ| ≤ 5 / 2
    · obtain ⟨rfl, h⟩ := h
      rw [hFflat τ s h] at hmem
      exact absurd ⟨_, hmemball τ s hs (by linarith), rfl⟩ hmem
    · exact hFold i τ s h
  have hper : ∀ i s t, |t| ≤ 1 → F i (s + 1, t) = F i (s, t) := by
    intro i τ s _
    rw [hF]
    simp only [coord_add_one]
    rw [hb.2.1]
  have hint : ∀ i s t, |t| ≤ 1 → I.IsInteriorPoint (F i (s, t)) := by
    intro i τ s hs
    by_cases h : i = i₀ ∧ |coord t₀ c τ| ≤ 5 / 2
    · obtain ⟨rfl, h⟩ := h
      rw [hFflat τ s h]
      exact isInteriorPoint_of_isOrientedBall hγ _
    · rw [hFold i τ s h]
      exact hb.2.2.2.2 i τ s hs
  have hloc : ∀ i s t, |t| ≤ 1 → ∃ O ∈ 𝓝 ((s, t) : ℝ × ℝ), ∃ R : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ R O ∧ (∀ q ∈ O, |q.2| ≤ 1 → F i q = R q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I R (s, t)) := by
    intro i τ s hs
    by_cases h : i = i₀ ∧ |coord t₀ c τ| ≤ 2
    · obtain ⟨rfl, h⟩ := h
      obtain ⟨k, hk⟩ : ∃ k : ℤ, k = round (τ - t₀) := ⟨_, rfl⟩
      have hgap : |τ - t₀ - k| < 1 / 2 := by
        have h1 := abs_coord t₀ c τ
        rw [h1, div_le_iff₀ (abs_pos.2 hc)] at h
        rw [hk]
        unfold gap at h
        linarith
      have hev1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (τ, s), round (q.1 - t₀) = k := by
        have hcont : ContinuousAt (fun q : ℝ × ℝ => q.1 - t₀) (τ, s) := by fun_prop
        exact hcont.eventually (eventually_round_eq hgap)
      have hev2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (τ, s), |coord t₀ c q.1| < 5 / 2 := by
        have hcont : ContinuousAt (fun q : ℝ × ℝ => |coord t₀ c q.1|) (τ, s) :=
          ((continuous_abs_coord t₀).comp continuous_fst).continuousAt
        exact hcont.eventually (gt_mem_nhds (by linarith))
      obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), g = fun q =>
          (fun q' : ℝ × ℝ => (!₂[q'.1, q'.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)))
            ((q.1 - (t₀ + k)) / c, e * q.2) :=
        ⟨_, rfl⟩
      have hflatsm : ContDiff ℝ ∞
          (fun q' : ℝ × ℝ => (!₂[q'.1, q'.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) :=
        (isStripOn_flat Fin.elim0).contDiff
      have hgsm : ContDiff ℝ ∞ g := by
        rw [hg]
        exact hflatsm.comp (((contDiff_fst.sub contDiff_const).div_const c).prodMk
          (contDiff_const.mul contDiff_snd))
      refine ⟨{q | round (q.1 - t₀) = k ∧ |coord t₀ c q.1| < 5 / 2}, hev1.and hev2,
        fun q => γ (g q), (hγ.1.comp hgsm.contMDiff).contMDiffOn, fun q hq _ => ?_, ?_⟩
      · obtain ⟨hq1, hq2⟩ := hq
        rw [show q = (q.1, q.2) from rfl, hFflat q.1 q.2 hq2.le, hg]
        simp only [coord, hq1]
        rw [sub_sub]
      · have hp : ((τ - (t₀ + k)) / c, e * s) = (coord t₀ c τ, e * s) := by
          rw [coord, sub_sub, hk]
        have h1 := injective_fderiv_comp_affine
          (S := fun q' : ℝ × ℝ => (!₂[q'.1, q'.2 / 4, 0] : EuclideanSpace ℝ (Fin 3)))
          (a := t₀ + k) hc he0
          (p := (τ, s)) ((hflatsm.differentiable (by simp)).differentiableAt)
          (by
            rw [hp]
            exact (isStripOn_flat Fin.elim0).injective_fderiv _ (abs_le.1 (by linarith)) _
              (hes s hs))
        rw [hg]
        exact injective_mfderiv_comp_of_isOrientedBall hγ h1.1 h1.2
    · have hopen : IsOpen {q : ℝ × ℝ | i = i₀ → 2 < |coord t₀ c q.1|} := by
        by_cases hi : i = i₀
        · have : {q : ℝ × ℝ | i = i₀ → 2 < |coord t₀ c q.1|} =
              {q : ℝ × ℝ | 2 < |coord t₀ c q.1|} := by
            ext q
            simp [hi]
          rw [this]
          exact isOpen_lt continuous_const ((continuous_abs_coord t₀).comp continuous_fst)
        · have : {q : ℝ × ℝ | i = i₀ → 2 < |coord t₀ c q.1|} = univ := by
            ext q
            simp [hi]
          rw [this]
          exact isOpen_univ
      refine ⟨{q : ℝ × ℝ | i = i₀ → 2 < |coord t₀ c q.1|},
        hopen.mem_nhds fun hi => not_le.1 fun h' => h ⟨hi, h'⟩, b i,
        (hb.1 i).contMDiffOn, fun q hq hq1 => ?_, hb.2.2.1 i τ s hs⟩
      by_cases h' : i = i₀ ∧ |coord t₀ c q.1| ≤ 5 / 2
      · obtain ⟨rfl, h'⟩ := h'
        rw [show q = (q.1, q.2) from rfl, hFflat q.1 q.2 h']
        exact (hold q.1 q.2 hq1 (hq rfl).le (by linarith)).symm
      · exact hFold i q.1 q.2 h'
  have hinj : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → F i (s, t) = F j (s', t') →
      i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k := by
    intro i j τ s τ' s' hs hs' heq
    by_cases hmem : F i (τ, s) ∈ γ '' standardBall
    · obtain ⟨rfl, h3⟩ := hrep i τ s hs hmem
      obtain ⟨rfl, h3'⟩ := hrep j τ' s' hs' (heq ▸ hmem)
      rw [hFwin τ s hs h3, hFwin τ' s' hs' h3'] at heq
      have hP := hγ.2.2 (hmemball τ s hs h3) (hmemball τ' s' hs' h3') heq
      have h0 : coord t₀ c τ = coord t₀ c τ' := by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hP
        simpa using this
      have h1 : e * s / 4 = e * s' / 4 := by
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hP
        simpa using this
      refine ⟨rfl, ?_, exists_int_of_coord_eq hc h0⟩
      have h2 : e * s = e * s' := by linarith
      exact mul_left_cancel₀ he0 h2
    · have hmem' : F j (τ', s') ∉ γ '' standardBall := heq ▸ hmem
      rw [hrep' i τ s hs hmem, hrep' j τ' s' hs' hmem'] at heq
      exact hb.2.2.2.1 i j τ s τ' s' hs hs' heq

  obtain ⟨b', hb', hb'F⟩ := exists_isBandFamily_of_local_strip F hper hint hloc hinj
  refine ⟨b', hb', fun i hi τ s hs => ?_, fun τ s hs h => ?_, fun τ s hs h => ?_⟩
  · rw [hb'F i τ s hs, hFold i τ s fun h => hi h.1]
  · rw [hb'F i₀ τ s hs, hFold i₀ τ s fun h' => absurd h'.2 (not_le.2 h)]
  · rw [hb'F i₀ τ s hs, hFwin τ s hs h]

variable (I) in
/-- The band `b i₀` passes once through the oriented coordinate ball `γ` (a CELL): the family
meets the cell exactly in the piece of the band `i₀` between the parameters `p₀` and `p₁`; the
band enters as the flat strip, `b i₀ (p₀ + c₀ (t + 3), e s) = γ (t, s / 4, 0)` for
`t ∈ [-3, -2]`, and leaves as the flat strip, `b i₀ (p₁ + c₁ (t - 3), e s) = γ (t, s / 4, 0)`
for `t ∈ [2, 3]`.  Nothing is assumed on the parametrisation of the band inside the cell. -/
structure IsCell (o : Manifold.Orientation I M) (b : Fin n → ℝ × ℝ → M)
    (γ : EuclideanSpace ℝ (Fin 3) → M) (i₀ : Fin n) (p₀ c₀ p₁ c₁ e : ℝ) : Prop where
  isBandFamily : IsBandFamily I b
  isOrientedBall : IsOrientedBall o γ
  abs_e : |e| = 1
  speed₀ : 0 < c₀ * (p₁ - p₀)
  speed₁ : 0 < c₁ * (p₁ - p₀)
  abs_sub_lt : |p₁ - p₀| < 1
  abs_add_lt : |c₀| + |c₁| < |p₁ - p₀|
  entry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₀ (p₀ + c₀ * (t + 3), e * s) = γ !₂[t, s / 4, 0]
  exit : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₀ (p₁ + c₁ * (t - 3), e * s) = γ !₂[t, s / 4, 0]
  inter : bandSet b ∩ γ '' standardBall = b i₀ '' (uIcc p₀ p₁ ×ˢ Icc (-1 : ℝ) 1)

section Cell

variable {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {γ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {p₀ c₀ p₁ c₁ e : ℝ}

/-- The flat strip through a cell, in the affine parametrisation of the window between the two
ends of the cell: a family of bands which is wide at the cell, with the same bands outside it
and the same parametrisation away from the window. -/
theorem IsCell.exists_isWide_window [T2Space M] (h : IsCell I o b γ i₀ p₀ c₀ p₁ c₁ e) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ b' : Fin n → ℝ × ℝ → M, IsWide I o b' γ i₀ ((p₀ + p₁) / 2) ((p₁ - p₀) / 6) e ∧
      bandSet b' \ γ '' standardBall = bandSet b \ γ '' standardBall ∧
      (∀ i, i ≠ i₀ → ∀ τ s, |s| ≤ 1 → b' i (τ, s) = b i (τ, s)) ∧
      ∀ τ s, |s| ≤ 1 → (∀ k : ℤ, τ + (k : ℝ) ∉ Icc (min p₀ p₁ - δ) (max p₀ p₁ + δ)) →
        b' i₀ (τ, s) = b i₀ (τ, s) := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = (p₀ + p₁) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (p₁ - p₀) / 6 := ⟨_, rfl⟩
  rw [← ht₀, ← hcdef]
  have hL : p₁ - p₀ ≠ 0 := fun h0 => by
    have := h.speed₀
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hc : c ≠ 0 := by
    rw [hcdef]
    exact div_ne_zero hL (by norm_num)
  have hc6 : |c| < 1 / 6 := by
    rw [hcdef, abs_div, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
    linarith [h.abs_sub_lt]
  have hee : e * e = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 h.abs_e with h' | h' <;> rw [h'] <;> norm_num
  have hes : ∀ s : ℝ, |s| ≤ 1 → |e * s| ≤ 1 := fun s hs => by rwa [abs_mul, h.abs_e, one_mul]
  have hct : ∀ t : ℝ, |t| ≤ 3 → |c * t| < 1 / 2 := fun t ht => by
    rw [abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg t]
  have hcoord : ∀ t : ℝ, |t| ≤ 3 → coord t₀ c (t₀ + c * t) = t := fun t ht => by
    have := coord_apply hc t₀ (hct t ht) 0
    simpa using this
  -- the point `t₀ + c t` of the window lies between the two ends
  have hwin_mem : ∀ t : ℝ, |t| ≤ 3 → t₀ + c * t ∈ Icc (min p₀ p₁) (max p₀ p₁) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    have e1 : t₀ + c * t = p₀ + (p₁ - p₀) * ((t + 3) / 6) := by
      rw [ht₀, hcdef]
      ring
    have hl0 : 0 ≤ (t + 3) / 6 := by linarith
    have hl1 : (t + 3) / 6 ≤ 1 := by linarith
    rw [e1]
    rcases le_total p₀ p₁ with hp | hp
    · rw [min_eq_left hp, max_eq_right hp]
      constructor <;> nlinarith
    · rw [min_eq_right hp, max_eq_left hp]
      constructor <;> nlinarith
  -- the change of speed
  obtain ⟨S, hS, hSmono, hS0, hS1⟩ := exists_cell_speed h.speed₀ h.speed₁ h.abs_add_lt
  have hSm3 : S (-3) = p₀ := by
    rw [hS0 (-3) (by norm_num)]
    ring
  have hS3 : S 3 = p₁ := by
    rw [hS1 3 (by norm_num)]
    ring
  have hSd : Differentiable ℝ S := hS.differentiable (by simp)
  have hSmem : ∀ y ∈ Icc (-3 : ℝ) 3, S y ∈ uIcc p₀ p₁ := by
    intro y hy
    rcases hSmono with hpos | hneg
    · have hm : StrictMono S := strictMono_of_deriv_pos hpos
      rw [← hSm3, ← hS3]
      exact mem_uIcc_of_le (hm.monotone hy.1) (hm.monotone hy.2)
    · have hm : StrictAnti S := strictAnti_of_deriv_neg hneg
      rw [← hSm3, ← hS3]
      exact mem_uIcc_of_ge (hm.antitone hy.2) (hm.antitone hy.1)
  obtain ⟨b₁, hb₁, hset₁, hne₁, hwin₁, hoff₁⟩ := h.isBandFamily.exists_affine_window i₀
    (show (-3 : ℝ) < 3 by norm_num) hS
    (hSmono.imp (fun h' y _ => h' y) (fun h' y _ => h' y))
    (by rw [hS3, hSm3]; exact h.abs_sub_lt) hδ
  have hwin : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s, b₁ i₀ (t₀ + c * y, s) = b i₀ (S y, s) := by
    intro y hy s
    rw [← hwin₁ y hy s, hS3, hSm3, ht₀, hcdef]
    congr 2
    ring
  -- the old band at the parameters of the window
  have hb₁win : ∀ τ s, |coord t₀ c τ| ≤ 3 →
      b₁ i₀ (τ, s) = b i₀ (S (coord t₀ c τ), s) := by
    intro τ s h3
    rw [← hwin _ (abs_le.1 h3) s]
    have e2 := apply_add_int_of_periodic (hb₁.2.1 i₀) (round (τ - t₀))
      (t₀ + c * coord t₀ c τ) s
    rw [mul_coord hc] at e2
    exact e2
  have hends : ∀ t, 2 ≤ |t| → |t| ≤ 3 → ∀ s ∈ Icc (-1 : ℝ) 1,
      b₁ i₀ (t₀ + c * t, e * s) = γ !₂[t, s / 4, 0] := by
    intro t h2 h3 s hs
    obtain ⟨ht1, ht2⟩ := abs_le.1 h3
    rw [hwin t ⟨ht1, ht2⟩]
    rcases le_abs'.1 h2 with h2' | h2'
    · rw [hS0 t h2']
      exact h.entry t ⟨ht1, h2'⟩ s hs
    · rw [hS1 t h2']
      exact h.exit t ⟨h2', ht2⟩ s hs
  have hmeet : ∀ i τ s, |s| ≤ 1 → b₁ i (τ, s) ∈ γ '' standardBall →
      i = i₀ ∧ |coord t₀ c τ| ≤ 3 := by
    intro i τ s hs hmem
    have h1 : b₁ i (τ, s) ∈ bandSet b ∩ γ '' standardBall :=
      ⟨hset₁ ▸ ⟨i, τ, s, hs, rfl⟩, hmem⟩
    rw [h.inter] at h1
    obtain ⟨⟨σ, s'⟩, ⟨hσ, hs'⟩, heq⟩ := h1
    have hσ' : σ ∈ S '' uIcc (-3 : ℝ) 3 := by
      have := intermediate_value_uIcc (f := S) (a := -3) (b := 3) hSd.continuous.continuousOn
      rw [hSm3, hS3] at this
      exact this hσ
    obtain ⟨y, hy, rfl⟩ := hσ'
    rw [uIcc_of_le (by norm_num)] at hy
    rw [← hwin y hy s'] at heq
    obtain ⟨rfl, -, k, hk⟩ := hb₁.2.2.2.1 _ _ _ _ _ _ (abs_le.2 hs') hs heq
    refine ⟨rfl, ?_⟩
    rw [hk, coord_apply hc t₀ (hct y (abs_le.2 hy)) k]
    exact abs_le.2 hy
  obtain ⟨b₂, hb₂, hother₂, hfar₂, hflat₂⟩ :=
    exists_isBandFamily_flat_window hb₁ h.isOrientedBall hc hc6 h.abs_e hends hmeet
  have hstrip₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₂ i₀ (t₀ + c * t, e * s) = γ !₂[t, s / 4, 0] := by
    intro t ht s hs
    have ht3 : |t| ≤ 3 := abs_le.2 ht
    rw [hflat₂ _ _ (hes s (abs_le.2 hs)) (by rw [hcoord t ht3]; exact ht3), hcoord t ht3,
      ← mul_assoc, hee, one_mul]
  -- the points of the new bands in the cell
  have hb₂old : ∀ i τ s, |s| ≤ 1 → ¬(i = i₀ ∧ |coord t₀ c τ| ≤ 3) →
      b₂ i (τ, s) = b₁ i (τ, s) := by
    intro i τ s hs hnot
    by_cases hi : i = i₀
    · subst hi
      exact hfar₂ τ s hs (by
        have := not_le.1 fun h' => hnot ⟨rfl, h'⟩
        linarith)
    · exact hother₂ i hi τ s hs
  have hb₂mem : ∀ i τ s, |s| ≤ 1 → b₂ i (τ, s) ∈ γ '' standardBall →
      i = i₀ ∧ |coord t₀ c τ| ≤ 3 := by
    intro i τ s hs hmem
    by_contra hnot
    rw [hb₂old i τ s hs hnot] at hmem
    exact hnot (hmeet i τ s hs hmem)
  have hb₁mem : ∀ τ s, |s| ≤ 1 → |coord t₀ c τ| ≤ 3 → b₁ i₀ (τ, s) ∈ γ '' standardBall := by
    intro τ s hs h3
    have h1 : b₁ i₀ (τ, s) ∈ bandSet b ∩ γ '' standardBall := by
      rw [h.inter, hb₁win τ s h3]
      exact ⟨(S (coord t₀ c τ), s), ⟨hSmem _ (abs_le.1 h3), abs_le.1 hs⟩, rfl⟩
    exact h1.2
  obtain ⟨b', hb', hsame, hwide⟩ :=
    hb₂.exists_wide_strip h.isOrientedBall hc h.abs_e hstrip₂
  refine ⟨b', ⟨hb', h.isOrientedBall, hc, h.abs_e, fun t ht s hs => ?_, fun t ht s hs => ?_, ?_⟩,
    ?_, fun i hi τ s hs => ?_, fun τ s hs hτ => ?_⟩
  · exact hwide t ⟨by linarith [ht.1], ht.2⟩ s hs
  · rw [hsame _ _ _ (hes s (abs_le.2 hs))]
    exact hstrip₂ t ht s hs
  · ext x
    constructor
    · rintro ⟨⟨i, τ, s, hs, rfl⟩, hx⟩
      rw [hsame i τ s hs] at hx ⊢
      obtain ⟨rfl, h3⟩ := hb₂mem i τ s hs hx
      rw [hflat₂ τ s hs h3]
      exact ⟨_, ⟨(coord t₀ c τ, e * s), ⟨abs_le.1 h3, abs_le.1 (hes s hs)⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
      refine ⟨⟨i₀, t₀ + c * t, e * s, hes s (abs_le.2 hs), ?_⟩, _,
        StripSurgery.flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs), rfl⟩
      rw [hsame _ _ _ (hes s (abs_le.2 hs))]
      exact hstrip₂ t ht s hs
  · ext x
    constructor
    · rintro ⟨⟨i, τ, s, hs, rfl⟩, hx⟩
      rw [hsame i τ s hs] at hx ⊢
      have hnot : ¬(i = i₀ ∧ |coord t₀ c τ| ≤ 3) := by
        rintro ⟨rfl, h3⟩
        rw [hflat₂ τ s hs h3] at hx
        exact hx ⟨_, StripSurgery.flat_mem_standardBall h3 (hes s hs), rfl⟩
      rw [hb₂old i τ s hs hnot] at hx ⊢
      exact ⟨hset₁ ▸ ⟨i, τ, s, hs, rfl⟩, hx⟩
    · rintro ⟨hxb, hx⟩
      rw [← hset₁] at hxb
      obtain ⟨i, τ, s, hs, rfl⟩ := hxb
      have hnot : ¬(i = i₀ ∧ |coord t₀ c τ| ≤ 3) := by
        rintro ⟨rfl, h3⟩
        exact hx (hb₁mem τ s hs h3)
      refine ⟨⟨i, τ, s, hs, ?_⟩, hx⟩
      rw [hsame i τ s hs, hb₂old i τ s hs hnot]
  · rw [hsame i τ s hs, hother₂ i hi τ s hs, hne₁ i hi]
  · have h3 : ¬|coord t₀ c τ| ≤ 3 := by
      intro h3
      have h1 := hwin_mem _ h3
      have h2 := mul_coord hc t₀ τ
      refine hτ (-round (τ - t₀)) ⟨?_, ?_⟩
      · push_cast
        linarith [h1.1]
      · push_cast
        linarith [h1.2]
    rw [hsame i₀ τ s hs, hfar₂ τ s hs (by linarith [not_le.1 h3])]
    refine hoff₁ τ s fun k hk => hτ (-k) ⟨?_, ?_⟩
    · push_cast
      rw [hSm3, hS3] at hk
      linarith [hk.1]
    · push_cast
      rw [hSm3, hS3] at hk
      linarith [hk.2]

/-- **RESTRIP.**  A band which passes once through a cell can be replaced there by the flat
strip of the cell: there is a band family which is wide at the cell, has the same bands as `b`
outside the cell, with the same parametrisation except on the band `i₀` within `δ` of the piece
inside the cell. -/
theorem IsCell.exists_isWide [T2Space M] (h : IsCell I o b γ i₀ p₀ c₀ p₁ c₁ e) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (t₀ c e' : ℝ), IsWide I o b' γ i₀ t₀ c e' ∧
      bandSet b' \ γ '' standardBall = bandSet b \ γ '' standardBall ∧
      (∀ i, i ≠ i₀ → ∀ τ s, |s| ≤ 1 → b' i (τ, s) = b i (τ, s)) ∧
      ∀ τ s, |s| ≤ 1 → (∀ k : ℤ, τ + (k : ℝ) ∉ Icc (min p₀ p₁ - δ) (max p₀ p₁ + δ)) →
        b' i₀ (τ, s) = b i₀ (τ, s) := by
  obtain ⟨b', hb'⟩ := h.exists_isWide_window hδ
  exact ⟨b', _, _, _, hb'⟩

end Cell

section Move

variable {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M}
  {γ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {p₀ c₀ p₁ c₁ e : ℝ}

/-- If the family meets the cell in the image of the strip `S₀`, and `S₀` is
joined to `S₁` by a family of germs of strips, then replacing `γ ∘ S₀` by `γ ∘ S₁` gives an
isotopic framed link, with a band family in which the new strip is an affinely parametrised
lengthwise piece, and which has the same bands, with the same parametrisation, away from the
cell. -/
theorem IsCell.exists_move [T2Space M] (h : IsCell I o b γ i₀ p₀ c₀ p₁ c₁ e)
    {S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS₀ : IsStripOn 1 S₀ ℓ) (hS₁ : IsStripOn 1 S₁ ℓ) (hiso : StripIsotopic S₀ ℓ S₁ ℓ)
    (hset : bandSet b ∩ γ '' standardBall = γ '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (t₀ c e' : ℝ) (hb' : IsBandFamily I b'), c ≠ 0 ∧ |e'| = 1 ∧
      bandSet b' = (bandSet b \ γ '' standardBall) ∪
        γ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∧
      (⟨bandSet b, n, b, h.isBandFamily, rfl⟩ : FramedLink I M).IsotopicB
        ⟨bandSet b', n, b', hb', rfl⟩ ∧
      (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b' i₀ (t₀ + c * t, e' * s) = γ (S₁ (t, s))) ∧
      (∀ i, i ≠ i₀ → ∀ τ s, |s| ≤ 1 → b' i (τ, s) = b i (τ, s)) ∧
      ∀ τ s, |s| ≤ 1 → (∀ k : ℤ, τ + (k : ℝ) ∉ Icc (min p₀ p₁ - δ) (max p₀ p₁ + δ)) →
        b' i₀ (τ, s) = b i₀ (τ, s) := by
  obtain ⟨b'', t₀, c, e', hw, hdiff, hother, hoff⟩ := h.exists_isWide hδ
  have hstrip : ∀ S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      stripSet S ℓ = S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    intro S
    rw [stripSet]
    have : (⋃ j, ℓ j '' {q : ℝ × ℝ | |q.2| ≤ 1}) = ∅ := by
      ext x
      simp only [mem_iUnion, mem_empty_iff_false, iff_false]
      rintro ⟨j, -⟩
      exact j.elim0
    rw [this, union_empty]
  have hb' : IsBandFamily I (surgery b'' γ i₀ t₀ c e' S₁ ℓ) := isBandFamily_surgery hw hS₁
  have hset' : bandSet (surgery b'' γ i₀ t₀ c e' S₁ ℓ) = (bandSet b \ γ '' standardBall) ∪
      γ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [bandSet_surgery hw hS₁, hdiff, hstrip]
  have hL0 : (⟨bandSet b, n, b, h.isBandFamily, rfl⟩ : FramedLink I M) = surgeryLink hw hS₀ := by
    apply FramedLink.ext
    rw [coe_surgeryLink, hdiff, hstrip, ← hset]
    exact (sdiff_union_inter _ _).symm
  have hL1 : (⟨bandSet (surgery b'' γ i₀ t₀ c e' S₁ ℓ), n, surgery b'' γ i₀ t₀ c e' S₁ ℓ, hb',
      rfl⟩ : FramedLink I M) = surgeryLink hw hS₁ := FramedLink.ext rfl
  refine ⟨surgery b'' γ i₀ t₀ c e' S₁ ℓ, t₀, c, e', hb', hw.c_ne, hw.abs_e, hset', ?_,
    fun t ht s hs => ?_, fun i hi τ s hs => ?_, fun τ s hs hτ => ?_⟩
  · rw [hL0, hL1]
    exact hiso.isotopic hw hS₀ hS₁
  · exact surgery_strip_apply hw hS₁.flat ht hs
  · have e1 : surgery b'' γ i₀ t₀ c e' S₁ ℓ i = StripSurgery.strip b'' γ i₀ t₀ c e' S₁ i :=
      surgery_castAdd (m := 0) i
    rw [e1, strip_eq_of_ne hi, clamp_of_abs_le (by linarith)]
    exact hother i hi τ s hs
  · have e1 : surgery b'' γ i₀ t₀ c e' S₁ ℓ i₀ = StripSurgery.strip b'' γ i₀ t₀ c e' S₁ i₀ :=
      surgery_castAdd (m := 0) i₀
    -- the parameter is not in the window of the cell
    have hτ' : ¬|coord t₀ c τ| ≤ 3 := by
      intro h3
      have h1 : b'' i₀ (τ, s) ∈ γ '' standardBall := by
        rw [hw.apply_eq h3 hs]
        exact ⟨_, StripSurgery.flat_mem_standardBall h3
          (by rw [abs_mul, hw.abs_e, one_mul]; exact hs), rfl⟩
      rw [hoff τ s hs hτ] at h1
      have h2 : b i₀ (τ, s) ∈ bandSet b ∩ γ '' standardBall := ⟨⟨i₀, τ, s, hs, rfl⟩, h1⟩
      rw [h.inter] at h2
      obtain ⟨⟨σ, s'⟩, ⟨hσ, hs'⟩, heq⟩ := h2
      obtain ⟨-, -, k, hk⟩ := h.isBandFamily.2.2.2.1 _ _ _ _ _ _ (abs_le.2 hs') hs heq
      refine hτ (-k) ⟨?_, ?_⟩
      · push_cast
        have := hσ.1
        rw [uIcc, mem_Icc] at hσ
        linarith [hσ.1]
      · push_cast
        rw [uIcc, mem_Icc] at hσ
        linarith [hσ.2]
    rcases strip_cases hw hS₁.flat i₀ τ hs with ⟨-, h3, -⟩ | ⟨heq, -, -⟩
    · exact absurd h3 hτ'
    · rw [e1, heq]
      exact hoff τ s hs hτ

end Move

end Skein.KCF
