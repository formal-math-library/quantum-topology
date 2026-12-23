/-
Widening the thin flat bands at a crossing of a relative framed link over a surface.
-/
import Canon.Lemmas.Skein.Fibred.WidenIsotopy
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.Relative.AmbientFix
import Canon.Lemmas.Skein.RelFibred.GeneralPosition
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam

/-!
# Widening thin flat bands at a crossing

Let the centre lines of a collared parametrisation of a relative framed link over a surface be
standard at a crossing in a fibre chart `φ`, and let the bands be thin flat strips along the two
strands of the crossing.  A diffeomorphism of the chart widens the strips to the two bands of the
standard crossing; the wide link is the image of the thin one, so nothing has to be checked on
the wide bands.

* `Skein.RelFibred.relGerm_mem_bandSet_union_arcSet`: the points of the system of a
  parametrisation lie on the link.
* `Skein.RelFibred.IsStandardCoresOn.exists_band_of_thin`: the widening: the new bands
  parametrise a relative framed link isotopic to the old one, with the same centre lines and
  the same collars, which meets the standard ball of the chart in the standard crossing.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I W}
  {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {δ : ℝ}

omit [TopologicalSpace W] [T2Space W] in
/-- The point of the curve `x` of the system of a parametrisation with a lengthwise parameter
in the window of `x` and a crosswise parameter in `[-1, 1]` lies on the link. -/
theorem relGerm_mem_bandSet_union_arcSet {x : Fin (n + m)} {σ t : ℝ}
    (hσ : σ ∈ window (relPer n m) x) (ht : |t| ≤ 1) :
    relGerm b a x (σ, t) ∈ bandSet b ∪ arcSet a := by
  induction x using Fin.addCases with
  | left i => exact Or.inl ⟨i, σ, t, ht, by rw [relGerm_castAdd]⟩
  | right j =>
    rw [window_eq_Icc (relPer_natAdd j)] at hσ
    exact Or.inr ⟨j, σ, t, hσ.1, hσ.2, ht, by rw [relGerm_natAdd]⟩

/-- (X2c) **Widening thin flat bands by a diffeomorphism of the chart.**  Let the centre lines
of a collared parametrisation `(b, a)` of a relative framed link be standard at a crossing in the
fibre chart `φ`, whose square `|x|, |y| ≤ 4` misses the zone, and let the bands be flat strips
of half-widths `κ₁, κ₂ ≤ 1 / 4` along the two strands, which contain all the points of the link
over the square `|x|, |y| ≤ 13 / 4`.  Then the image `(b', a')` of the bands under some
diffeomorphism of `W` parametrises a relative framed link isotopic to the first one, with the
same centre lines and collars of the same size, whose bands are the two bands of the standard
crossing in the chart, and which meets the standard ball of the chart in the standard
crossing. -/
theorem IsStandardCoresOn.exists_band_of_thin (hps : ∀ y, p (s y) = y)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → W}
    {x₁ x₂ : Fin (n + m)} {t₁ c₁ t₂ c₂ : ℝ}
    (hstd : IsStandardCoresOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) e φ
      x₁ x₂ t₁ c₁ t₂ c₂)
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ a)
    (hzone : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 → p (φ q) ∉ zone χ δ)
    {e₁ e₂ κ₁ κ₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1) (hκ₁ : 0 < κ₁) (hκ₁' : κ₁ ≤ 1 / 4)
    (hκ₂ : 0 < κ₂) (hκ₂' : κ₂ ≤ 1 / 4)
    (hover : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
      relGerm b a x₁ (t₁ + c₁ * x, t) = φ !₂[x, e₁ * κ₁ * t, hill x])
    (hunder : ∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-1 : ℝ) 1,
      relGerm b a x₂ (t₂ + c₂ * y, t) = φ !₂[e₂ * κ₂ * t, y, -hill y])
    (htube : ∀ z ∈ bandSet b ∪ arcSet a, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 13 / 4 →
      |q 1| ≤ 13 / 4 → p z = p (φ q) →
      (∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ t ∈ Icc (-1 : ℝ) 1,
        z = φ !₂[x, e₁ * κ₁ * t, hill x]) ∨
      ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ t ∈ Icc (-1 : ℝ) 1,
        z = φ !₂[e₂ * κ₂ * t, y, -hill y]) :
    ∃ (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b' a' ∧ IsCollared s χ δ a' ∧
      Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) (bandSet b ∪ arcSet a)
        (bandSet b' ∪ arcSet a') ∧
      (∀ x, ∀ σ ∈ window (relPer n m) x, relGerm b' a' x (σ, 0) = relGerm b a x (σ, 0)) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ t ∈ Icc (-1 : ℝ) 1,
        relGerm b' a' x₁ (t₁ + c₁ * x, e₁ * t) = φ (overStrip (x, t))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ t ∈ Icc (-1 : ℝ) 1,
        relGerm b' a' x₂ (t₂ + c₂ * y, e₂ * t) = φ (underStrip (y, t))) ∧
      (bandSet b' ∪ arcSet a') ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
  have hφ := hstd.chart
  obtain ⟨C, hC, hCo, hCu, hCB, hC1, hC1'⟩ :=
    exists_isCompactIsotopy_widen_crossing hκ₁ hκ₁' hκ₂ hκ₂'
  obtain ⟨Ξ, hΞ, hΞ0, hΞφ, hΞsupp⟩ :=
    exists_diffeomorph_family_of_isCompactIsotopy hφ.injective hφ.isLocalDiffeomorph hC
  have he₁' : e₁ * e₁ = 1 := by rw [← abs_mul_abs_self, he₁, one_mul]
  have he₂' : e₂ * e₂ = 1 := by rw [← abs_mul_abs_self, he₂, one_mul]
  have hκt₁ : ∀ t ∈ Icc (-1 : ℝ) 1, |κ₁ * t| ≤ κ₁ := fun t ht => by
    rw [abs_mul, abs_of_pos hκ₁]
    exact mul_le_of_le_one_right hκ₁.le (abs_le.2 ht)
  have hκt₂ : ∀ t ∈ Icc (-1 : ℝ) 1, |κ₂ * t| ≤ κ₂ := fun t ht => by
    rw [abs_mul, abs_of_pos hκ₂]
    exact mul_le_of_le_one_right hκ₂.le (abs_le.2 ht)
  have het₁ : ∀ t ∈ Icc (-1 : ℝ) 1, e₁ * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    refine abs_le.1 ?_
    rw [abs_mul, he₁, one_mul]
    exact abs_le.2 ht
  have het₂ : ∀ t ∈ Icc (-1 : ℝ) 1, e₂ * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    refine abs_le.1 ?_
    rw [abs_mul, he₂, one_mul]
    exact abs_le.2 ht
  have hee₁ : ∀ t : ℝ, e₁ * κ₁ * (e₁ * t) = κ₁ * t := fun t => by
    linear_combination κ₁ * t * he₁'
  have hee₂ : ∀ t : ℝ, e₂ * κ₂ * (e₂ * t) = κ₂ * t := fun t => by
    linear_combination κ₂ * t * he₂'
  -- the diffeomorphisms fix the boundary and the points over the zone
  have hbd : I.boundary W ⊆ (φ '' centredCube (13 / 4))ᶜ := by
    rintro x hx ⟨q, -, rfl⟩
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hφ.isInteriorPoint q) hx
  have hN : (interior (univ : Set W))ᶜ ⊆ (φ '' centredCube (13 / 4))ᶜ := by
    rw [interior_univ, compl_univ]
    exact empty_subset _
  have hzfix : ∀ x, p x ∈ zone χ δ → Ξ 1 x = x := by
    intro x hx
    refine hΞsupp 1 x ?_
    rintro ⟨q, hq, rfl⟩
    exact hzone q ((hq 0).trans (by norm_num)) ((hq 1).trans (by norm_num)) hx
  have hg : ∀ x q, relGerm (fun i q => Ξ 1 (b i q)) (fun j q => Ξ 1 (a j q)) x q =
      Ξ 1 (relGerm b a x q) := relGerm_comp_left (Ξ 1) b a
  have himg : Ξ 1 '' (bandSet b ∪ arcSet a) =
      bandSet (fun i q => Ξ 1 (b i q)) ∪ arcSet (fun j q => Ξ 1 (a j q)) := by
    rw [image_union, bandSet_comp, arcSet_map]
  refine ⟨fun i q => Ξ 1 (b i q), fun j q => Ξ 1 (a j q),
    h.comp_of_fixing (Ξ 1) (hΞsupp 1) hN hbd, ⟨hcol.1, hcol.2.1, fun j => ?_⟩, ?_,
    fun x σ hσ => ?_, fun x hx t ht => ?_, fun y hy t ht => ?_, ?_⟩
  · -- the collars do not move
    obtain ⟨i₁, i₁', hii⟩ := hcol.2.2 j
    refine ⟨i₁, i₁', fun σ hσ t ht => ?_⟩
    obtain ⟨e1, e2⟩ := hii σ hσ t ht
    constructor
    · change Ξ 1 (a j (σ, t)) = _
      rw [e1]
      refine hzfix _ ?_
      rw [proj_collarBand hps]
      exact symm_halfPoint_mem_zone i₁ hσ.1 hσ.2 (by rw [abs_neg]; exact abs_le.2 ht)
    · change Ξ 1 (a j (1 - σ, t)) = _
      rw [e2]
      refine hzfix _ ?_
      rw [proj_collarBand hps]
      exact symm_halfPoint_mem_zone i₁' hσ.1 hσ.2 (abs_le.2 ht)
  · -- the isotopy
    have hL : Directed.IsRelLink I univ ξ (bandSet b ∪ arcSet a) := ⟨n, m, b, a, h, rfl⟩
    rw [← himg]
    exact Relation.EqvGen.rel _ _ (hL.relBandIsotopic_image_of_fixing Ξ hΞ hΞ0 hΞsupp hN hbd)
  · -- the centre lines do not move
    rw [hg]
    by_cases hx : relGerm b a x (σ, 0) ∈ φ '' centredCube (13 / 4)
    · obtain ⟨q, hq, hqx⟩ := hx
      rcases hstd.column x σ hσ q ((hq 0).trans (by norm_num)) ((hq 1).trans (by norm_num))
        (congrArg p hqx.symm) with ⟨-, h1⟩ | ⟨-, h1⟩
      · have h1' : relGerm b a x (σ, 0) = φ !₂[q 0, 0, hill (q 0)] := h1
        rw [h1', hΞφ, hCo]
      · have h1' : relGerm b a x (σ, 0) = φ !₂[0, q 1, -hill (q 1)] := h1
        rw [h1', hΞφ, hCu]
    · exact hΞsupp 1 _ hx
  · -- the upper band
    have hx' : x ∈ Icc (-(7 / 2) : ℝ) (7 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have e' : κ₁ * t / (4 * κ₁) = t / 4 := by
      field_simp
    rw [hg, hover x hx' _ (het₁ t ht), hee₁, hΞφ, hC1 x _ (abs_le.2 hx) (hκt₁ t ht), e']
    rfl
  · -- the lower band
    have hy' : y ∈ Icc (-(7 / 2) : ℝ) (7 / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have e' : κ₂ * t / (4 * κ₂) = t / 4 := by
      field_simp
    rw [hg, hunder y hy' _ (het₂ t ht), hee₂, hΞφ, hC1' _ y (hκt₂ t ht) (abs_le.2 hy), e']
    rfl
  · -- the link in the standard ball
    rw [← himg]
    have hCbij : Function.Bijective (C 1) := hC.2.2.1 1
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, q, hq, hqz⟩
      obtain ⟨q', rfl⟩ := hCbij.2 q
      have hwq : w = φ q' := (Ξ 1).injective (hqz.symm.trans (hΞφ 1 q').symm)
      have hq' : q' ∈ standardBall := (hCB 1 q').1 hq
      rcases htube w hw q' ((hq' 0).trans (by norm_num)) ((hq' 1).trans (by norm_num))
        (congrArg p hwq) with ⟨x, -, t, ht, hwx⟩ | ⟨y, -, t, ht, hwy⟩
      · have hq'e : q' = !₂[x, e₁ * κ₁ * t, hill x] := hφ.injective (hwq.symm.trans hwx)
        have hx3 : |x| ≤ 3 := by simpa [hq'e] using hq' 0
        have hκt : |e₁ * κ₁ * t| ≤ κ₁ := by
          rw [mul_assoc, abs_mul, he₁, one_mul]
          exact hκt₁ t ht
        refine ⟨C 1 q', ⟨Or.inl ?_, hq⟩, hqz⟩
        rw [hq'e, hC1 x _ hx3 hκt]
        refine ⟨?_, by simp⟩
        have : |e₁ * κ₁ * t / (4 * κ₁)| ≤ 1 / 4 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * κ₁), div_le_iff₀ (by positivity)]
          linarith
        simpa using this
      · have hq'e : q' = !₂[e₂ * κ₂ * t, y, -hill y] := hφ.injective (hwq.symm.trans hwy)
        have hy3 : |y| ≤ 3 := by simpa [hq'e] using hq' 1
        have hκt : |e₂ * κ₂ * t| ≤ κ₂ := by
          rw [mul_assoc, abs_mul, he₂, one_mul]
          exact hκt₂ t ht
        refine ⟨C 1 q', ⟨Or.inr ?_, hq⟩, hqz⟩
        rw [hq'e, hC1' _ y hκt hy3]
        refine ⟨?_, by simp⟩
        have : |e₂ * κ₂ * t / (4 * κ₂)| ≤ 1 / 4 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * κ₂), div_le_iff₀ (by positivity)]
          linarith
        simpa using this
    · rintro ⟨q, ⟨hq | hq, hqB⟩, rfl⟩
      · have hq0 : q 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hqB 0)
        have ht : 4 * q 1 ∈ Icc (-1 : ℝ) 1 := by
          have := abs_le.1 hq.1
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        refine ⟨⟨relGerm b a x₁ (t₁ + c₁ * q 0, e₁ * (4 * q 1)),
          relGerm_mem_bandSet_union_arcSet
            (hstd.strand_over (q 0) ⟨by linarith [hq0.1], by linarith [hq0.2]⟩).1
            (abs_le.2 (het₁ _ ht)), ?_⟩, q, hqB, rfl⟩
        rw [hover (q 0) ⟨by linarith [hq0.1], by linarith [hq0.2]⟩ _ (het₁ _ ht), hee₁, hΞφ,
          hC1 (q 0) _ (hqB 0) (hκt₁ _ ht)]
        congr 1
        ext l
        fin_cases l
        · simp
        · simp
          field_simp
        · simpa using hq.2.symm
      · have hq1 : q 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hqB 1)
        have ht : 4 * q 0 ∈ Icc (-1 : ℝ) 1 := by
          have := abs_le.1 hq.1
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        refine ⟨⟨relGerm b a x₂ (t₂ + c₂ * q 1, e₂ * (4 * q 0)),
          relGerm_mem_bandSet_union_arcSet
            (hstd.strand_under (q 1) ⟨by linarith [hq1.1], by linarith [hq1.2]⟩).1
            (abs_le.2 (het₂ _ ht)), ?_⟩, q, hqB, rfl⟩
        rw [hunder (q 1) ⟨by linarith [hq1.1], by linarith [hq1.2]⟩ _ (het₂ _ ht), hee₂, hΞφ,
          hC1' _ (q 1) (hκt₂ _ ht) (hqB 1)]
        congr 1
        ext l
        fin_cases l
        · simp
          field_simp
        · simp
        · simpa using hq.2.symm

end Skein.RelFibred
