/-
The thin germs of a regular relative band germ with embedded shadows are regular band germs.
-/
import Canon.Lemmas.Analysis.StadiumReturn
import Canon.Lemmas.Skein.RelFibred.ThinBox
import Canon.Lemmas.Skein.RelFibred.ThinCalc
import Canon.Lemmas.Skein.RelFibred.ThinWitness
import Canon.Lemmas.Skein.RelFibred.GeneralPosition
import Canon.Lemmas.Skein.RelFibred.ZoneFix
import Canon.Lemmas.Skein.RelFibred.LinkGerm
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# The thin germs of a regular relative band germ

Let `b`, `a` parametrise a relative framed link over a surface, with collared rectangles, whose
system of centre lines is regular and has embedded, pairwise disjoint shadows.  The thin germ
`Skein.RelFibred.thinGerm δ w b a` replaces every rectangle by a thin closed band inside it: a
loop which runs along the centre line of the rectangle and comes back beside it at the height
`w`.  This file proves that for small `δ` and small `w` the thin germ is a regular band germ.

Near the two ends of the rectangles this is the thin picture in the collars
(`Skein.RelFibred.exists_thin_clean`).  Away from the ends the centre line of the rectangle is
covered by fold boxes of one size (`Skein.RelFibred.IsFoldBox`), and a tube around the centre
lines keeps the shadows of far points apart.  In a fold box two thin points with the same shadow
are either the same point of the loop, or a point of the axis and a point off the axis, and then
the two branches of the shadow cross transversally; the zeros of the twist function of the loop
are simple, since they are the zeros of the Jacobian determinant of the shadow of the rectangle
along the loop.

## Main results

* `Real.exists_stadium_thin`: the centre line of the stadium over the middle of the axis is
  flat, with a bound which does not depend on the width.
* `Skein.RelFibred.IsRelBandGerm.exists_forall_isFoldBox`: fold boxes of one size along the
  middle parts of the centre lines of the rectangles.
* `Skein.RelFibred.exists_isRegularGerm_thinGerm`: the thin germs of a regular relative band
  germ with embedded shadows are regular band germs.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Real

/-- **The thin points of the stadium over the middle of the axis.**  There is a bound `K` such
that for every width `w > 0`: at a parameter of the centre line of the stadium whose first
coordinate lies in `[δ, 1 - δ]` the height is between `0` and `w`, the first coordinate moves,
and the slope of the centre line is at most `K` times its height; and two such parameters which
are both on the axis or both off it have heights which differ by at most `K w` times the
difference of their first coordinates. -/
theorem exists_stadium_thin {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℝ, 0 < w →
      (∀ s, stadiumLam δ s ∈ Icc δ (1 - δ) →
        0 ≤ stadiumHeight w s ∧ stadiumHeight w s ≤ w ∧ deriv (stadiumLam δ) s ≠ 0 ∧
          |deriv (stadiumHeight w) s| ≤ K * stadiumHeight w s * |deriv (stadiumLam δ) s|) ∧
      ∀ s s', stadiumLam δ s ∈ Icc δ (1 - δ) → stadiumLam δ s' ∈ Icc δ (1 - δ) →
        (stadiumHeight w s = 0 ↔ stadiumHeight w s' = 0) →
        |stadiumHeight w s - stadiumHeight w s'| ≤
          K * w * |stadiumLam δ s - stadiumLam δ s'| := by
  obtain ⟨K, hK, h1, h2⟩ := exists_stadium_return hδ hδ'
  refine ⟨K, hK, fun w hw => ⟨fun s hs => ?_, fun s s' hs hs' hiff => ?_⟩⟩
  · rcases le_or_gt 0 (sin (2 * π * s)) with hsin | hsin
    · have hh := stadiumHeight_of_sin_nonneg w hsin
      have hd := deriv_stadiumHeight_of_sin_nonneg w hsin
      refine ⟨hh.ge, hh.le.trans hw.le, (deriv_stadiumLam_pos_of_sin_nonneg hδ hδ' hsin).ne', ?_⟩
      rw [hd, hh]
      simp
    · obtain ⟨hneg, hrest⟩ := h1 s hsin hs
      obtain ⟨hpos, hle, hslope⟩ := hrest w hw
      exact ⟨hpos.le, hle, hneg.ne, hslope⟩
  · rcases le_or_gt 0 (sin (2 * π * s)) with hsin | hsin
    · have hh := stadiumHeight_of_sin_nonneg w hsin
      rw [hh, hiff.1 hh, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hK hw.le) (abs_nonneg _)
    · have hpos := ((h1 s hsin hs).2 w hw).1
      have hsin' : sin (2 * π * s') < 0 := by
        by_contra hcon
        exact hpos.ne' (hiff.2 (stadiumHeight_of_sin_nonneg w (not_lt.1 hcon)))
      exact h2 s s' hsin hsin' hs hs' w hw

end Real

namespace Skein.RelFibred

open Skein.Fibred Diagram

/-- **A uniform size on a compact set.**  If a property of a point of the line and a size holds
at every point of a compact set for some size, and passes to the smaller sizes at the nearby
points, then it holds at all points of the set for one size. -/
theorem exists_pos_forall_of_isCompact_of_mono {C : Set ℝ} (hC : IsCompact C) {Q : ℝ → ℝ → Prop}
    (hmono : ∀ σ σ' r r', Q σ r → 0 < r' → |σ' - σ| + r' ≤ r → Q σ' r')
    (hloc : ∀ σ ∈ C, ∃ r, 0 < r ∧ Q σ r) : ∃ r, 0 < r ∧ ∀ σ ∈ C, Q σ r := by
  choose! ρ hρ hQ using hloc
  obtain ⟨t, htC, hcover⟩ := hC.elim_nhds_subcover (fun σ => Ioo (σ - ρ σ / 2) (σ + ρ σ / 2))
    (fun σ hσ => Ioo_mem_nhds (by linarith [hρ σ hσ]) (by linarith [hρ σ hσ]))
  obtain ⟨r, hr, -, hle⟩ := exists_pos_le_le_of_finite (ι := t) (f := fun σ => ρ σ / 2)
    (fun σ => half_pos (hρ σ (htC σ σ.2))) one_pos
  refine ⟨r, hr, fun σ' hσ' => ?_⟩
  obtain ⟨σ, hσt, hσ'mem⟩ := mem_iUnion₂.1 (hcover hσ')
  refine hmono σ σ' (ρ σ) r (hQ σ (htC σ hσt)) hr ?_
  have h1 := hle ⟨σ, hσt⟩
  have h2 : |σ' - σ| < ρ σ / 2 := by
    rw [abs_lt]
    constructor <;> linarith [hσ'mem.1, hσ'mem.2]
  change r ≤ ρ σ / 2 at h1
  linarith

variable {F : Type*} [TopologicalSpace F]

/-- **A tube around two families of points.**  Let `g₁` and `g₂` be continuous on the product of
a compact set `C` with the interval `[-1, 1]`.  If no point `g₁ (x, 0)`, `x ∈ C`, is the point
`g₂ (x, 0)`, then no point `g₁ (x, t)` is a point `g₂ (x, t')` with `|t|, |t'| ≤ ε`, for some
`ε > 0`. -/
theorem exists_pos_forall_ne_of_isCompact_two [T2Space F] {P : Type*} [TopologicalSpace P]
    [T2Space P] {C : Set P} (hC : IsCompact C) {g₁ g₂ : P × ℝ → F}
    (h₁ : ContinuousOn g₁ (C ×ˢ Icc (-1 : ℝ) 1)) (h₂ : ContinuousOn g₂ (C ×ˢ Icc (-1 : ℝ) 1))
    (h0 : ∀ x ∈ C, g₁ (x, 0) ≠ g₂ (x, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ C, ∀ t ∈ Icc (-ε) ε, ∀ t' ∈ Icc (-ε) ε,
      g₁ (x, t) ≠ g₂ (x, t') := by
  have hbox : IsCompact (C ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    hC.prod (isCompact_Icc.prod isCompact_Icc)
  have hc₁ : ContinuousOn (fun z : P × ℝ × ℝ => g₁ (z.1, z.2.1))
      (C ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    h₁.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, hz.2.1⟩
  have hc₂ : ContinuousOn (fun z : P × ℝ × ℝ => g₂ (z.1, z.2.2))
      (C ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    h₂.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, hz.2.2⟩
  have hcl : IsClosed {z : P × ℝ × ℝ | z ∈ C ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      g₁ (z.1, z.2.1) = g₂ (z.1, z.2.2)} := hbox.isClosed.isClosed_eq hc₁ hc₂
  have hZ : IsCompact {z : P × ℝ × ℝ | z ∈ C ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      g₁ (z.1, z.2.1) = g₂ (z.1, z.2.2)} := hbox.of_isClosed_subset hcl fun z hz => hz.1
  obtain ⟨ε, hε, hle⟩ := hZ.exists_forall_le' (f := fun z : P × ℝ × ℝ => max |z.2.1| |z.2.2|)
    ((continuous_abs.comp (continuous_fst.comp continuous_snd)).max
      (continuous_abs.comp (continuous_snd.comp continuous_snd))).continuousOn (a := 0) (by
      rintro ⟨x, t, t'⟩ ⟨⟨hx, ht, ht'⟩, he⟩
      refine lt_max_iff.2 ?_
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      have e1 : t = 0 := abs_nonpos_iff.1 h1
      have e2 : t' = 0 := abs_nonpos_iff.1 h2
      subst e1 e2
      exact h0 x hx he)
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _,
    fun x hx t ht t' ht' he => ?_⟩
  have ht1 : |t| ≤ min (ε / 2) 1 := abs_le.2 ht
  have ht1' : |t'| ≤ min (ε / 2) 1 := abs_le.2 ht'
  have h1 := hle (x, t, t') ⟨⟨hx, abs_le.1 (ht1.trans (min_le_right _ _)),
    abs_le.1 (ht1'.trans (min_le_right _ _))⟩, he⟩
  have h2 : |t| ≤ ε / 2 := ht1.trans (min_le_left _ _)
  have h2' : |t'| ≤ ε / 2 := ht1'.trans (min_le_left _ _)
  change ε ≤ max |t| |t'| at h1
  have := max_le h2 h2'
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ₀ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Fold boxes of one size.**  Along the middle parts of the centre lines of the rectangles of
a regular relative band germ there are fold boxes of one size, for every bound `K`. -/
theorem IsRelBandGerm.exists_forall_isFoldBox (hba : IsRelBandGerm I s χ δ₀ b a)
    (hp : IsSmoothlyFibred o p) (hreg : IsRegularGermOn o p (relGerm b a) (relPer n m))
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, ∀ σ₁ ∈ Icc δ₁ (1 - δ₁), ∃ e ψ, IsFibreChart o p e ψ ∧
      IsFoldBox p (a j) e ψ K σ₁ r := by
  have key : ∀ j : Fin m, ∃ r : ℝ, 0 < r ∧ ∀ σ₁ ∈ Icc δ₁ (1 - δ₁), ∃ e ψ,
      IsFibreChart o p e ψ ∧ IsFoldBox p (a j) e ψ K σ₁ r := by
    intro j
    refine exists_pos_forall_of_isCompact_of_mono isCompact_Icc
      (Q := fun σ r => ∃ e ψ, IsFibreChart o p e ψ ∧ IsFoldBox p (a j) e ψ K σ r) ?_ ?_
    · rintro σ σ' r r' ⟨e, ψ, hψ, hbox⟩ hr' hle
      exact ⟨e, ψ, hψ, hbox.mono hle⟩
    · intro σ hσ
      have hσ' : σ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.1, hσ.2]⟩
      obtain ⟨e, ψ, hψ, r, hr, hbox⟩ := hba.exists_isFoldBox hp hreg j hσ' K
      exact ⟨r, hr, e, ψ, hψ, hbox⟩
  choose ρ hρ hρbox using key
  obtain ⟨r, hr, -, hle⟩ := exists_pos_le_le_of_finite hρ one_pos
  refine ⟨r, hr, fun j σ₁ hσ₁ => ?_⟩
  obtain ⟨e, ψ, hψ, hbox⟩ := hρbox j σ₁ hσ₁
  exact ⟨e, ψ, hψ, hbox.mono (by simpa using hle j)⟩

/-! ### Thin points in a fold box -/

section ThinPoint

variable {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → W} {K r δ w : ℝ} {j : Fin m} {t t' : ℝ}

omit [IsManifold I ∞ W] [ChartedSpace H W] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace W] in
/-- A thin point lies in the fold boxes about the nearby points of the axis, and its velocity is
flat. -/
theorem thin_mem_box (hK : 0 ≤ K) (hwr : w < r) (hKw : K * w ≤ r) {σ₁ : ℝ}
    (hσ₁ : |Real.stadiumLam δ t - σ₁| < r)
    (ht : 0 ≤ Real.stadiumHeight w t ∧ Real.stadiumHeight w t ≤ w ∧
      deriv (Real.stadiumLam δ) t ≠ 0 ∧ |deriv (Real.stadiumHeight w) t| ≤
        K * Real.stadiumHeight w t * |deriv (Real.stadiumLam δ) t|) :
    |(Real.stadium δ w (t, 0)).1 - σ₁| < r ∧ |(Real.stadium δ w (t, 0)).2| < r ∧
      |deriv (Real.stadiumHeight w) t| ≤ r * |deriv (Real.stadiumLam δ) t| := by
  obtain ⟨h0, hw, -, hc⟩ := ht
  rw [Real.stadium_apply_zero]
  refine ⟨hσ₁, by rw [abs_of_nonneg h0]; exact hw.trans_lt hwr, hc.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left hw hK).trans hKw

omit [IsManifold I ∞ W] [ChartedSpace H W] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace W] in
/-- The shadow of the thin centre line has nonzero velocity at a thin point of a fold box. -/
theorem IsFoldBox.deriv_thinGerm_ne_zero {σ₁ : ℝ} (hbox : IsFoldBox p (a j) e ψ K σ₁ r)
    (b : Fin n → ℝ × ℝ → W) (hK : 0 ≤ K) (hwr : w < r) (hKw : K * w ≤ r)
    (hσ₁ : |Real.stadiumLam δ t - σ₁| < r)
    (ht : 0 ≤ Real.stadiumHeight w t ∧ Real.stadiumHeight w t ≤ w ∧
      deriv (Real.stadiumLam δ) t ≠ 0 ∧ |deriv (Real.stadiumHeight w) t| ≤
        K * Real.stadiumHeight w t * |deriv (Real.stadiumLam δ) t|) :
    deriv (fun t => e (p (thinGerm δ w b a (Fin.natAdd n j) (t, 0)))) t ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := thin_mem_box hK hwr hKw hσ₁ ht
  rw [deriv_chart_proj_thinGerm_natAdd b a j ((hbox.1 _ h1 h2).2.differentiableAt (by norm_num))]
  exact (hbox.2.2.2 _ h1 h2 _ _ ht.2.2.1 h3).1

omit [IsManifold I ∞ W] [ChartedSpace H W] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace W] in
/-- The zeros of the twist function of the thin germ at the thin points of a fold box are
simple, in the chart of the box. -/
theorem IsFoldBox.deriv_twistDet_thinGerm_ne_zero {σ₁ : ℝ}
    (hbox : IsFoldBox p (a j) e ψ K σ₁ r) (b : Fin n → ℝ × ℝ → W) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) (hw : 0 < w) (hK : 0 ≤ K) (hwr : w < r) (hKw : K * w ≤ r)
    (hσ₁ : |Real.stadiumLam δ t - σ₁| < r)
    (ht : 0 ≤ Real.stadiumHeight w t ∧ Real.stadiumHeight w t ≤ w ∧
      deriv (Real.stadiumLam δ) t ≠ 0 ∧ |deriv (Real.stadiumHeight w) t| ≤
        K * Real.stadiumHeight w t * |deriv (Real.stadiumLam δ) t|)
    (h0 : twistDet p e (thinGerm δ w b a) (Fin.natAdd n j) t = 0) :
    deriv (twistDet p e (thinGerm δ w b a) (Fin.natAdd n j)) t ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := thin_mem_box hK hwr hKw hσ₁ ht
  exact deriv_twistDet_thinGerm_natAdd_ne_zero hδ hδ' hw b a j (hbox.1 _ h1 h2).2
    (hbox.2.2.2 _ h1 h2 _ _ ht.2.2.1 h3).2 h0

omit [IsManifold I ∞ W] [ChartedSpace H W] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace W] in
/-- Two thin points of a fold box with the same shadow which are both on the axis or both off
it are the same point of the thin centre line. -/
theorem IsFoldBox.exists_int_of_thin
    (hbox : IsFoldBox p (a j) e ψ K (Real.stadiumLam δ t) r) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hw : 0 < w) (hK : 0 ≤ K) (hr : 0 < r) (hwr : w < r) (hKw : K * w ≤ r)
    (ht : 0 ≤ Real.stadiumHeight w t ∧ Real.stadiumHeight w t ≤ w ∧
      deriv (Real.stadiumLam δ) t ≠ 0 ∧ |deriv (Real.stadiumHeight w) t| ≤
        K * Real.stadiumHeight w t * |deriv (Real.stadiumLam δ) t|)
    (ht' : 0 ≤ Real.stadiumHeight w t' ∧ Real.stadiumHeight w t' ≤ w ∧
      deriv (Real.stadiumLam δ) t' ≠ 0 ∧ |deriv (Real.stadiumHeight w) t'| ≤
        K * Real.stadiumHeight w t' * |deriv (Real.stadiumLam δ) t'|)
    (hnear : |Real.stadiumLam δ t' - Real.stadiumLam δ t| < r)
    (hlip : |Real.stadiumHeight w t - Real.stadiumHeight w t'| ≤
      K * w * |Real.stadiumLam δ t - Real.stadiumLam δ t'|)
    (heq : p (a j (Real.stadium δ w (t, 0))) = p (a j (Real.stadium δ w (t', 0)))) :
    ∃ z : ℤ, t' = t + z := by
  obtain ⟨h1, h2, -⟩ := thin_mem_box hK hwr hKw (σ₁ := Real.stadiumLam δ t)
    (by simpa using hr) ht
  obtain ⟨h1', h2', -⟩ := thin_mem_box hK hwr hKw hnear ht'
  refine Real.exists_int_eq_add_of_stadium_eq hδ hδ' hw (hbox.2.2.1 _ _ h1 h2 h1' h2' ?_ heq)
  rw [Real.stadium_apply_zero, Real.stadium_apply_zero]
  exact hlip.trans (mul_le_mul_of_nonneg_right hKw (abs_nonneg _))

omit [IsManifold I ∞ W] [ChartedSpace H W] [ChartedSpace (EuclideanHalfSpace 2) F]
  [TopologicalSpace W] in
/-- A thin point on the axis and a thin point off the axis of a fold box with the same shadow
have independent velocities of the shadow of the thin centre line. -/
theorem IsFoldBox.planeDet_thin_ne_zero
    (hbox : IsFoldBox p (a j) e ψ K (Real.stadiumLam δ t) r) (b : Fin n → ℝ × ℝ → W)
    (hK : 0 ≤ K) (hr : 0 < r) (hwr : w < r) (hKw : K * w ≤ r)
    (ht : 0 ≤ Real.stadiumHeight w t ∧ Real.stadiumHeight w t ≤ w ∧
      deriv (Real.stadiumLam δ) t ≠ 0 ∧ |deriv (Real.stadiumHeight w) t| ≤
        K * Real.stadiumHeight w t * |deriv (Real.stadiumLam δ) t|)
    (ht' : 0 ≤ Real.stadiumHeight w t' ∧ Real.stadiumHeight w t' ≤ w ∧
      deriv (Real.stadiumLam δ) t' ≠ 0 ∧ |deriv (Real.stadiumHeight w) t'| ≤
        K * Real.stadiumHeight w t' * |deriv (Real.stadiumLam δ) t'|)
    (hnear : |Real.stadiumLam δ t' - Real.stadiumLam δ t| < r)
    (h0 : Real.stadiumHeight w t = 0) (hpos : Real.stadiumHeight w t' ≠ 0)
    (heq : p (a j (Real.stadium δ w (t, 0))) = p (a j (Real.stadium δ w (t', 0)))) :
    planeDet (deriv (fun t => e (p (thinGerm δ w b a (Fin.natAdd n j) (t, 0)))) t)
      (deriv (fun t => e (p (thinGerm δ w b a (Fin.natAdd n j) (t, 0)))) t') ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := thin_mem_box hK hwr hKw (σ₁ := Real.stadiumLam δ t)
    (by simpa using hr) ht
  obtain ⟨h1', h2', -⟩ := thin_mem_box hK hwr hKw hnear ht'
  rw [deriv_chart_proj_thinGerm_natAdd b a j ((hbox.1 _ h1 h2).2.differentiableAt (by norm_num)),
    deriv_chart_proj_thinGerm_natAdd b a j
      ((hbox.1 _ h1' h2').2.differentiableAt (by norm_num))]
  have hc : deriv (Real.stadiumHeight w) t = 0 := by
    have h3 := ht.2.2.2
    rw [h0, mul_zero, zero_mul] at h3
    exact abs_nonpos_iff.1 h3
  have hq : Real.stadium δ w (t, 0) = (Real.stadiumLam δ t, 0) := by
    rw [Real.stadium_apply_zero, h0]
  have hq' : Real.stadium δ w (t', 0) = (Real.stadiumLam δ t', Real.stadiumHeight w t') :=
    Real.stadium_apply_zero _ _ _
  rw [hq, hq'] at heq
  rw [hc, hq, hq']
  have hsm : ((deriv (Real.stadiumLam δ) t, (0 : ℝ)) : ℝ × ℝ) =
      deriv (Real.stadiumLam δ) t • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [hsm, map_smul, Reidemeister.planeDet_smul_left]
  exact mul_ne_zero ht.2.2.1 (hbox.2.1 _ _ _ _ _ (by simpa using hr) hnear
    (lt_of_le_of_ne ht'.1 (Ne.symm hpos)) (ht'.2.1.trans_lt hwr) ht'.2.2.1 ht'.2.2.2 heq)

end ThinPoint

/-! ### The thin germ of a regular relative band germ -/

omit [IsManifold I ∞ W] [ChartedSpace H W] [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The twist function of a curve of a system of germs depends only on the germ of that curve. -/
theorem twistDet_congr_germ {N N' : ℕ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {g : Fin N → ℝ × ℝ → W} {g' : Fin N' → ℝ × ℝ → W} {x : Fin N} {x' : Fin N'}
    (h : g x = g' x') : twistDet p e g x = twistDet p e g' x' := by
  funext t
  simp only [twistDet, h]

/-- **The thin germs of a regular relative band germ with embedded shadows are regular.**  Let
`p : W → F` be a smoothly fibred map with a smooth section `s` and standard ends, and let `b`,
`a` parametrise a relative framed link with collared rectangles which is regular as a relative
band germ and whose centre lines have embedded, pairwise disjoint shadows.  Then for all small
sizes `δ` and all widths `w` small with respect to `δ` the thin germ `thinGerm δ w b a` is a
regular band germ: its centre lines, the closed curves and the thin loops inside the
rectangles, have regular shadows, and its vertical points are simple zeros of the twist
function.  The loop in a rectangle runs along the centre line and comes back beside it, and
crosses its own shadow only near the vertical points of the rectangle, transversally. -/
theorem exists_isRegularGerm_thinGerm [T2Space W] [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : IsRelLinkParam I univ ξ b a) (hcol : IsCollared s χ δ₀ a)
    (hreg : IsRegularGermOn o p (relGerm b a) (relPer n m))
    (hinj : ∀ x y, ∀ σ ∈ window (relPer n m) x, ∀ σ' ∈ window (relPer n m) y,
      p (relGerm b a x (σ, 0)) = p (relGerm b a y (σ', 0)) → SameParam (relPer n m) x y σ σ') :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ ∀ δ ∈ Ioc 0 δ₁, ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ δ / 4 ∧
      ∀ w ∈ Ioc 0 w₀, IsRegularGerm o p (thinGerm δ w b a) := by
  have hba : IsRelBandGerm I s χ δ₀ b a := h.isRelBandGerm hst hcol
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  obtain ⟨δ₁, w₁, Ω, hδ₁, hδ₁₀, hw₁, -, hzΩ, -, hthin⟩ :=
    exists_thin_clean hps o hst h.isRelFamily_const (fun _ _ => hcol)
  have hδ₀' : δ₀ < 1 / 2 := hcol.2.1
  refine ⟨δ₁, hδ₁, hδ₁₀.le, fun δ hδ => ?_⟩
  have hδ' : δ < 1 / 2 := by linarith [hδ.2]
  obtain ⟨K, hK, hstad⟩ := Real.exists_stadium_thin hδ.1 hδ'
  obtain ⟨r, hr, hboxes⟩ := hba.exists_forall_isFoldBox hp hreg hδ₁ K
  -- the tubes around the middle parts of the centre lines of the rectangles
  have hIcc : Icc δ₁ (1 - δ₁) ⊆ Icc (0 : ℝ) 1 := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hacont : ∀ j, ContinuousOn (fun z : ℝ × ℝ => p (a j z)) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    fun j => hpc.comp_continuousOn (hba.contMDiffOn j).continuousOn
  have hbcont : ∀ i, Continuous fun z : ℝ × ℝ => p (b i z) := fun i =>
    hpc.comp (hba.isBandGerm.1 i).continuous
  have hne_cast : ∀ (i : Fin n) (j : Fin m), Fin.castAdd m i ≠ Fin.natAdd n j := fun i j hij => by
    have := congrArg Fin.val hij
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have htube₁ : ∀ x : Fin n × Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ t, ∀ σ ∈ Icc δ₁ (1 - δ₁),
      ∀ u ∈ Icc (-ε) ε, p (b x.1 (t, 0)) ≠ p (a x.2 (σ, u)) := by
    rintro ⟨i, j⟩
    obtain ⟨ε, hε, -, hne⟩ := exists_pos_forall_ne_of_isCompact_two
      (C := Icc (0 : ℝ) 1 ×ˢ Icc δ₁ (1 - δ₁)) (isCompact_Icc.prod isCompact_Icc)
      (g₁ := fun z : (ℝ × ℝ) × ℝ => p (b i (z.1.1, 0)))
      (g₂ := fun z : (ℝ × ℝ) × ℝ => p (a j (z.1.2, z.2)))
      ((hbcont i).comp (by fun_prop :
        Continuous fun z : (ℝ × ℝ) × ℝ => ((z.1.1, (0 : ℝ)) : ℝ × ℝ))).continuousOn
      ((hacont j).comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.2, z.2)).continuousOn
        fun z hz => ⟨hIcc hz.1.2, hz.2⟩)
      (by
        rintro ⟨t, σ⟩ ⟨-, hσ⟩ heq
        have hS := hinj (Fin.castAdd m i) (Fin.natAdd n j) t (by simp [window]) σ
          (Icc_subset_window _ _ (hIcc hσ)) (by simpa using heq)
        exact hne_cast i j hS.1)
    refine ⟨ε, hε, fun t σ hσ u hu => ?_⟩
    have hper : Function.Periodic (fun t : ℝ => b i (t, 0)) 1 := fun t => hba.isBandGerm.2.1 i t 0
    obtain ⟨t₀, ht₀, ht₀e⟩ := hper.exists_mem_Ico₀ one_pos t
    have ht₀e' : b i (t, 0) = b i (t₀, 0) := ht₀e
    rw [ht₀e']
    exact hne (t₀, σ) ⟨⟨ht₀.1, ht₀.2.le⟩, hσ⟩ 0 ⟨by linarith, hε.le⟩ u hu
  have htube₂ : ∀ x : Fin m × Fin m, ∃ ε : ℝ, 0 < ε ∧ ∀ σ ∈ Icc δ₁ (1 - δ₁),
      ∀ σ' ∈ Icc δ₁ (1 - δ₁), (x.1 ≠ x.2 ∨ r ≤ |σ - σ'|) → ∀ u ∈ Icc (-ε) ε, ∀ u' ∈ Icc (-ε) ε,
        p (a x.1 (σ, u)) ≠ p (a x.2 (σ', u')) := by
    rintro ⟨j, j'⟩
    have hcl : IsClosed {z : ℝ × ℝ | j ≠ j' ∨ r ≤ |z.1 - z.2|} := by
      have h1 : IsClosed {z : ℝ × ℝ | j ≠ j'} := isClosed_const
      have h2 : IsClosed {z : ℝ × ℝ | r ≤ |z.1 - z.2|} :=
        isClosed_le continuous_const (by fun_prop)
      exact h1.union h2
    obtain ⟨ε, hε, -, hne⟩ := exists_pos_forall_ne_of_isCompact_two
      (C := (Icc δ₁ (1 - δ₁) ×ˢ Icc δ₁ (1 - δ₁)) ∩ {z : ℝ × ℝ | j ≠ j' ∨ r ≤ |z.1 - z.2|})
      ((isCompact_Icc.prod isCompact_Icc).inter_right hcl)
      (g₁ := fun z : (ℝ × ℝ) × ℝ => p (a j (z.1.1, z.2)))
      (g₂ := fun z : (ℝ × ℝ) × ℝ => p (a j' (z.1.2, z.2)))
      ((hacont j).comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2)).continuousOn
        fun z hz => ⟨hIcc hz.1.1.1, hz.2⟩)
      ((hacont j').comp
        (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.2, z.2)).continuousOn
        fun z hz => ⟨hIcc hz.1.1.2, hz.2⟩)
      (by
        rintro ⟨σ, σ'⟩ ⟨⟨hσ, hσ'⟩, hfar⟩ heq
        have hS := hinj (Fin.natAdd n j) (Fin.natAdd n j') σ (Icc_subset_window _ _ (hIcc hσ)) σ'
          (Icc_subset_window _ _ (hIcc hσ')) (by simpa using heq)
        have hjj : j = j' := (Fin.natAdd_inj n).1 hS.1
        have hσσ : σ' = σ := by
          rcases hS.2 with h1 | ⟨h1, -⟩
          · exact h1
          · simp at h1
        rcases hfar with h1 | h1
        · exact h1 hjj
        · rw [hσσ, sub_self, abs_zero] at h1
          exact absurd h1 (not_le.2 hr))
    exact ⟨ε, hε, fun σ hσ σ' hσ' hfar u hu u' hu' => hne (σ, σ') ⟨⟨hσ, hσ'⟩, hfar⟩ u hu u' hu'⟩
  choose ε₁f hε₁f htube₁f using htube₁
  choose ε₂f hε₂f htube₂f using htube₂
  obtain ⟨ε₁, hε₁, -, hε₁le⟩ := exists_pos_le_le_of_finite hε₁f one_pos
  obtain ⟨ε₂, hε₂, -, hε₂le⟩ := exists_pos_le_le_of_finite hε₂f one_pos
  have hK1 : 0 < K + 1 := by linarith
  refine ⟨min (min w₁ (δ / 4)) (min (min ε₁ ε₂) (min (r / 2) (r / (K + 1)))),
    lt_min (lt_min hw₁ (by linarith [hδ.1])) (lt_min (lt_min hε₁ hε₂)
      (lt_min (half_pos hr) (div_pos hr hK1))),
    (min_le_left _ _).trans (min_le_right _ _), fun w hw => ?_⟩
  have hww₁ : w ≤ w₁ := hw.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw4 : w ≤ δ / 4 := hw.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hwε₁ : w ≤ ε₁ := hw.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))
  have hwε₂ : w ≤ ε₂ := hw.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))
  have hwr : w < r := by
    have : w ≤ r / 2 := hw.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    linarith
  have hKw : K * w ≤ r := by
    have h1 : w ≤ r / (K + 1) := hw.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
    rw [le_div_iff₀ hK1] at h1
    nlinarith [hw.1]
  obtain ⟨hfacts, hlip⟩ := hstad w hw.1
  have hΩreg : IsRegularGermOver o p (thinGerm δ w b a) Ω :=
    (hthin δ hδ w ⟨hw.1, hww₁⟩ hw4).2.2 (fun _ _ => 0) fun _ _ => ⟨le_rfl, zero_le_one⟩
  have hband : IsBandGerm I (thinGerm δ w b a) := isBandGerm_thinGerm h hδ.1 hδ' hw.1 hw4
  have hgcl : ∀ i, thinGerm δ w b a (Fin.castAdd m i) = b i := thinGerm_castAdd δ w b a
  have hgarc : ∀ j t, thinGerm δ w b a (Fin.natAdd n j) (t, 0) =
      a j (Real.stadium δ w (t, 0)) := fun j t => by rw [thinGerm_natAdd]
  have hint : ∀ x t, I.IsInteriorPoint (thinGerm δ w b a x (t, 0)) := hband.2.2.2.2
  -- the points of the thin loops off the open set lie over the middle parts
  have hoff : ∀ j t, p (a j (Real.stadium δ w (t, 0))) ∉ Ω →
      Real.stadiumLam δ t ∈ Icc δ₁ (1 - δ₁) ∧ Real.stadiumLam δ t ∈ Icc δ (1 - δ) ∧
        0 ≤ Real.stadiumHeight w t ∧ Real.stadiumHeight w t ≤ w ∧
        deriv (Real.stadiumLam δ) t ≠ 0 ∧ |deriv (Real.stadiumHeight w) t| ≤
          K * Real.stadiumHeight w t * |deriv (Real.stadiumLam δ) t| := by
    intro j t hΩm
    have hmem := Real.stadium_mem hδ.1 hδ' hw.1 hw4 (t, 0)
    rw [Real.stadium_apply_zero] at hmem hΩm
    obtain ⟨⟨hm1, hm2⟩, hm3, hm4⟩ := hmem
    simp only at hm1 hm2 hm3 hm4
    obtain ⟨i, i', hii'⟩ := hcol.2.2 j
    have hht : Real.stadiumHeight w t ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
    have hmid : Real.stadiumLam δ t ∈ Ioo δ₁ (1 - δ₁) := by
      by_contra hcon
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
      rcases hcon with hle | hge
      · refine hΩm (hzΩ ?_)
        rw [(hii' _ ⟨by linarith [hδ.1], hle.trans hδ₁₀.le⟩ _ hht).1]
        exact proj_collarBand_mem_zone hps.proj_section i (by linarith [hδ.1]) hle
          (by rw [abs_neg]; exact abs_le.2 hht)
      · refine hΩm (hzΩ ?_)
        have h2 := (hii' (1 - Real.stadiumLam δ t) ⟨by linarith [hδ.1], by linarith⟩ _ hht).2
        rw [sub_sub_cancel] at h2
        rw [h2]
        exact proj_collarBand_mem_zone hps.proj_section i' (by linarith [hδ.1]) (by linarith)
          (abs_le.2 hht)
    have hbandm : Real.stadiumLam δ t ∈ Icc δ (1 - δ) :=
      ⟨by linarith [hmid.1, hδ.2], by linarith [hmid.2, hδ.2]⟩
    exact ⟨Ioo_subset_Icc_self hmid, hbandm, hfacts t hbandm⟩
  -- two points of thin loops with the same shadow off the open set
  have hcoin_arc : ∀ j j' t t', p (a j (Real.stadium δ w (t, 0))) ∉ Ω →
      p (a j (Real.stadium δ w (t, 0))) = p (a j' (Real.stadium δ w (t', 0))) →
      j = j' ∧ |Real.stadiumLam δ t' - Real.stadiumLam δ t| < r := by
    intro j j' t t' hΩm heq
    obtain ⟨hσ, -, hf⟩ := hoff j t hΩm
    obtain ⟨hσ', -, hf'⟩ := hoff j' t' (heq ▸ hΩm)
    by_contra hcon
    rw [not_and_or, not_lt] at hcon
    rw [Real.stadium_apply_zero, Real.stadium_apply_zero] at heq
    refine htube₂f (j, j') _ hσ _ hσ' ?_ (Real.stadiumHeight w t) ?_
      (Real.stadiumHeight w t') ?_ heq
    · rcases hcon with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by rwa [abs_sub_comm] at h2)
    · have := hε₂le (j, j')
      exact ⟨by linarith [hf.1, hε₂f (j, j')], by linarith [hf.2.1]⟩
    · have := hε₂le (j, j')
      exact ⟨by linarith [hf'.1, hε₂f (j, j')], by linarith [hf'.2.1]⟩
  -- coincidences off the open set: the same point, or the axis and the way back of one loop
  have hcoin : ∀ x y t t', p (thinGerm δ w b a x (t, 0)) ∉ Ω →
      p (thinGerm δ w b a x (t, 0)) = p (thinGerm δ w b a y (t', 0)) →
      (x = y ∧ ∃ z : ℤ, t' = t + z) ∨ ∃ j, x = Fin.natAdd n j ∧ y = Fin.natAdd n j ∧
        ¬(Real.stadiumHeight w t = 0 ↔ Real.stadiumHeight w t' = 0) := by
    intro x y t t'
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) y
    · intro _ heq
      rw [hgcl, hgcl] at heq
      obtain ⟨hxy, hs⟩ := hinj (Fin.castAdd m i) (Fin.castAdd m i') t (by simp [window]) t'
        (by simp [window]) (by simpa using heq)
      refine Or.inl ⟨hxy, ?_⟩
      rcases hs with rfl | ⟨-, z, hz⟩
      · exact ⟨0, by simp⟩
      · exact ⟨z, hz⟩
    · intro hΩm heq
      rw [hgcl] at hΩm heq
      rw [hgarc] at heq
      exfalso
      obtain ⟨hσ', -, hf'⟩ := hoff j' t' (heq ▸ hΩm)
      rw [Real.stadium_apply_zero] at heq
      have := hε₁le (i, j')
      exact htube₁f (i, j') t _ hσ' _
        ⟨by linarith [hf'.1, hε₁f (i, j')], by linarith [hf'.2.1]⟩ heq
    · intro hΩm heq
      rw [hgarc] at hΩm heq
      rw [hgcl] at heq
      exfalso
      obtain ⟨hσ, -, hf⟩ := hoff j t hΩm
      rw [Real.stadium_apply_zero] at heq
      have := hε₁le (i', j)
      exact htube₁f (i', j) t' _ hσ _
        ⟨by linarith [hf.1, hε₁f (i', j)], by linarith [hf.2.1]⟩ heq.symm
    · intro hΩm heq
      rw [hgarc] at hΩm heq
      rw [hgarc] at heq
      obtain ⟨rfl, hnear⟩ := hcoin_arc j j' t t' hΩm heq
      by_cases hkind : Real.stadiumHeight w t = 0 ↔ Real.stadiumHeight w t' = 0
      · obtain ⟨hσ, hbm, hf⟩ := hoff j t hΩm
        obtain ⟨hσ', hbm', hf'⟩ := hoff j t' (heq ▸ hΩm)
        obtain ⟨e, ψ, hψ, hbox⟩ := hboxes j _ hσ
        exact Or.inl ⟨rfl, hbox.exists_int_of_thin hδ.1 hδ' hw.1 hK hr hwr hKw hf hf' hnear
          (hlip t t' hbm hbm' hkind) heq⟩
      · exact Or.inr ⟨j, rfl, rfl, hkind⟩
  -- the axis and the way back cross transversally
  have htrans : ∀ j t t', p (a j (Real.stadium δ w (t, 0))) ∉ Ω →
      p (a j (Real.stadium δ w (t, 0))) = p (a j (Real.stadium δ w (t', 0))) →
      ¬(Real.stadiumHeight w t = 0 ↔ Real.stadiumHeight w t' = 0) →
      ∃ e ψ, IsFibreChart o p e ψ ∧ p (a j (Real.stadium δ w (t, 0))) ∈ e.source ∧
        LinearIndependent ℝ
          ![deriv (fun t => e (p (thinGerm δ w b a (Fin.natAdd n j) (t, 0)))) t,
            deriv (fun t => e (p (thinGerm δ w b a (Fin.natAdd n j) (t, 0)))) t'] := by
    intro j t t' hΩm heq hkind
    obtain ⟨-, hnear⟩ := hcoin_arc j j t t' hΩm heq
    obtain ⟨hσ, -, hf⟩ := hoff j t hΩm
    obtain ⟨hσ', -, hf'⟩ := hoff j t' (heq ▸ hΩm)
    have hnear' : |Real.stadiumLam δ t - Real.stadiumLam δ t'| < r := by rwa [abs_sub_comm]
    by_cases h0 : Real.stadiumHeight w t = 0
    · have hpos : Real.stadiumHeight w t' ≠ 0 := fun h0' => hkind ⟨fun _ => h0', fun _ => h0⟩
      obtain ⟨e, ψ, hψ, hbox⟩ := hboxes j _ hσ
      refine ⟨e, ψ, hψ, ?_, linearIndependent_of_planeDet_ne_zero
        (hbox.planeDet_thin_ne_zero b hK hr hwr hKw hf hf' hnear h0 hpos heq)⟩
      obtain ⟨h1, h2, -⟩ := thin_mem_box hK hwr hKw (σ₁ := Real.stadiumLam δ t)
        (by simpa using hr) hf
      obtain ⟨q, hq⟩ := (hbox.1 _ h1 h2).1
      rw [← hq]
      exact hψ.proj_mem_source q
    · have h0' : Real.stadiumHeight w t' = 0 := by
        by_contra hne
        exact hkind ⟨fun h => absurd h h0, fun h => absurd h hne⟩
      obtain ⟨e, ψ, hψ, hbox⟩ := hboxes j _ hσ'
      have hdet := hbox.planeDet_thin_ne_zero b hK hr hwr hKw hf' hf hnear' h0' h0 heq.symm
      refine ⟨e, ψ, hψ, ?_, linearIndependent_of_planeDet_ne_zero ?_⟩
      · obtain ⟨h1, h2, -⟩ := thin_mem_box hK hwr hKw hnear' hf
        obtain ⟨q, hq⟩ := (hbox.1 _ h1 h2).1
        rw [← hq]
        exact hψ.proj_mem_source q
      · rw [Reidemeister.planeDet_swap]
        exact neg_ne_zero.2 hdet
  refine ⟨hband, isRegularOver_of_exists_isFibreChart hband.isCoreSystem
    (fun x t _ => ?_) (fun x y t t' _ heq hne => ?_) (fun x y z t t' t'' _ h12 h23 => ?_),
    fun e ψ hψ x t hsrc h0 => ?_⟩
  · -- the velocity of the shadow
    by_cases hΩm : p (thinGerm δ w b a x (t, 0)) ∈ Ω
    · obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 _ (hint x t)
      exact ⟨e, ψ, hψ, hsrc, hΩreg.1.1 e ψ hψ x t hΩm hsrc⟩
    · revert hΩm
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · intro _
        obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 _ (hint (Fin.castAdd m i) t)
        refine ⟨e, ψ, hψ, hsrc, ?_⟩
        have h1 := hreg.1.1 e ψ hψ (Fin.castAdd m i) t (by simp [window]) (mem_univ _)
          (by
            have hsrc' : p (b i (t, 0)) ∈ e.source := by rwa [hgcl] at hsrc
            simpa only [relGerm_castAdd] using hsrc')
        simp only [relGerm_castAdd] at h1
        simp only [hgcl]
        exact h1
      · intro hΩm
        rw [hgarc] at hΩm
        obtain ⟨hσ, -, hf⟩ := hoff j t hΩm
        obtain ⟨e, ψ, hψ, hbox⟩ := hboxes j _ hσ
        obtain ⟨h1, h2, -⟩ := thin_mem_box hK hwr hKw (σ₁ := Real.stadiumLam δ t)
          (by simpa using hr) hf
        obtain ⟨q, hq⟩ := (hbox.1 _ h1 h2).1
        refine ⟨e, ψ, hψ, ?_, hbox.deriv_thinGerm_ne_zero b hK hwr hKw (by simpa using hr) hf⟩
        rw [hgarc, ← hq]
        exact hψ.proj_mem_source q
  · -- double points
    by_cases hΩm : p (thinGerm δ w b a x (t, 0)) ∈ Ω
    · obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 _ (hint x t)
      exact ⟨e, ψ, hψ, hsrc, hΩreg.1.2.1 e ψ hψ x y t t' hΩm hsrc heq hne⟩
    · rcases hcoin x y t t' hΩm heq with hsame | ⟨j, rfl, rfl, hkind⟩
      · exact absurd hsame hne
      · rw [hgarc] at hΩm
        rw [hgarc, hgarc] at heq
        obtain ⟨e, ψ, hψ, hsrc, hli⟩ := htrans j t t' hΩm heq hkind
        exact ⟨e, ψ, hψ, by rw [hgarc]; exact hsrc, hli⟩
  · -- triple points
    by_cases hΩm : p (thinGerm δ w b a x (t, 0)) ∈ Ω
    · exact hΩreg.1.2.2 x y z t t' t'' hΩm h12 h23
    · have hΩm' : p (thinGerm δ w b a y (t', 0)) ∉ Ω := h12 ▸ hΩm
      rcases hcoin x y t t' hΩm h12 with h1 | ⟨j, -, -, hk1⟩
      · exact Or.inl h1
      · rcases hcoin y z t' t'' hΩm' h23 with h2 | ⟨j', -, -, hk2⟩
        · exact Or.inr (Or.inl h2)
        · rcases hcoin x z t t'' hΩm (h12.trans h23) with h3 | ⟨j'', -, -, hk3⟩
          · exact Or.inr (Or.inr h3)
          · exfalso
            by_cases hA : Real.stadiumHeight w t = 0 <;>
              by_cases hB : Real.stadiumHeight w t' = 0 <;>
              by_cases hC : Real.stadiumHeight w t'' = 0 <;> simp [hA, hB, hC] at hk1 hk2 hk3
  · -- the zeros of the twist function
    by_cases hΩm : p (thinGerm δ w b a x (t, 0)) ∈ Ω
    · exact hΩreg.2 e ψ hψ x t hΩm hsrc h0
    · revert hΩm hsrc h0
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · intro hsrc h0 _
        have hcongr : twistDet p e (thinGerm δ w b a) (Fin.castAdd m i) =
            twistDet p e (relGerm b a) (Fin.castAdd m i) :=
          twistDet_congr_germ ((hgcl i).trans (relGerm_castAdd b a i).symm)
        rw [hcongr] at h0 ⊢
        exact hreg.2 e ψ hψ (Fin.castAdd m i) t (by simp [window])
          (by
            have hsrc' : p (b i (t, 0)) ∈ e.source := by rwa [hgcl] at hsrc
            simpa only [relGerm_castAdd] using hsrc') h0
      · intro hsrc h0 hΩm
        rw [hgarc] at hΩm
        obtain ⟨hσ, -, hf⟩ := hoff j t hΩm
        obtain ⟨e₀, ψ₀, hψ₀, hbox⟩ := hboxes j _ hσ
        obtain ⟨h1, h2, -⟩ := thin_mem_box hK hwr hKw (σ₁ := Real.stadiumLam δ t)
          (by simpa using hr) hf
        have hs₀ : thinGerm δ w b a (Fin.natAdd n j) (t, 0) ∈ range ψ₀ := by
          rw [hgarc]
          exact (hbox.1 _ h1 h2).1
        exact hψ₀.deriv_twistDet_ne_zero_of_isFibreChart hψ hband.1 (Fin.natAdd n j) hs₀
          (hψ.mem_range _ (hint _ t) hsrc)
          (hbox.deriv_twistDet_thinGerm_ne_zero b hδ.1 hδ' hw.1 hK hwr hKw
            (by simpa using hr) hf) h0

end Skein.RelFibred
