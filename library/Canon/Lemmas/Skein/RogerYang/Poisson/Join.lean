/-
Joining two straight ends at a puncture by vertical bands.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.ChartBall
import Canon.Lemmas.Skein.RogerYang.Poisson.HeightArcs
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Strand

/-!
# The resolutions of two straight ends as vertical bands

Two curves leave a puncture along one line of a chart, in opposite directions, and carry vertical
bands whose ends there are at the levels `hi` and `lo`.  For a small scale `c` the curve which
follows the first, passes the puncture on the side `e` and follows the second carries a vertical
band: away from the puncture the heights of the two bands, in between a transition from one
level to the other.  The points where this curve meets itself come from double points of the two
curves, or have one branch at the puncture and the other outside the levels of the two ends.

## Main definitions and statements

* `Skein.RogerYang.Poisson.IsGermPair`, `IsFar`: the hypotheses.
* `Skein.RogerYang.Poisson.joinCurve`, `joinHeight`: the joined band.
* `Skein.RogerYang.Poisson.join_double_point`: its double points.
* `Skein.RogerYang.Poisson.isArcSystem_joinCurve`: the joined curve is an arc.
-/

open scoped Manifold ContDiff
open Set Skein.RogerYang.Merge Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {v : Sbar} {χ : OpenPartialHomeomorph Sbar ℂ}
  {ζ : ℂ} {k : Fin 2 → ℝ → Sbar} {δ η c e : ℝ} {G : Fin 2 → ℝ × ℝ → ℝ} {h : ℝ → ℝ} {lo hi : ℝ}

/-- The direction of the `j`-th of two opposite germs. -/
def germDir (ζ : ℂ) (j : Fin 2) : ℂ :=
  if j = 0 then -ζ else ζ

/-- The curves start at the puncture along one line, in the directions `-ζ` and `ζ`. -/
structure IsGermPair (χ : OpenPartialHomeomorph Sbar ℂ) (ζ : ℂ) (k : Fin 2 → ℝ → Sbar) (δ : ℝ) :
    Prop where
  ne_zero : ζ ≠ 0
  pos : 0 < δ
  le_half : δ ≤ 1 / 2
  ball : ∀ z : ℂ, ‖z‖ ≤ 4 * δ * ‖ζ‖ → z ∈ χ.target
  apply_eq : ∀ j, ∀ t ∈ Icc (0 : ℝ) δ, k j t = χ.symm ((t : ℂ) * germDir ζ j)

/-- Past the parameter `δ` the bands meet the disc of radius `4 η ‖ζ‖` only below `lo` or above
`hi`, and the germs fit in. -/
structure IsFar (χ : OpenPartialHomeomorph Sbar ℂ) (ζ : ℂ) (k : Fin 2 → ℝ → Sbar) (δ η : ℝ)
    (G : Fin 2 → ℝ × ℝ → ℝ) (lo hi : ℝ) : Prop where
  pos : 0 < η
  le : η ≤ δ
  avoid : ∀ j, ∀ t ∈ Icc δ 1, ∀ z : ℂ, ‖z‖ ≤ 4 * η * ‖ζ‖ → k j t = χ.symm z →
    G j (t, 1) < lo ∨ hi < G j (t, -1)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- A smaller disc is still avoided. -/
theorem IsFar.mono (hf : IsFar χ ζ k δ η G lo hi) {η' : ℝ} (h0 : 0 < η') (hle : η' ≤ η) :
    IsFar χ ζ k δ η' G lo hi :=
  ⟨h0, hle.trans hf.le, fun j t ht z hz => hf.avoid j t ht z (hz.trans (by gcongr))⟩

/-- The point of the chart over the parameter `u` of the window of the join. -/
def joinZ (ζ : ℂ) (c e u : ℝ) : ℂ :=
  ζ * ⟨u, e * (c * hill (u / c))⟩

/-- The joined curve. -/
def joinCurve (χ : OpenPartialHomeomorph Sbar ℂ) (ζ : ℂ) (c e : ℝ) (k : Fin 2 → ℝ → Sbar)
    (t : ℝ) : Sbar :=
  if 2 * t - 1 ≤ -(2 * c) then k 0 (-(2 * t - 1))
  else if 2 * t - 1 < 2 * c then χ.symm (joinZ ζ c e (2 * t - 1)) else k 1 (2 * t - 1)

/-- The heights of the joined band. -/
def joinHeight (c : ℝ) (h : ℝ → ℝ) (G : Fin 2 → ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if 2 * q.1 - 1 ≤ -(2 * c) then G 0 (-(2 * q.1 - 1), q.2)
  else if 2 * q.1 - 1 < 2 * c then h (resHeight ((2 * q.1 - 1) / c) + q.2 / 4)
  else G 1 (2 * q.1 - 1, q.2)

/-- The height change `h` carries the standard levels to those of the two bands on their germs,
and the levels of the window into `(lo, hi)`. -/
structure IsLevelled (G : Fin 2 → ℝ × ℝ → ℝ) (δ : ℝ) (h : ℝ → ℝ) (lo hi : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ h
  deriv_pos : ∀ z, 0 < deriv h z
  upper : ∀ t ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1, G 0 (t, s) = h (1 + s / 4)
  lower : ∀ t ∈ Icc (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1, G 1 (t, s) = h (-1 + s / 4)
  mem : ∀ z ∈ Icc (-3 : ℝ) 3, h z ∈ Icc lo hi

theorem hill_div_eq_zero (hc : 0 < c) {u : ℝ} (hu : c ≤ |u|) : hill (u / c) = 0 :=
  hill_eq_zero_of_one_le_abs (by rwa [abs_div, abs_of_pos hc, one_le_div hc])

theorem joinZ_re_im (ζ : ℂ) (c e u : ℝ) :
    joinZ ζ c e u = ζ * ((u : ℂ) + (e * (c * hill (u / c)) : ℝ) * Complex.I) := by
  rw [joinZ]
  congr 1
  apply Complex.ext <;> simp

theorem joinZ_of_le_abs (hc : 0 < c) {u : ℝ} (hu : c ≤ |u|) : joinZ ζ c e u = (u : ℂ) * ζ := by
  rw [joinZ_re_im, hill_div_eq_zero hc hu]
  simp [mul_comm]

theorem norm_joinZ_le (he : |e| = 1) (hc : 0 ≤ c) (u : ℝ) :
    ‖joinZ ζ c e u‖ ≤ (|u| + c) * ‖ζ‖ := by
  rw [joinZ, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (norm_nonneg _)
  refine add_le_add le_rfl ?_
  have h1 : |hill (u / c)| ≤ 1 := by
    rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  simp only [abs_mul, he, one_mul, abs_of_nonneg hc]
  exact mul_le_of_le_one_right hc h1

theorem joinZ_ne_zero (hζ : ζ ≠ 0) (he : |e| = 1) (hc : 0 < c) (u : ℝ) : joinZ ζ c e u ≠ 0 := by
  rw [joinZ, mul_ne_zero_iff]
  refine ⟨hζ, fun h => ?_⟩
  obtain ⟨h0, h1⟩ : u = 0 ∧ e * (c * hill (u / c)) = 0 := by simpa [Complex.ext_iff] using h
  rw [h0, zero_div, hill_zero, mul_one] at h1
  rcases mul_eq_zero.1 h1 with h1 | h1
  · simp [h1] at he
  · exact hc.ne' h1

theorem contDiff_joinZ (ζ : ℂ) (c e : ℝ) : ContDiff ℝ ∞ (joinZ ζ c e) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => ((u, e * (c * hill (u / c))) : ℝ × ℝ) :=
    contDiff_id.prodMk (contDiff_const.mul (contDiff_const.mul
      (contDiff_hill.comp (contDiff_id.div_const c))))
  exact contDiff_const.mul (Complex.equivRealProdCLM.symm.contDiff.comp h)

section Cases

variable (hχ : IsEndChart V χ v) (hk : IsArcSystem V k) (hg : IsGermPair χ ζ k δ)
  (hf : IsFar χ ζ k δ η G lo hi) (hc : 0 < c) (hcη : 3 * c ≤ η) (he : |e| = 1)

include hg hf hc hcη he in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- Inside the disc the joined curve is read in the chart. -/
theorem joinCurve_inner {t : ℝ} (ht : |2 * t - 1| ≤ δ) :
    joinZ ζ c e (2 * t - 1) ∈ χ.target ∧
      joinCurve χ ζ c e k t = χ.symm (joinZ ζ c e (2 * t - 1)) := by
  set u := 2 * t - 1 with hu
  have hδ := hf.le
  refine ⟨hg.ball _ ((norm_joinZ_le he hc.le u).trans
    (mul_le_mul_of_nonneg_right (by linarith [hg.pos]) (norm_nonneg _))), ?_⟩
  rw [abs_le] at ht
  unfold joinCurve
  rw [← hu]
  split_ifs with h1 h2
  · rw [hg.apply_eq 0 _ ⟨by linarith, by linarith⟩, joinZ_of_le_abs hc
      (le_abs.2 (Or.inr (by linarith)))]
    simp [germDir]
  · rfl
  · rw [hg.apply_eq 1 _ ⟨by linarith, by linarith⟩, joinZ_of_le_abs hc
      (le_abs.2 (Or.inl (by linarith)))]
    simp [germDir]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
include hc in
/-- Outside the window the joined band is one of the two bands. -/
theorem join_outer {t : ℝ} (ht : 2 * c ≤ |2 * t - 1|) :
    (2 * t - 1 < 0 ∧ joinCurve χ ζ c e k t = k 0 (-(2 * t - 1)) ∧
        ∀ s, joinHeight c h G (t, s) = G 0 (-(2 * t - 1), s)) ∨
      (0 < 2 * t - 1 ∧ joinCurve χ ζ c e k t = k 1 (2 * t - 1) ∧
        ∀ s, joinHeight c h G (t, s) = G 1 (2 * t - 1, s)) := by
  rcases le_abs.1 ht with h1 | h1
  · refine Or.inr ⟨by linarith, ?_, fun s => ?_⟩
    · rw [joinCurve, if_neg (by linarith), if_neg (by linarith)]
    · rw [joinHeight, if_neg (by linarith), if_neg (by linarith)]
  · refine Or.inl ⟨by linarith, ?_, fun s => ?_⟩
    · rw [joinCurve, if_pos (by linarith)]
    · rw [joinHeight, if_pos (by linarith)]

/-- The band which the joined band follows at `t`. -/
def joinIndex (t : ℝ) : Fin 2 :=
  if 2 * t - 1 < 0 then 0 else 1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
include hc in
/-- Outside the window the joined band at `t` is that band at the distance from the middle. -/
theorem join_outer_index {t : ℝ} (ht : 2 * c ≤ |2 * t - 1|) :
    joinCurve χ ζ c e k t = k (joinIndex t) |2 * t - 1| ∧
      ∀ s, joinHeight c h G (t, s) = G (joinIndex t) (|2 * t - 1|, s) := by
  rcases join_outer (χ := χ) (ζ := ζ) (e := e) (k := k) (h := h) (G := G) hc ht with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · simp only [joinIndex, if_pos h0, abs_of_neg h0]
    exact ⟨h1, h2⟩
  · simp only [joinIndex, if_neg h0.not_gt, abs_of_pos h0]
    exact ⟨h1, h2⟩

variable (hl : IsLevelled G δ h lo hi)

include hl hc in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- Inside the disc the joined band stays between the levels. -/
theorem joinHeight_inner {t s : ℝ} (ht : |2 * t - 1| ≤ δ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    joinHeight c h G (t, s) = h (resHeight ((2 * t - 1) / c) + s / 4) ∧
      joinHeight c h G (t, s) ∈ Icc lo hi := by
  set u := 2 * t - 1 with hu
  rw [abs_le] at ht
  have e1 : joinHeight c h G (t, s) = h (resHeight (u / c) + s / 4) := by
    unfold joinHeight
    rw [← hu]
    split_ifs with h1 h2
    · rw [hl.upper _ ⟨by linarith, by linarith⟩ _ hs, resHeight_of_le
        (by rw [div_le_iff₀ hc]; linarith)]
    · rfl
    · rw [hl.lower _ ⟨by linarith, by linarith⟩ _ hs, resHeight_of_ge
        (by rw [le_div_iff₀ hc]; linarith)]
  refine ⟨e1, e1 ▸ hl.mem _ ?_⟩
  have := abs_le.1 (abs_resHeight_le (u / c))
  constructor <;> linarith [hs.1, hs.2]

include hg hf hc hcη he in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- A point of the joined curve inside the small disc and one outside: the outer branch is past
the germs and outside the levels. -/
theorem inner_outer {t t' : ℝ} (ht : |2 * t - 1| ≤ η) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (ho : η < |2 * t' - 1|) (heq : joinCurve χ ζ c e k t = joinCurve χ ζ c e k t') :
    G (joinIndex t') (|2 * t' - 1|, 1) < lo ∨ hi < G (joinIndex t') (|2 * t' - 1|, -1) := by
  by_cases hd : |2 * t' - 1| ≤ δ
  · obtain ⟨h1, e1⟩ := joinCurve_inner hg hf hc hcη he (ht.trans hf.le)
    obtain ⟨h2, e2⟩ := joinCurve_inner hg hf hc hcη he hd
    rw [e1, e2] at heq
    have := χ.symm.injOn h1 h2 heq
    simp only [joinZ, mul_eq_mul_left_iff, hg.ne_zero, or_false, Complex.mk.injEq] at this
    rw [← this.1] at ho
    linarith
  · obtain ⟨h1, e1⟩ := joinCurve_inner hg hf hc hcη he (ht.trans hf.le)
    refine hf.avoid _ _ ⟨(not_le.1 hd).le, abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩⟩
      (joinZ ζ c e (2 * t - 1)) ((norm_joinZ_le he hc.le _).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) ?_
    rw [← (join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := fun _ => 0) (G := G) hc
      (by linarith [hf.pos])).1, ← heq, e1]

include hg hf hc hcη he in
omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] in
/-- **The double points of the joined curve.**  Either both branches are outside the small disc,
or one is inside it and the other outside the levels. -/
theorem join_double_point {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hne : t ≠ t') (heq : joinCurve χ ζ c e k t = joinCurve χ ζ c e k t') :
    (η < |2 * t - 1| ∧ η < |2 * t' - 1| ∧
        (joinIndex t, |2 * t - 1|) ≠ (joinIndex t', |2 * t' - 1|)) ∨
      (|2 * t - 1| ≤ η ∧ η < |2 * t' - 1| ∧
        (G (joinIndex t') (|2 * t' - 1|, 1) < lo ∨ hi < G (joinIndex t') (|2 * t' - 1|, -1))) ∨
      (|2 * t' - 1| ≤ η ∧ η < |2 * t - 1| ∧
        (G (joinIndex t) (|2 * t - 1|, 1) < lo ∨ hi < G (joinIndex t) (|2 * t - 1|, -1))) := by
  rcases le_or_gt |2 * t - 1| η with h1 | h1 <;> rcases le_or_gt |2 * t' - 1| η with h2 | h2
  · obtain ⟨h3, e1⟩ := joinCurve_inner hg hf hc hcη he (h1.trans hf.le)
    obtain ⟨h4, e2⟩ := joinCurve_inner hg hf hc hcη he (h2.trans hf.le)
    rw [e1, e2] at heq
    have := χ.symm.injOn h3 h4 heq
    simp only [joinZ, mul_eq_mul_left_iff, hg.ne_zero, or_false, Complex.mk.injEq] at this
    exact absurd (by linarith [this.1]) hne
  · exact Or.inr (Or.inl ⟨h1, h2, inner_outer hg hf hc hcη he h1 ht' h2 heq⟩)
  · exact Or.inr (Or.inr ⟨h2, h1, inner_outer hg hf hc hcη he h2 ht h1 heq.symm⟩)
  · refine Or.inl ⟨h1, h2, fun e => hne ?_⟩
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
    simp only [joinIndex] at e0
    rcases abs_eq_abs.1 e1 with e1 | e1
    · linarith
    · split_ifs at e0 with a b b <;> simp at e0 <;> linarith

include hχ hk hg hf hc hcη he in
omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- **The joined curve is an arc.** -/
theorem isArcSystem_joinCurve : IsArcSystem V fun _ : Fin 1 => joinCurve χ ζ c e k := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hl0 : ContDiff ℝ ∞ fun t : ℝ => -(2 * t - 1) := by fun_prop
  have hr0 : ContDiff ℝ ∞ fun t : ℝ => 2 * t - 1 := by fun_prop
  have key : ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (joinCurve χ ζ c e k) (Icc 0 1) t ∧
        Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (joinCurve χ ζ c e k) (Icc 0 1) t) ∧
        (joinCurve χ ζ c e k t ∈ V ↔ t = 0 ∨ t = 1) := by
    intro t ht
    rcases lt_or_ge |2 * t - 1| δ with h1 | h1
    · -- in the chart
      have hev : joinCurve χ ζ c e k =ᶠ[nhdsWithin t (Icc 0 1)]
          χ.symm ∘ fun t => joinZ ζ c e (2 * t - 1) := by
        have : {t : ℝ | |2 * t - 1| < δ} ∈ nhds t :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds h1
        filter_upwards [nhdsWithin_le_nhds this] with x hx
          using (joinCurve_inner hg hf hc hcη he (le_of_lt hx)).2
      obtain ⟨h2, e2⟩ := joinCurve_inner hg hf hc hcη he h1.le
      have hd : HasDerivAt (fun t => joinZ ζ c e (2 * t - 1))
          (deriv (fun t => joinZ ζ c e (2 * t - 1)) t) t :=
        (((contDiff_joinZ ζ c e).comp hr0).differentiable (by simp) t).hasDerivAt
      refine ⟨?_, ?_, ⟨fun hV => ?_, fun h => ?_⟩⟩
      · exact ((hχ.contMDiffOn_symm.contMDiffAt (χ.open_target.mem_nhds h2)).comp t
          ((contDiff_joinZ ζ c e).comp hr0).contMDiff.contMDiffAt).contMDiffWithinAt
            |>.congr_of_eventuallyEq hev e2
      · rw [hev.mfderivWithin_eq e2]
        refine injective_mfderivWithin_symm_comp hχ (hu t ht) hd.hasDerivWithinAt (fun h0 => ?_) h2
        have h3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.const_mul ζ⁻¹))
        have h4 : (fun t => Complex.reCLM (ζ⁻¹ * joinZ ζ c e (2 * t - 1))) = fun t => 2 * t - 1 :=
          funext fun x => by rw [joinZ, inv_mul_cancel_left₀ hg.ne_zero]; rfl
        rw [h0, mul_zero, map_zero] at h3
        have h5 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
        exact two_ne_zero ((h4 ▸ h5).unique h3)
      · rw [e2] at hV
        have h3 := χ.right_inv h2
        rw [mem_singleton_iff.1 (hχ.inter_subset ⟨χ.map_target h2, hV⟩), hχ.map_self] at h3
        exact absurd h3.symm (joinZ_ne_zero hg.ne_zero he hc _)
      · rcases h with rfl | rfl <;> norm_num at h1 <;> linarith [hg.le_half]
    · -- on one of the two curves
      have hδ := hf.le
      have h2c : 2 * c < |2 * t - 1| := by linarith [hf.pos]
      have hx : |2 * t - 1| ∈ Icc (0 : ℝ) 1 :=
        ⟨abs_nonneg _, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      have hside : ∀ (j : Fin 2) (f : ℝ → ℝ), ContDiff ℝ ∞ f → (∀ x, deriv f x ≠ 0) →
          (∀ᶠ x in nhds t, f x = |2 * x - 1| ∧ joinIndex x = j) →
          ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (joinCurve χ ζ c e k) (Icc 0 1) t ∧
            Function.Injective (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (joinCurve χ ζ c e k) (Icc 0 1) t) := by
        intro j f hf' hd hev'
        obtain ⟨hft, hjt⟩ := hev'.self_of_nhds
        have hev : joinCurve χ ζ c e k =ᶠ[nhdsWithin t (Icc 0 1)] k j ∘ f := by
          filter_upwards [nhdsWithin_le_nhds hev', nhdsWithin_le_nhds
            ((isOpen_lt continuous_const (by fun_prop :
              Continuous fun x : ℝ => |2 * x - 1|)).mem_nhds h2c)] with x ⟨hx1, hx2⟩ hx3
          rw [(join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := fun _ => 0) (G := G) hc
            (le_of_lt hx3)).1, hx2, Function.comp_apply, hx1]
        have e2 : joinCurve χ ζ c e k t = (k j ∘ f) t := by
          rw [(join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := fun _ => 0) (G := G) hc
            h2c.le).1, hjt, Function.comp_apply, hft]
        have hft' : f t ∈ Icc (0 : ℝ) 1 := hft ▸ hx
        have hmaps : ∀ᶠ x in nhdsWithin t (Icc 0 1), f x ∈ Icc (0 : ℝ) 1 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev'] with x hx1 hx2
          rw [hx2.1]
          exact ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hx1.1], by linarith [hx1.2]⟩⟩
        obtain ⟨W, hW, hWm⟩ : ∃ W ∈ nhds t, MapsTo f (W ∩ Icc 0 1) (Icc 0 1) := by
          obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hmaps
          exact ⟨W, hW, hsub⟩
        refine ⟨?_, ?_⟩
        · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ hev e2
          exact (contMDiffWithinAt_inter hW).1 (((hk.contMDiffOn j) _ hft').comp t
            hf'.contMDiff.contMDiffAt.contMDiffWithinAt (inter_comm W _ ▸ hWm))
        · rw [hev.mfderivWithin_eq e2, ← mfderivWithin_inter hW]
          have hS : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1 ∩ W) t :=
            ((hu t ht).inter hW).uniqueMDiffWithinAt
          rw [mfderivWithin_comp t
            (((hk.contMDiffOn j) _ hft').mdifferentiableWithinAt (by simp))
            (hf'.contMDiff.mdifferentiable (by simp) t).mdifferentiableWithinAt
            (inter_comm W _ ▸ hWm) hS]
          refine (hk.injective_deriv j _ hft').comp ?_
          rw [mfderivWithin_eq_fderivWithin, (hf'.differentiable (by simp) t).hasFDerivAt
            |>.hasFDerivWithinAt.fderivWithin hS.uniqueDiffWithinAt]
          refine (injective_iff_map_eq_zero _).2 fun (x : ℝ) hx => ?_
          have hx' : (fderiv ℝ f t : ℝ → ℝ) x = 0 := hx
          rw [fderiv_eq_deriv_mul] at hx'
          exact (mul_eq_zero.1 hx').resolve_left (hd t)
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      rotate_left
      · rw [(join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := fun _ => 0) (G := G) hc
          h2c.le).1, hk.mem_iff _ _ hx]
        constructor
        · rintro (h | h)
          · linarith [hf.pos]
          · rcases (abs_eq (zero_le_one' ℝ)).1 h with h | h
            · exact Or.inr (by linarith)
            · exact Or.inl (by linarith)
        · rintro (rfl | rfl) <;> exact Or.inr (by norm_num)
      all_goals
        rcases le_abs.1 h1 with h3 | h3
        · have hpos : ∀ᶠ x in nhds t, 2 * x - 1 = |2 * x - 1| ∧ joinIndex x = 1 := by
            filter_upwards [(isOpen_lt continuous_const (by fun_prop :
              Continuous fun x : ℝ => 2 * x - 1)).mem_nhds
                (show (0 : ℝ) < 2 * t - 1 by linarith [hg.pos])] with x (hx : 0 < 2 * x - 1)
            exact ⟨(abs_of_pos hx).symm, by simp [joinIndex, hx.not_gt]⟩
          have := hside 1 (fun x => 2 * x - 1) hr0 (fun x => by simp) hpos
          first | exact this.1 | exact this.2
        · have hneg : ∀ᶠ x in nhds t, -(2 * x - 1) = |2 * x - 1| ∧ joinIndex x = 0 := by
            filter_upwards [(isOpen_lt (by fun_prop : Continuous fun x : ℝ => 2 * x - 1)
              continuous_const).mem_nhds (show 2 * t - 1 < (0 : ℝ) by linarith [hg.pos])]
              with x (hx : 2 * x - 1 < 0)
            exact ⟨(abs_of_neg hx).symm, by simp [joinIndex, hx]⟩
          have := hside 0 (fun x => -(2 * x - 1)) hl0 (fun x => by simp) hneg
          first | exact this.1 | exact this.2
  exact ⟨fun _ t ht => (key t ht).1, fun _ t ht => (key t ht).2.1, fun _ t ht => (key t ht).2.2⟩

end Cases

end Skein.RogerYang.Poisson
