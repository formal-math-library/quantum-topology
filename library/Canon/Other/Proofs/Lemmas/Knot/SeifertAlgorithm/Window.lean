import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.SeifertCircles
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Windows at the crossings of a projection

Every crossing of a projection has a window: a chart of a small square about it in which the upper
branch is the diagonal `p = q`, the lower one `p = -q`, both run with `q` increasing, and no other
point is over the shadow. The windows are disjoint, and small against the edges between the
crossings.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon

/-- The open square of half side `a`. -/
def openSquare (a : ℝ) : Set (ℝ × ℝ) := Ioo (-a) a ×ˢ Ioo (-a) a

lemma mem_openSquare {a : ℝ} {w : ℝ × ℝ} : w ∈ openSquare a ↔ |w.1| < a ∧ |w.2| < a := by
  simp [openSquare, abs_lt]

namespace LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- The coordinates at a crossing: `(p, q)` goes to the point with upper coordinate
`r (q + p) / 2` and lower coordinate `r (q - p) / 2`. -/
def windowChart (L : Link) (strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ) (r : ℝ)
    (c : Fin D.numCrossings) (w : ℝ × ℝ) : ℝ × ℝ :=
  L.crossingChart (strand (c, true)) (strand (c, false))
    (r * ((w.2 + w.1) / 2), r * ((w.2 - w.1) / 2))

/-- A projection with a window at each crossing and the length of each edge. -/
structure ProjectionFrame (D : LinkDiagram) (L : Link) where
  /-- The parameters of the two strands at each crossing, `true` being the upper one. -/
  strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ
  isGeneric : L.IsGeneric
  isVia : D.IsProjectionVia L strand
  /-- The length in parameter of the edge that leaves a strand. -/
  gap : Fin D.numCrossings × Bool → ℝ
  gap_le : ∀ v, gap v ≤ 1
  next_fst : ∀ v, (strand ((D.seifertNext v).1, !(D.seifertNext v).2)).1 = (strand v).1
  next_snd : ∀ v, ∃ k : ℤ,
    (strand v).2 + gap v = (strand ((D.seifertNext v).1, !(D.seifertNext v).2)).2 + k
  not_isDoublePoint : ∀ v, ∀ u ∈ Ioo (strand v).2 ((strand v).2 + gap v),
    ¬ L.IsDoublePoint ((strand v).1, u)
  /-- The size of the windows. -/
  size : ℝ
  size_pos : 0 < size
  size_lt : size < 1 / 20
  size_lt_gap : ∀ v, 20 * size < gap v
  injOn_window : ∀ c, InjOn (windowChart L strand size c) (openSquare 3)
  planeCross_ne_zero : ∀ c, ∀ w ∈ openSquare 3,
    Link.planeCross (deriv (L.shadow (strand (c, true)).1)
        ((strand (c, true)).2 + size * ((w.2 + w.1) / 2)))
      (deriv (L.shadow (strand (c, false)).1)
        ((strand (c, false)).2 + size * ((w.2 - w.1) / 2))) ≠ 0
  eq_axis : ∀ c, ∀ w ∈ openSquare 3, ∀ x : Fin L.numComponents × ℝ,
    L.shadow x.1 x.2 = windowChart L strand size c w →
      w.1 = w.2 ∧ SameParam x ((strand (c, true)).1, (strand (c, true)).2 + size * w.2) ∨
      w.1 = -w.2 ∧ SameParam x ((strand (c, false)).1, (strand (c, false)).2 + size * w.2)
  disjoint_window : ∀ c c', c ≠ c' →
    Disjoint (windowChart L strand size c '' openSquare 3)
      (windowChart L strand size c' '' openSquare 3)

/-- Every projection has a frame. -/
theorem IsProjectionOf.nonempty_frame (hD : D.IsProjectionOf L) :
    Nonempty (ProjectionFrame D L) := by
  classical
  obtain ⟨hg, strand, hvia⟩ := hD
  obtain ⟨hinj, hrange, hcross, hnext, hfree⟩ := hvia
  have hmeet : ∀ c, L.shadow (strand (c, true)).1 (strand (c, true)).2 =
      L.shadow (strand (c, false)).1 (strand (c, false)).2 := fun c => (hcross c).1
  have hIco : ∀ x, (strand x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((hrange _).1 ⟨x, rfl⟩).1
  have hne : ∀ c, ¬SameParam (strand (c, true)) (strand (c, false)) := fun c h => by
    simpa using hinj (L.eq_of_sameParam_of_mem (hIco _) (hIco _) h)
  have hsel : ∀ v : Fin D.numCrossings × Bool, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (strand ((D.seifertNext v).1, !(D.seifertNext v).2)).1 = (strand v).1 ∧
      (∃ k : ℤ, (strand v).2 + δ =
        (strand ((D.seifertNext v).1, !(D.seifertNext v).2)).2 + k) ∧
      ∀ u ∈ Ioo (strand v).2 ((strand v).2 + δ), ¬ L.IsDoublePoint ((strand v).1, u) := by
    rintro ⟨c, b⟩
    obtain ⟨c', b', he, h1, δ, h2, h3, h4, h5⟩ := hnext c b
    rw [D.seifertNext_eq he]
    simp only [Bool.not_not]
    exact ⟨δ, h2, h3, h1, h4, h5⟩
  choose δ hδ0 hδ1 hδs hδk hδn using hsel
  -- the centres of different windows are different
  have hcentre : ∀ c c', L.shadow (strand (c, true)).1 (strand (c, true)).2 =
      L.shadow (strand (c', true)).1 (strand (c', true)).2 → c = c' := by
    intro c c' h
    rcases hg.double _ _ _ (hIco (c, true)) (hIco (c, false)) (hIco (c', true)) (hmeet c) h with
      e | e | e <;> simpa using hinj e
  have hcont : ∀ c, Continuous (L.crossingChart (strand (c, true)) (strand (c, false))) := fun c =>
    (((L.contDiff_shadow_infty _).continuous.comp (continuous_const.add continuous_fst)).add
      ((L.contDiff_shadow_infty _).continuous.comp
        (continuous_const.add continuous_snd))).sub continuous_const
  have hzero : ∀ c, L.crossingChart (strand (c, true)) (strand (c, false)) 0 =
      L.shadow (strand (c, true)).1 (strand (c, true)).2 := fun c => by
    simp [Link.crossingChart]
  have hsep : ∀ c c', c ≠ c' → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ a ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε, ∀ b ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε,
        L.crossingChart (strand (c, true)) (strand (c, false)) a ≠
          L.crossingChart (strand (c', true)) (strand (c', false)) b := by
    intro c c' hcc
    have hev : ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 0,
        L.crossingChart (strand (c, true)) (strand (c, false)) z.1 -
          L.crossingChart (strand (c', true)) (strand (c', false)) z.2 ≠ 0 :=
      ContinuousAt.eventually_ne
        (((hcont c).comp continuous_fst).sub ((hcont c').comp continuous_snd)).continuousAt
        (by simpa [sub_eq_zero, hzero] using fun h => hcc (hcentre c c' h))
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε a ha b hb he
    refine hρs (y := (a, b)) ?_ (sub_eq_zero.2 he)
    simp only [Set.mem_prod, mem_Icc] at ha hb
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    refine lt_of_le_of_lt ?_ hε.2
    exact max_le (max_le (abs_le.2 ha.1) (abs_le.2 ha.2)) (max_le (abs_le.2 hb.1) (abs_le.2 hb.2))
  obtain ⟨ε, ⟨⟨hchart, hdis⟩, hgap⟩, hε0, hε1⟩ :=
    ((((eventually_all.2 fun c => hg.eventually_crossingChart (hne c) (hmeet c)).and
      (eventually_all.2 fun c => eventually_all.2 fun c' =>
        eventually_imp_distrib_left.2 fun h : c ≠ c' => hsep c c' h)).and
      (eventually_all.2 fun v => (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        (eventually_lt_nhds (show (0 : ℝ) < δ v / 20 by linarith [hδ0 v])))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num))).exists
  have hscale : ∀ w : ℝ × ℝ, w ∈ openSquare 3 →
      ((ε / 3 * ((w.2 + w.1) / 2), ε / 3 * ((w.2 - w.1) / 2)) : ℝ × ℝ) ∈
        Icc (-ε) ε ×ˢ Icc (-ε) ε := by
    intro w hw
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
    simp only [Set.mem_prod, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  refine ⟨{
    strand := strand
    isGeneric := hg
    isVia := ⟨hinj, hrange, hcross, hnext, hfree⟩
    gap := δ
    gap_le := hδ1
    next_fst := hδs
    next_snd := hδk
    not_isDoublePoint := hδn
    size := ε / 3
    size_pos := by linarith
    size_lt := by linarith
    size_lt_gap := fun v => by linarith [hgap v]
    injOn_window := fun c w hw w' hw' he => ?_
    planeCross_ne_zero := fun c w hw => (hchart c).2.1 _ (hscale w hw)
    eq_axis := fun c w hw x hx => ?_
    disjoint_window := fun c c' hcc => ?_ }⟩
  · have h := (hchart c).1 (hscale w hw) (hscale w' hw') he
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    exact Prod.ext (by nlinarith) (by nlinarith)
  · rcases (hchart c).2.2 _ (hscale w hw) x hx with ⟨h0, h⟩ | ⟨h0, h⟩
    · have hpq : w.1 = w.2 := by
        have : ε / 3 * ((w.2 - w.1) / 2) = 0 := h0
        nlinarith
      exact Or.inl ⟨hpq, by convert h using 4; rw [hpq]; ring⟩
    · have hpq : w.1 = -w.2 := by
        have : ε / 3 * ((w.2 + w.1) / 2) = 0 := h0
        nlinarith
      exact Or.inr ⟨hpq, by convert h using 4; rw [hpq]; ring⟩
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    exact hdis c c' hcc _ (hscale w hw) _ (hscale w' hw') he.symm

/-- The sign of a strand in the coordinates of its window: the upper strand is `p = q`. -/
def branchSign (b : Bool) : ℝ := if b then 1 else -1

lemma branchSign_cases (b : Bool) : branchSign b = 1 ∨ branchSign b = -1 := by
  cases b <;> simp [branchSign]

lemma branchSign_not (b : Bool) : branchSign (!b) = -branchSign b := by
  cases b <;> simp [branchSign]

lemma branchSign_injective : Injective branchSign := by
  intro a b h
  cases a <;> cases b <;> simp_all [branchSign] <;> norm_num at h

lemma branchSign_mul_abs (b : Bool) (x : ℝ) : |branchSign b * x| = |x| := by
  cases b <;> simp [branchSign]

namespace ProjectionFrame

variable (F : ProjectionFrame D L)

/-- The window at a crossing. -/
def chart (c : Fin D.numCrossings) : ℝ × ℝ → ℝ × ℝ := windowChart L F.strand F.size c

lemma strand_mem_Ico (x : Fin D.numCrossings × Bool) : (F.strand x).2 ∈ Ico (0 : ℝ) 1 :=
  ((F.isVia.2.1 _).1 ⟨x, rfl⟩).1

lemma isDoublePoint_strand (x : Fin D.numCrossings × Bool) : L.IsDoublePoint (F.strand x) :=
  ((F.isVia.2.1 _).1 ⟨x, rfl⟩).2

lemma shadow_strand (c : Fin D.numCrossings) :
    L.shadow (F.strand (c, true)).1 (F.strand (c, true)).2 =
      L.shadow (F.strand (c, false)).1 (F.strand (c, false)).2 :=
  (F.isVia.2.2.1 c).1

/-- On the line of a branch the window follows that branch. -/
lemma chart_branch (c : Fin D.numCrossings) (b : Bool) (q : ℝ) :
    F.chart c (branchSign b * q, q) =
      L.shadow (F.strand (c, b)).1 ((F.strand (c, b)).2 + F.size * q) := by
  cases b
  · rw [chart, windowChart, branchSign, if_neg Bool.false_ne_true]
    rw [show F.size * ((q + -1 * q) / 2) = 0 by ring,
      show F.size * ((q - -1 * q) / 2) = F.size * q by ring,
      Link.crossingChart_snd (F.shadow_strand c)]
  · rw [chart, windowChart, branchSign, if_pos rfl]
    rw [show F.size * ((q + 1 * q) / 2) = F.size * q by ring,
      show F.size * ((q - 1 * q) / 2) = 0 by ring, Link.crossingChart_fst]

lemma contDiff_chart (c : Fin D.numCrossings) : ContDiff ℝ ∞ (F.chart c) :=
  (((L.contDiff_shadow_infty _).comp (contDiff_const.add (contDiff_const.mul
    ((contDiff_snd.add contDiff_fst).div_const 2)))).add
    ((L.contDiff_shadow_infty _).comp (contDiff_const.add (contDiff_const.mul
      ((contDiff_snd.sub contDiff_fst).div_const 2))))).sub contDiff_const

/-- The velocities of the two branches at the point of the window. -/
def branchVelocity (c : Fin D.numCrossings) (w : ℝ × ℝ) : Bool → ℝ × ℝ
  | true => deriv (L.shadow (F.strand (c, true)).1)
      ((F.strand (c, true)).2 + F.size * ((w.2 + w.1) / 2))
  | false => deriv (L.shadow (F.strand (c, false)).1)
      ((F.strand (c, false)).2 + F.size * ((w.2 - w.1) / 2))

/-- The derivative of a window. -/
def chartDeriv (c : Fin D.numCrossings) (w : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (F.size / 2) • ((ContinuousLinearMap.toSpanSingleton ℝ (F.branchVelocity c w true)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.toSpanSingleton ℝ (F.branchVelocity c w false)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ))

lemma hasFDerivAt_chart (c : Fin D.numCrossings) (w : ℝ × ℝ) :
    HasFDerivAt (F.chart c) (F.chartDeriv c w) w := by
  have hs := fun i t => ((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt
  have h₁ : HasFDerivAt (fun y : ℝ × ℝ => (F.strand (c, true)).2 + F.size * ((y.2 + y.1) / 2))
      ((F.size / 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)) w := by
    refine ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).add
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w))).const_mul (F.size / 2)).const_add
      (F.strand (c, true)).2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]
    ring
  have h₂ : HasFDerivAt (fun y : ℝ × ℝ => (F.strand (c, false)).2 + F.size * ((y.2 - y.1) / 2))
      ((F.size / 2) • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)) w := by
    refine ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w)).sub
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := w))).const_mul (F.size / 2)).const_add
      (F.strand (c, false)).2).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]
    ring
  refine ((((hs _ _).hasFDerivAt.comp w h₁).add ((hs _ _).hasFDerivAt.comp w h₂)).sub_const
    (L.shadow (F.strand (c, false)).1 (F.strand (c, false)).2)).congr_fderiv ?_
  ext <;> simp [chartDeriv, branchVelocity]

lemma chartDeriv_apply (c : Fin D.numCrossings) (w v : ℝ × ℝ) :
    F.chartDeriv c w v = (F.size / 2) • ((v.2 + v.1) • F.branchVelocity c w true +
      (v.2 - v.1) • F.branchVelocity c w false) := by
  simp [chartDeriv, add_smul, sub_smul]

lemma planeCross_chartDeriv (c : Fin D.numCrossings) (w u v : ℝ × ℝ) :
    Link.planeCross (F.chartDeriv c w u) (F.chartDeriv c w v) =
      F.size ^ 2 / 2 * (u.1 * v.2 - u.2 * v.1) *
        Link.planeCross (F.branchVelocity c w true) (F.branchVelocity c w false) := by
  simp only [chartDeriv_apply, Link.planeCross, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul]
  ring

/-- The orientation of a window: the sign of its crossing. -/
def orient (c : Fin D.numCrossings) : ℝ := if D.isPositive c then 1 else -1

lemma orient_cases (_F : ProjectionFrame D L) (c : Fin D.numCrossings) :
    orient c = 1 ∨ orient c = -1 := by
  cases h : D.isPositive c <;> simp [orient, h]

lemma zero_mem_openSquare : (0 : ℝ × ℝ) ∈ openSquare 3 := by simp [mem_openSquare]

lemma orient_mul_planeCross_pos (c : Fin D.numCrossings) {w : ℝ × ℝ} (hw : w ∈ openSquare 3) :
    0 < orient c * Link.planeCross (F.branchVelocity c w true) (F.branchVelocity c w false) := by
  set f := fun y : ℝ × ℝ =>
    Link.planeCross (F.branchVelocity c y true) (F.branchVelocity c y false) with hf
  have hne : ∀ y ∈ openSquare 3, f y ≠ 0 := fun y hy => F.planeCross_ne_zero c y hy
  have hcont : Continuous f := by
    have h := fun i => (L.contDiff_shadow_infty i).continuous_deriv (by simp)
    simp only [hf, branchVelocity, Link.planeCross]
    fun_prop
  have hconn : IsPreconnected (openSquare 3) :=
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have h0 : 0 < orient c * f 0 := by
    have hsign := (F.isVia.2.2.1 c).2.2
    have h0' := hne 0 zero_mem_openSquare
    simp only [hf, branchVelocity, Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero, zero_div,
      mul_zero] at h0' ⊢
    cases hc : D.isPositive c
    · simp only [hc, Bool.false_eq_true, false_iff, not_lt] at hsign
      simp only [orient, hc, Bool.false_eq_true, if_false, neg_one_mul, Left.neg_pos_iff]
      exact lt_of_le_of_ne hsign h0'
    · simpa [orient, hc] using hsign.1 hc
  show 0 < orient c * f w
  rcases F.orient_cases c with h | h <;> rw [h] at h0 ⊢
  · by_contra! hle
    obtain ⟨y, hy, hy0⟩ := hconn.intermediate_value hw zero_mem_openSquare hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (f w) (f 0) from ⟨by linarith, by linarith⟩)
    exact hne y hy hy0
  · by_contra! hle
    obtain ⟨y, hy, hy0⟩ := hconn.intermediate_value zero_mem_openSquare hw hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (f 0) (f w) from ⟨by linarith, by linarith⟩)
    exact hne y hy hy0

lemma orient_mul_planeCross_chartDeriv_pos (c : Fin D.numCrossings) {w u v : ℝ × ℝ}
    (hw : w ∈ openSquare 3) (huv : 0 < u.1 * v.2 - u.2 * v.1) :
    0 < orient c * Link.planeCross (F.chartDeriv c w u) (F.chartDeriv c w v) := by
  rw [planeCross_chartDeriv, show ∀ a b x : ℝ, a * (F.size ^ 2 / 2 * b * x) =
    F.size ^ 2 / 2 * b * (a * x) from fun a b x => by ring]
  have := F.size_pos
  exact mul_pos (mul_pos (by positivity) huv) (F.orient_mul_planeCross_pos c hw)

lemma injective_chartDeriv (c : Fin D.numCrossings) {w : ℝ × ℝ} (hw : w ∈ openSquare 3) :
    Injective (F.chartDeriv c w) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  have h := F.orient_mul_planeCross_chartDeriv_pos c hw (u := v) (v := (-v.2, v.1))
    (by
      have : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
        by_contra! h'
        exact hv0 (Prod.ext h'.1 h'.2)
      rcases this with h | h <;>
        nlinarith [mul_self_pos.2 h, sq_nonneg v.1, sq_nonneg v.2])
  simp [hv, Link.planeCross] at h

/-- The derivative of a window as an equivalence. -/
def chartDerivEquiv (c : Fin D.numCrossings) {w : ℝ × ℝ} (hw : w ∈ openSquare 3) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (LinearEquiv.ofInjectiveEndo (F.chartDeriv c w).toLinearMap
    (F.injective_chartDeriv c hw)).toContinuousLinearEquiv

lemma isOpen_openSquare (a : ℝ) : IsOpen (openSquare a) := isOpen_Ioo.prod isOpen_Ioo

lemma isOpen_image_chart (c : Fin D.numCrossings) {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (hs' : s ⊆ openSquare 3) : IsOpen (F.chart c '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  have h : HasStrictFDerivAt (F.chart c) (F.chartDerivEquiv c (hs' hw) : ℝ × ℝ →L[ℝ] ℝ × ℝ) w :=
    (F.contDiff_chart c).contDiffAt.hasStrictFDerivAt' (F.hasFDerivAt_chart c w) (by simp)
  rw [← h.map_nhds_eq_of_equiv]
  exact image_mem_map (hs.mem_nhds hw)

/-- The inverse of a window. -/
def coord (c : Fin D.numCrossings) : ℝ × ℝ → ℝ × ℝ := invFunOn (F.chart c) (openSquare 3)

lemma coord_chart (c : Fin D.numCrossings) {w : ℝ × ℝ} (hw : w ∈ openSquare 3) :
    F.coord c (F.chart c w) = w :=
  (F.injOn_window c).leftInvOn_invFunOn hw

lemma contDiffOn_coord (c : Fin D.numCrossings) :
    ContDiffOn ℝ ∞ (F.coord c) (F.chart c '' openSquare 3) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hd : HasFDerivAt (F.chart c) (F.chartDerivEquiv c hw : ℝ × ℝ →L[ℝ] ℝ × ℝ) w :=
    F.hasFDerivAt_chart c w
  have hc : ContDiffAt ℝ ∞ (F.chart c) w := (F.contDiff_chart c).contDiffAt
  refine (hc.to_localInverse hd (by simp)).congr_of_eventuallyEq ?_
  have hst := hc.hasStrictFDerivAt' hd (by simp)
  have hin : ∀ᶠ y in 𝓝 (F.chart c w), hst.localInverse _ _ _ y ∈ openSquare 3 :=
    hst.localInverse_tendsto.eventually ((isOpen_openSquare 3).mem_nhds hw)
  filter_upwards [hst.eventually_right_inverse, hin] with y hy hy'
  show F.coord c y = hst.localInverse _ _ _ y
  conv_lhs => rw [← hy]
  exact F.coord_chart c hy'

lemma fderiv_coord_chartDeriv (c : Fin D.numCrossings) {w : ℝ × ℝ} (hw : w ∈ openSquare 3)
    (v : ℝ × ℝ) : fderiv ℝ (F.coord c) (F.chart c w) (F.chartDeriv c w v) = v := by
  have hd : HasFDerivAt (F.coord c) (fderiv ℝ (F.coord c) (F.chart c w)) (F.chart c w) :=
    (((F.contDiffOn_coord c).contDiffAt
      ((F.isOpen_image_chart c (isOpen_openSquare 3) subset_rfl).mem_nhds
        (mem_image_of_mem _ hw))).differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp w (F.hasFDerivAt_chart c w)
  have heq : (F.coord c ∘ F.chart c) =ᶠ[𝓝 w] id := by
    filter_upwards [(isOpen_openSquare 3).mem_nhds hw] with y hy using F.coord_chart c hy
  exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A v)
    (h.unique ((hasFDerivAt_id w).congr_of_eventuallyEq heq))

end ProjectionFrame

end LinkDiagram

end Canon
