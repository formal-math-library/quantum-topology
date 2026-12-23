import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Lassos
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Analysis.MorseSard

/-!
# Vertical lines from afar

A vertical line is moved from afar along a line of the plane that crosses the shadow transversally
and away from the double points. So all lines are forgotten once the small meridians at such
crossings are.

## Main definitions

* `Link.IsPlainCrossing`, `SphereTurn.meridianLoop`.

## Main results

* `ClarkMorrisonWalker.isForgotten_lineLoop_of_meridians`.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Topology Real
open Real (smoothTransition sin cos)

namespace Canon

open SphereTurn SphereIsotopy

namespace SphereTurn

/-- Down the line over `(x, a)` and back up the line over `(x, b)`. -/
def meridianLoop (x a b : ℝ) : ℝ → EuclideanSpace ℝ (Fin 4) :=
  joinLoops (lineLoop (x, a)) fun s => lineLoop (x, b) (1 - s)

end SphereTurn

namespace Link

variable {A : Link}

/-- The vertical segment of the plane meets the shadow at one parameter alone, crossed there. -/
structure IsPlainCrossing (A : Link) (i : Fin A.numComponents) (t₀ a b : ℝ) : Prop where
  deriv_ne_zero : deriv (fun t => (A.shadow i t).1) t₀ ≠ 0
  lt_snd : a < (A.shadow i t₀).2
  snd_lt : (A.shadow i t₀).2 < b
  eq_of_mem : ∀ j t, (A.shadow j t).1 = (A.shadow i t₀).1 → (A.shadow j t).2 ∈ Icc a b →
    j = i ∧ ∃ k : ℤ, t = t₀ + k

theorem IsPlainCrossing.shadow_ne {i : Fin A.numComponents} {t₀ a b : ℝ}
    (h : A.IsPlainCrossing i t₀ a b) {y : ℝ} (hy : y ∈ Icc a b) (hne : y ≠ (A.shadow i t₀).2)
    (j : Fin A.numComponents) (t : ℝ) : A.shadow j t ≠ ((A.shadow i t₀).1, y) := fun e => by
  obtain ⟨rfl, k, rfl⟩ := h.eq_of_mem j t (by rw [e]) (by rwa [e])
  exact hne (by rw [← A.shadow_add_int j t₀ k, e])

theorem isLoopOff_meridianLoop {x a b : ℝ} (ha : ∀ i t, A.shadow i t ≠ (x, a))
    (hb : ∀ i t, A.shadow i t ≠ (x, b)) : A.IsLoopOff (meridianLoop x a b) := by
  have hℓ := isLoopOff_of_isPolePath (isPolePath_lineLoop hb)
  exact (isLoopOff_of_isPolePath (isPolePath_lineLoop ha)).join
    ⟨hℓ.continuous.comp (continuous_const.sub continuous_id), fun s => hℓ.norm_eq _,
      fun s hs => hℓ.eq_of_one_le _ (by linarith), fun s hs => hℓ.eq_of_nonpos _ (by linarith),
      fun i s t => hℓ.ne_curve i _ t⟩

/-- In every open set of the line is one that the shadow crosses transversally and without
double points. -/
theorem IsGeneric.exists_mem_good_line (hA : A.IsGeneric) {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ i t, (A.shadow i t).1 = x → deriv (fun t => (A.shadow i t).1) t ≠ 0 ∧
      ∀ j t', A.shadow j t' = A.shadow i t → j = i ∧ ∃ k : ℤ, t' = t + k := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hf : ∀ i, ContDiff ℝ ∞ fun t => (A.shadow i t).1 := fun i =>
    contDiff_euclidean.1 (A.smooth i) 0
  let K : Set ℝ := (⋃ i, (fun t => (A.shadow i t).1) ''
    {t | t ∈ univ ∧ fderiv ℝ (fun t => (A.shadow i t).1) t = 0}) ∪
      (fun p => (A.shadow p.1 p.2).1) '' {p | p.2 ∈ Ico (0 : ℝ) 1 ∧ A.IsDoublePoint p}
  have hK : volume K = 0 := measure_union_null (measure_iUnion_null fun i =>
    volume_image_critical_eq_zero isOpen_univ (hf i).contDiffOn)
      ((hA.finite_doublePoints.image _).measure_zero _)
  refine (hU.measure_pos volume hne).ne' (measure_mono_null (fun x hx => ?_) hK)
  by_contra hxK
  refine hcon x hx fun i t hit => ⟨fun hd => hxK (.inl (mem_iUnion.2 ⟨i, t, ⟨trivial, ?_⟩, hit⟩)),
    fun j t' he => ?_⟩
  · exact ContinuousLinearMap.ext_ring (by simpa using hd)
  by_contra hne'
  have hfr : ∀ (i : Fin A.numComponents) (t : ℝ), A.shadow i (Int.fract t) = A.shadow i t :=
    fun i t => by
      rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by push_cast; simp [Int.fract, sub_eq_add_neg]]
      exact A.shadow_add_int i t _
  refine hxK (.inr ⟨(i, Int.fract t), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (j, Int.fract t'),
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩, by simp only [hfr, hit]⟩)
  · rintro ⟨rfl, k, hk⟩
    refine hne' ⟨rfl, ⌊t'⌋ - ⌊t⌋ - k, ?_⟩
    simp only [Int.fract] at hk
    push_cast
    linarith
  · simp only [hfr, he]

/-- A good line meets the shadow in finitely many points. -/
theorem finite_crossings {x : ℝ}
    (hx : ∀ i t, (A.shadow i t).1 = x → deriv (fun t => (A.shadow i t).1) t ≠ 0) :
    {y | ∃ i t, A.shadow i t = (x, y)}.Finite := by
  have hfin : ∀ i, {t ∈ Icc (0 : ℝ) 1 | (A.shadow i t).1 = x}.Finite := fun i => by
    have hf : ContDiff ℝ ∞ fun t => (A.shadow i t).1 := contDiff_euclidean.1 (A.smooth i) 0
    refine IsCompact.finite (isCompact_Icc.inter_right
      (isClosed_eq hf.continuous continuous_const)) ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    rintro t ⟨-, ht⟩
    refine inf_principal_eq_bot.2 ?_
    filter_upwards [((hf.differentiable (by simp) t).hasDerivAt.eventually_ne (c := x) (hx i t ht))]
      with z hz hz'
    exact hz hz'.2
  refine ((finite_iUnion fun i => (hfin i).image fun t => (A.shadow i t).2)).subset ?_
  rintro y ⟨i, t, e⟩
  have hfr : A.shadow i (Int.fract t) = A.shadow i t := by
    rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by push_cast; simp [Int.fract, sub_eq_add_neg]]
    exact A.shadow_add_int i t _
  exact mem_iUnion.2 ⟨i, Int.fract t, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    by rw [hfr, e]⟩, by simp only [hfr, e]⟩

end Link

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}
  {A : Link}

/-- Across a forgotten meridian a forgotten line gives a forgotten line. -/
theorem isForgotten_lineLoop_of_meridian (hF : IsMovieFunctor hsq cls) {x a b : ℝ}
    (ha : ∀ i t, A.shadow i t ≠ (x, a)) (hb : ∀ i t, A.shadow i t ≠ (x, b))
    (hm : IsForgotten cls A (meridianLoop x a b)) (hℓ : IsForgotten cls A (lineLoop (x, b))) :
    IsForgotten cls A (lineLoop (x, a)) := by
  have hla := Link.isLoopOff_of_isPolePath (Link.isPolePath_lineLoop ha)
  have hlb := Link.isLoopOff_of_isPolePath (Link.isPolePath_lineLoop hb)
  have hd : A.IsLoopOff fun τ => lineLoop (x, a) (2 * τ) :=
    ⟨hla.continuous.comp (continuous_const.mul continuous_id), fun _ => hla.norm_eq _,
      fun τ hτ => hla.eq_of_nonpos _ (by linarith), fun τ hτ => hla.eq_of_one_le _ (by linarith),
      fun i τ t => hla.ne_curve i _ t⟩
  rw [← isForgotten_double_iff hla, ← isForgotten_double_iff hd]
  have hj := (isForgotten_join_iff hF (Link.isLoopOff_meridianLoop ha hb) hlb hℓ).2 hm
  -- the way back and forth along the line over `(x, b)` shrinks away
  let g : ℝ → ℝ := fun τ => if τ ≤ 1 / 2 then 2 - 4 * τ else 2 * τ - 1
  have hg : Continuous g := Continuous.if_le (continuous_const.sub (continuous_const.mul
    continuous_id)) ((continuous_const.mul continuous_id).sub continuous_const) continuous_id
      continuous_const fun τ hτ => by rw [show τ = 1 / 2 from hτ]; norm_num
  let Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun v τ =>
    if τ ≤ 1 / 4 then lineLoop (x, a) (4 * τ) else lineLoop (x, b) ((1 - v) * g τ + v)
  have hΓc : Continuous (uncurry Γ) := Continuous.if_le
    (hla.continuous.comp (continuous_const.mul continuous_snd))
    (hlb.continuous.comp (((continuous_const.sub continuous_fst).mul (hg.comp continuous_snd)).add
      continuous_fst)) continuous_snd continuous_const fun z hz => by
        simp only [hz]
        rw [hla.eq_of_one_le _ (by norm_num), hlb.eq_of_one_le _ (by norm_num [g])]
  have key := isForgotten_iff_of_family (cls := cls) (A := A) hΓc fun v hv => by
    refine ⟨(hΓc.comp ((continuous_const (y := v)).prodMk continuous_id) :), fun τ => ?_,
      fun τ hτ => ?_, fun τ hτ => ?_, fun i τ t => ?_⟩
    · simp only [Γ]
      split
      exacts [hla.norm_eq _, hlb.norm_eq _]
    · simp only [Γ, if_pos (show τ ≤ 1 / 4 by linarith)]
      exact hla.eq_of_nonpos _ (by linarith)
    · simp only [Γ, if_neg (show ¬τ ≤ 1 / 4 by linarith)]
      refine hlb.eq_of_one_le _ ?_
      simp only [g, if_neg (show ¬τ ≤ 1 / 2 by linarith)]
      nlinarith [hv.2]
    · simp only [Γ]
      split
      exacts [hla.ne_curve i _ t, hlb.ne_curve i _ t]
  convert key.1 ?_ using 1
  · funext τ
    simp only [Γ]
    split_ifs with h
    · ring_nf
    · rw [hla.eq_of_one_le _ (by linarith), hlb.eq_of_one_le _ (by ring_nf; rfl)]
  convert hj using 1
  funext τ
  simp only [Γ, g, joinLoops, meridianLoop, sub_zero, one_mul, add_zero]
  split_ifs <;> first | linarith | ring_nf

theorem continuous_lineLoop_segment (x y y' : ℝ) :
    Continuous fun z : ℝ × ℝ => lineLoop (x, (1 - z.1) * y + z.1 * y') z.2 := by
  have hc : Continuous fun z : ℝ × ℝ =>
      ((x, (1 - z.1) * y + z.1 * y'), π * smoothTransition z.2) :=
    (continuous_const.prodMk (((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul continuous_const))).prodMk
        (continuous_const.mul (smoothTransition.continuous.comp continuous_snd))
  exact (contDiff_vertPoint.continuous.comp hc :)

/-- All lines are forgotten once the small meridians are. -/
theorem isForgotten_lineLoop_of_meridians (hF : IsMovieFunctor hsq cls) (hA : A.IsGeneric)
    (hmer : ∀ i t₀ a b, A.IsPlainCrossing i t₀ a b →
      IsForgotten cls A (meridianLoop (A.shadow i t₀).1 a b))
    (q : ℝ × ℝ) (hq : ∀ i t, A.shadow i t ≠ q) : IsForgotten cls A (lineLoop q) := by
  -- move to a good line near by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_isForgotten_lineLoop_iff (cls := cls) hq)
  obtain ⟨x, hx, hgood⟩ := hA.exists_mem_good_line (Metric.isOpen_ball (x := q.1) (ε := ε))
    ⟨q.1, Metric.mem_ball_self hε⟩
  obtain ⟨hq', hiff⟩ := hball (y := (x, q.2)) (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hx)
  refine hiff.1 ?_
  obtain ⟨r, hr⟩ := exists_isForgotten_lineLoop_far (cls := cls) hF A
  let S : Set ℝ := {y | ∀ y', y ≤ y' → (∀ i t, A.shadow i t ≠ (x, y')) →
    IsForgotten cls A (lineLoop (x, y'))}
  suffices h : q.2 ∈ S from h q.2 le_rfl hq'
  by_contra hqS
  have hS : S.Nonempty := ⟨|r| + 1, fun y' hy _ => (hr (x, y') (by
    rw [Prod.norm_def, Real.norm_eq_abs y']
    exact lt_of_lt_of_le (by linarith [le_abs_self r, le_abs_self y']) (le_max_right _ _))).2⟩
  have hlb : BddBelow S := ⟨q.2, fun y hy => le_of_lt <| lt_of_not_ge fun h =>
    hqS fun y' hy' => hy y' (h.trans hy')⟩
  set y₀ := sInf S
  have habove : ∀ y, y₀ < y → (∀ i t, A.shadow i t ≠ (x, y)) →
      IsForgotten cls A (lineLoop (x, y)) := fun y hy hoff => by
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hS hy
    exact hz y hzy.le hoff
  -- the crossings on the line are isolated
  have hfin := Link.finite_crossings fun i t h => (hgood i t h).1
  obtain ⟨δ, hδ, hδy⟩ : ∃ δ > 0, ∀ y, |y - y₀| ≤ δ → y ≠ y₀ → ∀ i t, A.shadow i t ≠ (x, y) := by
    have hC := (hfin.sdiff (t := {y₀})).isClosed.isOpen_compl.mem_nhds (x := y₀) (by simp)
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hC
    refine ⟨δ / 2, by linarith, fun y hy hne i t e => h (a := y) ?_ ⟨⟨i, t, e⟩, hne⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  -- the infimum is passed
  have hbelow : ∀ y ∈ Ico (y₀ - δ) y₀, IsForgotten cls A (lineLoop (x, y)) := by
    rintro y ⟨hy₁, hy₂⟩
    have hya : ∀ i t, A.shadow i t ≠ (x, y) :=
      hδy y (abs_le.2 ⟨by linarith, by linarith⟩) hy₂.ne
    have hyb : ∀ i t, A.shadow i t ≠ (x, y₀ + δ) :=
      hδy _ (by rw [add_sub_cancel_left, abs_of_pos hδ]) (by linarith)
    have hfb := habove _ (by linarith) hyb
    by_cases hy₀ : ∀ i t, A.shadow i t ≠ (x, y₀)
    · -- no crossing: slide
      have key := isForgotten_iff_of_family (cls := cls) (A := A)
        (Γ := fun v => lineLoop (x, (1 - v) * y + v * (y₀ + δ)))
        (continuous_lineLoop_segment x y (y₀ + δ))
        fun v hv => Link.isLoopOff_of_isPolePath (Link.isPolePath_lineLoop fun i t e => by
          by_cases h : (1 - v) * y + v * (y₀ + δ) = y₀
          · exact hy₀ i t (by rw [e, h])
          · refine hδy _ (abs_le.2 ⟨?_, ?_⟩) h i t e <;> nlinarith [hv.1, hv.2])
      simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
      exact key.2 hfb
    · simp only [not_forall, not_not] at hy₀
      obtain ⟨i, t₀, e₀⟩ := hy₀
      obtain ⟨hd, huniq⟩ := hgood i t₀ (by rw [e₀])
      have hP : A.IsPlainCrossing i t₀ y (y₀ + δ) :=
        ⟨hd, by rw [e₀]; exact hy₂, by rw [e₀]; linarith, fun j t h₁ h₂ => huniq j t <| by
          rw [e₀] at h₁ ⊢
          refine Prod.ext h₁ ?_
          by_contra hne
          exact hδy _ (abs_le.2 ⟨by linarith [h₂.1], by linarith [h₂.2]⟩) hne j t
            (Prod.ext h₁ rfl)⟩
      have hm := hmer i t₀ y (y₀ + δ) hP
      rw [e₀] at hm
      exact isForgotten_lineLoop_of_meridian hF hya hyb hm hfb
  have hmem : y₀ - δ ∈ S := fun y' hy' hoff => by
    rcases lt_trichotomy y' y₀ with h | rfl | h
    · exact hbelow y' ⟨hy', h⟩
    · obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff.1
        (eventually_isForgotten_lineLoop_iff (cls := cls) hoff)
      obtain ⟨hy, hiff'⟩ := hball' (y := (x, y₀ + ε' / 2)) (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (by linarith)]
        linarith)
      exact hiff'.1 (habove _ (by linarith) hy)
    · exact habove y' h hoff
  linarith [csInf_le hlb hmem]

end ClarkMorrisonWalker

end Canon

end
