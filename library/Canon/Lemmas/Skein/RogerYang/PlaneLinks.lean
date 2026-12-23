/-
Links of planes with punctures: arcs over graphs and framed links.
-/
import Canon.Skein.RogerYang.Link
import Canon.Skein.TangleRelations
import Canon.Lemmas.Skein.RogerYangStack
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.RibbonGrid

/-!
# Generalized framed links of planes with punctures

Vertical bands over graphs between punctures and framed links of the thickened plane, for the
examples and counterexamples for the skein module of arcs and links.

## Main results

* `Skein.RogerYang.Plane.isLinkParam_graphBand`, `exists_link_graphBand`, `exists_link_segment`,
  `exists_link_bend`: arcs.
* `Skein.RogerYang.Plane.exists_link_union`, `exists_link_framed`: unions and closed bands.
* `Skein.RogerYang.Plane.exists_strands_resolutions_links`, `exists_curl_crossing_links`: two
  strands at a puncture with their resolutions, and a crossing with its smoothings.
-/

noncomputable section

namespace Skein.RogerYang.Plane

open scoped Manifold ContDiff
open Set

/-- The plane. -/
abbrev E2 : Type :=
  EuclideanSpace ℝ (Fin 2)

/-- Space. -/
abbrev E3 : Type :=
  EuclideanSpace ℝ (Fin 3)

/-- The point `(x, y)` of the plane. -/
def point (x y : ℝ) : E2 :=
  !₂[x, y]

/-- Points of the plane are equal when both coordinates are. -/
theorem point_eq_iff {x y x' y' : ℝ} : point x y = point x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => by rw [h, h']⟩
  · simpa [point] using congrArg (fun p : E2 => p 0) h
  · simpa [point] using congrArg (fun p : E2 => p 1) h

/-- The vertical band over the graph of `g` above the segment from `a` to `b`, around the
height `z`. -/
def graphBand (g z : ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) : E2 × ℝ :=
  (point ((1 - p.1) * a + p.1 * b) (g ((1 - p.1) * a + p.1 * b)),
    z ((1 - p.1) * a + p.1 * b) + p.2 / 4)

variable {g z : ℝ → ℝ} {a b : ℝ}

/-- The graph band is smooth. -/
theorem contMDiff_graphBand (hg : ContDiff ℝ ∞ g) (hz : ContDiff ℝ ∞ z) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (graphBand g z a b) := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * a + p.1 * b := by fun_prop
  refine ContMDiff.prodMk (contMDiff_iff_contDiff.2 ?_)
    (contMDiff_iff_contDiff.2 ((hz.comp hx).add (by fun_prop)))
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [graphBand, point] using hx
  · simpa [graphBand, point, Function.comp_def] using hg.comp hx

/-- The graph band is injective over a segment with two different ends. -/
theorem graphBand_injective (hab : a ≠ b) : Function.Injective (graphBand g z a b) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have e := (point_eq_iff.1 h1).1
  have hs : (s - s') * (b - a) = 0 := by linear_combination e
  have hss : s = s' :=
    sub_eq_zero.1 ((mul_eq_zero.1 hs).resolve_right (sub_ne_zero.2 (Ne.symm hab)))
  subst hss
  simpa [graphBand] using h2

/-- The graph band has injective differential over a segment with two different ends. -/
theorem injective_mfderivWithin_graphBand (hg : ContDiff ℝ ∞ g) (hz : ContDiff ℝ ∞ z)
    (hab : a ≠ b) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (graphBand g z a b) bandRect p) := by
  set x : ℝ := (1 - p.1) * a + p.1 * b with hx
  let l : ℝ × ℝ →L[ℝ] ℝ := (b - a) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hl : HasFDerivAt (fun q : ℝ × ℝ => (1 - q.1) * a + q.1 * b) l p := by
    have e : (fun q : ℝ × ℝ => (1 - q.1) * a + q.1 * b) = fun q => a + l q := by
      funext q
      simp [l]
      ring
    rw [e]
    exact l.hasFDerivAt.const_add _
  have hG : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
  have hZ : HasDerivAt z (deriv z x) x := (hz.differentiable (by simp) x).hasDerivAt
  let c : ℝ →L[ℝ] E2 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (point 1 (deriv g x))
  have hC : HasFDerivAt (fun y => point y (g y)) c x := by
    refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((hasFDerivAt_id x).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [point])
      ext
      simp [c, point]
    · refine (hG.hasFDerivAt.congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [point])
      ext
      simp [c, point]
  let L : ℝ × ℝ →L[ℝ] E2 × ℝ :=
    (c.comp l).prod ((deriv z x) • l + (1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasFDerivAt (graphBand g z a b) L p := by
    refine HasFDerivAt.prodMk ?_ ?_
    · exact hC.comp p hl
    · refine HasFDerivAt.add (hZ.comp_hasFDerivAt p hl) ?_
      have e : (fun q : ℝ × ℝ => q.2 / 4) =
          fun q => ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        funext q
        simp
        ring
      rw [e]
      exact ContinuousLinearMap.hasFDerivAt _
  have hM : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (graphBand g z a b) p L := by
    rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hL.hasMFDerivAt
  rw [mfderivWithin_eq_mfderiv (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
    hM.mdifferentiableAt, hM.mfderiv]
  intro (v : ℝ × ℝ) (w : ℝ × ℝ) (h : L v = L w)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hv : v.1 = w.1 := by
    have e := congrArg (fun q : E2 => q 0) h1
    simpa [L, c, l, point, sub_ne_zero.2 (Ne.symm hab)] using e
  refine Prod.ext hv ?_
  simpa [L, l, hv] using h2

/-- A graph band whose ends, and no other points, lie over punctures parametrises a link. -/
theorem isLinkParam_graphBand {V : Set E2} (hg : ContDiff ℝ ∞ g) (hz : ContDiff ℝ ∞ z)
    (hab : a ≠ b) (hV : ∀ t ∈ Icc (0 : ℝ) 1,
      point ((1 - t) * a + t * b) (g ((1 - t) * a + t * b)) ∈ V ↔ t = 0 ∨ t = 1) :
    IsLinkParam V (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      fun _ : Fin 1 => graphBand g z a b := by
  obtain ⟨h1, h2, -⟩ := isLinkParam_empty (V := V)
  refine ⟨h1, h2, fun _ => (contMDiff_graphBand hg hz).contMDiffOn,
    fun _ p hp => injective_mfderivWithin_graphBand hg hz hab hp,
    fun j j' p _ p' _ h => ⟨Subsingleton.elim j j', graphBand_injective hab h⟩,
    fun _ p hp => hV p.1 hp.1, fun _ t _ s _ => rfl, fun _ t _ s _ s' _ hs => ?_,
    by simp [bandSet]⟩
  show z _ + s / 4 < z _ + s' / 4
  linarith

/-- The set of a single graph band. -/
theorem bandSystemSet_graphBand :
    bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun _ : Fin 1 => graphBand g z a b) = graphBand g z a b '' bandRect := by
  simp [bandSystemSet, bandSet, arcBandSet, iUnion_const]

/-- A graph band whose ends, and no other points, lie over punctures is a link. -/
theorem exists_link_graphBand {V : Set E2} (hg : ContDiff ℝ ∞ g) (hz : ContDiff ℝ ∞ z)
    (hab : a ≠ b) (ha : point a (g a) ∈ V) (hb : point b (g b) ∈ V)
    (hV : ∀ t ∈ Ioo (0 : ℝ) 1,
      point ((1 - t) * a + t * b) (g ((1 - t) * a + t * b)) ∉ V) :
    ∃ L : Link V, L.1 = graphBand g z a b '' bandRect := by
  refine ⟨⟨_, 0, 1, _, _, isLinkParam_graphBand hg hz hab fun t ht => ⟨fun h => ?_, ?_⟩, rfl⟩,
    bandSystemSet_graphBand⟩
  · by_contra hc
    rw [not_or] at hc
    exact hV t ⟨lt_of_le_of_ne ht.1 (Ne.symm hc.1), lt_of_le_of_ne ht.2 hc.2⟩ h
  · rintro (rfl | rfl)
    · simpa using ha
    · simpa using hb

/-- The points of a graph band. -/
theorem mem_image_graphBand (hab : a < b) {q : E2 × ℝ} :
    q ∈ graphBand g z a b '' bandRect ↔
      a ≤ q.1 0 ∧ q.1 0 ≤ b ∧ q.1 1 = g (q.1 0) ∧ |q.2 - z (q.1 0)| ≤ 1 / 4 := by
  have hba : (0 : ℝ) < b - a := sub_pos.2 hab
  constructor
  · rintro ⟨⟨t, s⟩, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
    simp only [graphBand, point, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply, add_sub_cancel_left, abs_le]
    exact ⟨by nlinarith, by nlinarith, trivial, by linarith, by linarith⟩
  · rintro ⟨ha, hb, hg, hz⟩
    obtain ⟨P, h⟩ := q
    refine ⟨((P 0 - a) / (b - a), 4 * (h - z (P 0))), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.2 ha) hba.le
    · exact (div_le_one hba).2 (sub_le_sub_right hb a)
    · rw [abs_le] at hz
      constructor <;> linarith [hz.1, hz.2]
    · have e : (1 - (P 0 - a) / (b - a)) * a + (P 0 - a) / (b - a) * b = P 0 := by
        field_simp
        ring
      simp only [graphBand, e]
      refine Prod.ext ?_ (by ring)
      ext i
      fin_cases i
      · simp [point]
      · simpa [point] using hg.symm

/-- The union of two disjoint links is a link. -/
theorem exists_link_union {V : Set E2} (L L' : Link V) (h : Disjoint L.1 L'.1) :
    ∃ M : Link V, M.1 = L.1 ∪ L'.1 := by
  obtain ⟨n, m, c, a, hP, e⟩ := L.2
  obtain ⟨n', m', c', a', hP', e'⟩ := L'.2
  rw [e, e'] at h
  exact ⟨⟨L.1 ∪ L'.1, _, _, _, _, hP.append hP' h,
    by rw [TangleStack.bandSystemSet_append, e, e']⟩, rfl⟩

/-- The punctures `(0, 0)`, `(5, 0)` and `(-5, 0)`. -/
def threePunctures : Set E2 :=
  {point 0 0, point 5 0, point (-5) 0}

/-- Membership in the three punctures. -/
theorem mem_threePunctures {x y : ℝ} :
    point x y ∈ threePunctures ↔ y = 0 ∧ (x = 0 ∨ x = 5 ∨ x = -5) := by
  simp only [threePunctures, mem_insert_iff, mem_singleton_iff, point_eq_iff]
  tauto

/-- A straight arc at height `d` between neighbouring punctures. -/
theorem exists_link_segment (d : ℝ) {a b : ℝ} (h : a = -5 ∧ b = 0 ∨ a = 0 ∧ b = 5) :
    ∃ L : Link threePunctures, L.1 = graphBand 0 (fun _ => d) a b '' bandRect := by
  refine exists_link_graphBand contDiff_const contDiff_const (by rcases h with h | h <;> linarith)
    (mem_threePunctures.2 ⟨rfl, by rcases h with h | h <;> simp [h.1]⟩)
    (mem_threePunctures.2 ⟨rfl, by rcases h with h | h <;> simp [h.2]⟩) fun t ht => ?_
  rw [mem_threePunctures]
  rintro ⟨-, hx⟩
  obtain ⟨h0, h1⟩ := ht
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hx with hx | hx | hx <;> linarith

/-- The middle height of the standard resolution. -/
def slope (x : ℝ) : ℝ :=
  1 - 2 * Real.smoothTransition ((x + 1) / 2)

/-- The slope is smooth. -/
theorem contDiff_slope : ContDiff ℝ ∞ slope :=
  contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The middle height vanishes in the middle. -/
theorem slope_zero : slope 0 = 0 := by
  have h : expNegInvGlue (1 / 2 : ℝ) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  simp only [slope, Real.smoothTransition, zero_add]
  norm_num
  field_simp
  ring

/-- The hill is smooth. -/
theorem contDiff_hill : ContDiff ℝ ∞ hill :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The hill vanishes outside `(-1, 1)`. -/
theorem hill_eq_zero {x : ℝ} (h : 1 ≤ x * x) : hill x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- A bent arc between the outer punctures on the side `e = 1` or `e = -1`. -/
theorem exists_link_bend {e : ℝ} (he : e ≠ 0) :
    ∃ L : Link threePunctures,
      L.1 = graphBand (fun x => e * hill x) slope (-5) 5 '' bandRect := by
  refine exists_link_graphBand (contDiff_const.mul contDiff_hill) contDiff_slope (by norm_num)
    (mem_threePunctures.2 ⟨by simp [hill_eq_zero (x := -5) (by norm_num)], by simp⟩)
    (mem_threePunctures.2 ⟨by simp [hill_eq_zero (x := 5) (by norm_num)], by simp⟩) fun t ht => ?_
  rw [mem_threePunctures]
  rintro ⟨hy, hx | hx | hx⟩
  · rw [hx] at hy
    simp [hill, Real.smoothTransition.one, he] at hy
  · linarith [ht.2]
  · linarith [ht.1]

/-- The point of space over a point of the thickened plane. -/
theorem mem_image_split {S : Set E3} {q : E2 × ℝ} :
    q ∈ RibbonCurl.split '' S ↔ (!₂[q.1 0, q.1 1, q.2] : E3) ∈ S := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    convert hp using 1
    ext i
    fin_cases i <;> simp [RibbonCurl.split]
  · intro h
    refine ⟨_, h, Prod.ext ?_ (by simp [RibbonCurl.split])⟩
    ext i
    fin_cases i <;> simp [RibbonCurl.split]

/-- The standard ball seen in the thickened plane. -/
theorem mem_image_standardBall {q : E2 × ℝ} :
    q ∈ RibbonCurl.split '' standardBall ↔ |q.1 0| ≤ 3 ∧ |q.1 1| ≤ 3 ∧ |q.2| ≤ 3 := by
  rw [mem_image_split]
  simp [standardBall, Fin.forall_fin_succ]

/-- A framed link of the thickened plane that avoids the lines over the punctures is a link. -/
theorem exists_link_framed {V : Set E2}
    (K : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (E2 × ℝ))
    (hV : ∀ p ∈ (K : Set (E2 × ℝ)), p.1 ∉ V) : ∃ L : Link V, L.1 = (K : Set (E2 × ℝ)) := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  have hK' : (K : Set (E2 × ℝ)) = bandSet b := hK
  rw [hK'] at hV ⊢
  refine ⟨⟨bandSet b, n, 0, b, fun j => j.elim0, ⟨hb, hV, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩, ?_⟩, rfl⟩ <;>
  simp [bandSystemSet, arcBandSet]

/-- Two straight arcs at the heights `1` and `-1` and their two bent resolutions are links that
agree outside a ball around the puncture in the middle and are the standard pictures inside it. -/
theorem exists_strands_resolutions_links :
    ∃ Lp Ll Lr : Link threePunctures,
      (∃ φ : EuclideanSpace ℝ (Fin 3) → E2 × ℝ,
        (IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
          ∃ (ψ : ℝ × ℝ → E2) (h : ℝ → ℝ), StrictMono h ∧ ψ (0, 0) = point 0 0 ∧
            (∀ p, φ p = (ψ (p 0, p 1), h (p 2))) ∧
            ∀ p ∈ standardBall, ((φ p).1 ∈ threePunctures ↔ p 0 = 0 ∧ p 1 = 0)) ∧
        Lp.1 ∩ φ '' standardBall = φ '' (({p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - 1| ≤ 1 / 4} ∪
          {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ |p 2 + 1| ≤ 1 / 4}) ∩ standardBall) ∧
        Ll.1 ∩ φ '' standardBall = φ '' ({p | p 1 = 1 * hill (p 0) ∧
          |p 2 - (1 - 2 * Real.smoothTransition ((p 0 + 1) / 2))| ≤ 1 / 4} ∩ standardBall) ∧
        Lr.1 ∩ φ '' standardBall = φ '' ({p | p 1 = -1 * hill (p 0) ∧
          |p 2 - (1 - 2 * Real.smoothTransition ((p 0 + 1) / 2))| ≤ 1 / 4} ∩ standardBall) ∧
        Lp.1 \ φ '' standardBall = Ll.1 \ φ '' standardBall ∧
        Lp.1 \ φ '' standardBall = Lr.1 \ φ '' standardBall) ∧
        (point 0 0, (1 : ℝ)) ∈ Lp.1 ∧ (point 0 0, (-1 : ℝ)) ∈ Lp.1 ∧
        (point 0 1, (0 : ℝ)) ∈ Ll.1 ∧ (point 0 (-1), (0 : ℝ)) ∈ Lr.1 ∧
        (point 0 1, (0 : ℝ)) ∉ Lr.1 := by
  obtain ⟨A, hA⟩ := exists_link_segment 1 (a := -5) (b := 0) (.inl ⟨rfl, rfl⟩)
  obtain ⟨B, hB⟩ := exists_link_segment (-1) (a := 0) (b := 5) (.inr ⟨rfl, rfl⟩)
  have hAB : Disjoint A.1 B.1 := by
    rw [hA, hB, Set.disjoint_left]
    intro q h h'
    rw [mem_image_graphBand (by norm_num)] at h h'
    have := abs_le.1 h.2.2.2
    have := abs_le.1 h'.2.2.2
    linarith
  obtain ⟨P, hP⟩ := exists_link_union A B hAB
  obtain ⟨Ll, hl⟩ := exists_link_bend (e := 1) one_ne_zero
  obtain ⟨Lr, hr⟩ := exists_link_bend (e := -1) (by norm_num)
  rw [hA, hB] at hP
  have hslope : ∀ x, (1 ≤ -x → slope x = 1) ∧ (1 ≤ x → slope x = -1) := fun x =>
    ⟨fun h => by
      rw [slope, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ring,
    fun h => by
      rw [slope, Real.smoothTransition.one_of_one_le (by linarith)]
      ring⟩
  have hb : ∀ (x y h : ℝ), |y| ≤ 1 → |h| ≤ 5 / 4 → |x| ≤ 3 →
      ((point x y, h) : E2 × ℝ) ∈ RibbonCurl.split '' standardBall := fun x y h hy hh hx =>
    mem_image_standardBall.2 ⟨by simpa [point] using hx,
      by simpa [point] using hy.trans (by norm_num), by simpa using hh.trans (by norm_num)⟩
  have hball : ∀ p ∈ standardBall,
      ((RibbonCurl.split p).1 ∈ threePunctures ↔ p 0 = 0 ∧ p 1 = 0) := by
    intro p hp
    refine ⟨fun hQ => ?_, fun ⟨h, h'⟩ => ?_⟩
    swap
    · show point (p 0) (p 1) ∈ threePunctures
      rw [h, h']
      exact mem_threePunctures.2 ⟨rfl, .inl rfl⟩
    refine point_eq_iff.1 (?_ : point (p 0) (p 1) = point 0 0)
    have h0 : |(point (p 0) (p 1)) 0| ≤ 3 := by simpa [point] using hp 0
    revert hQ h0
    show point (p 0) (p 1) ∈ threePunctures → _
    generalize point (p 0) (p 1) = Q
    intro hQ h0
    rcases hQ with rfl | rfl | hQ
    · rfl
    · norm_num [point] at h0
    · rw [mem_singleton_iff] at hQ
      subst hQ
      norm_num [point] at h0
  have hres : ∀ (e : ℝ) (L : Link threePunctures), |e| = 1 →
      L.1 = graphBand (fun x => e * hill x) slope (-5) 5 '' bandRect →
      L.1 ∩ RibbonCurl.split '' standardBall =
          RibbonCurl.split '' (({p : EuclideanSpace ℝ (Fin 3) | p 1 = e * hill (p 0) ∧
            |p 2 - (1 - 2 * Real.smoothTransition ((p 0 + 1) / 2))| ≤ 1 / 4}) ∩ standardBall) ∧
        P.1 \ RibbonCurl.split '' standardBall = L.1 \ RibbonCurl.split '' standardBall := by
    intro e L he hL
    have hbound : ∀ x, |e * hill x| ≤ 1 := fun x => by
      rw [abs_mul, he, one_mul, abs_le]
      exact ⟨le_trans (by norm_num) (Real.smoothTransition.nonneg _),
        Real.smoothTransition.le_one _⟩
    constructor
    · ext ⟨Q, h⟩
      rw [mem_inter_iff, hL, mem_image_graphBand (by norm_num), mem_image_standardBall,
        mem_image_split]
      simp only [mem_inter_iff, standardBall, mem_ofPred_eq, slope,
        Fin.forall_fin_succ]
      constructor
      · rintro ⟨⟨-, -, h1, h2⟩, h3⟩
        exact ⟨⟨by simpa using h1, by simpa using h2⟩, by simpa using h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
        have := abs_le.1 h3.1
        exact ⟨⟨by linarith, by linarith, h1, h2⟩, h3.1, h3.2.1, h3.2.2.1⟩
    · ext ⟨Q, h⟩
      have hQ : Q = point (Q 0) (Q 1) := by
        ext i
        fin_cases i <;> simp [point]
      simp only [mem_sdiff, hP, hL, mem_union, mem_image_graphBand (show (-5 : ℝ) < 5 by norm_num),
        mem_image_graphBand (show (-5 : ℝ) < 0 by norm_num),
        mem_image_graphBand (show (0 : ℝ) < 5 by norm_num)]
      refine and_congr_left fun hn => ⟨?_, ?_⟩
      · intro hm
        have h3 : 3 < |Q 0| := by
          by_contra hle
          refine hn ?_
          rw [hQ]
          refine hb _ _ _ ?_ ?_ (not_lt.1 hle)
          · rcases hm with hm | hm <;> simp [hm.2.2.1]
          · rw [abs_le]
            rcases hm with hm | hm <;> have := abs_le.1 hm.2.2.2 <;>
              constructor <;> linarith
        have h1 : 1 ≤ Q 0 * Q 0 := by nlinarith [abs_mul_abs_self (Q 0)]
        rcases hm with hm | hm
        · have hx : Q 0 < -3 := by
            rw [abs_of_nonpos hm.2.1] at h3
            linarith
          exact ⟨hm.1, by linarith, by simpa [hill_eq_zero h1] using hm.2.2.1,
            by simpa [(hslope (Q 0)).1 (by linarith)] using hm.2.2.2⟩
        · have hx : 3 < Q 0 := by
            rwa [abs_of_nonneg hm.1] at h3
          exact ⟨by linarith, hm.2.1, by simpa [hill_eq_zero h1] using hm.2.2.1,
            by simpa [(hslope (Q 0)).2 (by linarith)] using hm.2.2.2⟩
      · rintro ⟨h0, h0', h1, h2⟩
        have hs : |slope (Q 0)| ≤ 1 := by
          rw [slope, abs_le]
          constructor <;> linarith [Real.smoothTransition.nonneg ((Q 0 + 1) / 2),
            Real.smoothTransition.le_one ((Q 0 + 1) / 2)]
        have h3 : 3 < |Q 0| := by
          by_contra hle
          refine hn ?_
          rw [hQ]
          refine hb _ _ _ ?_ ?_ (not_lt.1 hle)
          · rw [h1]
            exact hbound _
          · have := abs_sub_abs_le_abs_sub h (slope (Q 0))
            linarith
        have h4 : 1 ≤ Q 0 * Q 0 := by nlinarith [abs_mul_abs_self (Q 0)]
        rw [hill_eq_zero h4, mul_zero] at h1
        rcases le_total 0 (Q 0) with hx | hx
        · rw [abs_of_nonneg hx] at h3
          exact .inr ⟨hx, h0', h1, by simpa [(hslope (Q 0)).2 (by linarith)] using h2⟩
        · rw [abs_of_nonpos hx] at h3
          exact .inl ⟨h0, hx, h1, by simpa [(hslope (Q 0)).1 (by linarith)] using h2⟩
  have h0 : hill 0 = 1 := by simp [hill, Real.smoothTransition.one]
  have hP' : P.1 ∩ RibbonCurl.split '' standardBall =
      RibbonCurl.split '' ((({p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - 1| ≤ 1 / 4} :
        Set (EuclideanSpace ℝ (Fin 3))) ∪ {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ |p 2 + 1| ≤ 1 / 4}) ∩
          standardBall) := by
    ext ⟨Q, h⟩
    rw [mem_inter_iff, hP, mem_union, mem_image_graphBand (show (-5 : ℝ) < 0 by norm_num),
      mem_image_graphBand (show (0 : ℝ) < 5 by norm_num), mem_image_standardBall, mem_image_split]
    simp only [mem_inter_iff, mem_union, standardBall, mem_ofPred_eq,
      Fin.forall_fin_succ, Pi.zero_apply]
    constructor
    · rintro ⟨hm, h3⟩
      refine ⟨?_, by simpa using h3⟩
      rcases hm with hm | hm
      · exact .inl ⟨by simpa using hm.2.2.1, by simpa using hm.2.1, by simpa using hm.2.2.2⟩
      · exact .inr ⟨by simpa using hm.2.2.1, by simpa using hm.1, by simpa using hm.2.2.2⟩
    · rintro ⟨hm, h3⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm h3
      have := abs_le.1 h3.1
      refine ⟨?_, h3.1, h3.2.1, h3.2.2.1⟩
      rcases hm with hm | hm
      · exact .inl ⟨by linarith, hm.2.1, hm.1, hm.2.2⟩
      · exact .inr ⟨hm.2.1, by linarith, hm.1, by simpa using hm.2.2⟩
  obtain ⟨hl1, hl2⟩ := hres 1 Ll abs_one hl
  obtain ⟨hr1, hr2⟩ := hres (-1) Lr (by norm_num) hr
  refine ⟨P, Ll, Lr, ⟨_, ⟨isOrientedBall_splitEuclidean,
    fun x => point x.1 x.2, id, strictMono_id, rfl, fun p => rfl, hball⟩, hP', hl1, hr1, hl2,
    hr2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, mem_union, mem_image_graphBand (show (-5 : ℝ) < 0 by norm_num)]
    exact .inl (by norm_num [point])
  · rw [hP, mem_union, mem_image_graphBand (show (0 : ℝ) < 5 by norm_num)]
    exact .inr (by norm_num [point])
  · rw [hl, mem_image_graphBand (by norm_num)]
    norm_num [point, slope_zero, h0]
  · rw [hr, mem_image_graphBand (by norm_num)]
    norm_num [point, slope_zero, h0]
  · rw [hr, mem_image_graphBand (by norm_num)]
    norm_num [point, h0]

/-- The upright curl and its two smoothings are links without punctures that agree outside an
oriented ball and are a standard crossing and its smoothings inside it. -/
theorem exists_curl_crossing_links :
    ∃ Lp LA LB : Link (∅ : Set E2),
      (∃ φ : EuclideanSpace ℝ (Fin 3) → E2 × ℝ,
        IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2)) φ ∧
        (∀ p ∈ standardBall, (φ p).1 ∉ (∅ : Set E2)) ∧
        (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → E2 × ℝ) (a : Fin m → ℝ × ℝ → E2 × ℝ),
          IsLinkParam ∅ c a ∧ Lp.1 = bandSystemSet c a ∧
          (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
          (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)) ∧
        Lp.1 ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
        LA.1 ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
        LB.1 ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
        Lp.1 \ φ '' standardBall = LA.1 \ φ '' standardBall ∧
        Lp.1 \ φ '' standardBall = LB.1 \ φ '' standardBall) ∧
        Lp.1 = RibbonCurl.curlLink ∧ LA.1 = RibbonCurl.zeroLink ∧
        LB.1 = RibbonCurl.inftyLink := by
  obtain ⟨P, hP⟩ := exists_link_framed (V := ∅) RibbonCurl.curlLink fun _ _ => id
  obtain ⟨A, hA⟩ := exists_link_framed (V := ∅) RibbonCurl.zeroLink fun _ _ => id
  obtain ⟨B, hB⟩ := exists_link_framed (V := ∅) RibbonCurl.inftyLink fun _ _ => id
  obtain ⟨φ, hφ, ⟨n, m, c, a, hT, e, ho, hu⟩, h1, h2, h3, h4, h5, -⟩ :=
    RibbonCurl.curl_triple (∅ : Set E2) Unit
  simp only [RibbonCurl.ofLink_bands] at e h1 h2 h3 h4 h5
  have hm : IsEmpty (Fin m) := ⟨fun j => (hT.2.1 j 0 (.inl rfl) 0 (by simp)).1⟩
  refine ⟨P, A, B, ⟨φ, hφ, fun _ _ => id, ⟨n, m, c, a, ⟨hT.1.1,
    fun _ _ => id, fun j => isEmptyElim j,
    fun j => isEmptyElim j, fun j => isEmptyElim j, fun j => isEmptyElim j, fun j => isEmptyElim j,
    fun j => isEmptyElim j, hT.1.2.2.2.2.2⟩,
    hP.trans e, ho, hu⟩, ?_, ?_, ?_, ?_, ?_⟩, hP, hA, hB⟩
  all_goals simp only [hP, hA, hB]
  exacts [h1, h2, h3, h4, h5]

end Skein.RogerYang.Plane

end
