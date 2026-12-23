/-
The two rectangles of the nice model have the same sign at the end of the turn.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.FramePairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.SlideCaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.ShiftedDiscs

/-!
# The rectangles of a slide

In the nice model of a slide the old circle and the kept one cut two rectangles out of the ring
between the upper circles.  The translation in the coordinate of the frame carries the upper
rectangle to the lower one, so the two have the same sign for the frames at the end of the turn.

## Main definitions

* `RefinedNotions.rectCorner`, `RefinedNotions.rectCoeff`: the corners and the domains.

## Main results

* `RefinedNotions.polygonSign_rectangles`: the signs of the rectangles.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open HeegaardFloer.CurveFamily SymmetricProductSpace
open FloerAnalysis.Orientation FloerAnalysis.NiceModel FarFloer FarFloer.Based FarFloer.Signs
open FloerTheory.TwistedInfinity (TamedSystem)
open RefinedNotions.SignedNaturality
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

/-- The first (`true`) and the second generator of the upper rectangle (`true`) and of the lower
one. -/
def rectCorner (s t : Bool) : Gen :=
  if s then if t then genPF true true else genQE true true
  else if t then genQE false true else genPF true false

/-- The domains of the upper rectangle (`true`) and of the lower one. -/
def rectCoeff (s : Bool) : Coeff := if s then ⟨0, 0, 0, 0, 0, 1, 0⟩ else ⟨0, 0, 0, 1, 0, 0, 1⟩

/-- The rectangles are domains of index one. -/
theorem rectCoeff_mem (s : Bool) :
    rectCoeff s ∈ indexOne (rectCorner s true) (rectCorner s false) := by
  revert s
  decide +kernel

section Frame

variable {N : BasedDiagram} {K : Set N.Surface} {B : SlideFrame N.Surface N.d K} {e δ ρ : ℝ}
  {E : ℂ → ℂ} {χ : OpenPartialHomeomorph N.Surface ℂ} (h : IsFlatFrame B e δ E χ) (hδ : 0 < δ)
  (he : B.shape.IsPictureSmall e (frameMargin B))
  {R : NiceRealisation N {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid}} (hR : R.IsFramed B e)
  {a : Fin N.d → Circle → N.Surface} {f : OpenPartialHomeomorph N.Surface N.Surface}
  (hf : IsShift a N.upper B.kept B.slid ρ χ f) (hρ : 0 < ρ) (hρδ : ρ ≤ δ)
  (hp : IsFlatPair a N.upper B.kept B.slid δ χ)
include h hδ he hR hf hρ hρδ hp

/-- The shift carries the corners of the upper rectangle to those of the lower one. -/
theorem tuple_shift (t : Bool) (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    R.tuple (rectCorner false t, r) =
      (fun k => f (R.tuple (rectCorner true t, r) k)) ∘ Equiv.swap B.kept B.slid := by
  have hidx (g : Gen) (j : Bool ⊕ {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid}) :
      R.tuple (g, r) (niceIndex B j) = R.table.crossing (crossingAt (g, r) j) := by
    rw [NiceRealisation.tuple, hR.idx_eq, Equiv.symm_apply_apply]
  have hmove (c c' : Kind × Bool) (hcc : flatCorner c' = flatCorner c - 1) :
      (R.table.crossing (.inl c') : N.Surface) = f (R.table.crossing (.inl c)) := by
    rw [h.crossing_eq hδ hR he, h.crossing_eq hδ hR he, hf.apply_eq _ (flatCorner_mem hρ c), hcc]
  funext k
  obtain ⟨j, rfl⟩ := (niceIndex B).surjective k
  rw [comp_apply]
  rcases j with (_ | _) | l
  · refine (hidx _ _).trans (Eq.trans ?_ (congrArg f ((hidx _ (.inl true)).symm.trans
      (congrArg _ (Equiv.swap_apply_right B.kept B.slid).symm))))
    cases t
    · exact hmove (.e, true) (.f, false) (by simp [flatCorner, Complex.ext_iff])
    · exact hmove (.p, true) (.q, false) (by simp [flatCorner, Complex.ext_iff])
  · refine (hidx _ _).trans (Eq.trans ?_ (congrArg f ((hidx _ (.inl false)).symm.trans
      (congrArg _ (Equiv.swap_apply_left B.kept B.slid).symm))))
    cases t
    · exact hmove (.q, true) (.p, true) (by simp [flatCorner, Complex.ext_iff]; norm_num)
    · exact hmove (.f, true) (.e, true) (by simp [flatCorner, Complex.ext_iff]; norm_num)
  · refine (hidx _ _).trans (Eq.trans ?_ (congrArg f ((hidx _ (.inr l)).symm.trans
      (congrArg _ (Equiv.swap_apply_of_ne_of_ne l.2.1 l.2.2).symm))))
    have h1 := R.upper_mem (.inr (l, r l))
    rw [hR.idx_eq] at h1
    exact (hf.apply_other hp hρδ l.2.1 l.2.2 (.inr h1)).symm

omit hf hρ hρδ hp he in
/-- Where the domain of the upper rectangle is not zero. -/
theorem exists_of_spread_ne_zero {s : Bool} {q : N.Surface}
    (hq : R.table.spread (ofCoeff (rectCoeff s, 0)) q ≠ 0) :
    ∃ z ∈ (if s then Ioo (1 : ℝ) 2 else Ioo 0 1) ×ℂ Ioo (0 : ℝ) 1, χ.symm z = q := by
  obtain ⟨hlow, hstrip, hupp⟩ := h.region_eq hδ hR
  rw [RegionTable.spread] at hq
  split_ifs at hq with h'
  · obtain ⟨hn, hqn⟩ := And.intro hq h'.choose_spec
    generalize h'.choose = n at hn hqn
    rcases n with n | n
    · cases s <;> cases n <;> simp [ofCoeff, rectCoeff] at hn
      · obtain ⟨z, hz, rfl⟩ := hstrip.le hqn
        exact ⟨z, ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := hlow.le hqn
        exact ⟨z, ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩, rfl⟩
      · exact hupp.le hqn
    · simp [ofCoeff] at hn
  · exact absurd rfl hq

omit he in
/-- The shift carries the domain of the upper rectangle to that of the lower one. -/
theorem eqOn_indicator_shift (hal : range ∘ a = range ∘ N.lower) :
    EqOn (f.target.indicator (R.table.spread (ofCoeff (rectCoeff true, 0)) ∘ f.symm))
      (R.table.spread (ofCoeff (rectCoeff false, 0)))
      (offCurves (range ∘ N.lower) (range ∘ N.upper)) := by
  obtain ⟨hlow, hstrip, hupp⟩ := h.region_eq hδ hR
  intro q hq
  by_cases hmem : ∃ z ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1, χ.symm z = q
  · obtain ⟨z, hz, rfl⟩ := hmem
    have hzw : z ∈ flatWindow ρ := ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hne : z.re ≠ 1 / 2 := fun h0 => hq (.inl (mem_iUnion.2 ⟨B.kept, (congrFun hal B.kept).le
      ((hp.kept z (flatWindow_mono hρδ hzw)).2 (.inl h0))⟩))
    have h2 : R.table.spread (ofCoeff (rectCoeff false, 0)) (χ.symm z) = 1 := by
      rcases lt_or_gt_of_ne hne with h3 | h3
      · exact R.table.spread_apply _ (hlow.ge ⟨z, ⟨⟨hz.1.1, h3⟩, hz.2⟩, rfl⟩)
      · exact R.table.spread_apply _ (hstrip.ge ⟨z, ⟨⟨h3, hz.1.2⟩, hz.2⟩, rfl⟩)
    have hz1 : z + 1 ∈ Ioo (1 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1 := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    have h3 : f (χ.symm (z + 1)) = χ.symm z := by
      rw [hf.apply_eq _ ⟨⟨by linarith [hz1.1.1], by linarith [hz1.1.2]⟩, by linarith [hz1.2.1],
        by linarith [hz1.2.2]⟩, add_sub_cancel_right]
    have h4 := hf.mem_source (z + 1) ⟨Ioo_subset_Icc_self hz1.1, Ioo_subset_Icc_self hz1.2⟩
    rw [h2, ← h3, indicator_of_mem (f.map_source h4), comp_apply, f.left_inv h4]
    exact R.table.spread_apply _ (hupp.ge ⟨z + 1, hz1, rfl⟩)
  · have h1 : R.table.spread (ofCoeff (rectCoeff false, 0)) q = 0 :=
      by_contra fun h0 => hmem (exists_of_spread_ne_zero h hδ hR h0)
    rw [h1, indicator_apply_eq_zero]
    refine fun hqt => by_contra fun h0 => hmem ?_
    obtain ⟨z, hz, hzq⟩ := exists_of_spread_ne_zero h hδ hR h0
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ : z ∈ Ioo (1 : ℝ) 2 ×ℂ Ioo (0 : ℝ) 1 := hz
    refine ⟨z - 1, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    rotate_right
    · rw [← hf.apply_eq z ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hzq,
        f.right_inv hqt]
    all_goals simp; linarith

omit hρ hρδ hp in
/-- The first corners of the upper rectangle are where the shift is defined. -/
theorem tuple_mem_source (hal : range ∘ a = range ∘ N.lower)
    (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) (k : Fin N.d) :
    R.tuple (rectCorner true true, r) k ∈ f.source := by
  obtain ⟨j, rfl⟩ := (niceIndex B).surjective k
  rw [NiceRealisation.tuple, hR.idx_eq, Equiv.symm_apply_apply]
  rcases j with (_ | _) | l
  · exact (h.crossing_eq hδ hR he (.f, true)).symm ▸ hf.mem_source _ (by
      constructor <;> constructor <;> simp [flatCorner])
  · exact (h.crossing_eq hδ hR he (.p, true)).symm ▸ hf.mem_source _ (by
      constructor <;> constructor <;> simp [flatCorner])
  · have h1 := R.lower_mem (.inr (l, r l))
    rw [hR.idx_eq] at h1
    exact hf.range_subset _ l.2.1 l.2.2 ((congrFun hal _).ge h1)

end Frame

variable {D : PointedDiagram} {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {e δ ρ : ℝ}
  {E : ℂ → ℂ} {χ : OpenPartialHomeomorph D.Surface ℂ}

/-- **The two rectangles have the same sign** for the frames at the end of the turn. -/
theorem polygonSign_rectangles (h : IsFlatFrame B e δ E χ) (hδ : 0 < δ)
    (he : B.shape.IsPictureSmall e (frameMargin B))
    {R : NiceRealisation (toBasedDiagram D) {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}}
    (hR : NiceRealisation.IsFramed (D := toBasedDiagram D) B e R) (A : FloerAnalysis.AnalyticData D)
    (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J})
    {a : Fin D.d → Circle → D.Surface} (ha : IsSmoothFamily a) (hb : IsSmoothFamily D.upper)
    (hab : Crosses a D.upper) (hal : range ∘ a = range ∘ D.lower)
    (hp : IsFlatPair a D.upper B.kept B.slid δ χ) {T : SlideTurns a D.upper B.kept B.slid}
    (hρ : 0 < ρ) (hρδ : ρ < δ) (hρ' : ρ ≤ 1 / 2) (hT : T.IsFlat ρ χ)
    {sgn : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d} (hsys : IsSignSystem sgn)
    (hins : IsNormalised sgn) (r : {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    Sutured.polygonSign (toBasedData A)
        (restrictPaths (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb hab hal 1)
          fun _ h => h) ht)
        (R.generator (rectCorner false true, r)) (R.generator (rectCorner false false, r))
        (R.table.spread (ofCoeff (rectCoeff false, 0))) =
      Sutured.polygonSign (toBasedData A)
        (restrictPaths (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb hab hal 1)
          fun _ h => h) ht)
        (R.generator (rectCorner true true, r)) (R.generator (rectCorner true false, r))
        (R.table.spread (ofCoeff (rectCoeff true, 0))) := by
  obtain ⟨f, hf⟩ := hp.exists_isShift ha.1 hb.1 hρ hρδ (by linarith)
  choose hφ hclass hpoly using fun s => isPolygonDomain_spread R
    ((isIndexOne_iff (rectCorner s true, r) (rectCorner s false, r) (rectCoeff s, 0)).2
      (.inl ⟨rfl, rectCoeff_mem s, rfl⟩))
  choose φ hφ using hφ
  have hμ s := ((hclass s _ (hφ s)).1 1).2 rfl
  obtain ⟨ψ, u, hψ, hu, hpts⟩ := Sutured.exists_polygonDisc_points (hpoly true)
  have hcorner (t : Bool) : points (R.generator (rectCorner false t, r)).1 =
      (points (R.generator (rectCorner true t, r)).1).map f := by
    rw [← points_map]
    refine congrArg points (Eq.trans ?_ (map_mk f _).symm)
    exact ((mk_eq_mk_iff _ _).2 ⟨_, tuple_shift h hδ he hR hf hρ hρδ.le hp t r⟩).symm
  have hQ : Icc (1 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1 ⊆ flatWindow δ := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hcl : closure {q | q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧
      R.table.spread (ofCoeff (rectCoeff true, 0)) q ≠ 0} ⊆
        χ.symm '' (Icc (1 : ℝ) 2 ×ℂ Icc (0 : ℝ) 1) := by
    refine closure_minimal (fun q hq => ?_) ((isCompact_Icc.reProdIm
      isCompact_Icc).image_of_continuousOn (χ.continuousOn_symm.mono
        (hQ.trans hp.subset_target))).isClosed
    obtain ⟨z, hz, rfl⟩ := exists_of_spread_ne_zero h hδ hR hq.2
    exact ⟨z, ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩
  have hue (z) (q) (hq : q ∈ points (u z)) : q ∈ f.source := by
    rcases hpts z q hq with h1 | h1
    · obtain ⟨w, hw, rfl⟩ := hcl h1
      exact hf.mem_source w hw
    · obtain ⟨k, rfl⟩ := mem_points_mk.1 h1
      exact tuple_mem_source h hδ he hR hf hal r k
  obtain ⟨ψ', v, hv, hF, hsign⟩ := hf.exists_disc hp hρ hρδ.le hρ' hT ha hb hab hal
    (ht A.isPath_complexStructurePath) hsys hins (hcorner true) (hcorner false) hu hue hψ
  have hψ' : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ'
      (R.table.spread (ofCoeff (rectCoeff false, 0))) := by
    obtain ⟨F, hF'⟩ := exists_isDomain ψ'
    exact hF'.congr fun q hq =>
      (hF F hF' hq).trans (eqOn_indicator_shift h hδ hR hf hρ hρδ.le hp hal hq)
  exact hasDiskSign_unique _
    (hasDiskSign_polygonSign A _ (hφ false) (hμ false) (hpoly false) hψ' hv ht)
    (hsign _ (hasDiskSign_polygonSign A _ (hφ true) (hμ true) (hpoly true) hψ hu ht))

end RefinedNotions
