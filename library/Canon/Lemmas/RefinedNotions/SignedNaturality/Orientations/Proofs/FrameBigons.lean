/-
Two domains of the nice model between the same generators have opposite signs.
-/
import Canon.Lemmas.FloerApplications.Based.HS.FrameRealisation
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceOrbits
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.LensPolygons
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.Proofs.CrescentCharts

/-!
# The bigons of the nice model on a frame

In the nice model two domains of index one between the same generators are bigons on the two sides
of an arc: the two crescents of the kept circle and the inner one, or the two lenses of a thin pair.
On a slide frame they are in charts, so coordinate systems of orientations give them opposite signs.

## Main results

* `RefinedNotions.IsBigonPair.polygonSign_eq_neg`: the signs of two bigons in closed sets of charts.
* `RefinedNotions.polygonSign_eq_neg_of_isFramed`: the signs on a frame.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open FloerAnalysis.NiceModel FarFloer FarFloer.Based FarFloer.Signs
open FloerTheory.TwistedInfinity (TamedSystem)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

/-- Closed sets in charts that hold the regions of two domains out of the generator `x` and no
point of `x` but that on the circle `i`, with two common points at most on the upper circles. -/
structure IsBigonPair {N : BasedDiagram} {ι : Type*} (R : NiceRealisation N ι)
    (x : Gen × (ι → Bool)) (c : Bool → Coeff × (ι → ℤ × ℤ)) (i : Bool ⊕ ι)
    (L : Bool → Set N.Surface) (p q : N.Surface) : Prop where
  /-- The sets are closed. -/
  isClosed : ∀ s, IsClosed (L s)
  /-- They are in charts. -/
  exists_chart : ∀ s, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω N.Surface, L s ⊆ χ.source
  /-- They miss the other points of the generator. -/
  notMem : ∀ s k, k ≠ i → (R.table.crossing (crossingAt x k) : N.Surface) ∉ L s
  /-- They have no other common points on the upper circles. -/
  eq_or_eq : ∀ r ∈ curveUnion (range ∘ N.upper), r ∈ L true → r ∈ L false → r = p ∨ r = q
  /-- They hold the regions. -/
  region_subset : ∀ s n, ofCoeff (c s) n ≠ 0 → R.table.region n ⊆ L s

variable {D : PointedDiagram}

/-- **Two bigons with the same corners have opposite signs**, for domains of the nice model. -/
theorem IsBigonPair.polygonSign_eq_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : NiceRealisation (toBasedDiagram D) ι} {x y : Gen × (ι → Bool)}
    {c : Bool → Coeff × (ι → ℤ × ℤ)} {i : Bool ⊕ ι} {L : Bool → Set D.Surface} {p q : D.Surface}
    (h : IsBigonPair R x c i L p q) (hxy : x ≠ y) (hc : ∀ s, IsIndexOne x y (c s))
    (A : FloerAnalysis.AnalyticData D) {o : TamedSystem D} (ho : IsCoordinateSystem o)
    (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) :
    Sutured.polygonSign (toBasedData A) (restrictPaths o ht) (R.generator x) (R.generator y)
        (R.table.spread (ofCoeff (c false))) =
      -Sutured.polygonSign (toBasedData A) (restrictPaths o ht) (R.generator x) (R.generator y)
        (R.table.spread (ofCoeff (c true))) := by
  choose hφ hclass hpoly using fun s => isPolygonDomain_spread R (hc s)
  choose φ hφ using hφ
  refine polygonSign_bigons A ho (R.bijective_generator.injective.ne hxy) (Q := R.tuple x) rfl
    h.isClosed h.exists_chart (i := R.idx i)
    (fun s k hk => h.notMem s _ fun e => hk (by rw [← e, R.idx.apply_symm_apply])) h.eq_or_eq hφ
    (fun s => ((hclass s _ (hφ s)).1 1).2 rfl) hpoly (fun s r _ hr => ?_) ht
  rw [RegionTable.spread] at hr
  split_ifs at hr with h'
  exacts [h.region_subset s _ hr h'.choose_spec, absurd rfl hr]

/-- The closed crescents of the kept circle and the inner one, `true` naming that in the kept
circle. -/
def coreCrescent (p : PantsShape) (e : ℝ) (s : Bool) : Set ℂ :=
  if s then {z | p.keptForm z ≤ 0 ∧ 0 ≤ p.innerForm e z}
  else {z | p.innerForm e z ≤ 0 ∧ 0 ≤ p.keptForm z}

/-- The crescents are in the pants thickened by the margin. -/
theorem coreCrescent_subset {p : PantsShape} {e ε : ℝ} (h : p.IsPictureSmall e ε) (s : Bool) :
    coreCrescent p e s ⊆ p.thickened ε := by
  have hε : 0 < ε := by nlinarith [h.pos, h.margin, p.old_lt, p.oldRight_lt, p.kept_lt]
  intro z hz
  cases s
  · exact ⟨(h.out_neg (.inr (.inl hz.1))).le.trans hε.le, (h.neg_lt_oldForm (.inr hz.1)).le,
      (neg_nonpos.2 hε.le).trans hz.2⟩
  · exact ⟨(h.out_neg (.inr (.inr (.inl hz.1)))).le.trans hε.le, (neg_nonpos.2 hε.le).trans
      (not_lt.1 fun h' => (PantsShape.keptForm_pos h'.le).not_ge hz.1),
      (h.neg_lt_keptForm (.inr hz.2)).le⟩

/-- What is between the core of a band and a low graph of the sine is in the lenses. -/
theorem image_subset_bandLenses {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {G : ℝ × ℝ → S} (hG : IsBand G) (s : Bool) :
    G '' {q | if s then 0 < q.2 ∧ q.2 < 1 / 8 * Real.sin q.1
      else q.2 < 0 ∧ 1 / 8 * Real.sin q.1 < q.2} ⊆ bandLenses G s := by
  rintro _ ⟨⟨θ, t⟩, h, rfl⟩
  have hper : Periodic (fun θ => (G (θ, t), Real.sin θ)) (2 * π) := fun θ =>
    Prod.ext (hG.periodic θ t) (Real.sin_periodic θ)
  obtain ⟨u, hu, he⟩ := hper.exists_mem_Ioc Real.two_pi_pos θ (-π)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  simp only at h1 h2
  simp only [mem_ofPred_eq, h2] at h
  rw [h1]
  have hu' : |u| < π := abs_lt.2 ⟨hu.1, lt_of_le_of_ne (by linarith [hu.2]) fun e => by
    rw [e, Real.sin_pi] at h
    cases s <;> simp at h <;> linarith⟩
  cases s
  · refine ⟨_, turn_mem_lensModel (y := t) hu' h.1 ?_, ?_⟩
    · rw [lensHeight]
      simp at h
      linarith
    · show G (u + π + π, - -t) = G (u, t)
      rw [neg_neg, add_assoc, ← two_mul, hG.periodic]
  · refine ⟨_, mem_lensModel_of_lt hu' h.1 ?_, rfl⟩
    rw [lensHeight]
    simp at h
    linarith

section Frame

variable {N : BasedDiagram} {K : Set N.Surface} {B : SlideFrame N.Surface N.d K} {e : ℝ}
  {R : NiceRealisation N {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid}} (hR : R.IsFramed B e)
include hR

/-- The crossings on the middle lines of the bands. -/
theorem exists_crossing_eq_shell (c : Crossing {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid}) :
    ∃ θ, B.shell (niceIndex B (lowerIndex c)) (θ, 0) = (R.table.crossing c : N.Surface) := by
  have h := R.lower_mem c
  rwa [congrFun hR.lower_eq, hR.idx_eq, B.range_coreCurve] at h

/-- The two bigons of the core. -/
theorem exists_isBigonPair_core (he : B.shape.IsPictureSmall e (frameMargin B)) (b : Bool)
    (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool) :
    ∃ L p q, IsBigonPair R (genQE b true, r)
      (fun s => (if s then ⟨1, 0, 0, 1, 0, 0, 0⟩ else ⟨0, 0, 1, 0, 1, 0, 0⟩, 0)) (.inl true)
      L p q := by
  have hwin := fun s => (coreCrescent_subset he s).trans (thickened_subset_window B)
  have hdom := fun s => (hwin s).trans B.window_subset
  have hin : ∀ {z s}, z ∈ B.shape.thickened (frameMargin B) →
      B.chart z ∈ B.chart '' coreCrescent B.shape e s → z ∈ coreCrescent B.shape e s := by
    rintro z s hz ⟨w, hw, h⟩
    exact B.isDisc.injOn (hdom s hw) (B.window_subset (thickened_subset_window B hz)) h ▸ hw
  have hpos := fun {z} => PantsShape.keptForm_pos (p := B.shape) (z := z)
  have := he.pos; have := he.old; have := he.kept; have := he.gap
  have := B.shape.old_lt; have := B.shape.oldRight_lt; have := B.shape.kept_lt
  obtain ⟨u, v, -, hmeet⟩ := exists_roundForm_meet (x := B.shape.oldRight - e)
    (x' := B.shape.keptLeft) (y := B.shape.keptRight - 2 * e) (y' := B.shape.keptRight)
    (by linarith) (by linarith) (by linarith)
  refine ⟨fun s => B.chart '' coreCrescent B.shape e s, B.chart ⟨u, v⟩, B.chart ⟨u, -v⟩,
    fun s => ?_, fun s => ?_, fun s k hk => ?_, fun p _ hp hq => ?_, fun s n hn => ?_⟩
  · refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_
      (B.isDisc.contMDiffOn.continuousOn.mono (hdom s)))
    cases s
    exacts [isCompact_crescent _ _ _ _, isCompact_crescent _ _ _ _]
  · have h := fun {x y x' y' l} => exists_chart_crescent (x := x) (y := y) (x' := x') (y' := y')
      (l := l) B.isDisc.isOpen B.isDisc.contMDiffOn.continuousOn B.isDisc.injOn
    cases s
    exacts [h (l := B.shape.keptRight - e) (by nlinarith) (by nlinarith) (hdom false),
      h (l := B.shape.oldRight) (by nlinarith) (by nlinarith) (hdom true)]
  · rcases k with (_ | _) | l
    · obtain ⟨z, hz, hlo, hup, -⟩ := hR.crossing_core (.q, b)
      have hup' : B.shape.outerForm e z = 0 := hup
      have hlo' : B.shape.oldForm z = 0 := hlo
      show (R.table.crossing (.inl (.q, b)) : N.Surface) ∉ _
      rw [hz]
      intro h
      have h' := hin (he.mem_planeZone (.inl hup)).1 h
      have h2 : 0 < B.shape.innerForm e z := not_le.1 fun h => (he.outerForm_neg h).ne hup'
      cases s
      exacts [h'.1.not_gt h2, h'.1.not_gt (hpos hlo'.le)]
    · exact absurd rfl hk
    · obtain ⟨θ, hθ⟩ := exists_crossing_eq_shell hR (.inr (l, r l))
      show (R.table.crossing (.inr (l, r l)) : N.Surface) ∉ _
      rw [← hθ]
      exact fun h => B.shell_window _ l.2.1 l.2.2 _ (by simp) (image_mono (hwin s) h)
  · obtain ⟨z, hz, rfl⟩ := hp
    have hz' := hin (coreCrescent_subset he true hz) hq
    exact ((hmeet z).1 ⟨le_antisymm hz'.1 hz.2, le_antisymm hz.1 hz'.2⟩).imp (congrArg _)
      (congrArg _)
  · rcases n with n | n
    · rw [hR.region_core]
      refine image_mono fun z hz => ?_
      have hio : 0 < B.shape.outerForm e z → 0 < B.shape.innerForm e z := fun h =>
        not_le.1 fun h' => (he.outerForm_neg h').not_gt h
      cases s <;> cases n <;> simp [ofCoeff] at hn
      exacts [⟨hz.2.le, (hpos hz.1.le).le⟩, ⟨hz.2.1.le, hz.1.le⟩, ⟨hz.1.le, (hio hz.2).le⟩,
        ⟨hz.1.le, hz.2.2.le⟩]
    · simp [ofCoeff] at hn

/-- The two bigons of a thin pair. -/
theorem isBigonPair_thin (g : Gen) (r : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool)
    (l : {l : Fin N.d // l ≠ B.kept ∧ l ≠ B.slid}) :
    IsBigonPair R (g, r)
      (fun s => (⟨0, 0, 0, 0, 0, 0, 0⟩, Pi.single l (if !s then (1, 0) else (0, 1)))) (.inr l)
      (fun s => closure (bandLenses (B.shell l.1) !s)) (R.table.crossing (.inr (l, true)))
      (R.table.crossing (.inr (l, false))) := by
  have hG := B.isBandFamily_shell.isBand
  refine ⟨fun s => isClosed_closure, fun s => (hG l.1).exists_chart_closure_lenses _,
    fun s k hk hx => ?_, fun x hx hp hq => ?_, fun s n hn => ?_⟩
  · obtain ⟨q, hq, h, -⟩ := (hG l.1).exists_eq_of_mem_closure_lenses hx
    obtain ⟨θ, hθ⟩ := exists_crossing_eq_shell hR (crossingAt (g, r) k)
    rw [lowerIndex_crossingAt] at hθ
    exact hk ((niceIndex B).injective (B.isBandFamily_shell.eq_of_apply_eq _ _ (θ, 0) q (by simp)
      (hq.trans_lt (by norm_num)) (hθ.trans h.symm)))
  · obtain ⟨q, hq1, h, -, h1⟩ := (hG l.1).exists_eq_of_mem_closure_lenses hp
    obtain ⟨q', hq2, h', h2, -⟩ := (hG l.1).exists_eq_of_mem_closure_lenses hq
    have h3 := (hG l.1).injective q q' (hq1.trans_lt (by norm_num)) (hq2.trans_lt (by norm_num))
      (h.trans h'.symm)
    have h4 : q.2 = 0 := le_antisymm (h1 rfl) (h3.1 ▸ h2 rfl)
    have h5 : x ∈ curveUnion (range ∘ N.lower) := by
      rw [hR.lower_eq]
      exact mem_iUnion.2 ⟨l, (B.range_coreCurve l).ge ⟨q.1, by rw [← h, ← h4]⟩⟩
    obtain ⟨c, hc⟩ := R.table.crossing.surjective ⟨x, h5, hx⟩
    have hcx : (R.table.crossing c : N.Surface) = x := congrArg Subtype.val hc
    obtain ⟨θ, hθ⟩ := exists_crossing_eq_shell hR c
    have h6 : lowerIndex c = .inr l := (niceIndex B).injective
      (B.isBandFamily_shell.eq_of_apply_eq _ _ (θ, 0) q (by simp) (hq1.trans_lt (by norm_num))
        (hθ.trans (hcx.trans h.symm)))
    rw [← hcx]
    rcases c with ⟨k, s⟩ | ⟨m, s⟩
    · cases k <;> cases h6
    · cases h6
      cases s
      exacts [.inr rfl, .inl rfl]
  · rcases n with n | ⟨m, t⟩
    · cases n <;> exact absurd rfl hn
    · rcases eq_or_ne m l with rfl | hm
      · obtain rfl : t = !s := by cases s <;> cases t <;> simp [ofCoeff] at hn ⊢
        rw [hR.region_thin]
        exact (image_subset_bandLenses (hG m.1) _).trans subset_closure
      · simp [ofCoeff, hm] at hn

end Frame

/-- **Two domains of index one of the nice model between the same generators have opposite signs**
on a slide frame, for coordinate systems of orientations. -/
theorem polygonSign_eq_neg_of_isFramed {K : Set D.Surface} {B : SlideFrame D.Surface D.d K} {e : ℝ}
    (he : B.shape.IsPictureSmall e (frameMargin B))
    {R : NiceRealisation (toBasedDiagram D) {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid}}
    (hR : NiceRealisation.IsFramed (D := toBasedDiagram D) B e R) (A : FloerAnalysis.AnalyticData D)
    {o : TamedSystem D} (ho : IsCoordinateSystem o)
    (ht : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J})
    {x y : Gen × ({l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} → Bool)}
    {c c' : Coeff × ({l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} → ℤ × ℤ)} (h : IsIndexOne x y c)
    (h' : IsIndexOne x y c') (hne : c ≠ c') :
    Sutured.polygonSign (toBasedData A) (restrictPaths o ht) (R.generator x) (R.generator y)
        (R.table.spread (ofCoeff c)) =
      -Sutured.polygonSign (toBasedData A) (restrictPaths o ht) (R.generator x) (R.generator y)
        (R.table.spread (ofCoeff c')) := by
  have hgen : ∀ b, genQE b true ≠ genQE b false := by decide
  have hmem : ∀ b s : Bool, (if s then ⟨1, 0, 0, 1, 0, 0, 0⟩ else ⟨0, 0, 1, 0, 1, 0, 0⟩ : Coeff) ∈
      indexOne (genQE b true) (genQE b false) := by decide +kernel
  refine forall_bigons (σ := fun x y c => Sutured.polygonSign (toBasedData A) (restrictPaths o ht)
    (R.generator x) (R.generator y) (R.table.spread (ofCoeff c))) (fun b r => ?_)
    (fun g r l hl => ?_) x y c c' h h' hne
  · obtain ⟨L, p, q, hL⟩ := exists_isBigonPair_core hR he b r
    exact hL.polygonSign_eq_neg (y := (genQE b false, r)) (fun e => hgen b (congrArg Prod.fst e))
      (fun s => (isIndexOne_iff _ _ _).2 (.inl ⟨rfl, hmem b s, rfl⟩)) A ho ht
  · refine (isBigonPair_thin hR g r l).polygonSign_eq_neg (y := (g, update r l false))
      (fun e => ?_) (fun s => (isIndexOne_iff _ _ _).2 (.inr ⟨rfl, rfl, l, hl, by simp,
        fun m hm => by simp [hm], !s, rfl⟩)) A ho ht
    simpa [hl] using congrFun (congrArg Prod.snd e) l

end RefinedNotions
