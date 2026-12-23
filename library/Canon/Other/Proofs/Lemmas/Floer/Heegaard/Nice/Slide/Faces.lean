import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiscColumn
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Regions

/-!
# The faces after a band slide

The darts from which the shortened edges of one face start stay in one face, but for the face of
the band, which is cut in two, on either side of the band. The strips are regions of their own,
and the band joins the region across the gap.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.sameFace_of_dartRegion_eq`: darts in one region
  after the slide are in one face.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide Nice

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {site : H.SlideSite o} {F : H.CurveFrame o} {t e : H.Dart}
  (hte : site.AreEnds F t e) (h : F.toSquareMap.CanSlide t e)

/-! ### Steps -/

include h in
theorem sameFace_slideEquiv (X : F.toSquareMap.SlideDart t e) :
    (site.slidFrame F).SameFace (site.slideEquiv hte X)
        (site.slideEquiv hte ((F.toSquareMap.slide t e h).sA X)) ∧
      (site.slidFrame F).SameFace (site.slideEquiv hte X)
        (site.slideEquiv hte ((F.toSquareMap.slide t e h).sB X)) := by
  rw [slideEquiv_sA hte h, slideEquiv_sB hte h]
  exact ⟨CurveFrame.sameFace_edgeStep _ _, CurveFrame.sameFace_edgeStep _ _⟩

include hte h in
theorem slideStart_betaEnd (b k : Bool) :
    site.slideStart hte.hasFootBands (SquareMap.betaEnd (M := F.toSquareMap) t (b, k)) =
      site.oldDart F (SquareMap.betaEnd (M := F.toSquareMap) t (b, k)) := by
  rw [slideStart, dif_neg fun hb => h.notMem_side (b, k) ((mem_side_iff hte).2 hb)]

include hte h in
/-- The band joins both ends of the edge across it and the two ends of the old edge above. -/
theorem sameFace_band :
    (site.slidFrame F).SameFace (site.oldDart F (H.flipDart false t))
        (site.oldDart F (H.flipDart false (F.edgeStep false t))) ∧
      (site.slidFrame F).SameFace (site.oldDart F e) (site.oldDart F (H.flipDart false t)) ∧
      (site.slidFrame F).SameFace (site.oldDart F (F.edgeStep false e))
        (site.oldDart F (H.flipDart false t)) := by
  set M := F.toSquareMap
  have he : e ∈ M.side e := SquareMap.self_mem_side (M := M) e
  have hse : M.sB e ∈ M.side e := (SquareMap.sB_mem_side (M := M) e).2 he
  have hb : ∀ b k, (site.slidFrame F).SameFace
      (site.slideEquiv hte (.inl (SquareMap.betaEnd (M := M) t (b, k))))
      (site.slideEquiv hte (.inr (SquareMap.slideEnd (M := M) e b, k))) := fun b k => by
    have := (sameFace_slideEquiv hte h (.inl (SquareMap.betaEnd (M := M) t (b, k)))).2
    rwa [SquareMap.slide_sB_betaEnd h] at this
  have hs : ∀ (y : H.Dart) (hy : y ∈ M.side e), (site.slidFrame F).SameFace
      (site.slideEquiv hte (.inl y)) (site.slideEquiv hte (.inr (⟨y, hy⟩, true))) := fun y hy => by
    have := (sameFace_slideEquiv hte h (.inl y)).1
    rwa [SquareMap.slide_sA_inl h hy] at this
  have hee : (site.slidFrame F).SameFace (site.slideEquiv hte (.inl e))
      (site.slideEquiv hte (.inl (M.sB e))) := by
    have := (sameFace_slideEquiv hte h (.inl e)).2
    rwa [SquareMap.slide_sB_inl h fun ⟨p, hp⟩ => h.notMem_side p (hp ▸ he)] at this
  have h1 : (site.slidFrame F).SameFace (site.oldDart F (F.edgeStep false e))
      (site.oldDart F (H.flipDart false t)) := (hs _ hse).trans (hb true true).symm
  refine ⟨?_, hee.trans h1, h1⟩
  exact h1.symm.trans (hee.symm.trans ((hs e he).trans (hb false true).symm))

include h in
/-- Off the edges at the feet of the bridge the starts of shortened edges follow the old steps. -/
theorem sameFace_slideStart_edgeStep (a : Bool) (x : H.Dart)
    (hx : a = false → x ≠ t ∧ x ≠ F.edgeStep false t ∧ x ≠ e ∧ x ≠ F.edgeStep false e) :
    (site.slidFrame F).SameFace (site.slideStart hte.hasFootBands x)
      (site.slideStart hte.hasFootBands (F.edgeStep a x)) := by
  cases a
  · obtain ⟨h1, h2, h3, h4⟩ := hx rfl
    by_cases hb : ∃ q, SquareMap.betaEnd (M := F.toSquareMap) t q = x
    · obtain ⟨⟨b, k⟩, rfl⟩ := hb
      cases k
      · cases b
        exacts [absurd rfl h2, absurd rfl h1]
      · have hf := sameFace_band hte h
        have e1 := slideStart_betaEnd hte h false true
        have e2 := slideStart_betaEnd hte h true true
        have e3 : F.edgeStep false (SquareMap.betaEnd (M := F.toSquareMap) t (b, true)) =
            SquareMap.betaEnd (M := F.toSquareMap) t (!b, true) := by
          cases b
          · show F.edgeStep false (H.flipDart false (F.edgeStep false t)) = H.flipDart false t
            rw [CurveFrame.edgeStep_flipDart, F.involutive_edgeStep false]
          · exact CurveFrame.edgeStep_flipDart false t
        rw [e3]
        cases b
        · rw [Bool.not_false, e1, e2]
          exact hf.1.symm
        · rw [Bool.not_true, e1, e2]
          exact hf.1
    · have := (sameFace_slideEquiv hte h (SquareMap.slideOld (M := F.toSquareMap) t e x)).2
      rwa [SquareMap.slide_sB_old h hb h3 h4, site.slideEquiv_slideOld hte,
        site.slideEquiv_slideOld hte] at this
  · have := CurveFrame.sameFace_edgeStep (F := site.slidFrame F) true
      (site.slideStart hte.hasFootBands x)
    rwa [site.edgeStep_true_slideStart hte.hasFootBands x] at this

variable [CompactSpace S] (hpoly : H.HasPolygonRegions o)

omit hte in
include h hpoly in
theorem dartRegion_ends :
    dartRegion F.isTransverse e = dartRegion F.isTransverse t ∧
      dartRegion F.isTransverse (H.flipDart false t) ≠ dartRegion F.isTransverse t :=
  ⟨((CurveFrame.sameFace_toSquareMap_iff hpoly).1 h.sameFace).symm,
    fun he => h.ne_beyond_beta ((CurveFrame.sameFace_toSquareMap_iff hpoly).2 he.symm)⟩

include hte h hpoly in
/-- Away from the face of the band one old face stays one face. -/
theorem sameFace_slideStart_of_dartRegion_eq {x y : H.Dart}
    (hxy : dartRegion F.isTransverse x = dartRegion F.isTransverse y)
    (hx : dartRegion F.isTransverse x ≠ dartRegion F.isTransverse t) :
    (site.slidFrame F).SameFace (site.slideStart hte.hasFootBands x)
      (site.slideStart hte.hasFootBands y) := by
  have hR := (dartRegion_ends h hpoly).1
  refine (((F.sameFace_of_isDisc (hpoly.isDisc _) hxy.symm).mem_iff
    (T := {z | dartRegion F.isTransverse z = dartRegion F.isTransverse x ∧
      (site.slidFrame F).SameFace (site.slideStart hte.hasFootBands x)
        (site.slideStart hte.hasFootBands z)}) fun a z ⟨hz, hzx⟩ => ?_).1
    ⟨rfl, Relation.EqvGen.refl _⟩).2
  refine ⟨(CurveFrame.dartRegion_edgeStep a z).trans hz,
    hzx.trans (sameFace_slideStart_edgeStep hte h a z fun _ => ?_)⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply hx <;> rw [← hz] <;>
    simp only [CurveFrame.dartRegion_edgeStep, hR]

include hte h hpoly in
/-- The face of the band is cut in at most two. -/
theorem sameFace_slideStart_cases {x : H.Dart}
    (hx : dartRegion F.isTransverse x = dartRegion F.isTransverse t) :
    ∃ b, (site.slidFrame F).SameFace (site.slideStart hte.hasFootBands x)
      (site.oldDart F (SquareMap.betaEnd (M := F.toSquareMap) t (b, false))) := by
  set G := site.slidFrame F
  have hold : ∀ b, site.slideStart hte.hasFootBands
      (SquareMap.betaEnd (M := F.toSquareMap) t (b, false)) =
        site.oldDart F (SquareMap.betaEnd (M := F.toSquareMap) t (b, false)) := fun b =>
    slideStart_betaEnd hte h b false
  have hend : ∀ b, G.SameFace (site.slideStart hte.hasFootBands
      (SquareMap.slideEnd (M := F.toSquareMap) e b).1)
      (site.oldDart F (SquareMap.betaEnd (M := F.toSquareMap) t (b, false))) := fun b => by
    have := (sameFace_slideEquiv hte h
      (.inl (SquareMap.betaEnd (M := F.toSquareMap) t (b, false)))).2
    rw [SquareMap.slide_sB_betaEnd h] at this
    rw [slideStart, dif_pos ((mem_side_iff hte).1 (SquareMap.slideEnd (M := F.toSquareMap) e b).2)]
    exact this.symm
  refine ((F.sameFace_of_isDisc (hpoly.isDisc _) hx).mem_iff
    (T := {z | ∃ b, G.SameFace (site.slideStart hte.hasFootBands z)
      (site.oldDart F (SquareMap.betaEnd (M := F.toSquareMap) t (b, false)))}) fun a z hz => ?_).1
    ⟨true, by rw [← hold true]; exact Relation.EqvGen.refl _⟩
  cases a
  · by_cases h1 : z = t
    · subst h1
      exact ⟨false, (congrArg (G.SameFace · _) (hold false)).mpr (Relation.EqvGen.refl _)⟩
    by_cases h2 : z = F.edgeStep false t
    · subst h2
      rw [F.involutive_edgeStep false t]
      exact ⟨true, (congrArg (G.SameFace · _) (hold true)).mpr (Relation.EqvGen.refl _)⟩
    by_cases h3 : z = e
    · subst h3
      exact ⟨true, hend true⟩
    by_cases h4 : z = F.edgeStep false e
    · subst h4
      rw [F.involutive_edgeStep false e]
      exact ⟨false, hend false⟩
    obtain ⟨b, hb⟩ := hz
    exact ⟨b, (sameFace_slideStart_edgeStep hte h false z fun _ => ⟨h1, h2, h3, h4⟩).symm.trans hb⟩
  · obtain ⟨b, hb⟩ := hz
    exact ⟨b, (sameFace_slideStart_edgeStep hte h true z (fun hc => by simp at hc)).symm.trans hb⟩

/-! ### Points of the regions -/

omit h hpoly [CompactSpace S] in
include hte in
/-- A point beside the edge at the foot on the circle slid, in the regions before and after. -/
theorem exists_segment_of_onEdge {d : H.Dart} {v : Bool}
    (hon : F.OnEdge false site.src 0 v d) :
    ∃ (σ : Bool) (X y : ℝ), d.2.val % 2 = (if σ == v then 1 else 0) ∧
      X ∈ Icc (site.width / 2) (1 - site.width / 2) ∧ 0 < sgn v * y ∧ |y| < 1 / 4 ∧
      site.map (X, y) ∈ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.oldDart F d)) ∧
      ∀ X' ∈ uIcc X (if σ then 1 else 0),
        site.map (X', y) ∈ H.regionSet (dartRegion F.isTransverse d) := by
  have hf := hte.hasFootBands
  have hr := site.width_pos
  obtain ⟨x, σ, hx, hd, hmax⟩ := site.exists_dartAt_of_onEdge_zero hf (b := false) hon
  have hxw := site.width_le_of_mem_alpha ((site.mem_times_foot hf false x).1 hd.mem_times)
  have hlim : Tendsto (fun u : ℝ => (x + sgn σ * u, sgn v * u)) (𝓝[>] 0) (𝓝 (x, (0 : ℝ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
  obtain ⟨u, ⟨hu, hu'⟩, hu0, hu1⟩ := ((hlim.eventually
    ((site.eventually_mem_regionSet_foot hf (b := false) hd).and
      (site.eventually_mem_regionSet_oldDart hf hx hd))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < site.width / 2 by linarith))).exists
  set X := x + sgn σ * u with hX
  set y := sgn v * u with hy
  have hy0 : 0 < sgn v * y := by rw [hy, ← mul_assoc, sgn_mul_self, one_mul]; exact hu0
  have hXx : 0 < sgn σ * (X - x) := by
    rw [hX, add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]; exact hu0
  have hy1 : |y| < 1 / 4 := by
    rw [hy, abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul, abs_of_pos hu0]
    linarith [site.width_le]
  have h0 := hxw 0
  have h1 := hxw 1
  rw [Int.cast_zero, sub_zero, abs_of_pos hx.1] at h0
  rw [Int.cast_one, abs_of_neg (by linarith [hx.2])] at h1
  have hXI : X ∈ Icc (site.width / 2) (1 - site.width / 2) := by
    rw [hX]
    cases σ <;> constructor <;> simp <;> linarith
  refine ⟨σ, X, y, ?_, hXI, hy0, hy1, hu' hXx hy0, fun X' hX' => ?_⟩
  · rw [hd.parity]
    cases σ <;> cases v <;> rfl
  have hbase : site.map (X, y) ∈ H.regionSet (dartRegion F.isTransverse d) :=
    hu hXx (by simpa [footHeight] using hy0)
  have hdom : ∀ z : ℝ, (z, y) ∈ bridgeDomain site.width := fun z =>
    Or.inl (by show y < 1; linarith [(abs_lt.1 hy1).2])
  refine subset_regionSet_of_isPreconnected (T := (fun z => site.map (z, y)) ''
      uIcc X (if σ then 1 else 0)) (isPreconnected_uIcc.image _
        (site.continuousOn_map.comp (by fun_prop) fun z _ => hdom z)) ?_
    ⟨X, left_mem_uIcc, rfl⟩ hbase ⟨X', hX', rfl⟩
  rintro _ ⟨z, hz, rfl⟩ (hα | hβ)
  · obtain ⟨-, hα⟩ := ((site.alpha_iff _ (hdom z)).1 hα).resolve_right fun ⟨h2, _⟩ => by
      linarith [(abs_lt.1 hy1).2, show 2 < y from h2]
    have hzI : z ∈ Icc (0 : ℝ) 1 := by
      refine uIcc_subset_Icc ⟨?_, ?_⟩ ?_ hz
      · linarith [hXI.1]
      · linarith [hXI.2]
      · cases σ <;> simp
    have hw0 := site.width_le_of_mem_alpha (b := false) hα 0
    have hw1 := site.width_le_of_mem_alpha (b := false) hα 1
    have hz0 : 0 < z := lt_of_le_of_ne hzI.1 fun e => by subst e; simp at hw0; linarith
    have hz1 : z < 1 := lt_of_le_of_ne hzI.2 fun e => by subst e; simp at hw1; linarith
    have hle := hmax z ⟨hz0, hz1⟩ ((site.mem_times_foot hf false z).2 hα)
    cases σ
    · simp at hle hXx hz
      rw [uIcc_of_ge (by linarith [hXI.1])] at hz
      linarith [hz.2]
    · simp at hle hXx hz
      rw [uIcc_of_le (by linarith [hXI.2])] at hz
      linarith [hz.1]
  · rcases (site.beta_iff _ (hdom z)).1 hβ with h' | h'
    · rw [show y = 0 from h', mul_zero] at hy0
      exact lt_irrefl _ hy0
    · linarith [(abs_lt.1 hy1).2, show y = 3 from h']

omit h hpoly [CompactSpace S] in
include hte in
theorem belowBridge_mem_oldDart {d : H.Dart} (hon : F.OnEdge false site.src 0 false d) :
    site.belowBridge ∈ site.slidSystem.regionSet
      (dartRegion (site.slidFrame F).isTransverse (site.oldDart F d)) := by
  obtain ⟨σ, X, y, -, -, hy, hy1, hz, hseg⟩ := exists_segment_of_onEdge hte hon
  simp only [sgn_false, neg_mul, one_mul] at hy
  have hyd : y < 0 := by linarith
  have hdom : ∀ z : ℝ, (z, y) ∈ bridgeDomain site.width := fun z =>
    Or.inl (by show y < 1; linarith)
  have hsub : (fun z => site.map (z, y)) '' uIcc X (if σ then 1 else 0) ⊆
      site.slidSystem.complement := by
    rintro _ ⟨z, hz, rfl⟩
    have hzc := regionSet_subset_complement _ (hseg z hz)
    exact site.mem_complement_slidSystem.2 ⟨fun hh => hzc (Or.inl hh),
      site.notMem_slidCircle_of_neg hyd, fun l _ hl => hzc (Or.inr (mem_iUnion.2 ⟨l, hl⟩))⟩
  have h0 := subset_regionSet_of_isPreconnected (isPreconnected_uIcc.image _
    (site.continuousOn_map.comp (by fun_prop) fun z _ => hdom z)) hsub ⟨X, left_mem_uIcc, rfl⟩ hz
    (mem_image_of_mem _ right_mem_uIcc)
  refine subset_regionSet_of_isPreconnected site.isPreconnected_column
    (fun z hz => (site.column_subset_complement hz).2) (z := site.map (0, y))
    ⟨(0, y), ⟨⟨neg_lt_zero.2 site.width_pos, site.width_pos⟩, hyd⟩, rfl⟩ ?_
    site.belowBridge_mem_column
  cases σ
  · exact h0
  · have e := site.map_add_int 0 y 1
    simp only [Int.cast_one, zero_add] at e
    exact e ▸ h0

include hte h hpoly in
/-- The region of the start of a shortened edge has a point in the old one outside the strips. -/
theorem exists_mem_regionSet_slideStart (x : H.Dart) :
    ∃ z, z ∈ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.slideStart hte.hasFootBands x)) ∧
      z ∈ H.regionSet (dartRegion F.isTransverse x) ∧ z ∉ site.stripSet := by
  have hf := hte.hasFootBands
  have hr := site.width_pos
  by_cases ht : dartRegion F.isTransverse x = dartRegion F.isTransverse t
  · obtain ⟨b, hb⟩ := sameFace_slideStart_cases hte h hpoly ht
    obtain ⟨σ, X, y, -, hX, hy, hy1, hz, hseg⟩ :=
      exists_segment_of_onEdge hte (hte.onEdge_betaEnd b false)
    simp only [Bool.not_false, sgn_true, one_mul] at hy
    rw [← hb.dartRegion_eq] at hz
    refine ⟨_, hz, ?_, site.notMem_stripSet_of_openHole (Or.inl ?_)
      (site.mem_openHole_of_forall (fun n => ?_) hy (by linarith [(abs_lt.1 hy1).2]))⟩
    · rw [ht]
      cases b
      · exact (CurveFrame.dartRegion_edgeStep false t) ▸ hseg X left_mem_uIcc
      · exact hseg X left_mem_uIcc
    · show y < 1
      linarith [(abs_lt.1 hy1).2]
    · rcases le_or_gt n 0 with hn | hn
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
        exact le_trans (by linarith [hX.1]) (le_abs_self _)
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact le_trans (by linarith [hX.2]) (neg_le_abs _)
  by_cases hbel : ∃ y, site.IsBelow F y ∧ dartRegion F.isTransverse y = dartRegion F.isTransverse x
  · obtain ⟨y, hy, hyx⟩ := hbel
    obtain ⟨a, σ, ha, hd⟩ := site.exists_dartAt_over F hf hy
    have haw := site.width_le_of_mem_alpha ((site.mem_times_foot hf true a).1 hd.mem_times)
    have hl : ∀ c : ℝ, Tendsto (fun u : ℝ => (a + sgn σ * u, c - u)) (𝓝[>] 0) (𝓝 (a, c)) :=
      fun c => tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
    obtain ⟨u, ⟨hu, hu'⟩, hu0, hu1⟩ := ((((hl 3).eventually
      (site.eventually_mem_regionSet_foot hf (b := true) hd)).and ((hl (5 / 2)).eventually
        (site.eventually_mem_regionSet_topDart hf ha hd))).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < site.width / 2 by linarith))).exists
    have hX : 0 < sgn σ * (a + sgn σ * u - a) := by
      rwa [add_sub_cancel_left, ← mul_assoc, sgn_mul_self, one_mul]
    have hz : site.map (a + sgn σ * u, 5 / 2 - u) ∈ site.slidSystem.regionSet (dartRegion
        (site.slidFrame F).isTransverse (site.slideStart hf y)) := by
      rw [slideStart, dif_pos hy]
      exact hu' hX (by simp; linarith)
    have hz3 : site.map (a + sgn σ * u, 3 - u) ∈ H.regionSet (dartRegion F.isTransverse y) :=
      hu hX (by simp [footHeight]; linarith)
    rw [(sameFace_slideStart_of_dartRegion_eq hte h hpoly hyx (hyx ▸ ht)).dartRegion_eq] at hz
    rw [hyx] at hz3
    have hw := site.width_le
    have hdom : ∀ w : ℝ, 2 < w → (a + sgn σ * u, w) ∈ bridgeDomain site.width := fun w hw =>
      Or.inr (Or.inl hw)
    refine ⟨_, hz, subset_regionSet_of_isPreconnected (T := (fun w => site.map (a + sgn σ * u, w))
      '' Icc (5 / 2 - u) (3 - u)) (isPreconnected_Icc.image _ (site.continuousOn_map.comp
        (by fun_prop) fun w hw' => hdom w (by linarith [hw'.1]))) ?_
      ⟨3 - u, ⟨by linarith, le_rfl⟩, rfl⟩ hz3 ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩,
      site.notMem_stripSet_of_openHole (hdom _ (by linarith))
        (site.mem_openHole_of_forall (fun n => ?_) (by linarith) (by linarith))⟩
    · have hzc := regionSet_subset_complement _ hz3
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩ (hα | hβ)
      · refine hzc (Or.inl ((site.alpha_iff _ (hdom _ (by linarith))).2 (Or.inr ⟨?_, ?_⟩)))
        · show 2 < 3 - u
          linarith
        · rcases (site.alpha_iff _ (hdom w (by linarith))).1 hα with ⟨h', -⟩ | ⟨-, h'⟩
          · linarith [show w < 1 from h']
          · exact h'
      · rcases (site.beta_iff _ (hdom w (by linarith))).1 hβ with h' | h' <;>
          linarith [show w = _ from h']
    · have h1 := abs_sub_abs_le_abs_sub (a - n : ℝ) (a + sgn σ * u - n)
      have h2 : |(a - n) - (a + sgn σ * u - n)| = u := by
        rw [show (a - n : ℝ) - (a + sgn σ * u - n) = -(sgn σ * u) by ring, abs_neg, abs_mul,
          show |sgn σ| = 1 by cases σ <;> simp, one_mul, abs_of_pos hu0]
      linarith [haw n]
  · push Not at hbel
    obtain ⟨z, hz, hz'⟩ := site.exists_mem_regionSet_oldDart hf x
    refine ⟨z, ?_, hz, ?_⟩
    · rwa [slideStart, dif_neg fun hb => hbel x hb rfl]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨d, hd, hdq⟩ := site.exists_below_of_mem F hf (by
          obtain ⟨-, s, σ, -, -, hs⟩ := hte.onEdge_over
          exact ⟨s, hs.mem_times⟩) hq.1.1 hq.1.2 (site.column_or_high_of_mem_pantsInterior hq)
        (regionSet_subset_complement _ hz)
      exact hbel d hd (eq_of_mem_regionSet hdq hz)

include hte h hpoly in
/-- The region of a start of a shortened edge goes through the gap exactly when the old region is
the one across the gap; otherwise it is within the old region and off the strips. -/
theorem regionSet_slideStart (x : H.Dart) :
    (dartRegion F.isTransverse x = dartRegion F.isTransverse (H.flipDart false t) →
      site.belowBridge ∈ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.slideStart hte.hasFootBands x))) ∧
    (dartRegion F.isTransverse x ≠ dartRegion F.isTransverse (H.flipDart false t) →
      site.belowBridge ∉ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.slideStart hte.hasFootBands x)) ∧
      site.slidSystem.regionSet
          (dartRegion (site.slidFrame F).isTransverse (site.slideStart hte.hasFootBands x)) ⊆
        H.regionSet (dartRegion F.isTransverse x) ∧
      Disjoint (site.slidSystem.regionSet (dartRegion (site.slidFrame F).isTransverse
        (site.slideStart hte.hasFootBands x))) site.stripSet) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [(sameFace_slideStart_of_dartRegion_eq hte h hpoly hx
      (hx ▸ (dartRegion_ends h hpoly).2)).dartRegion_eq,
      show H.flipDart false t = SquareMap.betaEnd (M := F.toSquareMap) t (true, true) from rfl,
      slideStart_betaEnd hte h true true]
    exact belowBridge_mem_oldDart hte (hte.onEdge_betaEnd true true)
  · obtain ⟨z, hz, hzR, hzs⟩ := exists_mem_regionSet_slideStart hte h hpoly x
    have hnot : site.belowBridge ∉ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.slideStart hte.hasFootBands x)) := by
      intro hB
      rcases site.regionSet_subset_of_belowBridge_mem F hB (site.belowBridge_mem_regionSet
        hte.hasFootBands (hte.onEdge_betaEnd true true)) hz with (h' | h') | h'
      · exact hx (eq_of_mem_regionSet hzR h')
      · exact hzs h'
      · exact regionSet_subset_complement _ hzR (Or.inr (mem_iUnion.2 ⟨_, h'⟩))
    obtain ⟨h1, h2⟩ := site.regionSet_subset_of_belowBridge_notMem hnot hz hzR
    exact ⟨hnot, h1, h2.resolve_left fun hs => hzs (hs hz)⟩

/-! ### The two sides of the band -/

omit hte h hpoly [CompactSpace S] [T2Space S] in
theorem mem_stripSet_of_abs_lt {X Y : ℝ} (hX : |X| < site.width / 4) (h0 : 0 < Y) (h3 : Y < 3) :
    site.map (X, Y) ∈ site.stripSet := by
  refine ⟨_, ⟨⟨h0, h3⟩, fun ⟨hf, _, _⟩ => ?_⟩, rfl⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hX
  have := site.width_le
  rcases le_or_gt 0 X with hp | hn
  · rw [Int.fract_eq_self.2 ⟨hp, by linarith⟩] at hf
    linarith [hf.1]
  · rw [show Int.fract X = X + 1 from Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by simp⟩]
      at hf
    linarith [hf.2]

include hte h hpoly in
/-- The two sides of the band are different regions. -/
theorem dartRegion_oldDart_ne :
    dartRegion (site.slidFrame F).isTransverse (site.oldDart F t) ≠
      dartRegion (site.slidFrame F).isTransverse (site.oldDart F (F.edgeStep false t)) := by
  intro heq
  have hr := site.width_pos
  have hw := site.width_le
  obtain ⟨σ, X, y, hpar, hX, hy, hy1, hz, hseg⟩ :=
    exists_segment_of_onEdge hte (hte.onEdge_betaEnd true false)
  obtain ⟨σ', X', y', hpar', hX', hy', hy1', hz', hseg'⟩ :=
    exists_segment_of_onEdge hte (hte.onEdge_betaEnd false false)
  simp only [Bool.not_false, sgn_true, one_mul] at hy hy'
  obtain rfl : σ = true := by
    rw [show (SquareMap.betaEnd (M := F.toSquareMap) t (true, false)).2.val % 2 = t.2.val % 2
      from rfl, hte.mod_two_src] at hpar
    cases σ <;> simp at hpar ⊢
  obtain rfl : σ' = false := by
    have h1 := CurveFrame.edgeStep_mod_two (F := F) false t
    rw [show (SquareMap.betaEnd (M := F.toSquareMap) t (false, false)).2.val % 2 =
      (F.edgeStep false t).2.val % 2 from rfl] at hpar'
    have := hte.mod_two_src
    cases σ' <;> simp at hpar' ⊢
    omega
  replace hseg : ∀ Z ∈ uIcc X 1, site.map (Z, y) ∈ H.regionSet (dartRegion F.isTransverse t) :=
    hseg
  replace hseg' : ∀ Z ∈ uIcc X' 0, site.map (Z, y') ∈ H.regionSet (dartRegion F.isTransverse t) :=
    fun Z hZ => (CurveFrame.dartRegion_edgeStep false t) ▸ hseg' Z hZ
  replace hz : site.map (X, y) ∈ site.slidSystem.regionSet
      (dartRegion (site.slidFrame F).isTransverse (site.oldDart F t)) := hz
  replace hz' : site.map (X', y') ∈ site.slidSystem.regionSet
      (dartRegion (site.slidFrame F).isTransverse (site.oldDart F t)) := heq ▸ hz'
  obtain ⟨-, hsub, hdis⟩ := (regionSet_slideStart hte h hpoly t).2
    (dartRegion_ends h hpoly).2.symm
  rw [show site.slideStart hte.hasFootBands t = site.oldDart F t from
    slideStart_betaEnd hte h true false] at hsub hdis
  set c := site.width / 8 with hc
  set R' := site.slidSystem.regionSet
    (dartRegion (site.slidFrame F).isTransverse (site.oldDart F t))
  have hcol : ∀ q ∈ Ioo (-c) c ×ˢ Ioo (0 : ℝ) 3, site.map q ∈ site.stripSet := fun q hq =>
    mem_stripSet_of_abs_lt (abs_lt.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩) hq.2.1 hq.2.2
  have hdom : ∀ z w : ℝ, w < 1 → (z, w) ∈ bridgeDomain site.width := fun z w hw => Or.inl hw
  have hcoldom : ∀ q ∈ Icc (-c) c ×ˢ Icc (0 : ℝ) 3, q ∈ bridgeDomain site.width := fun q hq =>
    Or.inr (Or.inr ⟨0, by
      rw [Int.cast_zero, sub_zero, abs_lt]
      constructor <;> linarith [hq.1.1, hq.1.2]⟩)
  have hout : ∀ (Z w : ℝ), w < 1 → Z ∈ Icc c (1 - c) →
      site.map (Z, w) ∉ site.map '' (Ioo (-c) c ×ˢ Ioo (0 : ℝ) 3) := by
    rintro Z w hw hZ ⟨q, hq, he⟩
    obtain ⟨-, n, hn⟩ := site.injective_mod q (hcoldom q ⟨Ioo_subset_Icc_self hq.1,
      Ioo_subset_Icc_self hq.2⟩) _ (hdom Z w hw) he
    simp only at hn
    rcases lt_trichotomy n 0 with hn' | rfl | hn'
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      linarith [hZ.1, hq.1.2]
    · rw [Int.cast_zero, add_zero] at hn
      linarith [hZ.1, hq.1.2]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      linarith [hZ.2, hq.1.1]
  set T := R' ∪ (fun Z => site.map (Z, y)) '' Icc X (1 - c) ∪
    (fun Z => site.map (Z, y')) '' Icc c X'
  have hTc : IsPreconnected T := by
    refine IsPreconnected.union (site.map (X', y')) (Or.inl hz')
      ⟨X', right_mem_Icc.2 (by linarith [hX'.1]), rfl⟩ (IsPreconnected.union (site.map (X, y)) hz
        ⟨X, left_mem_Icc.2 (by linarith [hX.2]), rfl⟩ ?_ ?_) ?_
    · rw [show R' = connectedComponentIn site.slidSystem.complement (site.map (X, y)) from
        regionSet_eq_connectedComponentIn hz]
      exact isPreconnected_connectedComponentIn
    · exact isPreconnected_Icc.image _ (site.continuousOn_map.comp (by fun_prop) fun Z _ =>
        hdom Z y (by linarith [(abs_lt.1 hy1).2]))
    · exact isPreconnected_Icc.image _ (site.continuousOn_map.comp (by fun_prop) fun Z _ =>
        hdom Z y' (by linarith [(abs_lt.1 hy1').2]))
  have hTR : T ⊆ H.regionSet (dartRegion F.isTransverse t) \
      site.map '' (Ioo (-c) c ×ˢ Ioo (0 : ℝ) 3) := by
    rintro z ((hz0 | ⟨Z, hZ, rfl⟩) | ⟨Z, hZ, rfl⟩)
    · exact ⟨hsub hz0, fun ⟨q, hq, he⟩ => Set.disjoint_left.1 hdis hz0 (he ▸ hcol q hq)⟩
    · exact ⟨hseg Z (Icc_subset_uIcc ⟨hZ.1, by linarith [hZ.2]⟩),
        hout Z y (by linarith [(abs_lt.1 hy1).2]) ⟨by linarith [hZ.1, hX.1], hZ.2⟩⟩
    · exact ⟨hseg' Z (Icc_subset_uIcc' ⟨by linarith [hZ.1], hZ.2⟩),
        hout Z y' (by linarith [(abs_lt.1 hy1').2]) ⟨hZ.1, by linarith [hZ.2, hX'.2]⟩⟩
  refine not_mem_both_of_column (hpoly.isDisc (dartRegion F.isTransverse t))
    (g := site.map) (a := 0) (b := 3) (show 0 < c by linarith)
    (site.continuousOn_map.mono hcoldom) ?_ ?_ ?_ ?_
    (y := y) (y' := y') ⟨hy, by linarith [(abs_lt.1 hy1).2]⟩
    ⟨hy', by linarith [(abs_lt.1 hy1').2]⟩ hTc hTR (And.intro ?_ ?_)
  · intro p hp q hq he
    have hwin : ∀ r ∈ Icc (-c) c ×ˢ Icc (0 : ℝ) 3,
        r ∈ bridgeDomain site.width ∩ {r | |r.1 - 0| < 1 / 2} := fun r hr' => ⟨hcoldom r hr', by
      show |r.1 - 0| < 1 / 2
      rw [sub_zero, abs_lt]
      constructor <;> linarith [hr'.1.1, hr'.1.2]⟩
    exact site.injOn_window 0 (hwin p hp) (hwin q hq) he
  · have hC : IsPreconnected (site.map '' (Icc (-c) c ×ˢ Ioo (0 : ℝ) 3)) :=
      (isPreconnected_Icc.prod isPreconnected_Ioo).image _ (site.continuousOn_map.mono fun q hq =>
        hcoldom q ⟨hq.1, Ioo_subset_Icc_self hq.2⟩)
    have hCH : site.map '' (Icc (-c) c ×ˢ Ioo (0 : ℝ) 3) ⊆ H.complement := by
      rintro _ ⟨q, hq, rfl⟩ (hα | hβ)
      · exact site.alpha_notMem_column (hcoldom q ⟨hq.1, Ioo_subset_Icc_self hq.2⟩) (n := 0)
          (by rw [Int.cast_zero, sub_zero, abs_lt]; constructor <;> linarith [hq.1.1, hq.1.2]) hα
      · rcases (site.beta_iff q (hcoldom q ⟨hq.1, Ioo_subset_Icc_self hq.2⟩)).1 hβ with h' | h' <;>
          linarith [hq.2.1, hq.2.2]
    refine subset_regionSet_of_isPreconnected hC hCH
      ⟨(0, y), ⟨⟨by linarith, by linarith⟩, hy, by linarith [(abs_lt.1 hy1).2]⟩, rfl⟩ ?_
    have e := site.map_add_int 0 y 1
    simp only [Int.cast_one, zero_add] at e
    exact e ▸ hseg 1 right_mem_uIcc
  · intro Z hZ
    constructor <;> intro hm <;> refine regionSet_subset_complement _ hm (Or.inr ?_)
    exacts [mem_iUnion.2 ⟨_, site.map_mem_beta_src⟩, mem_iUnion.2 ⟨_, site.map_mem_beta_over⟩]
  · exact site.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun q hq =>
      hcoldom q ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  · refine Or.inl (Or.inr ⟨1 - c, right_mem_Icc.2 (by linarith [hX.2]), ?_⟩)
    have e := site.map_add_int (-c) y 1
    rw [Int.cast_one, neg_add_eq_sub] at e
    exact e
  · exact Or.inr ⟨c, left_mem_Icc.2 (by linarith [hX'.1]), rfl⟩

/-! ### The strips -/

omit h hpoly [CompactSpace S] in
include hte in
/-- A strip is a region within the strips, holding the two ends of one edge below the circle slid
over. -/
theorem regionSet_strip {x : H.Dart} (hx : site.IsBelow F x) (h1 : x ≠ e)
    (h2 : x ≠ F.edgeStep false e) :
    site.slidSystem.regionSet (dartRegion (site.slidFrame F).isTransverse (site.oldDart F x)) ⊆
        site.stripSet ∧
      site.belowBridge ∉ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.oldDart F x)) ∧
      ∀ y, site.IsBelow F y →
        dartRegion (site.slidFrame F).isTransverse (site.oldDart F y) =
            dartRegion (site.slidFrame F).isTransverse (site.oldDart F x) →
          y = x ∨ y = F.edgeStep false x := by
  have hf := hte.hasFootBands
  have hr := site.width_pos
  have hlr : site.over ≠ site.src := site.src_ne_over.symm
  -- points of the slid region of a dart below, above the parallel, over times of its edge
  have hpt : ∀ y, site.IsBelow F y → ∃ X Y, Y ∈ Ioo (5 / 2 : ℝ) 3 ∧
      F.OnEdge false site.over X false y ∧ site.map (X, Y) ∈ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.oldDart F y)) := by
    intro y hy
    obtain ⟨a, σ, -, hd⟩ := site.exists_dartAt_over F hf hy
    obtain ⟨u, ⟨hu, hon⟩, hpos⟩ := (((CurveFrame.tendsto_sgn_mul σ).eventually
      ((site.eventually_band_mem_regionSet_oldDart hlr hd).and hd.eventually_onEdge)).and
        (CurveFrame.eventually_sgn_mul_pos σ)).exists
    obtain ⟨w, ⟨-, hw⟩, (hw0 : 0 < w)⟩ := ((hu hpos).and self_mem_nhdsWithin).exists
    rw [show F.band false site.over = site.levelBand (footHeight true) from hf true] at hw
    refine ⟨_, _, ?_, hon hpos, hw⟩
    have hneg := strictMono_squeezeLine (w := 1 / 2) (by norm_num)
      (show sgn false * w < 0 by simpa using hw0)
    rw [squeezeLine_zero] at hneg
    have := (abs_lt.1 (abs_squeezeLine_lt (w := 1 / 2) (by norm_num) (sgn false * w))).1
    constructor <;> show _ < _ <;> simp only [footHeight, cond_true] <;> linarith
  obtain ⟨X, Y, hY, hX, hmem⟩ := hpt x hx
  have hne : (F.times false site.over).Nonempty := by
    obtain ⟨-, s, σ, -, -, hs⟩ := hte.onEdge_over
    exact ⟨s, hs.mem_times⟩
  obtain ⟨a, ha, hax, hfa⟩ := F.exists_next hne X false
  obtain ⟨b, hb, hbx, hfb⟩ := F.exists_next hne X true
  simp only [sgn_false, sgn_true, one_mul, neg_mul] at hax hbx
  have hXn : X ∉ F.times false site.over := hX.1
  have hfree : ∀ z ∈ Ioo a b, z ∉ F.times false site.over := by
    intro z hz
    rcases lt_trichotomy z X with h' | rfl | h'
    · exact hfa z (by simp; linarith) (by simp; linarith [hz.1])
    · exact hXn
    · exact hfb z (by simp; linarith) (by simp; linarith [hz.2])
  have hint : ∀ (n : ℤ), (n : ℝ) ∉ Ioo a b := by
    intro n hn
    have hon := (hX.congr fun z hz => hfree z ?_).add_int (u := (n : ℝ)) (-n)
    · rw [Int.cast_neg, add_neg_cancel] at hon
      rcases hte.onEdge_over.eq_or_eq_edgeStep hon with he | he
      exacts [h1 he, h2 he]
    · rcases le_total X n with hl | hl
      · rw [uIcc_of_le hl] at hz
        exact ⟨by linarith [hz.1], by linarith [hz.2, hn.2]⟩
      · rw [uIcc_of_ge hl] at hz
        exact ⟨by linarith [hz.1, hn.1], by linarith [hz.2]⟩
  have hαa := (site.mem_times_foot hf true a).1 ha
  have hαb := (site.mem_times_foot hf true b).1 hb
  have hwide : ∀ Z ∈ Icc a b, ∀ n : ℤ, site.width / 2 ≤ |Z - n| := by
    intro Z hZ n
    have hn := hint n
    simp only [mem_Ioo, not_and_or, not_lt] at hn
    rcases hn with hn | hn
    · have := site.width_le_of_mem_alpha hαa n
      rw [abs_of_nonneg (by linarith)] at this
      exact le_trans (by linarith [hZ.1]) (le_abs_self _)
    · have := site.width_le_of_mem_alpha hαb n
      rw [abs_of_nonpos (by linarith)] at this
      exact le_trans (by linarith [hZ.2]) (neg_le_abs _)
  set Q := Ioo a b ×ˢ Ioo (5 / 2 : ℝ) 3
  set Q' := Icc a b ×ˢ Icc (5 / 2 : ℝ) 3
  have hQd : Q' ⊆ bridgeDomain site.width := fun q hq =>
    Or.inr (Or.inl (by linarith [hq.2.1]))
  set R' := site.slidSystem.regionSet
    (dartRegion (site.slidFrame F).isTransverse (site.oldDart F x))
  have hR : R' ⊆ site.map '' Q := by
    refine IsPreconnected.subset_left_of_subset_union
      (site.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun q hq =>
        hQd ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩)
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (site.continuousOn_map.mono hQd)).isClosed.isOpen_compl
      (Set.disjoint_left.2 fun z hz hz' =>
        hz' (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hz))
      (fun z hz => (em (z ∈ site.map '' Q')).imp (fun ⟨q, hq, he⟩ => ?_) id)
      ⟨_, hmem, (X, Y), ⟨⟨by linarith, by linarith⟩, hY⟩, rfl⟩
      (by rw [show R' = _ from regionSet_eq_connectedComponentIn hmem]
          exact isPreconnected_connectedComponentIn)
    obtain ⟨hzα, hzL, hzβ⟩ := site.mem_complement_slidSystem.1 (regionSet_subset_complement _ hz)
    subst he
    obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hq
    have hcor : ∀ p, site.map (p, 3) ∈ H.alphaUnion → q.1 = p → False := fun p hp hqp => by
      refine hzα ((site.alpha_iff q (hQd ⟨⟨hq1, hq2⟩, hq3, hq4⟩)).2 (Or.inr ⟨by linarith, ?_⟩))
      rwa [hqp]
    refine ⟨q, ⟨⟨lt_of_le_of_ne hq1 fun e => hcor a hαa e.symm,
      lt_of_le_of_ne hq2 fun e => hcor b hαb e⟩, lt_of_le_of_ne hq3 fun e => ?_,
      lt_of_le_of_ne hq4 fun e => ?_⟩, rfl⟩
    · refine hzL ?_
      rw [show q = (q.1, 5 / 2) from Prod.ext rfl e.symm]
      exact (site.mem_slidCircle_iff_of_forall (Or.inr (Or.inl (by norm_num)))
        (hwide q.1 ⟨hq1, hq2⟩)).2 (Or.inr rfl)
    · refine hzβ site.over hlr ?_
      rw [show q = (q.1, 3) from Prod.ext rfl e]
      exact site.map_mem_beta_over
  refine ⟨hR.trans (image_mono fun q hq => ⟨⟨by linarith [hq.2.1], hq.2.2⟩, fun hc => ?_⟩),
    fun hB => ?_, fun y hy hyx => ?_⟩
  · linarith [hq.2.1, hc.2.2, (loopHigh_mem_Icc hr q.1).2]
  · obtain ⟨q, hq, he⟩ := hR hB
    obtain ⟨h', -⟩ := site.injective_mod q (hQd ⟨Ioo_subset_Icc_self hq.1,
      Ioo_subset_Icc_self hq.2⟩) (0, -(1 / 4)) (Or.inl (by norm_num)) he
    linarith [hq.2.1, show q.2 = -(1 / 4) from h']
  · obtain ⟨X', Y', hY', hX', hmem'⟩ := hpt y hy
    rw [hyx] at hmem'
    obtain ⟨q, hq, he⟩ := hR hmem'
    obtain ⟨-, n, hn⟩ := site.injective_mod q (hQd ⟨Ioo_subset_Icc_self hq.1,
      Ioo_subset_Icc_self hq.2⟩) (X', Y') (Or.inr (Or.inl (by linarith [hY'.1]))) he
    simp only at hn
    refine hX.eq_or_eq_edgeStep ((hX'.add_int (-n)).congr fun z hz => hfree z ?_)
    have hq1 := hq.1
    rw [show X' + ((-n : ℤ) : ℝ) = q.1 by push_cast; linarith] at hz
    rcases le_total q.1 X with hl | hl
    · rw [uIcc_of_le hl] at hz
      exact ⟨by linarith [hz.1, hq1.1], by linarith [hz.2]⟩
    · rw [uIcc_of_ge hl] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2, hq1.2]⟩

omit hpoly [CompactSpace S] in
include hte h in
/-- Each dart is in the face of a start of a shortened edge or in a strip. -/
theorem exists_sameFace (D : site.slidSystem.Dart) :
    (∃ x, (site.slidFrame F).SameFace D (site.slideStart hte.hasFootBands x)) ∨
      ∃ x, site.IsBelow F x ∧ x ≠ e ∧ x ≠ F.edgeStep false e ∧
        (site.slidFrame F).SameFace D (site.oldDart F x) := by
  obtain ⟨X, rfl⟩ := (site.slideEquiv hte).surjective D
  have hcase : ∀ x : H.Dart, site.IsBelow F x →
      (∃ z, (site.slidFrame F).SameFace (site.oldDart F x)
        (site.slideStart hte.hasFootBands z)) ∨
      ∃ z, site.IsBelow F z ∧ z ≠ e ∧ z ≠ F.edgeStep false e ∧
        (site.slidFrame F).SameFace (site.oldDart F x) (site.oldDart F z) := by
    intro x hx
    have hs : site.slideStart hte.hasFootBands (H.flipDart false t) =
        site.oldDart F (H.flipDart false t) := slideStart_betaEnd hte h true true
    by_cases h1 : x = e
    · refine Or.inl ⟨H.flipDart false t, ?_⟩
      rw [hs, h1]
      exact (sameFace_band hte h).2.1
    by_cases h2 : x = F.edgeStep false e
    · refine Or.inl ⟨H.flipDart false t, ?_⟩
      rw [hs, h2]
      exact (sameFace_band hte h).2.2
    exact Or.inr ⟨x, hx, h1, h2, Relation.EqvGen.refl _⟩
  rcases X with x | ⟨⟨x, hx⟩, _ | _⟩
  · by_cases hb : site.IsBelow F x
    · exact hcase x hb
    · refine Or.inl ⟨x, ?_⟩
      rw [slideStart, dif_neg hb]
      exact Relation.EqvGen.refl _
  · refine Or.inl ⟨x, ?_⟩
    rw [slideStart, dif_pos ((mem_side_iff hte).1 hx)]
    exact Relation.EqvGen.refl _
  · have h1 := (sameFace_slideEquiv hte h (.inl x)).1
    rw [SquareMap.slide_sA_inl h hx] at h1
    rcases hcase x ((mem_side_iff hte).1 hx) with ⟨z, hz⟩ | ⟨z, hz1, hz2, hz3, hz⟩
    exacts [Or.inl ⟨z, h1.symm.trans hz⟩, Or.inr ⟨z, hz1, hz2, hz3, h1.symm.trans hz⟩]

include hte h hpoly in
/-- After the slide the darts of one region are one face. -/
theorem sameFace_of_dartRegion_eq {D D' : site.slidSystem.Dart}
    (hDD : dartRegion (site.slidFrame F).isTransverse D =
      dartRegion (site.slidFrame F).isTransverse D') :
    (site.slidFrame F).SameFace D D' := by
  set G := site.slidFrame F
  have hf := hte.hasFootBands
  have hmix : ∀ x y, site.IsBelow F y → y ≠ e → y ≠ F.edgeStep false e →
      dartRegion G.isTransverse (site.slideStart hf x) ≠
        dartRegion G.isTransverse (site.oldDart F y) := by
    intro x y hy hy1 hy2 heq
    obtain ⟨hs, hB, -⟩ := regionSet_strip hte hy hy1 hy2
    rw [← heq] at hs hB
    obtain ⟨z, hz, -, hzs⟩ := exists_mem_regionSet_slideStart hte h hpoly x
    exact hzs (hs hz)
  rcases exists_sameFace hte h D with ⟨x, hx⟩ | ⟨x, hx0, hx1, hx2, hx⟩ <;>
    rcases exists_sameFace hte h D' with ⟨y, hy⟩ | ⟨y, hy0, hy1, hy2, hy⟩ <;>
    refine hx.trans (CurveFrame.SameFace.trans ?_ hy.symm) <;>
    rw [hx.dartRegion_eq, hy.dartRegion_eq] at hDD
  · obtain ⟨hend, hne⟩ := dartRegion_ends h hpoly
    by_cases hxr : dartRegion F.isTransverse x = dartRegion F.isTransverse (H.flipDart false t)
    · refine sameFace_slideStart_of_dartRegion_eq hte h hpoly ?_ (hxr ▸ hne)
      by_contra hc
      exact ((regionSet_slideStart hte h hpoly y).2 (fun e => hc (hxr.trans e.symm))).1
        (hDD ▸ (regionSet_slideStart hte h hpoly x).1 hxr)
    obtain ⟨z, hz, hzR, -⟩ := exists_mem_regionSet_slideStart hte h hpoly x
    have hyr : dartRegion F.isTransverse y ≠ dartRegion F.isTransverse (H.flipDart false t) :=
      fun he => ((regionSet_slideStart hte h hpoly x).2 hxr).1
        (hDD ▸ (regionSet_slideStart hte h hpoly y).1 he)
    have hxy : dartRegion F.isTransverse x = dartRegion F.isTransverse y :=
      eq_of_mem_regionSet hzR (((regionSet_slideStart hte h hpoly y).2 hyr).2.1 (hDD ▸ hz))
    by_cases hxt : dartRegion F.isTransverse x = dartRegion F.isTransverse t
    · obtain ⟨b, hb⟩ := sameFace_slideStart_cases hte h hpoly hxt
      obtain ⟨b', hb'⟩ := sameFace_slideStart_cases hte h hpoly (hxy ▸ hxt)
      by_cases hbb : b = b'
      · exact hb.trans (hbb ▸ hb'.symm)
      · rw [hb.dartRegion_eq, hb'.dartRegion_eq] at hDD
        cases b <;> cases b' <;> simp at hbb
        exacts [absurd hDD.symm (dartRegion_oldDart_ne hte h hpoly),
          absurd hDD (dartRegion_oldDart_ne hte h hpoly)]
    · exact sameFace_slideStart_of_dartRegion_eq hte h hpoly hxy hxt
  · exact absurd hDD (hmix x y hy0 hy1 hy2)
  · exact absurd hDD.symm (hmix y x hx0 hx1 hx2)
  · rcases (regionSet_strip hte hx0 hx1 hx2).2.2 y hy0 hDD.symm with rfl | rfl
    · exact Relation.EqvGen.refl _
    · have := CurveFrame.sameFace_edgeStep (F := G) false (site.oldDart F x)
      have hl : (F.sideOf false x).1 ≠ site.src := by
        rw [hx0.fst_eq]; exact site.src_ne_over.symm
      rwa [site.edgeStep_false_oldDart F hl] at this

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
