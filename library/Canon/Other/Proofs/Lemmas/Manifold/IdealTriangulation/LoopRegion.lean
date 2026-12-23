import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.ChordOrbit
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLift
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.PieceFiniteness

/-!
# Regions bounded by developed loops

A lift of an interior arc on developed sheets whose two cusps have one position develops to a
Jordan curve touching the circle only there. Its region lies in the open disc and contains only
finitely many developed lifts of any interior point: outside finitely many sheets a straight
triangle reaches another cusp without meeting the curve.

## Main results

* `Canon.IdealTriangulation.exists_isLoopRegion`
* `Canon.IdealTriangulation.IsLoopRegion.finite_lifts`
-/

noncomputable section

open scoped Manifold Topology
open Set Filter Metric

namespace Canon.IdealTriangulation

open ModularWord FareyCusp

variable {S : MarkedSurface} (T : IdealTriangulation S) [TopologicalSpace ModularWord]
  [DiscreteTopology ModularWord]

/-- `Ω` is the bounded region of the developed path `L` closed up at the position of `P`. -/
structure IsLoopRegion (P : FareyCusp) (L : ℝ → T.CrossingSpace T.fareyCocycle) (Ω : Set ℂ) :
    Prop where
  isOpen : IsOpen Ω
  isPreconnected : IsPreconnected Ω
  isBounded : Bornology.IsBounded Ω
  frontier_eq : frontier Ω =
    insert (circlePoint P) ((fun s => devMap T.fareyPos 0 (L s)) '' Ioo 0 1)

variable {T} {d : Fin T.numFaces × Fin 3} {a : IdealArc S}
  {L : ℝ → T.CrossingSpace T.fareyCocycle} {c c' : T.Cusp T.fareyCocycle} {Ω : Set ℂ}
  {P : FareyCusp}

/-- The developed path lies in the open disc. -/
lemma devMap_mem_ball_of_mem_devDomain {e₀ : ℝ} {e : T.CrossingSpace T.fareyCocycle}
    (he : e ∈ devDomain (T.IsNode d)) : devMap T.fareyPos e₀ e ∈ ball (0 : ℂ) 1 := by
  obtain ⟨f, z, b, hp, hN⟩ := he
  obtain ⟨p, hpar⟩ := T.exists_isUnfoldedNode d hN
  exact (T.isStraightTiling_fareyPos d p).devMap_mem_ball ⟨f, z, b, hp, hpar⟩

/-- A connected set off the curve which meets the region lies in it. -/
lemma IsLoopRegion.subset (h : T.IsLoopRegion P L Ω) {X : Set ℂ} (hX : IsPreconnected X)
    (hd : Disjoint X (frontier Ω)) (hne : (X ∩ Ω).Nonempty) : X ⊆ Ω := by
  refine hX.subset_left_of_subset_union (v := (closure Ω)ᶜ) h.isOpen
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
    (fun x hx => ?_) hne
  by_contra hn
  simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
  exact disjoint_left.1 hd hx (h.isOpen.frontier_eq.symm ▸ ⟨hn.2, hn.1⟩)

/-- Of the circle the closed region contains at most the position of `P`. -/
lemma IsLoopRegion.eq_of_mem_closure (h : T.IsLoopRegion P L Ω)
    (hball : ∀ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d)) {x : ℂ} (hx : x ∈ closure Ω)
    (h1 : 1 ≤ ‖x‖) : x = circlePoint P := by
  have hfr : ∀ y ∈ frontier Ω, ‖y‖ < 1 ∨ y = circlePoint P := by
    rw [h.frontier_eq]
    rintro y (rfl | ⟨s, hs, rfl⟩)
    exacts [.inr rfl, .inl (mem_ball_zero_iff.1 (devMap_mem_ball_of_mem_devDomain (hball s hs)))]
  by_contra hne
  -- the ray from `x` outwards leaves every bounded set
  have hxΩ : x ∈ Ω := by
    by_contra hn
    exact (hfr x (h.isOpen.frontier_eq.symm ▸ ⟨hx, hn⟩)).elim (fun h' => by linarith) hne
  have hray : IsPreconnected ((fun r : ℝ => r • x) '' Ici 1) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have hd : Disjoint ((fun r : ℝ => r • x) '' Ici 1) (frontier Ω) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩ hf
    have hr' : (1 : ℝ) ≤ r := hr
    have hnorm : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    rcases hfr _ hf with h' | h'
    · nlinarith
    · have := norm_circlePoint P
      rw [← h', hnorm] at this
      obtain rfl : r = 1 := by nlinarith
      exact hne (by simpa using h')
  have hsub := h.subset hray hd ⟨x, ⟨1, mem_Ici.2 le_rfl, one_smul ℝ x⟩, hxΩ⟩
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall 0
  have := hR (hsub ⟨max 1 (R + 1), mem_Ici.2 (le_max_left 1 _), rfl⟩)
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at this
  nlinarith [le_max_left (1 : ℝ) (R + 1), le_max_right (1 : ℝ) (R + 1)]

/-- **Region of a loop**: a developed lift of an interior arc with one chord end at both sides
bounds a region. -/
theorem exists_isLoopRegion (h : T.LiftJoins T.fareyCocycle a L c c') (ha : a.IsInterior)
    (hN : ∀ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d))
    (hc : T.cuspFarey c' = T.cuspFarey c) : ∃ Ω, T.IsLoopRegion (T.cuspFarey c) L Ω := by
  obtain ⟨u, huc, hu₀, hu₁, hub, huI⟩ := T.exists_devPath d h hN
  rw [hc] at hu₁
  have hinj : InjOn u (Ico 0 1) := by
    have hint : ∀ s ∈ Ioo (0 : ℝ) 1, u s ≠ u 0 := fun s hs e => by
      have := hub hs
      rw [e, hu₀, mem_ball_zero_iff, norm_circlePoint] at this
      exact lt_irrefl _ this
    intro s hs t ht he
    rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
    · rfl
    · exact absurd he.symm (hint t ⟨ht0, ht.2⟩)
    · exact absurd he (hint s ⟨hs0, hs.2⟩)
    · rw [huI s ⟨hs0, hs.2⟩, huI t ⟨ht0, ht.2⟩] at he
      have hL : L s = L t := T.eq_of_devMap_eq d (hN s ⟨hs0, hs.2⟩) (hN t ⟨ht0, ht.2⟩)
        ((h.2.1 s ⟨hs0, hs.2⟩).symm ▸ ha (mem_image_of_mem _ (show s ∈ Ioo (0 : ℝ) 1 from
          ⟨hs0, hs.2⟩))) he
      exact a.injOn ⟨hs0, hs.2⟩ ⟨ht0, ht.2⟩
        ((h.2.1 s ⟨hs0, hs.2⟩).symm.trans (hL ▸ h.2.1 t ⟨ht0, ht.2⟩))
  -- the two halves of the curve
  let p : ℝ → ℂ := fun s => u (s / 2)
  let q : ℝ → ℂ := fun s => u ((1 + s) / 2)
  have hpq : p 1 = q 0 := by norm_num [p, q]
  have hqp : q 1 = p 0 := by norm_num [p, q, hu₁, hu₀]
  have hm₁ : MapsTo (fun s : ℝ => s / 2) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hm₂ : MapsTo (fun s : ℝ => (1 + s) / 2) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hpc : ContinuousOn p (Icc 0 1) := huc.comp (by fun_prop) hm₁
  have hqc : ContinuousOn q (Icc 0 1) := huc.comp (by fun_prop) hm₂
  have hpi : InjOn p (Icc 0 1) := fun s hs t ht e => by
    have := hinj (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s / 2 ∈ Ico (0 : ℝ) 1)
      (⟨by linarith [ht.1], by linarith [ht.2]⟩ : t / 2 ∈ Ico (0 : ℝ) 1) e
    linarith
  have hends : ∀ s ∈ Icc (0 : ℝ) 1, 0 < s → u s = u 1 → s = 1 := fun s hs h0 e => by
    by_contra hne
    rw [hu₁, ← hu₀] at e
    have := hinj (⟨hs.1, lt_of_le_of_ne hs.2 hne⟩ : s ∈ Ico (0 : ℝ) 1)
      (left_mem_Ico.2 zero_lt_one) e
    linarith
  have hqi : InjOn q (Icc 0 1) := by
    intro s hs t ht e
    have e' : u ((1 + s) / 2) = u ((1 + t) / 2) := e
    rcases hs.2.eq_or_lt with rfl | hs'
    · norm_num at e'
      have := hends _ (hm₂ ht) (by linarith [ht.1]) e'.symm
      linarith
    · rcases ht.2.eq_or_lt with rfl | ht'
      · norm_num at e'
        have := hends _ (hm₂ hs) (by linarith [hs.1]) e'
        linarith
      · have := hinj (⟨by linarith [hs.1], by linarith⟩ : (1 + s) / 2 ∈ Ico (0 : ℝ) 1)
          (⟨by linarith [ht.1], by linarith⟩ : (1 + t) / 2 ∈ Ico (0 : ℝ) 1) e'
        linarith
  have hsep : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, q s ≠ p t := fun s hs t ht e => by
    have := hinj (⟨by linarith [hs.1], by linarith [hs.2]⟩ : (1 + s) / 2 ∈ Ico (0 : ℝ) 1)
      (⟨by linarith [ht.1], by linarith [ht.2]⟩ : t / 2 ∈ Ico (0 : ℝ) 1) e
    linarith [hs.1, ht.2]
  obtain ⟨F, hFc, -, -, ho, hb, -, hfr⟩ := exists_jordan_disc
    (continuous_joinCurve hpq hqp hpc hqc) (injective_joinCurve hpq hqp hpi hqi hsep)
  refine ⟨F '' ball 0 1, ho,
    (convex_ball 0 1).isPreconnected.image _ (hFc.mono ball_subset_closedBall), hb, ?_⟩
  rw [hfr, range_joinCurve hpq hqp]
  ext x
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hm₁ hs) with e | e | e
      · exact .inl (by simp [p, show s / 2 = 0 from e, hu₀])
      · exact absurd (show s / 2 = 1 from e) (by linarith [hs.2])
      · exact .inr ⟨_, e, (huI _ e).symm⟩
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hm₂ hs) with e | e | e
      · exact absurd (show (1 + s) / 2 = 0 from e) (by linarith [hs.1])
      · exact .inl (by simp [q, show (1 + s) / 2 = 1 from e, hu₁])
      · exact .inr ⟨_, e, (huI _ e).symm⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact .inl ⟨0, left_mem_Icc.2 zero_le_one, by simp [p, hu₀]⟩
    · show devMap T.fareyPos 0 (L s) ∈ _
      rw [← huI s hs]
      rcases le_total s (1 / 2) with h' | h'
      · exact .inl ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, by simp [p]⟩
      · exact .inr ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, by simp [q]⟩

/-- Every point of a face other than a corner has a piece over it on every sheet. -/
lemma exists_inPiece_sheet (f : Fin T.numFaces) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ truncatedTriangle) (b : ModularWord) :
    ∃ e : T.CrossingSpace T.fareyCocycle, InPiece e f y b := by
  set x : S.punctured := ⟨T.face f y, T.face_notMem_marked_of_truncated f hy⟩
  rcases mem_stdTriangle_cases hy.1 with hi | ⟨k, hk⟩ | ⟨n, rfl⟩
  · have hx : x ∈ T.chartSet (.inl f) := show T.face f y ∈ T.openFace f from ⟨y, hi, rfl⟩
    exact ⟨_, hy.1, (congrArg Subtype.val (T.crossingProj_sheetPoint _ hx b)).symm,
      .inl ⟨hi, T.sheet_sheetPoint _ hx b⟩⟩
  · have hx : x ∈ T.chartSet (.inr (T.side f k)) := Or.inl ((T.face_side f k).mapsTo hk)
    exact ⟨_, hy.1,
      (congrArg Subtype.val (T.crossingProj_sheetPoint _ hx (T.fareyCocycle f k b))).symm,
      .inr ⟨k, hk, T.sheet_sheetPoint _ hx _⟩⟩
  · exact absurd ⟨n, rfl⟩ hy.2

/-- **Finiteness in a loop**: the region of a loop contains only finitely many developed lifts of
an interior point. -/
theorem IsLoopRegion.finite_lifts (hΩ : T.IsLoopRegion (T.cuspFarey c) L Ω)
    (h : T.LiftJoins T.fareyCocycle a L c c') (ha : a.IsInterior)
    (hN : ∀ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d))
    (hc : T.cuspFarey c' = T.cuspFarey c) {x : S.carrier} (hx : x ∈ S.interior)
    (hxm : x ∉ S.marked) :
    {e | e ∈ devDomain (T.IsNode d) ∧ (T.crossingProj T.fareyCocycle e).1 = x ∧
      devMap T.fareyPos 0 e ∈ Ω}.Finite := by
  obtain ⟨f, z, hz, hzx⟩ := (T.mem_marked_or_exists_face x).resolve_left hxm
  have hzX : z ∈ truncatedTriangle := ⟨hz, by
    rintro ⟨n, rfl⟩
    exact hxm (hzx ▸ T.face_vertex_mem_marked f n)⟩
  have hdepth := T.isSmallDepth_depth
  -- a depth beyond which `z` is in no corner
  obtain ⟨δ, hδ₀, hδd, hδz⟩ :
      ∃ δ, 0 < δ ∧ δ ≤ T.depth ∧ ∀ n, stdTriangleCoord n z ≤ 1 - δ := by
    have hlt : ∀ n, stdTriangleCoord n z < 1 := fun n => by
      by_contra hge
      refine hzX.2 ⟨n, (eq_of_stdTriangleCoord_eq fun i => ?_).symm⟩
      have h := mem_stdTriangle_iff_coord.1 hz
      have := h 0; have := h 1; have := h 2
      have := sum_stdTriangleCoord z
      rw [stdTriangleCoord_vertex]
      fin_cases i <;> fin_cases n <;> simp at hge ⊢ <;> linarith
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ n, stdTriangleCoord n z ≤ 1 - δ :=
      eventually_all.2 fun n => mem_of_superset (Ioo_mem_nhdsGT (sub_pos.2 (hlt n)))
        fun δ (hδ : δ ∈ Ioo (0 : ℝ) _) => show _ ≤ 1 - δ by linarith [hδ.2]
    obtain ⟨δ, hδ, hδ'⟩ := (hev.and (Ioo_mem_nhdsGT hdepth.1)).exists
    exact ⟨δ, hδ'.1, hδ'.2.le, hδ⟩
  -- near the ends the path is in corners of its cusps
  have hend : ∀ {l : Filter ℝ} {v : S.carrier} {e : T.Cusp T.fareyCocycle}, v ∈ S.marked →
      Tendsto a l (𝓝 v) → (∀ᶠ s in l, s ∈ Ioo (0 : ℝ) 1) →
      (∀ᶠ s in l, T.HasCusp T.fareyCocycle (L s) e) →
      ∀ᶠ s in l, ∀ g y b, InPiece (L s) g y b →
        ∃ n, corner b n = T.cuspFarey e ∧ 1 - δ < stdTriangleCoord n y := by
    intro l v e hv hlim hI hcusp
    filter_upwards [hlim.eventually ((T.isOpen_cuspNhd δ v).mem_nhds (T.mem_cuspNhd hδ₀ hv)),
      hI, hcusp] with s hs hsI hsc g y b hp
    obtain ⟨hy, hyx, hys⟩ := hp
    obtain ⟨n, -, hn⟩ := exists_corner_of_mem_cuspNhd hy
      (by rw [hyx, h.2.1 s hsI]; exact hs)
    refine ⟨n, ?_, hn⟩
    have hin : T.InCorner T.fareyCocycle T.depth (L s) ((g, n), b) :=
      ⟨y, hyx, (sub_le_sub_left hδd 1).trans_lt hn, hys⟩
    rw [← cusp_unique ⟨_, hin, rfl⟩ hsc]
    rfl
  obtain ⟨r, hr, hr₀⟩ : ∃ r > 0, ∀ s ∈ Ioo (0 : ℝ) r, ∀ g y b, InPiece (L s) g y b →
      ∃ n, corner b n = T.cuspFarey c ∧ 1 - δ < stdTriangleCoord n y :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (hend a.zero_mem
      ((a.continuousOn 0 (left_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩)) (Ioo_mem_nhdsGT zero_lt_one) h.2.2.1)
  obtain ⟨r', hr', hr₁⟩ : ∃ r' < 1, ∀ s ∈ Ioo r' (1 : ℝ), ∀ g y b, InPiece (L s) g y b →
      ∃ n, corner b n = T.cuspFarey c' ∧ 1 - δ < stdTriangleCoord n y :=
    mem_nhdsLT_iff_exists_Ioo_subset.1 (hend a.one_mem
      ((a.continuousOn 1 (right_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT_of_mem ⟨zero_lt_one, le_rfl⟩)) (Ioo_mem_nhdsLT zero_lt_one) h.2.2.2)
  set K := Icc (r / 2) ((r' + 1) / 2) ∩ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.inter_right isClosed_Icc
  have hKI : K ⊆ Ioo 0 1 := fun s hs =>
    ⟨lt_of_lt_of_le (by linarith [show (0 : ℝ) < r from hr]) hs.1.1, by linarith [hs.1.2]⟩
  refine ((finite_sheets_of_isCompact hK (h.1.mono hKI)).biUnion fun b _ =>
    (show {e : T.CrossingSpace T.fareyCocycle | e ∈ devDomain (T.IsNode d) ∧
        (T.crossingProj T.fareyCocycle e).1 = x ∧ InPiece e f z b}.Subsingleton from
      fun e he e' he' => T.eq_of_devMap_eq (e₀ := 0) d he.1 he'.1 (he.2.1.symm ▸ hx)
        (by rw [devMap_eq he.2.2, devMap_eq he'.2.2])).finite).subset ?_
  rintro e ⟨he, hex, heΩ⟩
  obtain ⟨b, hp⟩ := exists_inPiece_of_face_eq (e := e) hz (hzx.trans hex.symm)
  refine mem_biUnion ?_ ⟨he, hex, hp⟩
  have hN' := T.isNode_of_inPiece d he hp
  -- the part of the triangle away from the cusp of the loop
  set X := {y | y ∈ stdTriangle ∧
    ∀ n, corner b n = T.cuspFarey c → stdTriangleCoord n y ≤ 1 - δ}
  have hXc : Convex ℝ X := by
    rintro y ⟨hy, hy'⟩ w ⟨hw, hw'⟩ α β hα hβ hab
    refine ⟨convex_stdTriangle hy hw hα hβ hab, fun n hn => ?_⟩
    have e₁ : stdTriangleCoord n (α • y + β • w) =
        α * stdTriangleCoord n y + β * stdTriangleCoord n w := by
      obtain rfl : α = 1 - β := by linarith
      fin_cases n <;> simp [stdTriangleCoord]; ring
    rw [e₁]
    nlinarith [mul_le_mul_of_nonneg_left (hy' n hn) hα, mul_le_mul_of_nonneg_left (hw' n hn) hβ]
  obtain ⟨m, hm⟩ : ∃ m, corner b m ≠ T.cuspFarey c := by
    by_contra! hn
    exact (isEdge_corner b (show (0 : Fin 3) ≠ 1 by decide)).ne ((hn 0).trans (hn 1).symm)
  have hmX : stdTriangleVertex m ∈ X := ⟨stdTriangleVertex_mem m, fun n hn => by
    rw [stdTriangleCoord_vertex, if_neg fun (hnm : n = m) => hm (hnm ▸ hn)]
    linarith [hdepth.2.1]⟩
  have hvert : ∀ n, devPiece T.fareyPos 0 f b (stdTriangleVertex n) =
      circlePoint (corner b n) := fun n => by
    rw [devPiece, T.straighten_vertex]
    fin_cases n <;> simp [devAffine, cornerPos, fareyPos, stdTriangleCoord_vertex]
  -- it meets the curve, as it reaches a cusp outside the region
  obtain ⟨w, hwimg, hwfr⟩ : (devPiece T.fareyPos 0 f b '' X ∩ frontier Ω).Nonempty := by
    by_contra hn
    have hsub := hΩ.subset (hXc.isPreconnected.image _ (continuous_devPiece _ _ f b).continuousOn)
      (disjoint_left.2 fun w h₁ h₂ => hn ⟨w, h₁, h₂⟩)
      ⟨_, ⟨z, ⟨hz, fun n _ => hδz n⟩, rfl⟩, devMap_eq hp ▸ heΩ⟩
    refine hm (circlePoint_injective (hΩ.eq_of_mem_closure hN
      (subset_closure (hvert m ▸ hsub ⟨_, hmX, rfl⟩)) ?_))
    rw [norm_circlePoint]
  obtain ⟨y, ⟨hy, hyn⟩, rfl⟩ := hwimg
  rw [hΩ.frontier_eq] at hwfr
  by_cases hv : y ∈ range stdTriangleVertex
  · obtain ⟨n, rfl⟩ := hv
    rw [hvert n] at hwfr
    rcases hwfr with e₁ | ⟨s, hs, e₁⟩
    · have := hyn n (circlePoint_injective e₁)
      rw [stdTriangleCoord_vertex, if_pos rfl] at this
      linarith
    · have := mem_ball_zero_iff.1 (devMap_mem_ball_of_mem_devDomain (e₀ := 0) (hN s hs))
      rw [show devMap T.fareyPos 0 (L s) = circlePoint (corner b n) from e₁, norm_circlePoint]
        at this
      exact absurd this (lt_irrefl _)
  obtain ⟨e', hp'⟩ := T.exists_inPiece_sheet f ⟨hy, hv⟩ b
  have he' : e' ∈ devDomain (T.IsNode d) := ⟨f, y, b, hp', hN'⟩
  rw [← devMap_eq hp'] at hwfr
  rcases hwfr with e₁ | ⟨s, hs, e₁⟩
  · have := mem_ball_zero_iff.1 (devMap_mem_ball_of_mem_devDomain (e₀ := 0) he')
    rw [e₁, norm_circlePoint] at this
    exact absurd this (lt_irrefl _)
  obtain rfl : L s = e' :=
    T.eq_of_devMap_eq (e₀ := 0) d (hN s hs) he' ((h.2.1 s hs).symm ▸ ha (mem_image_of_mem _ hs)) e₁
  refine ⟨s, ⟨⟨?_, ?_⟩, Ioo_subset_Icc_self hs⟩, f, y, hp'⟩
  · by_contra hlt
    obtain ⟨n, hn, hn'⟩ := hr₀ s ⟨hs.1, by linarith [not_le.1 hlt]⟩ f y b hp'
    linarith [hyn n hn]
  · by_contra hlt
    obtain ⟨n, hn, hn'⟩ := hr₁ s ⟨by linarith [not_le.1 hlt], hs.2⟩ f y b hp'
    linarith [hyn n (hn.trans hc)]

end Canon.IdealTriangulation

end
