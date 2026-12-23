/-
Arcs pushed into either of the two faces at an edge give one class of the edge.
-/
import Canon.Lemmas.Skein.EdgeClass.SideUnique

/-!
# The class of an edge does not depend on the face

Let each side of a face that lies on an interior edge extend to a chart of the open triangle, the
open side and its two corners.  An arc pushed into the face along the side is then isotopic to the
band over the side itself.  From the face across the edge this is the same band, read backwards,
and the exponent of the simultaneous ends is the same.  So arcs pushed into either face, at all
heights of their ends, give one class of the edge.

## Main results

* `Skein.IsCornerPairChart.mono`: a chart of two corners restricts to a smaller region;
* `Skein.MullerSkein.IsEdgeClass.isSimultaneousExponent_opposite`: the exponent read from the
  face across the edge;
* `Skein.MullerSkein.IsEdgeClass.smul_mk_eq_of_sideChart`: one class for the two faces;
* `Skein.MullerSkein.IsEdgeClass.eq_of_sideChart`: an edge has at most one class.
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Filter Relation

noncomputable section

namespace Skein

/-- A chart of two corners restricts to a smaller region. -/
theorem IsCornerPairChart.mono {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {Φ : EuclideanSpace ℝ (Fin 2) → S}
    {K K' : Set (EuclideanSpace ℝ (Fin 2))} {P Q : EuclideanSpace ℝ (Fin 2)}
    (h : IsCornerPairChart Φ K P Q) (hK : K' ⊆ K) : IsCornerPairChart Φ K' P Q where
  contMDiffOn := h.contMDiffOn.mono (insert_subset_insert (insert_subset_insert hK))
  exists_leftInverse x hx := by
    obtain ⟨ψ, hψ, hev⟩ :=
      h.exists_leftInverse x (insert_subset_insert (insert_subset_insert hK) hx)
    exact ⟨ψ, hψ, hev.filter_mono
      (nhdsWithin_mono _ (insert_subset_insert (insert_subset_insert hK)))⟩
  injOn := h.injOn.mono hK
  notMem_boundary x hx := h.notMem_boundary x (hK hx)
  mem_boundary_left := h.mem_boundary_left
  mem_boundary_right := h.mem_boundary_right
  notMem_left hP := h.notMem_left (hK hP)
  notMem_right hQ := h.notMem_right (hK hQ)

namespace MullerSkein.IsEdgeClass

open Surface DiscArc

/-- The arc of parabola along the side `k`, pushed off it by `δ`. -/
private def pushArc (k : Fin 3) (δ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  bezierArc (planeVertex k)
    ((1 - δ) • ((1 / 2 : ℝ) • planeVertex k + (1 / 2 : ℝ) • planeVertex (k + 1)) +
      δ • !₂[1 / 3, 1 / 3])
    (planeVertex (k + 1))

/-- The barycentric coordinates of the pushed arc. -/
private lemma planeToTriangle_pushArc (k : Fin 3) (δ t : ℝ) :
    planeToTriangle (pushArc k δ t) k = (1 - t) ^ 2 + 2 * t * (1 - t) * ((1 - δ) / 2 + δ / 3) ∧
    planeToTriangle (pushArc k δ t) (k + 1) =
      t ^ 2 + 2 * t * (1 - t) * ((1 - δ) / 2 + δ / 3) ∧
    planeToTriangle (pushArc k δ t) (k + 2) = 2 * t * (1 - t) * (δ / 3) := by
  have hc : ∀ i, planeToTriangle (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) i = 1 / 3 := by
    intro i
    fin_cases i <;> norm_num [planeToTriangle]
  have hk : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by fin_cases k <;> decide
  simp only [pushArc, planeToTriangle_bezierArc, planeToTriangle_combo _ _ (sub_add_cancel 1 δ),
    planeToTriangle_combo _ _ (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num),
    planeToTriangle_planeVertex, hc, if_neg hk.1, if_neg hk.1.symm, if_neg hk.2.1,
    if_neg hk.2.2, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The pushed arc lies in the triangle with the open side. -/
private lemma pushArc_mem (k : Fin 3) {δ t : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    pushArc k δ t ∈ openPlaneTriangle ∪ {p | OnPlaneSide k p} ∧
      (0 < δ → pushArc k δ t ∈ openPlaneTriangle) := by
  obtain ⟨e0, e1, e2⟩ := planeToTriangle_pushArc k δ t
  have hcyc : ∀ i, i = k ∨ i = k + 1 ∨ i = k + 2 := by
    intro i
    fin_cases i <;> fin_cases k <;> decide
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  have hm : 0 < (1 - δ) / 2 + δ / 3 := by linarith [hδ.1, hδ.2]
  have hp0 : 0 < planeToTriangle (pushArc k δ t) k := by
    rw [e0]
    have := ht.1
    positivity
  have hp1 : 0 < planeToTriangle (pushArc k δ t) (k + 1) := by
    rw [e1]
    have := ht.1
    positivity
  have hopen : 0 < δ → pushArc k δ t ∈ openPlaneTriangle := fun hd i => by
    rcases hcyc i with rfl | rfl | rfl
    · exact hp0
    · exact hp1
    · rw [e2]
      have := ht.1
      positivity
  refine ⟨?_, hopen⟩
  rcases hδ.1.eq_or_lt with rfl | hd
  · have h2 : planeToTriangle (pushArc k 0 t) (k + 2) = 0 := by rw [e2]; ring
    have hs : planeToTriangle (pushArc k 0 t) k + planeToTriangle (pushArc k 0 t) (k + 1) +
        planeToTriangle (pushArc k 0 t) (k + 2) = 1 := by
      rw [e0, e1, e2]
      ring
    refine Or.inr ⟨mem_idealTriangle_iff.2
      ⟨fun i => ?_, planeToTriangle_sum _, fun i => ?_⟩, h2⟩
    · rcases hcyc i with rfl | rfl | rfl
      · exact hp0.le
      · exact hp1.le
      · exact h2.ge
    · rcases hcyc i with rfl | rfl | rfl <;> linarith
  · exact Or.inl (hopen hd)

/-- The pushed arc is injective. -/
private lemma pushArc_injective (k : Fin 3) (δ : ℝ) : Function.Injective (pushArc k δ) := by
  intro t t' e
  obtain ⟨e0, e1, -⟩ := planeToTriangle_pushArc k δ t
  obtain ⟨e0', e1', -⟩ := planeToTriangle_pushArc k δ t'
  rw [e, e0'] at e0
  rw [e, e1'] at e1
  linarith

/-- The band over the pushed arc is a planar band of the triangle with the open side. -/
private lemma isPlanarBand_pushArc (k : Fin 3) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (h₀ h₁ : ℝ) :
    IsPlanarBand (openPlaneTriangle ∪ {p | OnPlaneSide k p}) (planeVertex k) (planeVertex (k + 1))
      (fun p => pushArc k δ p.1) (fun p => LoopCurve.height h₀ h₁ p.1 + p.2) := by
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => pushArc k δ p.1) := by
    unfold pushArc bezierArc
    fun_prop
  refine ⟨hg.contDiffOn, (((LoopCurve.contDiff_height h₀ h₁).comp contDiff_fst).add
      contDiff_snd).contDiffOn, fun p _ q _ e1 e2 => ?_, fun p hp v e1 e2 => ?_,
    fun p hp h0 h1 => (pushArc_mem k hδ ⟨h0, h1⟩).1, fun s _ => by simp [pushArc, bezierArc],
    fun s _ => by simp [pushArc, bezierArc], fun s _ s' _ h => by simpa using h,
    fun s _ s' _ h => by simpa using h⟩
  · have h := pushArc_injective k δ e1
    exact Prod.ext h (by simpa [h] using e2)
  · have hu := uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1
      (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
    have hγ : HasDerivAt (pushArc k δ) _ p.1 := hasDerivAt_bezierArc _ _ _ p.1
    have dg := (HasFDerivAt.comp p hγ.hasFDerivAt
      (hasFDerivAt_fst (p := p))).hasFDerivWithinAt (s := bandRect)
    have dz : HasFDerivWithinAt (fun q : ℝ × ℝ => LoopCurve.height h₀ h₁ q.1 + q.2)
        ((h₁ - h₀) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) bandRect p :=
      (((hasFDerivAt_fst.const_mul (h₁ - h₀)).const_add h₀).add
        hasFDerivAt_snd).hasFDerivWithinAt
    rw [dg.fderivWithin (f := fun q : ℝ × ℝ => pushArc k δ q.1) hu] at e1
    rw [dz.fderivWithin hu] at e2
    have hv : v.1 = 0 := by
      have hk : k + 1 ≠ k := by fin_cases k <;> decide
      have hc : ∀ i, planeToTriangle (!₂[1 / 3, 1 / 3] : EuclideanSpace ℝ (Fin 2)) i = 1 / 3 := by
        intro i
        fin_cases i <;> norm_num [planeToTriangle]
      have hM : planeToTriangle ((1 - δ) • ((1 / 2 : ℝ) • planeVertex k +
            (1 / 2 : ℝ) • planeVertex (k + 1)) + δ • !₂[1 / 3, 1 / 3]) (k + 1) =
          planeToTriangle ((1 - δ) • ((1 / 2 : ℝ) • planeVertex k +
            (1 / 2 : ℝ) • planeVertex (k + 1)) + δ • !₂[1 / 3, 1 / 3]) k := by
        simp only [planeToTriangle_combo _ _ (sub_add_cancel 1 δ), hc,
          planeToTriangle_combo _ _ (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num),
          planeToTriangle_planeVertex, if_neg hk, if_neg hk.symm, ↓reduceIte]
        ring
      generalize (1 - δ) • ((1 / 2 : ℝ) • planeVertex k +
        (1 / 2 : ℝ) • planeVertex (k + 1)) + δ • !₂[1 / 3, 1 / 3] = M at e1 hM
      have h := congrArg (fun x => ⟪coordGrad (k + 1) - coordGrad k, x⟫_ℝ) e1
      simp [inner_add_right, inner_sub_left, inner_smul_right, inner_coordGrad,
        planeToTriangle_planeVertex, hk, hk.symm, hM] at h
      linear_combination h / 2
    refine Prod.ext hv ?_
    simpa [hv] using e2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]
  {U : TopologicalSpace.Opens S} {F E : Type*} {T : Surface.IdealTriangulation U F E} {f g : F}
  {k l : Fin 3}

/-- In the two orders of far apart heights, an arc pushed into the face is isotopic to the band
over the side. -/
private lemma exists_isSideArc_segment {Φ : EuclideanSpace ℝ (Fin 2) → S}
    (hΦ : IsCornerPairChart Φ (openPlaneTriangle ∪ {p | OnPlaneSide k p}) (planeVertex k)
      (planeVertex (k + 1)))
    (hext : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      Φ p = T.faceMap f ⟨planeToTriangle p, hp⟩)
    (hP : Φ (planeVertex k) ∉ U) (hQ : Φ (planeVertex (k + 1)) ∉ U) {h₀ h₁ : ℝ}
    (hh : 2 < |h₀ - h₁|) :
    ∃ (a : ℝ × ℝ → S × ℝ) (A B : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)), IsSideArc T f k a ∧
      A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) ∧
      (a (0, 0)).2 = h₀ ∧ (a (1, 0)).2 = h₁ ∧
      B.1.1 = (fun p : ℝ × ℝ => (Φ (pushArc k 0 p.1), LoopCurve.height h₀ h₁ p.1 + p.2)) ''
        bandRect ∧
      (Quot.mk _ A : StatedTangle.Class (𝓡∂ 2) ((U : Set S)ᶜ) Unit) = Quot.mk _ B := by
  have hpath : IsPlanarPath (openPlaneTriangle ∪ {p | OnPlaneSide k p}) (planeVertex k)
      (planeVertex (k + 1))
      (connectedComponentIn ((U : Set S)ᶜ) (Φ (planeVertex k)) =
        connectedComponentIn ((U : Set S)ᶜ) (Φ (planeVertex (k + 1))))
      (fun u p => pushArc k u p.1) (fun _ p => LoopCurve.height h₀ h₁ p.1 + p.2) := by
    refine ⟨ContDiff.contDiffOn ?_, ContDiff.contDiffOn ?_,
      fun u hu => isPlanarBand_pushArc k hu h₀ h₁, fun _ u _ s hs s' hs' e => ?_⟩
    · unfold pushArc bezierArc
      fun_prop
    · unfold LoopCurve.height
      fun_prop
    · simp only [LoopCurve.height, mul_zero, add_zero, mul_one] at e
      have : h₀ - h₁ = s' - s := by linarith
      rw [this] at hh
      have := abs_sub_le_iff.2 (⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩ :
        s' - s ≤ 2 ∧ s - s' ≤ 2)
      linarith
  have hband : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ)
      (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => planeBand Φ (fun p => pushArc k u p.1)
        (fun p => LoopCurve.height h₀ h₁ p.1 + p.2)) := fun u hu =>
    hΦ.isTangleParam_planeBand (hpath.band u hu) hP hQ fun hc => hpath.ends hc u hu
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have key := (hΦ.isPathInvariant_bandClass () () hP hQ).path hpath
  simp only [IsPlaneCoordinates.bandClass] at key
  rw [dif_pos (hband 0 h0), dif_pos (hband 1 h1)] at key
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < planeToTriangle (pushArc k 1 t) i := fun t ht =>
    (pushArc_mem k h1 ht).2 zero_lt_one
  classical
  set c : ℝ → idealTriangle := fun t =>
    if h : planeToTriangle (pushArc k 1 t) ∈ idealTriangle then ⟨_, h⟩
    else ⟨sideAt k (1 / 2), sideAt_mem k (by norm_num) (by norm_num)⟩ with hc
  have hct : ∀ t ∈ Ioo (0 : ℝ) 1, (c t : Fin 3 → ℝ) = planeToTriangle (pushArc k 1 t) :=
    fun t ht => by simp only [hc, dif_pos (planeToTriangle_mem_of_pos (hin t ht))]
  refine ⟨_, arcTangle (hband 1 h1) () (), arcTangle (hband 0 h0) () (),
    ⟨c, hband 1 h1, fun t ht => ⟨fun i => by rw [hct t ht]; exact hin t ht i, fun s _ => ?_⟩,
      fun t ht t' ht' e => ?_, ?_, ?_⟩,
    by rw [arcTangle_bands, bandSystemSet_fin_zero_one],
    by simp [planeBand, LoopCurve.height], by simp [planeBand, LoopCurve.height],
    arcTangle_bands _ _ _, (Option.some.inj key).symm⟩
  · simp only [planeBand, hext _ (planeToTriangle_mem_of_pos (hin t ht))]
    exact congrArg (fun x => ((T.faceMap f x : U) : S)) (Subtype.ext (hct t ht).symm)
  · refine pushArc_injective k 1 ?_
    rw [← triangleToPlane_planeToTriangle (pushArc k 1 t),
      ← triangleToPlane_planeToTriangle (pushArc k 1 t'), ← hct t ht, ← hct t' ht', e]
  all_goals
    have hcont : ∀ i, Continuous fun t => planeToTriangle (pushArc k 1 t) i := fun i => by
      have : Continuous (pushArc k 1) := by
        unfold pushArc bezierArc
        fun_prop
      exact ((continuous_apply i).comp continuous_planeToTriangle).comp this
  · refine Tendsto.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht =>
      (congrFun (hct t ht) k).symm) (((hcont k).tendsto' 0 1 ?_).mono_left nhdsWithin_le_nhds)
    rw [(planeToTriangle_pushArc k 1 0).1]
    ring
  · refine Tendsto.congr' (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht =>
      (congrFun (hct t ht) (k + 1)).symm)
      (((hcont (k + 1)).tendsto' 1 1 ?_).mono_left nhdsWithin_le_nhds)
    rw [(planeToTriangle_pushArc k 1 1).2.1]
    ring

/-- The exponent of the simultaneous ends of an arc along a side is that of the reversed arc
along the side glued to it. -/
theorem isSimultaneousExponent_opposite (hgk : (g, l) ≠ (f, k))
    (hside : T.side g l = T.side f k) {h₀ h₁ : ℝ} {n : ℤ}
    (h : IsSimultaneousExponent o T f k h₀ h₁ n) :
    IsSimultaneousExponent o T g l h₁ h₀ n := by
  have e3 : k + 1 + 2 = k := by fin_cases k <;> decide
  have e3' : l + 1 + 2 = l := by fin_cases l <;> decide
  have hG : CornerGlued T.side (g, l) (f, k + 1) :=
    ⟨by simp only [e3]; exact hgk, by simp only [e3]; exact hside⟩
  have hG' : CornerGlued T.side (f, k) (g, l + 1) :=
    ⟨by simp only [e3']; exact hgk.symm, by simp only [e3']; exact hside.symm⟩
  have v1 : T.vertex g l = T.vertex f (k + 1) := Quot.sound hG
  have v0 : T.vertex f k = T.vertex g (l + 1) := Quot.sound hG'
  -- a chain along the other side is a chain along this one, read backwards
  have hto : TransGen (fun p q => CornerGlued T.side q p) (g, l) (g, l + 1) →
      TransGen (fun p q => CornerGlued T.side q p) (f, k + 1) (f, k) := fun hc =>
    (TransGen.head (r := fun p q => CornerGlued T.side q p) hG hc).trans (TransGen.single hG')
  have hfrom : TransGen (fun p q => CornerGlued T.side q p) (g, l + 1) (g, l) →
      TransGen (fun p q => CornerGlued T.side q p) (f, k) (f, k + 1) := by
    intro hc
    obtain ⟨x, hx, hxl⟩ := TransGen.tail'_iff.1 hc
    obtain rfl : x = (f, k + 1) := (T.cornerGlued_left_unique hG hxl).symm
    rcases reflTransGen_iff_eq_or_transGen.1 hx with e | hx
    · exact absurd (Prod.ext_iff.2 ⟨(congrArg Prod.fst e).symm, add_right_cancel
        (congrArg Prod.snd e).symm⟩ : (g, l) = (f, k)) hgk
    · obtain ⟨y, hy, hyl⟩ := TransGen.head'_iff.1 hx
      rw [← T.cornerGlued_right_unique hG' hy] at hyl
      exact (reflTransGen_iff_eq_or_transGen.1 hyl).resolve_left
        (by simp [Prod.ext_iff])
  rcases h with ⟨hv | e, hn⟩ | ⟨hne, o', hs, h⟩
  · exact Or.inl ⟨Or.inl (by rw [v1, ← v0]; exact Ne.symm hv), hn⟩
  · exact Or.inl ⟨Or.inr e.symm, hn⟩
  have hend : ∀ {j : ℤ}, IsEndExponent T.side f k h₀ h₁ j →
      IsEndExponent T.side g l h₁ h₀ j := fun {j} hj => by
    refine ⟨fun hc => hj.2.1 (hto hc), fun hc => hj.1 (hfrom hc), fun n1 n2 => ?_⟩
    refine hj.2.2 (fun hc => ?_) (fun hc => ?_)
    all_goals
      have hv : T.vertex g l = T.vertex g (l + 1) := v1.trans (Eq.trans
        ((T.vertex_eq_iff_transGen (a := (f, k + 1)) (b := (f, k))
          (by simp [Prod.ext_iff])).2 (by first | exact Or.inl hc | exact Or.inr hc)) v0)
      rcases (T.vertex_eq_iff_transGen (a := (g, l)) (b := (g, l + 1))
        (by simp [Prod.ext_iff])).1 hv with hc | hc
      · exact n1 hc
      · exact n2 hc
  have hface : ∀ {o₁ : Manifold.Orientation (𝓡∂ 2) S},
      (∀ p ∈ T.faceSet f, o'.PreservesAt o₁ Subtype.val p) →
        ∀ p ∈ T.faceSet g, o'.PreservesAt o₁ Subtype.val p := fun hp =>
    Surface.IdealTriangulation.preservesAt_of_reflTransGen (c := (f, k + 1)) (e := (g, l)) hp
      (ReflTransGen.single hG)
  exact Or.inr ⟨hne.symm, o', hs,
    h.imp (fun h => ⟨hface h.1, hend h.2⟩) fun h => ⟨hface h.1, hend h.2⟩⟩

/-- **One class for the two faces at an edge.**  When two sides of faces on one edge extend to
charts of their open sides and corners, arcs pushed into the two faces give, at all heights of
their ends, one class with simultaneous ends. -/
theorem smul_mk_eq_of_sideChart [CompactSpace S] [T2Space S] (hfin : ((U : Set S)ᶜ).Finite)
    (hbd : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) (hgk : (g, l) ≠ (f, k))
    (hside : T.side g l = T.side f k) {Φ Ψ : EuclideanSpace ℝ (Fin 2) → S}
    (hΦ : IsCornerPairChart Φ (openPlaneTriangle ∪ {p | OnPlaneSide k p}) (planeVertex k)
      (planeVertex (k + 1)))
    (hΦf : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      Φ p = T.faceMap f ⟨planeToTriangle p, hp⟩)
    (hΨ : IsCornerPairChart Ψ (openPlaneTriangle ∪ {p | OnPlaneSide l p}) (planeVertex l)
      (planeVertex (l + 1)))
    (hΨg : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      Ψ p = T.faceMap g ⟨planeToTriangle p, hp⟩)
    {a b : ℝ × ℝ → S × ℝ} (ha : IsSideArc T f k a) (hb : IsSideArc T g l b)
    {A B : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)}
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hB : B.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b))
    {n m : ℤ} (hn : IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n)
    (hm : IsSimultaneousExponent o T g l (b (0, 0)).2 (b (1, 0)).2 m) (v : Rˣ) :
    ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A =
      ((v ^ m : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) B := by
  obtain ⟨P, hPU, hPeq, hPlim⟩ := T.exists_vertexPoint hfin
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the images of the corners are the marked points
  have hends : ∀ {f' : F} {k' : Fin 3} {X : EuclideanSpace ℝ (Fin 2) → S} {a' : ℝ × ℝ → S × ℝ},
      IsCornerPairChart X (openPlaneTriangle ∪ {p | OnPlaneSide k' p}) (planeVertex k')
        (planeVertex (k' + 1)) →
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        X p = T.faceMap f' ⟨planeToTriangle p, hp⟩) → IsSideArc T f' k' a' →
      X (planeVertex k') = P (f', k') ∧ X (planeVertex (k' + 1)) = P (f', k' + 1) := by
    intro f' k' X a' hX hXf ha'
    have hcw : ∀ x ∈ insert (planeVertex k') (insert (planeVertex (k' + 1)) openPlaneTriangle),
        ContinuousWithinAt X openPlaneTriangle x := fun x hx =>
      ((hX.mono subset_union_left).contMDiffOn.continuousOn x hx).mono fun y hy =>
        mem_insert_of_mem _ (mem_insert_of_mem _ hy)
    obtain ⟨d, -, -, hd0, hd1, -, had⟩ := ha'.exists_lift
      (fun p hp => hXf p (planeToTriangle_mem_of_pos hp)) (hcw _ (mem_insert _ _))
      (hcw _ (mem_insert_of_mem _ (mem_insert _ _)))
    obtain ⟨γ, -, rfl, -, -, -, -, e0, e1, -⟩ := ha'.curve hPlim
    exact ⟨by rw [← hd0, ← had (0, 0) ⟨by simp, hz⟩]; exact e0,
      by rw [← hd1, ← had (1, 0) ⟨by simp, hz⟩]; exact e1⟩
  obtain ⟨eP, eQ⟩ := hends hΦ hΦf ha
  obtain ⟨eP', eQ'⟩ := hends hΨ hΨg hb
  have e3 : k + 1 + 2 = k := by fin_cases k <;> decide
  have e3' : l + 1 + 2 = l := by fin_cases l <;> decide
  have v1 : T.vertex g l = T.vertex f (k + 1) :=
    Quot.sound (⟨by simp only [e3]; exact hgk, by simp only [e3]; exact hside⟩ :
      CornerGlued T.side (g, l) (f, k + 1))
  have v0 : T.vertex f k = T.vertex g (l + 1) :=
    Quot.sound (⟨by simp only [e3']; exact hgk.symm, by simp only [e3']; exact hside.symm⟩ :
      CornerGlued T.side (f, k) (g, l + 1))
  -- far apart heights in the order of the ends of `a`
  obtain ⟨h₀, h₁, hh, hn'⟩ : ∃ h₀ h₁ : ℝ, 2 < |h₀ - h₁| ∧
      IsSimultaneousExponent o T f k h₀ h₁ n := by
    by_cases hne : (a (0, 0)).2 = (a (1, 0)).2
    · have hv : T.vertex f k ≠ T.vertex f (k + 1) := fun hv => by
        obtain ⟨γ, -, rfl, -, -, -, -, e0, e1, -⟩ := ha.curve hPlim
        have hcl : (a (0, 0)).1 = (a (1, 0)).1 :=
          e0.trans (((hPeq (f, k) (f, k + 1)).2 hv).trans e1.symm)
        have hva := fun p hp => ha.fst_eq (p := p) hp
        obtain ⟨-, hp, -⟩ := ha
        exact (hp.curve_height hva).2.2.2.2 (congrArg _ hcl) 0 hz 0 hz hne
      rcases hn with ⟨-, hn⟩ | ⟨h, -⟩
      · exact ⟨0, 4, by norm_num, Or.inl ⟨Or.inl hv, hn⟩⟩
      · exact absurd hne h
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨0, 4, by norm_num, isSimultaneousExponent_congr_order (by nlinarith) hn⟩
    · exact ⟨4, 0, by norm_num, isSimultaneousExponent_congr_order (by nlinarith) hn⟩
  obtain ⟨a', A', A₀, ha', hA', rfl, rfl, hA₀, hcA⟩ := exists_isSideArc_segment hΦ hΦf
    (eP ▸ hPU _) (eQ ▸ hPU _) hh
  obtain ⟨b', B', B₀, hb', hB', eb0, eb1, hB₀, hcB⟩ := exists_isSideArc_segment hΨ hΨg
    (eP' ▸ hPU _) (eQ' ▸ hPU _) (by rwa [abs_sub_comm] at hh)
  have hm' : IsSimultaneousExponent o T g l (b' (0, 0)).2 (b' (1, 0)).2 n := by
    rw [eb0, eb1]
    exact isSimultaneousExponent_opposite hgk hside hn'
  rw [smul_mk_eq_of_cornerPairChart hfin hbd (hΦ.mono subset_union_left)
      (fun p hp => hΦf p (planeToTriangle_mem_of_pos hp)) ha ha' hA hA' hn hn' v,
    smul_mk_eq_of_cornerPairChart hfin hbd (hΨ.mono subset_union_left)
      (fun p hp => hΨg p (planeToTriangle_mem_of_pos hp)) hb hb' hB hB' hm hm' v,
    mk_eq_of_class_eq hcA, mk_eq_of_class_eq hcB]
  congr 2
  -- one band, read in the two directions
  refine StatedTangle.ext_of_fst_eq ?_
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, Ψ (pushArc l 0 t) = Φ (pushArc k 0 (1 - t)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [sub_zero, show pushArc l 0 0 = planeVertex l by simp [pushArc, bezierArc],
        show pushArc k 0 1 = planeVertex (k + 1) by simp [pushArc, bezierArc], eP', eQ]
      exact (hPeq _ _).2 v1
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [sub_self, show pushArc l 0 1 = planeVertex (l + 1) by simp [pushArc, bezierArc],
        show pushArc k 0 0 = planeVertex k by simp [pushArc, bezierArc], eP, eQ']
      exact (hPeq _ _).2 v0.symm
    have hmem : ∀ {j : Fin 3} {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 →
        planeToTriangle (pushArc j 0 u) ∈ idealTriangle := fun {j u} hu => by
      rcases (pushArc_mem j (left_mem_Icc.2 zero_le_one) hu).1 with h | h
      · exact planeToTriangle_mem_of_pos h
      · exact h.1
    rw [hΨg _ (hmem ⟨h0, h1⟩), hΦf _ (hmem ⟨by linarith, by linarith⟩)]
    obtain ⟨x0, x1, x2⟩ := planeToTriangle_pushArc l 0 t
    obtain ⟨y0, y1, y2⟩ := planeToTriangle_pushArc k 0 (1 - t)
    refine congrArg Subtype.val (T.faceMap_eq_faceMap_iff.2
      (Or.inr ⟨l, k, hgk, hside, ?_, ?_, ?_, ?_⟩))
    · exact x2.trans (by ring)
    · exact y2.trans (by ring)
    · exact y0.trans ((show _ = _ by ring).trans x1.symm)
    · exact y1.trans ((show _ = _ by ring).trans x0.symm)
  have hflip : ∀ p ∈ bandRect, ((1 : ℝ) - p.1, p.2) ∈ bandRect := fun p hp =>
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  rw [hA₀, hB₀]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(1 - p.1, p.2), hflip p hp, Prod.ext ?_ ?_⟩
    · simpa using hpt _ (hflip p hp).1
    · simp only [LoopCurve.height]
      ring
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(1 - p.1, p.2), hflip p hp, Prod.ext ?_ ?_⟩
    · exact (hpt _ hp.1).symm
    · simp only [LoopCurve.height]
      ring

/-- **An edge has at most one class** when each of its sides extends to a chart of the open side
and its two corners. -/
theorem eq_of_sideChart [CompactSpace S] [T2Space S] (hfin : ((U : Set S)ᶜ).Finite) {e : E}
    (hchart : ∀ f k, T.side f k = e → ∃ Φ : EuclideanSpace ℝ (Fin 2) → S,
      IsCornerPairChart Φ (openPlaneTriangle ∪ {p | OnPlaneSide k p}) (planeVertex k)
        (planeVertex (k + 1)) ∧
      ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        Φ p = T.faceMap f ⟨planeToTriangle p, hp⟩)
    {v : Rˣ} {x y : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hx : IsEdgeClass o v T e x)
    (hy : IsEdgeClass o v T e y) : x = y := by
  obtain ⟨hbd, f, k, A, a, n, hfk, ha, hA, rfl, hn⟩ := hx
  obtain ⟨-, g, l, B, b, m, hgl, hb, hB, rfl, hm⟩ := hy
  obtain ⟨Φ, hΦ, hΦf⟩ := hchart f k hfk
  by_cases hgk : (g, l) = (f, k)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hgk
    exact smul_mk_eq_of_cornerPairChart hfin hbd (hΦ.mono subset_union_left)
      (fun p hp => hΦf p (planeToTriangle_mem_of_pos hp)) ha hb hA hB hn hm v
  obtain ⟨Ψ, hΨ, hΨg⟩ := hchart g l hgl
  exact smul_mk_eq_of_sideChart hfin hbd hgk (hgl.trans hfk.symm) hΦ hΦf hΨ hΨg ha hb hA hB hn hm v

end MullerSkein.IsEdgeClass

end Skein
