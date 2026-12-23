/-
The exponent of the simultaneous ends of an arc along a loop side of a face.
-/
import Canon.Lemmas.Skein.EdgeClass.CornerOrder
import Canon.Lemmas.Skein.EdgeClass.StraightExists
import Canon.Lemmas.Skein.EdgeClass.VertexBoundary
import Canon.Lemmas.Skein.HalfPlaneCircleArcs
import Canon.Lemmas.Skein.MullerShift.HalfDiscChart
import Canon.Lemmas.Surface.IdealRealization.MirroredSmooth

/-!
# The class of an edge does not depend on the heights of its ends

Let an arc along a side of a face of a smooth ideal triangulation of a compact marked surface
have both ends at one marked point.  Around the marked point the glued corners turn
counterclockwise, so the end at the corner from which the chain starts is the clockwise one, and
Muller's boundary skein relation says that `v` times the arc with this end lower is `v⁻¹` times
the arc with this end higher.  Hence `v ^ n` times the class of a band over a given curve, with
`n` the exponent of the simultaneous ends, is the same for all heights of the ends.

## Main results

* `Skein.MullerSkein.IsEdgeClass.smul_mk_eq_of_transGen`: the relation for positive faces;
* `Skein.MullerSkein.IsEdgeClass.smul_mk_eq_of_isSideArc`: the class does not depend on the
  heights.
-/

open scoped Manifold ContDiff Topology
open Set Filter Relation

noncomputable section

namespace Skein

open HalfPlaneBand

/-- The loop under a vertical band whose two ends are at one point. -/
theorem loopCurve_of_band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {X : Set S} {a : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hva : ∀ p ∈ bandRect, (a p).1 = (a (p.1, 0)).1)
    (hinj : InjOn (fun t : ℝ => (a (t, 0)).1) (Ioo 0 1))
    (hclosed : (a (1, 0)).1 = (a (0, 0)).1) :
    LoopCurve I X fun t : ℝ => (a (t, 0)).1 := by
  obtain ⟨hγ, hγ', -⟩ := ha.curve_height hva
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hγ, hγ', hinj, fun t ht => ?_, (ha.2.1 0 0 (by simp) 0 hz).1, hclosed⟩
  rw [← ha.1.2.2.2.2.1 0 (t, 0) ⟨ht, hz⟩, ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩

namespace MullerSkein.IsEdgeClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]
  {U : TopologicalSpace.Opens S} {F E : Type*} {T : Surface.IdealTriangulation U F E} {f : F}
  {o' : Manifold.Orientation (𝓡∂ 2) U}

/-- Tangles of one isotopy class have one class in the skein module. -/
theorem mk_eq_of_class_eq {P : Set S} {q : Rˣ} {A B : MarkedTangle (𝓡∂ 2) P}
    (h : (Quot.mk _ A : StatedTangle.Class (𝓡∂ 2) P Unit) = Quot.mk _ B) :
    mk o P R q A = mk o P R q B :=
  congrArg (fun x : StatedTangle.Class (𝓡∂ 2) P Unit =>
    (Submodule.Quotient.mk (Finsupp.single x 1) : MullerSkein o P R q)) h

/-- **The boundary skein relation at a positive face.**  A curve through the interior of a
positive face starts at the corner `c` and ends at the corner `d`, to which a chain of glued
corners leads from `c`.  Then `v` times a band over it whose start is lower is `v⁻¹` times one
whose start is higher. -/
theorem smul_mk_eq_of_transGen [CompactSpace S] [T2Space S] (hfin : ((U : Set S)ᶜ).Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) (hs : T.IsSmooth (𝓡∂ 2) o')
    (hpos : ∀ p ∈ T.faceSet f, o'.PreservesAt o Subtype.val p) {c d : Fin 3}
    (hcd : TransGen (fun p q => Surface.CornerGlued T.side q p) (f, c) (f, d))
    {a b : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hb' : IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b))
    (hva : ∀ p ∈ bandRect, (a p).1 = (a (p.1, 0)).1)
    (hvb : ∀ p ∈ bandRect, (b p).1 = (b (p.1, 0)).1)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, (b (t, 0)).1 = (a (t, 0)).1)
    {x : ℝ → Surface.idealTriangle}
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, (∀ i, 0 < (x t : Fin 3 → ℝ) i) ∧
      (a (t, 0)).1 = (T.faceMap f (x t) : S))
    (hinj : InjOn (fun t : ℝ => (a (t, 0)).1) (Ioo 0 1))
    (h0 : Tendsto (fun t => (x t : Fin 3 → ℝ) c) (𝓝[>] 0) (𝓝 1))
    (h1 : Tendsto (fun t => (x t : Fin 3 → ℝ) d) (𝓝[<] 1) (𝓝 1))
    (hlt : (a (0, 0)).2 < (a (1, 0)).2) (hgt : (b (1, 0)).2 < (b (0, 0)).2) (v : Rˣ) :
    (v : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle ha () ()) =
      ((v⁻¹ : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hb' () ()) := by
  obtain ⟨P, hPU, hPeq, hPlim⟩ := T.exists_vertexPoint hfin
  obtain ⟨hγs, -⟩ := ha.curve_height hva
  have hend : ∀ (l : Filter ℝ) (t₀ : ℝ) (i : Fin 3), t₀ ∈ Icc (0 : ℝ) 1 → l ≤ 𝓝 t₀ →
      Ioo (0 : ℝ) 1 ∈ l → l.NeBot → Tendsto (fun t => (x t : Fin 3 → ℝ) i) l (𝓝 1) →
      (a (t₀, 0)).1 = P (f, i) := by
    intro l t₀ i ht₀ hl hIoo _ hi
    have hs' : l ≤ 𝓝[Icc 0 1] t₀ :=
      le_inf hl (le_principal_iff.2 (mem_of_superset hIoo Ioo_subset_Icc_self))
    refine tendsto_nhds_unique ((hγs.continuousOn t₀ ht₀).mono_left hs') ?_
    refine ((hPlim (f, i)).comp (tendsto_comap_iff.2 hi)).congr' ?_
    filter_upwards [hIoo] with t ht using (hin t ht).2.symm
  have e0 : (a (0, 0)).1 = P (f, c) := hend _ 0 c (left_mem_Icc.2 zero_le_one) nhdsWithin_le_nhds
    (Ioo_mem_nhdsGT zero_lt_one) inferInstance h0
  have e1 : (a (1, 0)).1 = P (f, d) := hend _ 1 d (right_mem_Icc.2 zero_le_one) nhdsWithin_le_nhds
    (Ioo_mem_nhdsLT zero_lt_one) inferInstance h1
  have hv : T.vertex f c = T.vertex f d := by
    by_cases h : c = d
    · rw [h]
    · exact (T.vertex_eq_iff_transGen (a := (f, c)) (b := (f, d)) (by simpa using h)).2 (Or.inl hcd)
  have hclosed : (a (1, 0)).1 = (a (0, 0)).1 := by rw [e0, e1]; exact ((hPeq _ _).2 hv).symm
  have hγ := loopCurve_of_band ha hva hinj hclosed
  have hγr := loopCurve_of_band (isTangleParam_reverse ha)
    (fun p hp => hva _ (bandRect_reverse_mem hp))
    (fun t ht t' ht' e => by
      have h := hinj (show 1 - t ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (show 1 - t' ∈ Ioo (0 : ℝ) 1 from ⟨by linarith [ht'.2], by linarith [ht'.1]⟩) e
      linarith)
    (by simpa using hclosed.symm)
  set γ : ℝ → S := fun t => (a (t, 0)).1 with hγdef
  -- the chart at the marked point and the two germs
  have hpb : P (f, c) ∈ (𝓡∂ 2).boundary S := hb (hPU (f, c))
  obtain ⟨ψ, hψ, hψ0, -, hW⟩ := exists_isOrientedHalfDisc_subset o hpb univ_mem
  obtain ⟨z, hz, hzψ, hzW⟩ := hψ.exists_coord
  have hint : ∀ {g : ℝ → S}, LoopCurve (𝓡∂ 2) ((U : Set S)ᶜ) g →
      ∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ (𝓡∂ 2).boundary S := fun hg t ht h => by
    rcases (hg.boundary_iff t (Ioo_subset_Icc_self ht)).1 h with e | e <;> linarith [ht.1, ht.2]
  obtain ⟨q₀, G₀, w₀, hg₀⟩ := EdgeClass.exists_isGerm hψ hψ0 hW hz hzψ hzW hγ.smooth e0
    (hγ.immersed 0 (left_mem_Icc.2 zero_le_one)) (hint hγ)
  obtain ⟨q₁, G₁, w₁, hg₁⟩ := EdgeClass.exists_isGerm hψ hψ0 hW hz hzψ hzW hγr.smooth
    (show (a (1 - 0, 0)).1 = P (f, c) by rw [sub_zero, hclosed, e0])
    (hγr.immersed 0 (left_mem_Icc.2 zero_le_one)) (hint hγr)
  -- the first germ is a graph inside the corner `c`
  obtain ⟨t₁, ht₁, ht₁w, ht₁c⟩ : ∃ t₁ > 0, t₁ ≤ w₀ ∧
      ∀ t ∈ Ioc (0 : ℝ) t₁, 1 / 2 < (x t : Fin 3 → ℝ) c := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 / 2 < (x t : Fin 3 → ℝ) c :=
      h0.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    exact ⟨min u w₀, lt_min hu hg₀.pos, min_le_right _ _,
      fun t ht => hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
  have hw₀ := hg₀.le
  have hI₁ : t₁ ∈ Icc 0 w₀ := ⟨ht₁.le, ht₁w⟩
  have hρ : 0 < EdgeClass.radius q₀ t₁ :=
    mul_pos ht₁ (norm_pos_iff.2 (HalfPolar.ne_zero (hg₀.eq t₁ hI₁).2))
  have hρw : EdgeClass.radius q₀ t₁ ≤ EdgeClass.radius q₀ w₀ :=
    hg₀.mono.monotoneOn hI₁ ⟨hg₀.pos.le, le_rfl⟩ ht₁w
  have hbdry : T.IsBoundaryVertex (T.vertex f c) :=
    T.isBoundaryVertex_of_vertexPoint_mem_boundary hfin hPU hPeq hPlim hpb
  obtain ⟨η, hη, hηd⟩ := Surface.IdealTriangulation.exists_slope_gt_of_transGen hψ hψ0 hW hz hzψ
    hzW (hPU (f, c)) (c := (f, c)) (d := (f, d)) hbdry
    (fun e he => (hPeq e (f, c)).2 he ▸ hPlim e) hs hpos hcd hρ
    (hg₀.continuous.mono (Ioc_subset_Ioc le_rfl hρw)) (fun r hr => by
      obtain ⟨t, ht, e⟩ := hg₀.surj r ⟨hr.1.le, hr.2.trans hρw⟩
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
        rw [← h] at e
        simp [EdgeClass.radius] at e
        linarith [hr.1]
      have htt : t ≤ t₁ := by
        by_contra h
        linarith [hg₀.mono hI₁ ht (lt_of_not_ge h), hr.2]
      obtain ⟨hx, hxt⟩ := hin t ⟨ht0, by linarith [ht.2]⟩
      refine ⟨x t, hx, ht₁c t ⟨ht0, htt⟩, hxt ▸ hg₀.mem t ht, ?_⟩
      show z (T.faceMap f (x t) : S) = _
      rw [← hxt]
      obtain ⟨hzq, hdom⟩ := hg₀.eq t ht
      have hn := hg₀.norm_eq ht
      have hne : z (γ t) ∈ HalfPolar.domain :=
        HalfPolar.mem_domain (hzW _ (hg₀.mem t ht)).1 (by
          rw [hzq]
          exact smul_ne_zero ht0.ne' (HalfPolar.ne_zero hdom))
      rw [← HalfPolar.point_norm_slope hne, hn, e]
      congr 1
      rw [hzq, HalfPolar.slope_smul ht0, (hg₀.slope_eq t ⟨ht0, ht.2⟩).1, e])
  -- so it is below the second germ
  obtain ⟨s₁, hs₁, hs₁w, hs₁d⟩ : ∃ s₁ > 0, s₁ ≤ w₁ ∧
      ∀ s ∈ Ioc (0 : ℝ) s₁, 1 - η < (x (1 - s) : Fin 3 → ℝ) d := by
    have hsub : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝[<] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id).tendsto' 0 1 (by simp)).mono_left
          nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun s hs => sub_lt_self (1 : ℝ) hs)
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 - η < (x (1 - s) : Fin 3 → ℝ) d :=
      (h1.comp hsub).eventually (lt_mem_nhds (by linarith))
    obtain ⟨u, hu, husub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    exact ⟨min u w₁, lt_min hu hg₁.pos, min_le_right _ _,
      fun s hs => husub ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  have hJ₁ : s₁ ∈ Icc 0 w₁ := ⟨hs₁.le, hs₁w⟩
  have hw₁ := hg₁.le
  have hr₀ : 0 < EdgeClass.radius q₁ s₁ :=
    mul_pos hs₁ (norm_pos_iff.2 (HalfPolar.ne_zero (hg₁.eq s₁ hJ₁).2))
  have hord : ∀ r ∈ Ioc 0 (EdgeClass.radius q₁ s₁), G₀ r < G₁ r := fun r hr => by
    obtain ⟨s, hs, e⟩ := hg₁.surj r
      ⟨hr.1.le, hr.2.trans (hg₁.mono.monotoneOn hJ₁ ⟨hg₁.pos.le, le_rfl⟩ hs₁w)⟩
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h => by
      rw [← h] at e
      simp [EdgeClass.radius] at e
      linarith [hr.1]
    have hss : s ≤ s₁ := by
      by_contra h
      linarith [hg₁.mono hJ₁ hs (lt_of_not_ge h), hr.2]
    obtain ⟨-, hxs⟩ := hin (1 - s) ⟨by linarith [hs.2], by linarith⟩
    obtain ⟨-, -, hlow⟩ := hηd (x (1 - s)) (hs₁d s ⟨hs0, hss⟩)
    rw [← hxs] at hlow
    change G₀ ‖z (γ (1 - s))‖ < HalfPolar.slope (z (γ (1 - s))) at hlow
    rwa [hg₁.norm_eq hs, (hg₁.eq s hs).1, e, HalfPolar.slope_smul hs0,
      (hg₁.slope_eq s ⟨hs0, hs.2⟩).1, e] at hlow
  obtain ⟨ψ', γ', h', hψ', hstd, hclass⟩ := EdgeClass.exists_isStandardLoop hψ hzψ hzW
    (show γ 0 = ψ 0 by rw [hψ0]; exact e0) hγ hg₀ hg₁ hr₀ hord
  have h04 : (2 : ℝ) < |0 - 4| := by norm_num
  have h40 : (2 : ℝ) < |(4 : ℝ) - 0| := by norm_num
  have h40' : 0 < (4 : ℝ) := by norm_num
  have heta : ∀ (u w : ℝ), LoopCurve.height u w 0 = u ∧ LoopCurve.height u w 1 = w := fun u w => by
    simp [LoopCurve.height]
  have hA : mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle ha () ()) =
      mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle (h'.isTangleParam_band h04) () ()) := by
    refine mk_eq_of_class_eq (Eq.trans ?_ (hclass 0 4 h04))
    refine class_arcTangle_eq_of_curve_eq hfin ha _ hva (fun p _ => rfl) (fun t _ => rfl) hinj
      fun _ => ?_
    simp only [verticalBand_apply, mul_zero, add_zero, (heta 0 4).1, (heta 0 4).2]
    nlinarith
  have hB : mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hb' () ()) =
      mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle (h'.isTangleParam_band h40) () ()) := by
    refine mk_eq_of_class_eq (Eq.trans ?_ (hclass 4 0 h40))
    refine class_arcTangle_eq_of_curve_eq hfin hb' _ hvb (fun p _ => rfl)
      (fun t ht => (hcurve t ht).symm)
      (Set.InjOn.congr hinj fun t ht => (hcurve t (Ioo_subset_Icc_self ht)).symm) fun _ => ?_
    simp only [verticalBand_apply, mul_zero, add_zero, (heta 4 0).1, (heta 4 0).2]
    nlinarith
  rw [hA, hB]
  exact hstd.smul_mk_band_eq hψ' v _ (by rw [(heta 0 4).1, (heta 0 4).2]; norm_num) _
    (by rw [(heta 4 0).1, (heta 4 0).2]; norm_num)

/-- Two orientations for which a triangulation is smooth agree on each face. -/
theorem not_preservesAt_neg_of_isSmooth {o'' : Manifold.Orientation (𝓡∂ 2) U}
    (hs : T.IsSmooth (𝓡∂ 2) o') (hs' : T.IsSmooth (𝓡∂ 2) o'')
    (hp : ∀ p ∈ T.faceSet f, o'.PreservesAt o Subtype.val p) :
    ¬ ∀ p ∈ T.faceSet f, o''.PreservesAt (-o) Subtype.val p := fun hm => by
  obtain ⟨hd, hg⟩ := hs
  obtain ⟨_, hg'⟩ := hs'
  obtain ⟨g, hge, -, hgb⟩ := hg f
  obtain ⟨g', hge', -, hgb'⟩ := hg' f
  set p : EuclideanSpace ℝ (Fin 2) := !₂[1 / 4, 1 / 4] with hp'
  have hpm : Surface.planeToTriangle p ∈ Surface.idealTriangle := by
    rw [Surface.mem_idealTriangle_iff, hp']
    simp [Surface.planeToTriangle, Fin.forall_fin_succ]
    norm_num
  have hgg : g p = g' p := by rw [hge p hpm, hge' p hpm]
  have key : ∀ y y' : U, y = y' → ∀ (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) y))
      (b' : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) y')),
      (∀ i, (show EuclideanSpace ℝ (Fin 2) from b i) = b' i) →
      (b.reindex (finCongr hd.symm)).orientation = o'.toFun y →
      (b'.reindex (finCongr hd.symm)).orientation = o''.toFun y' → o'.toFun y = o''.toFun y := by
    rintro y _ rfl b b' hbb h h'
    have hh : b = b' := Module.Basis.eq_of_apply_eq hbb
    rw [← h, ← h', hh]
  obtain ⟨b, hb1, hb2⟩ := hgb p hpm
  obtain ⟨b', hb1', hb2'⟩ := hgb' p hpm
  have hm' := mfderivWithin_congr (I := 𝓡 2) (I' := 𝓡∂ 2)
    (s := Surface.planeToTriangle ⁻¹' Surface.idealTriangle) (f₁ := g) (f := g')
    (fun q hq => by rw [hge q hq, hge' q hq]) hgg
  have e := key _ _ hgg b b'
    (fun i => by rw [hb1 i, hb1' i]; exact DFunLike.congr_fun hm' _) hb2 hb2'
  have hmem : g p ∈ T.faceSet f := ⟨_, (hge p hpm).symm⟩
  have h2 := (Manifold.Orientation.preservesAt_subtype_val_iff o' o _).1 (hp _ hmem)
  have h3 := (Manifold.Orientation.preservesAt_neg_subtype_val_iff o'' o _).1 (hm _ hmem)
  exact Module.Ray.ne_neg_self _ (h2.symm.trans (e.trans h3))

/-- **The clockwise end.**  When the corner `c` is clockwise to the corner `d` for the
orientation of the surface, `v` times a band from `c` to `d` with the start lower is `v⁻¹` times
one with the start higher. -/
theorem smul_mk_eq_of_clockwise [CompactSpace S] [T2Space S] (hfin : ((U : Set S)ᶜ).Finite)
    (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) (hs : T.IsSmooth (𝓡∂ 2) o') {c d : Fin 3}
    (hcw : (∀ p ∈ T.faceSet f, o'.PreservesAt o Subtype.val p) ∧
        TransGen (fun p q => Surface.CornerGlued T.side q p) (f, c) (f, d) ∨
      (∀ p ∈ T.faceSet f, o'.PreservesAt (-o) Subtype.val p) ∧
        TransGen (fun p q => Surface.CornerGlued T.side q p) (f, d) (f, c))
    {a b : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hb' : IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b))
    (hva : ∀ p ∈ bandRect, (a p).1 = (a (p.1, 0)).1)
    (hvb : ∀ p ∈ bandRect, (b p).1 = (b (p.1, 0)).1)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, (b (t, 0)).1 = (a (t, 0)).1)
    {x : ℝ → Surface.idealTriangle}
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, (∀ i, 0 < (x t : Fin 3 → ℝ) i) ∧
      (a (t, 0)).1 = (T.faceMap f (x t) : S))
    (hinj : InjOn (fun t : ℝ => (a (t, 0)).1) (Ioo 0 1))
    (h0 : Tendsto (fun t => (x t : Fin 3 → ℝ) c) (𝓝[>] 0) (𝓝 1))
    (h1 : Tendsto (fun t => (x t : Fin 3 → ℝ) d) (𝓝[<] 1) (𝓝 1))
    (hlt : (a (0, 0)).2 < (a (1, 0)).2) (hgt : (b (1, 0)).2 < (b (0, 0)).2) (v : Rˣ) :
    (v : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle ha () ()) =
      ((v⁻¹ : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hb' () ()) := by
  rcases hcw with ⟨hp, h⟩ | ⟨hm, h⟩
  · exact smul_mk_eq_of_transGen hfin hb hs hp h ha hb' hva hvb hcurve hin hinj h0 h1 hlt hgt v
  · have hface : T.mirrored.faceSet f = T.faceSet f := by
      ext q
      refine ⟨fun ⟨y, hy⟩ => ⟨Surface.IdealTriangulation.mirror y, hy⟩,
        fun ⟨y, hy⟩ => ⟨Surface.IdealTriangulation.mirror y, ?_⟩⟩
      rw [Surface.IdealTriangulation.mirrored_faceMap, Surface.IdealTriangulation.mirror_mirror]
      exact hy
    have e : ∀ i : Fin 3, 1 - (1 - i) = i := by decide
    have es : ∀ i : Fin 3, Equiv.swap (0 : Fin 3) 1 (1 - i) = i := by decide
    refine smul_mk_eq_of_transGen (T := T.mirrored) (f := f) (o' := -o') (c := 1 - c) (d := 1 - d)
      hfin hb hs.mirrored (fun p hp => ?_) ?_ ha hb' hva hvb hcurve
      (x := fun t => Surface.IdealTriangulation.mirror (x t)) (fun t ht => ⟨fun i => ?_, ?_⟩)
      hinj ?_ ?_ hlt hgt v
    · rw [Manifold.Orientation.preservesAt_subtype_val_iff, Manifold.Orientation.neg_toFun,
        (Manifold.Orientation.preservesAt_neg_subtype_val_iff o' o p).1 (hm p (hface ▸ hp))]
      exact neg_neg ((o.restrictOpens U).toFun p)
    · rw [T.transGen_mirrored_iff]
      simpa only [e] using h
    · rw [Surface.IdealTriangulation.mirror_apply]
      exact (hin t ht).1 _
    · rw [Surface.IdealTriangulation.mirrored_faceMap, Surface.IdealTriangulation.mirror_mirror]
      exact (hin t ht).2
    · refine h0.congr fun t => ?_
      rw [Surface.IdealTriangulation.mirror_apply, es]
    · refine h1.congr fun t => ?_
      rw [Surface.IdealTriangulation.mirror_apply, es]

/-- The second end is the clockwise one: `v⁻¹` times a band with the start lower is `v` times
one with the start higher. -/
theorem smul_mk_eq_of_secondClockwise [CompactSpace S] [T2Space S]
    (hfin : ((U : Set S)ᶜ).Finite) (hbd : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    (hs : T.IsSmooth (𝓡∂ 2) o') {c d : Fin 3}
    (hcw : (∀ p ∈ T.faceSet f, o'.PreservesAt o Subtype.val p) ∧
        TransGen (fun p q => Surface.CornerGlued T.side q p) (f, d) (f, c) ∨
      (∀ p ∈ T.faceSet f, o'.PreservesAt (-o) Subtype.val p) ∧
        TransGen (fun p q => Surface.CornerGlued T.side q p) (f, c) (f, d))
    {a a' b' : ℝ × ℝ → S × ℝ}
    (hva : ∀ p ∈ bandRect, (a' p).1 = (a' (p.1, 0)).1)
    (hvb : ∀ p ∈ bandRect, (b' p).1 = (b' (p.1, 0)).1)
    (ha : IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
    (hb : IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b'))
    (hca : ∀ t ∈ Icc (0 : ℝ) 1, (a' (t, 0)).1 = (a (t, 0)).1)
    (hcb : ∀ t ∈ Icc (0 : ℝ) 1, (b' (t, 0)).1 = (a (t, 0)).1)
    {x : ℝ → Surface.idealTriangle}
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, (∀ i, 0 < (x t : Fin 3 → ℝ) i) ∧
      (a (t, 0)).1 = (T.faceMap f (x t) : S))
    (hinj : InjOn (fun t : ℝ => (a (t, 0)).1) (Ioo 0 1))
    (h0 : Tendsto (fun t => (x t : Fin 3 → ℝ) c) (𝓝[>] 0) (𝓝 1))
    (h1 : Tendsto (fun t => (x t : Fin 3 → ℝ) d) (𝓝[<] 1) (𝓝 1))
    (hlt : (a' (0, 0)).2 < (a' (1, 0)).2) (hgt : (b' (1, 0)).2 < (b' (0, 0)).2) (v : Rˣ) :
    ((v ^ (-1 : ℤ) : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle ha () ()) =
      ((v ^ (-(-1) : ℤ) : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hb () ()) := by
  have hflip : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hflip' : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hGT : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => sub_lt_self (1 : ℝ) ht)
  have hLT : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => show (0 : ℝ) < 1 - t from sub_pos.2 ht)
  have h := smul_mk_eq_of_clockwise hfin hbd hs (c := d) (d := c) hcw
    (isTangleParam_reverse hb) (isTangleParam_reverse ha)
    (fun p hp => hvb _ (bandRect_reverse_mem hp)) (fun p hp => hva _ (bandRect_reverse_mem hp))
    (fun t ht => (hca _ (hflip' t ht)).trans (hcb _ (hflip' t ht)).symm)
    (x := fun t => x (1 - t))
    (fun t ht => ⟨(hin _ (hflip t ht)).1,
      (hcb _ (Ioo_subset_Icc_self (hflip t ht))).trans (hin _ (hflip t ht)).2⟩)
    (fun t ht t' ht' e => by
      simp only [hcb _ (Ioo_subset_Icc_self (hflip t ht)),
        hcb _ (Ioo_subset_Icc_self (hflip t' ht'))] at e
      linarith [hinj (hflip t ht) (hflip t' ht') e])
    (h1.comp hGT) (h0.comp hLT) (by simpa using hgt) (by simpa using hlt) v
  rw [arcTangle_reverse ha () (), arcTangle_reverse hb () ()] at h
  simpa using h.symm

/-- **The class of an edge does not depend on the heights of the ends.**  For two arcs along one
side of a face over one curve, the classes with simultaneous ends agree. -/
theorem smul_mk_eq_of_isSideArc [CompactSpace S] [T2Space S] (hfin : ((U : Set S)ᶜ).Finite)
    (hbd : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S) {k : Fin 3} {a b : ℝ × ℝ → S × ℝ}
    (ha : IsSideArc T f k a) (hb : IsSideArc T f k b)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, (b (t, 0)).1 = (a (t, 0)).1)
    {A B : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)}
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hB : B.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b))
    {n m : ℤ} (hn : IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n)
    (hm : IsSimultaneousExponent o T f k (b (0, 0)).2 (b (1, 0)).2 m) (v : Rˣ) :
    ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A =
      ((v ^ m : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) B := by
  obtain ⟨P, hPU, hPeq, hPlim⟩ := T.exists_vertexPoint hfin
  obtain ⟨γ, x, rfl, -, -, hinj, -, e0, e1, -, -, hin, h0, h1⟩ := ha.curve hPlim
  have hva := fun p hp => ha.fst_eq (p := p) hp
  have hvb := fun p hp => hb.fst_eq (p := p) hp
  obtain ⟨-, hpa, -⟩ := ha
  obtain ⟨-, hpb, -⟩ := hb
  obtain rfl : A = arcTangle hpa () () := StatedTangle.ext_of_fst_eq (hA.trans (by
    rw [arcTangle_bands, bandSystemSet_fin_zero_one]))
  obtain rfl : B = arcTangle hpb () () := StatedTangle.ext_of_fst_eq (hB.trans (by
    rw [arcTangle_bands, bandSystemSet_fin_zero_one]))
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : (f, k) ≠ (f, k + 1) := fun e => by simpa using congrArg Prod.snd e
  by_cases hv : T.vertex f k = T.vertex f (k + 1)
  · have hcl : (a (0, 0)).1 = (a (1, 0)).1 :=
      e0.trans (((hPeq (f, k) (f, k + 1)).2 hv).trans e1.symm)
    have hclb : (b (0, 0)).1 = (b (1, 0)).1 := by
      rw [hcurve 0 (left_mem_Icc.2 zero_le_one), hcurve 1 (right_mem_Icc.2 zero_le_one)]
      exact hcl
    have hha : (a (0, 0)).2 ≠ (a (1, 0)).2 :=
      (hpa.curve_height hva).2.2.2.2 (congrArg _ hcl) 0 hz 0 hz
    have hhb : (b (0, 0)).2 ≠ (b (1, 0)).2 :=
      (hpb.curve_height hvb).2.2.2.2 (congrArg _ hclb) 0 hz 0 hz
    obtain ⟨-, o₁, hs₁, hn₁⟩ := hn.resolve_left fun h => h.1.elim (fun e => e hv) hha
    obtain ⟨-, o₂, hs₂, hm₁⟩ := hm.resolve_left fun h => h.1.elim (fun e => e hv) hhb
    -- the exponent of a band, once the clockwise end is known
    have main : ∀ sgn : ℤ,
        ((a (0, 0)).2 < (a (1, 0)).2 → n = sgn) → ((a (1, 0)).2 < (a (0, 0)).2 → n = -sgn) →
        ((b (0, 0)).2 < (b (1, 0)).2 → m = sgn) → ((b (1, 0)).2 < (b (0, 0)).2 → m = -sgn) →
        (∀ {a' b' : ℝ × ℝ → S × ℝ} (ha' : IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ)
            (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a'))
          (hb' : IsTangleParam (𝓡∂ 2) ((U : Set S)ᶜ) (fun i : Fin 0 => i.elim0)
            (fun _ : Fin 1 => b')),
          (∀ p ∈ bandRect, (a' p).1 = (a' (p.1, 0)).1) →
          (∀ p ∈ bandRect, (b' p).1 = (b' (p.1, 0)).1) →
          (∀ t ∈ Icc (0 : ℝ) 1, (a' (t, 0)).1 = (a (t, 0)).1) →
          (∀ t ∈ Icc (0 : ℝ) 1, (b' (t, 0)).1 = (a (t, 0)).1) →
          (a' (0, 0)).2 < (a' (1, 0)).2 → (b' (1, 0)).2 < (b' (0, 0)).2 →
          ((v ^ sgn : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle ha' () ()) =
            ((v ^ (-sgn) : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hb' () ())) →
        ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hpa () ()) =
          ((v ^ m : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hpb () ()) := by
      intro sgn n1 n2 m1 m2 key
      have hsame : 0 < ((a (0, 0)).2 - (a (1, 0)).2) * ((b (0, 0)).2 - (b (1, 0)).2) →
          mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hpa () ()) =
            mk o ((U : Set S)ᶜ) R (v ^ 2) (arcTangle hpb () ()) := fun h =>
        mk_eq_of_class_eq (class_arcTangle_eq_of_curve_eq hfin hpa hpb hva hvb hcurve hinj
          fun _ => h)
      rcases lt_or_gt_of_ne hha with h | h <;> rcases lt_or_gt_of_ne hhb with h' | h'
      · rw [n1 h, m1 h', hsame (by nlinarith)]
      · rw [n1 h, m2 h']
        exact key hpa hpb hva hvb (fun t _ => rfl) hcurve h h'
      · rw [n2 h, m1 h']
        exact (key hpb hpa hvb hva hcurve (fun t _ => rfl) h' h).symm
      · rw [n2 h, m2 h', hsame (by nlinarith)]
    have hinj' : ∀ {a' : ℝ × ℝ → S × ℝ},
        (∀ t ∈ Icc (0 : ℝ) 1, (a' (t, 0)).1 = (a (t, 0)).1) →
        InjOn (fun t : ℝ => (a' (t, 0)).1) (Ioo 0 1) := fun h =>
      hinj.congr fun t ht => (h t (Ioo_subset_Icc_self ht)).symm
    rcases (T.vertex_eq_iff_transGen hne).1 hv with hc | hc <;>
      rcases hn₁ with ⟨hp, hn₁⟩ | ⟨hng, hn₁⟩ <;> rcases hm₁ with ⟨hp', hm₁⟩ | ⟨hng', hm₁⟩
    all_goals first
      | exact absurd hng' (not_preservesAt_neg_of_isSmooth hs₁ hs₂ hp)
      | exact absurd hng (not_preservesAt_neg_of_isSmooth hs₂ hs₁ hp')
      | skip
    · refine main 1 (hn₁.1 hc).2 (hn₁.1 hc).1 (hm₁.1 hc).2 (hm₁.1 hc).1
        fun ha' hb' hva' hvb' hca hcb hlt hgt => ?_
      simpa using smul_mk_eq_of_clockwise hfin hbd hs₁ (Or.inl ⟨hp, hc⟩) ha' hb' hva' hvb'
        (fun t ht => (hcb t ht).trans (hca t ht).symm)
        (fun t ht => ⟨(hin t ht).1, (hca t (Ioo_subset_Icc_self ht)).trans (hin t ht).2⟩)
        (hinj' hca) h0 h1 hlt hgt v
    · refine main (-1)
        (fun h => neg_eq_iff_eq_neg.1 ((hn₁.1 hc).2 h)) (fun h => neg_injective ((hn₁.1 hc).1 h))
        (fun h => neg_eq_iff_eq_neg.1 ((hm₁.1 hc).2 h)) (fun h => neg_injective ((hm₁.1 hc).1 h))
        fun {a'} {b'} ha' hb' hva' hvb' hca hcb hlt hgt => ?_
      exact smul_mk_eq_of_secondClockwise hfin hbd hs₁ (Or.inr ⟨hng, hc⟩) hva' hvb' ha' hb' hca
        hcb hin hinj h0 h1 hlt hgt v
    · refine main (-1) (hn₁.2.1 hc).1 (fun h => (hn₁.2.1 hc).2 h) (hm₁.2.1 hc).1
        (fun h => (hm₁.2.1 hc).2 h) fun {a'} {b'} ha' hb' hva' hvb' hca hcb hlt hgt => ?_
      exact smul_mk_eq_of_secondClockwise hfin hbd hs₁ (Or.inl ⟨hp, hc⟩) hva' hvb' ha' hb' hca
        hcb hin hinj h0 h1 hlt hgt v
    · refine main 1
        (fun h => neg_injective ((hn₁.2.1 hc).1 h))
        (fun h => neg_eq_iff_eq_neg.1 ((hn₁.2.1 hc).2 h))
        (fun h => neg_injective ((hm₁.2.1 hc).1 h))
        (fun h => neg_eq_iff_eq_neg.1 ((hm₁.2.1 hc).2 h))
        fun ha' hb' hva' hvb' hca hcb hlt hgt => ?_
      simpa using smul_mk_eq_of_clockwise hfin hbd hs₁ (Or.inr ⟨hng, hc⟩) ha' hb' hva' hvb'
        (fun t ht => (hcb t ht).trans (hca t ht).symm)
        (fun t ht => ⟨(hin t ht).1, (hca t (Ioo_subset_Icc_self ht)).trans (hin t ht).2⟩)
        (hinj' hca) h0 h1 hlt hgt v
  · have hno : ∀ {h₀ h₁ : ℝ} {j : ℤ}, IsSimultaneousExponent o T f k h₀ h₁ j → j = 0 := by
      intro h₀ h₁ j hj
      have n1 := fun h => hv ((T.vertex_eq_iff_transGen hne).2 (Or.inl h))
      have n2 := fun h => hv ((T.vertex_eq_iff_transGen hne).2 (Or.inr h))
      rcases hj with ⟨-, h⟩ | ⟨-, o₁, -, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · exact h.2.2 n1 n2
      · exact neg_eq_zero.1 (h.2.2 n1 n2)
    rw [hno hn, hno hm]
    refine congrArg _ (mk_eq_of_class_eq (class_arcTangle_eq_of_curve_eq hfin hpa hpb hva hvb
      hcurve hinj fun e => absurd ((hPeq (f, k) (f, k + 1)).1 ?_) hv))
    exact e0.symm.trans (e.trans e1)

end MullerSkein.IsEdgeClass

end Skein
