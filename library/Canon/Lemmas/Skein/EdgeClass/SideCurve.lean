/-
The curve under an arc along a side of a face, and the class of a band over a given curve.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.VerticalArcHeight
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.IdealTriangulationBoundary
import Canon.Skein.Muller.EdgeClass

/-!
# The curve under an arc along a side of a face

An arc along the side `k` of a face stands over an immersed curve which runs through the interior
of the face and whose ends are the marked points of the corners `k` and `k + 1`.  Two vertical
bands over one curve with finitely many marked points have one class when their ends are at
different points, or are at one point in the same order.

## Main results

* `Skein.MullerSkein.IsEdgeClass.IsSideArc.curve`: the curve and its properties;
* `Surface.IdealTriangulation.exists_vertexPoint`: the marked points of the corners;
* `Skein.class_arcTangle_eq_of_curve_eq`: the class depends on the curve and the order of the
  ends only.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {U : TopologicalSpace.Opens S} {F E : Type*}

/-- **The marked point of a corner**: in a compact surface minus finitely many points the points
of a face near a corner converge to a marked point, and two corners have the same one exactly
when they are at one ideal vertex. -/
theorem exists_vertexPoint [CompactSpace S] [T2Space S] (T : IdealTriangulation U F E)
    (hfin : ((U : Set S)ᶜ).Finite) :
    ∃ P : F × Fin 3 → S, (∀ e, P e ∉ U) ∧
      (∀ e e', P e = P e' ↔ T.vertex e.1 e.2 = T.vertex e'.1 e'.2) ∧
      ∀ e : F × Fin 3, Tendsto (fun x : idealTriangle => (T.faceMap e.1 x : S))
        (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) e.2) (𝓝 1)) (𝓝 (P e)) := by
  have := T.finite_faces
  have hj : Topology.IsOpenEmbedding (Subtype.val ∘ T.toHomeomorph : IdealRealization T.side → S) :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp T.toHomeomorph.isOpenEmbedding
  have hr : range (Subtype.val ∘ T.toHomeomorph : IdealRealization T.side → S) =
      ((U : Set S)ᶜ)ᶜ := by
    rw [compl_compl, range_comp, T.toHomeomorph.surjective.range_eq, image_univ]
    exact Subtype.range_coe
  refine ⟨IdealRealization.cornerLimit hfin hj hr,
    fun e => IdealRealization.cornerLimit_mem hfin hj hr e, fun e e' => ⟨fun h => ?_, fun h => ?_⟩,
    fun e => IdealRealization.tendsto_cornerLimit hfin hj hr e⟩
  · exact IdealRealization.quot_eq_of_cornerLimit_eq T.side_le_two hfin hj hr h
  · exact IdealRealization.cornerLimit_eq_of_quot_eq hfin hj hr h

end Surface.IdealTriangulation

namespace Skein

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}

/-- A preconnected component of a finite set is a point. -/
theorem eq_of_connectedComponentIn_eq_of_finite [T1Space S] (hX : X.Finite) {x y : S} (hx : x ∈ X)
    (hy : y ∈ X) (h : connectedComponentIn X x = connectedComponentIn X y) : x = y := by
  by_contra hne
  exact (isPreconnected_connectedComponentIn.infinite_of_nontrivial
    ⟨x, mem_connectedComponentIn hx, y, h ▸ mem_connectedComponentIn hy, hne⟩)
    (hX.subset (connectedComponentIn_subset _ _))

/-- **The class of a vertical band over a curve depends on the order of its two ends only**, and
on nothing when they are at different points. -/
theorem class_arcTangle_eq_of_curve_eq [T1Space S] (hX : X.Finite) {a b : ℝ × ℝ → S × ℝ}
    (ha : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hb : IsTangleParam I X (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b))
    (hva : ∀ p ∈ bandRect, (a p).1 = (a (p.1, 0)).1)
    (hvb : ∀ p ∈ bandRect, (b p).1 = (b (p.1, 0)).1)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, (b (t, 0)).1 = (a (t, 0)).1)
    (hinj : InjOn (fun t : ℝ => (a (t, 0)).1) (Ioo 0 1))
    (hord : (a (0, 0)).1 = (a (1, 0)).1 →
      0 < ((a (0, 0)).2 - (a (1, 0)).2) * ((b (0, 0)).2 - (b (1, 0)).2)) :
    (Quot.mk _ (arcTangle ha () ()) : StatedTangle.Class I X Unit) =
      Quot.mk _ (arcTangle hb () ()) := by
  obtain ⟨hγ, hγ', hζ, hpos, hdist⟩ := ha.curve_height hva
  obtain ⟨-, -, hξ, hpos', hdist'⟩ := hb.curve_height hvb
  set γ : ℝ → S := fun t => (a (t, 0)).1 with hγdef
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ I.boundary S ↔ t = 0 ∨ t = 1 := fun t ht => by
    rw [← ha.1.2.2.2.2.1 0 (t, 0) ⟨ht, h00⟩, ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  have hmem : γ 0 ∈ X ∧ γ 1 ∈ X :=
    ⟨(ha.2.1 0 0 (by simp) 0 h00).1, (ha.2.1 0 1 (by simp) 0 h00).1⟩
  have hsq : IsPreconnected (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isPreconnected_Icc.prod isPreconnected_Icc
  -- the two gaps between the ends keep their signs
  have hsign : γ 0 = γ 1 → ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1,
      0 < ((a (0, s)).2 - (a (1, s')).2) * ((b (0, s)).2 - (b (1, s')).2) := by
    intro e s hs s' hs'
    have hc : ∀ t ∈ ({0, 1} : Set ℝ), MapsTo (fun r : ℝ => (t, r)) (Icc (-1) 1) bandRect :=
      fun t ht r hr => ⟨by rcases ht with rfl | rfl <;> simp, hr⟩
    have hcont : ∀ {ζ : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ ζ bandRect →
        ContinuousOn (fun q : ℝ × ℝ => ζ (0, q.1) - ζ (1, q.2))
          (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun hζ =>
      (hζ.continuousOn.comp (continuous_const.prodMk continuous_fst).continuousOn
        fun q hq => hc 0 (by simp) hq.1).sub
      (hζ.continuousOn.comp (continuous_const.prodMk continuous_snd).continuousOn
        fun q hq => hc 1 (by simp) hq.2)
    by_contra hle
    obtain ⟨q, hq, hq0⟩ := hsq.intermediate_value (show (s, s') ∈ _ from ⟨hs, hs'⟩)
      (show ((0 : ℝ), (0 : ℝ)) ∈ _ from ⟨h00, h00⟩) ((hcont hζ).mul (hcont hξ))
      (show (0 : ℝ) ∈ Icc _ _ from ⟨le_of_not_gt hle, (hord e).le⟩)
    rcases mul_eq_zero.1 hq0 with h | h
    · exact hdist (congrArg _ e) _ hq.1 _ hq.2 (sub_eq_zero.1 h)
    · refine hdist' ?_ _ hq.1 _ hq.2 (sub_eq_zero.1 h)
      rw [hcurve 0 (left_mem_Icc.2 zero_le_one), hcurve 1 (right_mem_Icc.2 zero_le_one)]
      exact congrArg _ e
  set ζ : ℝ × ℝ → ℝ := fun p => (a p).2
  set ξ : ℝ × ℝ → ℝ := fun p => (b p).2
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => fun p : ℝ × ℝ => (γ p.1, (1 - u) * ζ p + u * ξ p)) := by
    intro u hu
    refine isTangleParam_curve_height (ζ := fun p => (1 - u) * ζ p + u * ξ p) _ hγ hγ'
      ((contDiffOn_const.mul hζ).add (contDiffOn_const.mul hξ)) (fun p hp => ?_) hinj hbd hmem
      fun hc s hs s' hs' e => ?_
    · have hd := (((hζ.differentiableOn (by simp) p hp).hasFDerivWithinAt.const_mul (1 - u)).add
        ((hξ.differentiableOn (by simp) p hp).hasFDerivWithinAt.const_mul u))
      rw [hd.fderivWithin (f := fun p => (1 - u) * ζ p + u * ξ p)
        ((uniqueDiffOn_Icc zero_lt_one).prod
        (uniqueDiffOn_Icc (by norm_num)) p hp)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rcases hu.1.eq_or_lt with rfl | hu0
      · simpa using hpos p hp
      · nlinarith [hpos p hp, mul_pos hu0 (hpos' p hp), hu.2]
    · have h := hsign (eq_of_connectedComponentIn_eq_of_finite hX hmem.1 hmem.2 hc) s hs s' hs'
      rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hu.1.eq_or_lt with rfl | hu0
      · linarith
      · nlinarith [mul_pos hu0 h2, mul_nonneg (sub_nonneg.2 hu.2) h1.le]
      · linarith
      · nlinarith [mul_pos hu0 (neg_pos.2 h2), mul_nonneg (sub_nonneg.2 hu.2) (neg_pos.2 h1).le]
  have e0 : arcTangle ha () () = arcTangle (hfam 0 (left_mem_Icc.2 zero_le_one)) () () :=
    StatedTangle.ext_of_fst_eq <| by
      rw [arcTangle_bands, arcTangle_bands]
      exact image_congr fun p hp => Prod.ext (hva p hp) (by simp [ζ])
  have e1 : arcTangle hb () () = arcTangle (hfam 1 (right_mem_Icc.2 zero_le_one)) () () :=
    StatedTangle.ext_of_fst_eq <| by
      rw [arcTangle_bands, arcTangle_bands]
      exact image_congr fun p hp => Prod.ext ((hvb p hp).trans (hcurve p.1 hp.1)) (by simp [ξ])
  rw [e0, e1]
  refine Quot.sound ⟨0, 1, fun _ i => i.elim0,
    fun u _ => fun p : ℝ × ℝ => (γ p.1, (1 - u) * ζ p + u * ξ p), fun _ _ => (),
    ⟨fun i => i.elim0, fun _ => ?_⟩, hfam, ?_, ?_⟩
  · refine (hγ.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
      fun p hp => hp.2.1).prodMk (ContDiffOn.contMDiffOn ?_)
    have hs : MapsTo (fun p : ℝ × ℝ × ℝ => p.2) (univ ×ˢ bandRect) bandRect := fun p hp => hp.2
    exact (((contDiff_const.sub contDiff_fst).contDiffOn.mul
      (hζ.comp contDiff_snd.contDiffOn hs)).add
      (contDiff_fst.contDiffOn.mul (hξ.comp contDiff_snd.contDiffOn hs)))
  · simp [arcTangle]
  · simp [arcTangle]

end Band

namespace MullerSkein.IsEdgeClass.IsSideArc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {U : TopologicalSpace.Opens S} {F E : Type*} {T : Surface.IdealTriangulation U F E} {f : F}
  {k : Fin 3} {a : ℝ × ℝ → S × ℝ}

/-- The cross sections of an arc along a side are vertical. -/
theorem fst_eq (h : IsSideArc T f k a) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (a p).1 = (a (p.1, 0)).1 := by
  obtain ⟨c, hparam, hface, -⟩ := h
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨t, s⟩ := p
  obtain ⟨⟨ht0, ht1⟩, hs⟩ := hp
  rcases ht0.eq_or_lt with rfl | ht0
  · exact (hparam.2.1 0 0 (by simp) s hs).2
  rcases ht1.eq_or_lt with rfl | ht1
  · exact (hparam.2.1 0 1 (by simp) s hs).2
  · exact ((hface t ⟨ht0, ht1⟩).2 s hs).trans ((hface t ⟨ht0, ht1⟩).2 0 hz).symm

/-- **The curve under an arc along a side** runs inside the face from the marked point of the
corner `k` to that of the corner `k + 1`. -/
theorem curve [T2Space S] (h : IsSideArc T f k a) {P : F × Fin 3 → S}
    (hP : ∀ e : F × Fin 3, Tendsto (fun x : Surface.idealTriangle => (T.faceMap e.1 x : S))
      (comap (fun x : Surface.idealTriangle => (x : Fin 3 → ℝ) e.2) (𝓝 1)) (𝓝 (P e))) :
    ∃ (γ : ℝ → S) (c : ℝ → Surface.idealTriangle), γ = (fun t => (a (t, 0)).1) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t ≠ 0) ∧
      InjOn γ (Ioo 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1) ∧
      γ 0 = P (f, k) ∧ γ 1 = P (f, k + 1) ∧ γ 0 ∉ U ∧ γ 1 ∉ U ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (∀ i, 0 < (c t : Fin 3 → ℝ) i) ∧ γ t = (T.faceMap f (c t) : S)) ∧
      Tendsto (fun t => (c t : Fin 3 → ℝ) k) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => (c t : Fin 3 → ℝ) (k + 1)) (𝓝[<] 1) (𝓝 1) := by
  have hv := fun p hp => h.fst_eq (p := p) hp
  obtain ⟨c, hparam, hface, hinj, h0, h1⟩ := h
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hγ, hγ', -⟩ := hparam.curve_height hv
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, (a (t, 0)).1 = (T.faceMap f (c t) : S) := fun t ht =>
    (hface t ht).2 0 hz
  have hend : ∀ (l : Filter ℝ) (t₀ : ℝ) (i : Fin 3), t₀ ∈ Icc (0 : ℝ) 1 → l ≤ 𝓝 t₀ →
      Ioo (0 : ℝ) 1 ∈ l → l.NeBot → Tendsto (fun t => (c t : Fin 3 → ℝ) i) l (𝓝 1) →
      (a (t₀, 0)).1 = P (f, i) := by
    intro l t₀ i ht₀ hl hIoo _ hi
    have hs : l ≤ 𝓝[Icc 0 1] t₀ :=
      le_inf hl (le_principal_iff.2 (mem_of_superset hIoo Ioo_subset_Icc_self))
    refine tendsto_nhds_unique ((hγ.continuousOn t₀ ht₀).mono_left hs) ?_
    refine ((hP (f, i)).comp (tendsto_comap_iff.2 hi)).congr' ?_
    filter_upwards [hIoo] with t ht using (hin t ht).symm
  refine ⟨_, c, rfl, hγ, hγ', fun t ht t' ht' e => ?_, fun t ht => ?_, ?_, ?_, ?_, ?_,
    fun t ht => ⟨(hface t ht).1, hin t ht⟩, h0, h1⟩
  · simp only [hin t ht, hin t' ht'] at e
    exact hinj ht ht' (T.eq_of_faceMap_eq_of_pos (hface t ht).1 (Subtype.ext e)).2
  · rw [← hparam.1.2.2.2.2.1 0 (t, 0) ⟨ht, hz⟩, ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  · exact hend _ 0 k (left_mem_Icc.2 zero_le_one) nhdsWithin_le_nhds
      (Ioo_mem_nhdsGT zero_lt_one) inferInstance h0
  · exact hend _ 1 (k + 1) (right_mem_Icc.2 zero_le_one) nhdsWithin_le_nhds
      (Ioo_mem_nhdsLT zero_lt_one) inferInstance h1
  · exact (hparam.2.1 0 0 (by simp) 0 hz).1
  · exact (hparam.2.1 0 1 (by simp) 0 hz).1

end MullerSkein.IsEdgeClass.IsSideArc

end Skein
