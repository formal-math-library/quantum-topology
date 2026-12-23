/-
An isotopy of a marked surface moves multicurves through multicurves.
-/
import Canon.Lemmas.Links5.Proofs.Multicurves.IsotopyOfMotion
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.MulticurveMotion

/-!
# Flat links moved by an isotopy of the surface

An isotopy of a marked surface that fixes the marked points and carries the curves of one flat link
onto those of another moves the one link through flat links into the other.  On the way the heights
and the lengths of the framing vectors are changed into those of the second link.

## Main results

* `Links5.exists_contMDiff_heights`: heights and lengths of a flat link as functions on the surface.
* `Links5.isIsotopic_of_isotopy`: the motion of the link.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff
open Canon Canon.Skein Canon.MarkedSurface

noncomputable section

namespace Links5

variable {S : MarkedSurface}

/-- The heights and the lengths of the framing vectors of a link without crossings are given by
smooth functions on the surface. -/
theorem exists_contMDiff_heights {T : Tangle S.punctured} (hT : T.IsEmbeddedDiagram) :
    ∃ G : S.carrier → ℝ × ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ G ∧
      ∀ k ∈ T.support, G (k.proj.1 : S.carrier) = (k.height, k.vector.2) := by
  classical
  let f : S.carrier → ℝ × ℝ := fun x =>
    if hx : ∃ k ∈ T.support, (k.proj.1 : S.carrier) = x then (hx.choose.height, hx.choose.vector.2)
    else 0
  have hf : ∀ k ∈ T.support, f (k.proj.1 : S.carrier) = (k.height, k.vector.2) := fun k hk => by
    have hx : ∃ k' ∈ T.support, (k'.proj.1 : S.carrier) = k.proj.1 := ⟨k, hk, rfl⟩
    have hk' : hx.choose = k := by
      obtain ⟨p, hp⟩ := (T.range_pointAt.symm ▸ hx.choose_spec.1 : hx.choose ∈ range T.pointAt)
      obtain ⟨q, hq⟩ := (T.range_pointAt.symm ▸ hk : k ∈ range T.pointAt)
      refine T.eq_of_mem_support hx.choose_spec.1 hk ?_
      rw [← hp, ← hq]
      exact hT.proj_eq (by rw [hp, hq]; exact Subtype.ext hx.choose_spec.2)
    simp only [f, dif_pos hx, hk']
  have hloop : ∀ i t, T.loop i t ∈ T.support := fun i t => Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ T.support := fun i t ht =>
    Or.inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  obtain ⟨G, hG, hGc, hGa⟩ := (isMovingCurves_const hT).exists_contMDiff_eq 0 (f := f)
    (fun i => by
      rw [show (fun t => f ((T.loop i t).proj.1 : S.carrier)) = _ from
        funext fun t => hf _ (hloop i t)]
      exact (contMDiff_iff_contDiff.1 (contMDiff_height.comp
        (T.isTangleBand.loops.smooth i))).prodMk (contMDiff_iff_contDiff.1
          (contMDiff_vectorSnd.comp (T.isTangleBand.loops.smooth i))))
    (fun i => ContDiffOn.congr ((contMDiffOn_iff_contDiffOn.1
        (contMDiff_height.comp_contMDiffOn (T.isTangleBand.smooth i))).prodMk
        (contMDiffOn_iff_contDiffOn.1 (contMDiff_vectorSnd.comp_contMDiffOn
          (T.isTangleBand.smooth i)))) fun t ht => hf _ (harc i t ht))
  refine ⟨G, hG, fun k hk => ?_⟩
  rw [← hf k hk]
  rcases hk with hk | hk
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hk
    exact hGc i t
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hk
    exact hGa i t ht

/-- A point of a link with vertical framing is given by its place, its height and the length of its
framing vector. -/
theorem vertPoint_pointAt {T : Tangle S.punctured} (hT : T.IsVertical) (p : T.Param) :
    vertPoint (T.pointAt p).proj.1 (T.pointAt p).height (T.pointAt p).vector.2 = T.pointAt p := by
  obtain ⟨c, e⟩ : ∃ c, (T.pointAt p).vector = (0, c) := by
    rcases p with ⟨i, t⟩ | ⟨i, t, ht⟩
    exacts [(hT.loop i t).imp fun _ h => h.2, (hT.arc i t ht).imp fun _ h => h.2]
  rw [e]
  exact (eq_vertPoint e).symm

/-- A stage of a change of heights of a flat link is flat, if the order of the heights along the
boundary is kept. -/
theorem isFlat_stage {T : Tangle S.punctured} (h : IsFlat T) (H : T.Heights) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsFlat ⟨_, _, _, _, H.isTangleBand_stage h.1.isVertical hσ⟩ := by
  refine ⟨⟨fun i t => ?_, fun i t ht => ?_, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2⟩, h.2.1,
    fun p q hpq => ?_⟩
  · obtain ⟨c, hc, e⟩ := h.1.1 i t
    exact ⟨_, Tangle.convexComb_pos hσ (by simpa [e] using hc) (H.loopLength_pos i t), rfl⟩
  · obtain ⟨c, hc, e⟩ := h.1.2.1 i t ht
    exact ⟨_, Tangle.convexComb_pos hσ (by simpa [e] using hc) (H.arcLength_pos i t ht), rfl⟩
  · have h1 : (T.endPoint p).height < (T.endPoint q).height := h.2.2 p q hpq
    have h2 := H.mul_pos (T.endParam p) (T.endParam q) (fun e => h1.ne (congrArg Prod.snd e))
      (Or.inr (sameBoundaryEdge_of_boundaryPrecedes hpq))
    have h3 := neg_of_mul_pos_right h2 (sub_neg.2 h1).le
    have h4 := Tangle.convexComb_pos hσ (sub_pos.2 h1) (neg_pos.2 h3)
    show (1 - σ) * (T.endPoint p).height + σ * H.heightAt (T.endParam p) <
      (1 - σ) * (T.endPoint q).height + σ * H.heightAt (T.endParam q)
    have h5 : 0 < (1 - σ) * ((T.endPoint q).height - (T.endPoint p).height) +
      σ * -(H.heightAt (T.endParam p) - H.heightAt (T.endParam q)) := h4
    linarith

/-- An isotopy of the surface that fixes the marked points, as a family of diffeomorphisms of the
surface without them. -/
theorem exists_punctured_isotopy
    (Θ : (ℝ × S.carrier) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S.carrier))
    (h1 : ∀ x, (Θ x).1 = x.1) (hb : ∀ t, ∀ b ∈ (S.marked : Set S.carrier), Θ (t, b) = (t, b)) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × S.punctured => Φ p.1 p.2) ∧
      ∀ t x, (Φ t x : S.carrier) = (Θ (t, x)).2 := by
  have h1' : ∀ x, (Θ.symm x).1 = x.1 := fun x => by
    rw [← h1 (Θ.symm x), Θ.apply_symm_apply]
  have hm : ∀ t (x : S.punctured), (Θ (t, (x : S.carrier))).2 ∈ S.punctured := fun t x hx =>
    x.2 (by
      have h2 : Θ (t, (x : S.carrier)) = (t, (Θ (t, (x : S.carrier))).2) := Prod.ext (h1 _) rfl
      have h3 : (x : S.carrier) = (Θ (t, (x : S.carrier))).2 :=
        congrArg Prod.snd (Θ.injective (h2.trans (hb t _ hx).symm))
      exact h3 ▸ hx)
  have hm' : ∀ t (x : S.punctured), (Θ.symm (t, (x : S.carrier))).2 ∈ S.punctured := fun t x hx =>
    x.2 (by
      have h2 : Θ.symm (t, (x : S.carrier)) = (t, (Θ.symm (t, (x : S.carrier))).2) :=
        Prod.ext (h1' _) rfl
      have h3 := hb t _ hx
      rw [← h2, Θ.apply_symm_apply] at h3
      have h4 : (x : S.carrier) = (Θ.symm (t, (x : S.carrier))).2 := congrArg Prod.snd h3
      exact h4 ▸ hx)
  have hval : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓘(ℝ).prod (𝓡∂ 2)) ∞
      fun p : ℝ × S.punctured => (p.1, (p.2 : S.carrier)) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have hs : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × S.punctured => (⟨_, hm p.1 p.2⟩ : S.punctured) := fun p =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ p).1
      (contMDiff_snd.comp (Θ.contMDiff.comp hval) p)
  have hs' : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × S.punctured => (⟨_, hm' p.1 p.2⟩ : S.punctured) := fun p =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ p).1
      (contMDiff_snd.comp (Θ.symm.contMDiff.comp hval) p)
  refine ⟨fun t =>
    { toFun := fun x => ⟨_, hm t x⟩
      invFun := fun x => ⟨_, hm' t x⟩
      left_inv := fun x => Subtype.ext ?_
      right_inv := fun x => Subtype.ext ?_
      contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hs'.comp (contMDiff_const.prodMk contMDiff_id) }, hs, fun _ _ => rfl⟩
  · have h2 : Θ (t, (x : S.carrier)) = (t, (Θ (t, (x : S.carrier))).2) := Prod.ext (h1 _) rfl
    show (Θ.symm (t, (Θ (t, (x : S.carrier))).2)).2 = x
    rw [← h2, Θ.symm_apply_apply]
  · have h2 : Θ.symm (t, (x : S.carrier)) = (t, (Θ.symm (t, (x : S.carrier))).2) :=
      Prod.ext (h1' _) rfl
    show (Θ (t, (Θ.symm (t, (x : S.carrier))).2)).2 = x
    rw [← h2, Θ.apply_symm_apply]

/-- **Isotopies of the surface move flat links.**  If an isotopy of the surface that fixes the
marked points carries the curves of one flat link onto those of another, then the first link moves
through flat links into the second. -/
theorem isIsotopic_of_isotopy {C C' : S.FlatMulticurve}
    (Θ : (ℝ × S.carrier) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S.carrier))
    (h1 : ∀ x, (Θ x).1 = x.1) (h0 : ∀ x, Θ (0, x) = (0, x))
    (hb : ∀ t, ∀ b ∈ (S.marked : Set S.carrier), Θ (t, b) = (t, b))
    (him : (fun x => (Θ (1, x)).2) '' curves C.link.toTangle = curves C'.link.toTangle) :
    C.IsIsotopic C' := by
  obtain ⟨Φ, hΦ, hΦΘ⟩ := exists_punctured_isotopy Θ h1 hb
  have hΦ0 : ∀ y, Φ 0 y = y := fun y => Subtype.ext (by rw [hΦΘ, h0])
  obtain ⟨G, hG, hGC⟩ := exists_contMDiff_heights C'.isFlat.1
  set T := C.link.toTangle with hTdef
  set T' := C'.link.toTangle with hTdef'
  -- the heights and lengths of the second link at the moved points of the first
  let A : S.punctured → ℝ × ℝ := fun x => G (Φ 1 x : S.carrier)
  have hA : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ A :=
    hG.comp (contMDiff_subtype_val.comp (Φ 1).contMDiff)
  have hover : ∀ p : T.Param, ∃ q : T'.Param, (T'.pointAt q).proj.1 = Φ 1 (T.pointAt p).proj.1 ∧
      A (T.pointAt p).proj.1 = ((T'.pointAt q).height, (T'.pointAt q).vector.2) := fun p => by
    have hp : ((T.pointAt p).proj.1 : S.carrier) ∈ curves T :=
      ⟨_, T.range_pointAt ▸ mem_range_self p, rfl⟩
    obtain ⟨k, hk, hkp⟩ := him.subset (mem_image_of_mem _ hp)
    obtain ⟨q, rfl⟩ := (T'.range_pointAt.symm ▸ hk : k ∈ range T'.pointAt)
    have hq : (T'.pointAt q).proj.1 = Φ 1 (T.pointAt p).proj.1 :=
      Subtype.ext (hkp.trans (hΦΘ 1 _).symm)
    exact ⟨q, hq, by rw [← hGC _ hk, hq]⟩
  have hmem : ∀ q : T'.Param, (T'.pointAt q).height ∈ Ioo (0 : ℝ) 1 ∧
      0 < (T'.pointAt q).vector.2 := by
    rintro (⟨i, t⟩ | ⟨i, t, ht⟩)
    · obtain ⟨c, hc, e⟩ := C'.isFlat.1.1 i t
      exact ⟨T'.isTangleBand.loop_height i t, (congrArg Prod.snd e).symm ▸ hc⟩
    · obtain ⟨c, hc, e⟩ := C'.isFlat.1.2.1 i t ht
      exact ⟨T'.isTangleBand.arc_height i t ht, (congrArg Prod.snd e).symm ▸ hc⟩
  have hAmem : ∀ p : T.Param, (A (T.pointAt p).proj.1).1 ∈ Ioo (0 : ℝ) 1 ∧
      0 < (A (T.pointAt p).proj.1).2 := fun p => by
    obtain ⟨q, -, hq⟩ := hover p
    rw [hq]
    exact hmem q
  -- their order along the boundary
  have hends : ∀ e e' : T.End, S.BoundaryPrecedes (T.endPoint e).proj.1 (T.endPoint e').proj.1 →
      (A (T.endPoint e).proj.1).1 < (A (T.endPoint e').proj.1).1 := fun e e' hee => by
    have hend : ∀ e : T.End, ∃ r : T'.End, (T'.endPoint r).proj.1 = Φ 1 (T.endPoint e).proj.1 ∧
        (A (T.endPoint e).proj.1).1 = (T'.endPoint r).height := fun e => by
      obtain ⟨q, hq, hAq⟩ := hover (T.endParam e)
      obtain ⟨r, hr⟩ := T'.exists_endPoint_of_mem_support (T'.range_pointAt ▸ mem_range_self q)
        (hq ▸ (isBoundaryPoint_diffeomorph (Φ 1) _).2 (T.isTangleBand.end_boundary e.1 e.2))
      exact ⟨r, hr ▸ hq, hr ▸ congrArg Prod.fst hAq⟩
    obtain ⟨r, hr, hAr⟩ := hend e
    obtain ⟨r', hr', hAr'⟩ := hend e'
    rw [hAr, hAr']
    refine C'.isFlat.2.2 r r' ?_
    rw [hr, hr']
    exact boundaryPrecedes_family hΦ hΦ0 1 (C.isLink.2 e) hee
  have hmul : ∀ p q : T.Param, (T.pointAt p).proj ≠ (T.pointAt q).proj →
      (T.pointAt p).proj.1 = (T.pointAt q).proj.1 ∨
        SameBoundaryEdge (T.pointAt p).proj.1 (T.pointAt q).proj.1 →
      0 < ((T.pointAt p).height - (T.pointAt q).height) *
        ((A (T.pointAt p).proj.1).1 - (A (T.pointAt q).proj.1).1) := by
    intro p q hne h
    have hne' : (T.pointAt p).proj.1 ≠ (T.pointAt q).proj.1 := fun e => hne (C.isFlat.1.proj_eq e)
    replace h := h.resolve_left hne'
    obtain ⟨e, he⟩ := T.exists_endPoint_of_mem_support (T.range_pointAt ▸ mem_range_self p)
      h.mem_boundary
    obtain ⟨e', he'⟩ := T.exists_endPoint_of_mem_support (T.range_pointAt ▸ mem_range_self q)
      h.symm.mem_boundary
    rw [← he, ← he'] at h hne' ⊢
    rcases boundaryPrecedes_or h hne' with hp | hp
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (C.isFlat.2.2 e e' hp)) (sub_neg.2 (hends e e' hp))
    · exact mul_pos (sub_pos.2 (C.isFlat.2.2 e' e hp)) (sub_pos.2 (hends e' e hp))
  have hAl : ∀ i, ContDiff ℝ ∞ fun t => A (T.loop i t).proj.1 := fun i =>
    contMDiff_iff_contDiff.1 (hA.comp (contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)))
  have hAa : ∀ i, ContDiffOn ℝ ∞ (fun t => A (T.arc i t).proj.1) (Icc 0 1) := fun i =>
    contMDiffOn_iff_contDiffOn.1
      (hA.comp_contMDiffOn (contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth i)))
  let H : T.Heights :=
    { loopHeight := fun i t => (A (T.loop i t).proj.1).1
      loopLength := fun i t => (A (T.loop i t).proj.1).2
      arcHeight := fun i t => (A (T.arc i t).proj.1).1
      arcLength := fun i t => (A (T.arc i t).proj.1).2
      contDiff_loopHeight := fun i => contDiff_fst.comp (hAl i)
      contDiff_loopLength := fun i => contDiff_snd.comp (hAl i)
      contDiffOn_arcHeight := fun i => contDiff_fst.comp_contDiffOn (hAa i)
      contDiffOn_arcLength := fun i => contDiff_snd.comp_contDiffOn (hAa i)
      periodic_loopHeight := fun i t => by simp only [T.isTangleBand.loops.periodic i t]
      periodic_loopLength := fun i t => by simp only [T.isTangleBand.loops.periodic i t]
      loopHeight_mem := fun i t => (hAmem (.inl (i, t))).1
      arcHeight_mem := fun i t ht => (hAmem (.inr (i, ⟨t, ht⟩))).1
      loopLength_pos := fun i t => (hAmem (.inl (i, t))).2
      arcLength_pos := fun i t ht => (hAmem (.inr (i, ⟨t, ht⟩))).2
      mul_pos := fun p q hne h => by
        have := hmul p q hne h
        rcases p with p | p <;> rcases q with q | q <;> exact this }
  have hv := C.isFlat.1.isVertical
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hm : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (S.punctured × ℝ) => thickMap (Φ p.1) p.2 :=
    (hΦ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hid : ∀ q : FramedPoint S.punctured,
      tangentMap thickeningModel thickeningModel (thickMap (Φ 0)) q = q := fun q => by
    rw [show thickMap (Φ 0) = id from funext fun z => Prod.ext (hΦ0 z.1) rfl, tangentMap_id]
    rfl
  refine ⟨fun i p => tangentMap thickeningModel thickeningModel (thickMap (Φ p.1))
      (H.loopStage (Real.smoothTransition p.1) i p.2),
    fun i p => tangentMap thickeningModel thickeningModel (thickMap (Φ p.1))
      (H.arcStage (Real.smoothTransition p.1) i p.2),
    fun s => ((⟨_, _, _, _, H.isTangleBand_stage hv (hσ s)⟩ :
      Tangle S.punctured).map (Φ s)).isTangleBand, fun i => ?_, fun i => ?_,
    fun s => (isFlat_stage C.isFlat H (hσ s)).map_family hΦ hΦ0 C.isLink.2 s,
    fun i t => ?_, fun i t ht => ?_, ?_⟩
  · exact (contMDiff_tangentMap_family (g := fun x => thickMap (Φ x)) hm).comp
      (contDiff_fst.contMDiff.prodMk (H.contMDiff_loopStage_family i))
  · exact (contMDiff_tangentMap_family (g := fun x => thickMap (Φ x)) hm).comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk (H.contMDiffOn_arcStage_family i))
  · refine (hid _).trans ((?_ : _ = _).trans (vertPoint_pointAt hv (.inl (i, t))))
    simp [Tangle.Heights.loopStage, Tangle.pointAt]
    rfl
  · refine (hid _).trans ((?_ : _ = _).trans (vertPoint_pointAt hv (.inr (i, ⟨t, ht⟩))))
    simp [Tangle.Heights.arcStage, Tangle.pointAt]
    rfl
  · let P : T.Param → FramedPoint S.punctured := fun p =>
      vertPoint (Φ 1 (T.pointAt p).proj.1) (A (T.pointAt p).proj.1).1 (A (T.pointAt p).proj.1).2
    have hpt : ∀ (x : S.punctured) (h l : ℝ), tangentMap thickeningModel thickeningModel
        (thickMap (Φ 1)) (vertPoint x h l) = vertPoint (Φ 1 x) h l := fun x h l =>
      eq_vertPoint (vector_map_of_vertical (Φ 1) rfl)
    have hP : ∀ p q, (T'.pointAt q).proj.1 = Φ 1 (T.pointAt p).proj.1 → P p = T'.pointAt q :=
      fun p q hpq => by
        have hA' : A (T.pointAt p).proj.1 = ((T'.pointAt q).height, (T'.pointAt q).vector.2) := by
          rw [← hGC _ (T'.range_pointAt ▸ mem_range_self q), hpq]
        have := vertPoint_pointAt C'.isFlat.1.isVertical q
        simp only [P, hA', ← hpq]
        exact this
    rw [← Tangle.range_pointAt]
    refine Eq.trans (congrArg range (funext fun p => ?_) : _ = range P) ?_
    · rcases p with ⟨i, t⟩ | ⟨i, t⟩
      · refine Eq.trans (congrArg (tangentMap _ _ (thickMap (Φ 1))) ?_) (hpt _ _ _)
        simp [Tangle.Heights.loopStage, H]
        rfl
      · refine Eq.trans (congrArg (tangentMap _ _ (thickMap (Φ 1))) ?_) (hpt _ _ _)
        simp [Tangle.Heights.arcStage, H]
        rfl
    · refine subset_antisymm (range_subset_iff.2 fun p => ?_) fun k hk => ?_
      · obtain ⟨q, hq, -⟩ := hover p
        exact hP p q hq ▸ T'.range_pointAt ▸ mem_range_self q
      · obtain ⟨_, ⟨k', hk', rfl⟩, hkk⟩ := him.symm.subset (mem_image_of_mem _ hk)
        obtain ⟨q, rfl⟩ := (T'.range_pointAt.symm ▸ hk : k ∈ range T'.pointAt)
        obtain ⟨p, rfl⟩ := (T.range_pointAt.symm ▸ hk' : k' ∈ range T.pointAt)
        exact ⟨p, hP p q (Subtype.ext (hkk.symm.trans (hΦΘ 1 _).symm))⟩

end Links5
