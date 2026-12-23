/-
A handle along a knot that bounds a slice disc: the flat sphere in the trace.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.CoreDisc
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SeamChart
import Canon.Lemmas.TopManifold.SliceDiscBasic

/-!
# The trace over a slice disc

Let the sphere be the boundary of a compact 4-manifold `Q` in which a knot `k` bounds a slice
disc `D`.  Attaching the handle along a tube of `k` gives a compact 4-manifold `P` bounded by the
surgery along the parallel of the tube, and the disc with the core of the handle is a closed
surface that is flat and lies in the interior.

Route: the core is a product in the collar of the handle, so it meets a boundary chart of the disc
flatly (`FarTopology.CG.hasFlatChartAt_seam`).

## Main results

* `FarTopology.CG.exists_traceBoundary`: the boundary of the trace.
* `FarTopology.CG.traceSphere`, `FarTopology.CG.hasFlatChartAt_traceSphere`: the flat surface.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open scoped Manifold NNReal

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)}

/-- Exchanging the two factors of the handle. -/
def handleSwap : Handle ≃ₜ Handle :=
  (Homeomorph.prodComm ℂ ℂ).subtype fun p => by
    show p ∈ closedBall (0 : ℂ × ℂ) 1 ↔ p.swap ∈ closedBall (0 : ℂ × ℂ) 1
    simp [Prod.norm_def, max_comm]

/-- The swap of the handle exchanges the two coordinates. -/
theorem coe_handleSwap (p : Handle) : (handleSwap p).1 = (p.1.2, p.1.1) := rfl

/-- The point `(p₂, p₁)` of the handle for the point `(p₁, p₂)` of the new solid torus. -/
def newTorusPoint : C(closedBall (0 : ℂ) 1 × Circle, Handle) :=
  ⟨fun p => ⟨((p.2 : ℂ), (p.1 : ℂ)), mem_closedBall_zero_iff.2 (by
    rw [Prod.norm_mk, Circle.norm_coe, max_eq_left (mem_closedBall_zero_iff.1 p.1.2)])⟩,
    (by fun_prop : Continuous fun p : closedBall (0 : ℂ) 1 × Circle =>
      ((p.2 : ℂ), (p.1 : ℂ))).subtype_mk _⟩

/-- **The boundary of the trace is the surgery along the parallel.** -/
theorem exists_traceBoundary (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) :
    ∃ eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus), IsEmbedding eP ∧
      range eP = boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus) ∧
      (∀ x : T.exterior, eP (T.toSurgery x) = inlMap _ _ (e x)) ∧
      ∀ p, eP (T.newTorus p) = inrMap _ _ (newTorusPoint p) := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hs : range (e ∘ T.circleTubeMap) ⊆ boundary 4 Q :=
    (range_comp_subset_range _ _).trans heb.subset
  have hH := isTopologicalManifold_handle
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hlinj : Injective l := (isClosedEmbedding_inlMap hQ hj hH isEmbedding_handleTorus).injective
  have hrinj : Injective r := (isClosedEmbedding_inrMap hQ hj hH isEmbedding_handleTorus).injective
  have hseam : ∀ (t : ℝ) (v : Circle),
      l (e (T 0 (t, (v : ℂ)))) = r (newTorusPoint (SolidTorusExtension.circleToDisc
        (Circle.exp t), v)) := by
    intro t v
    refine (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).2
      ⟨(Circle.exp t, (v : ℂ)), (Circle.norm_coe v).le, ?_, Subtype.ext ?_⟩
    · rw [comp_apply, T.circleTubeMap_exp]
    · rw [handleTorus_of_norm_le (Circle.norm_coe v).le]
      rfl
  have hglue : ∀ y, l (e (T.framingTorus y)) = r (newTorusPoint
      (Manifold3.torusToSolidTorus y)) := by
    rintro ⟨u, v⟩
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
    rw [T.framingTorus_exp, hseam t v]
    rfl
  let eP : C(T.ZeroSurgerySpace, Glued (e ∘ T.circleTubeMap) handleTorus) :=
    ⟨GluedSpace.desc (fun x : T.exterior => l (e x)) (fun p => r (newTorusPoint p)) hglue,
      GluedSpace.continuous_desc (f := fun x : T.exterior => l (e x))
        (g := fun p => r (newTorusPoint p)) hglue
        (l.continuous.comp (e.continuous.comp continuous_subtype_val))
        (r.continuous.comp newTorusPoint.continuous)⟩
  have hext : ∀ x : T.exterior, eP (T.toSurgery x) = l (e x) := fun x => rfl
  have hnew : ∀ p, eP (T.newTorus p) = r (newTorusPoint p) := fun p => rfl
  have hmix : ∀ x p, l (e (x : T.exterior)) = r (newTorusPoint p) →
      T.toSurgery x = T.newTorus p := by
    intro x p h
    obtain ⟨⟨u, v⟩, hv, hx, hp⟩ :=
      (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
    have hp' := congrArg Subtype.val hp
    rw [handleTorus_of_norm_le hv] at hp'
    obtain ⟨hp₂, hp₁⟩ := Prod.ext_iff.1 hp'
    refine T.toSurgery_eq_newTorus_iff.2 ⟨t, ?_, ?_⟩
    · rw [← he.injective hx, T.circleTubeMap_exp]
      exact congrArg (fun w => T 0 (t, w)) hp₂
    · exact hp₁.symm.trans (Circle.coe_exp t)
  have hinj : Injective eP := by
    intro a b h
    rcases T.surgery_cases a with ⟨x, rfl⟩ | ⟨p, rfl⟩ <;>
      rcases T.surgery_cases b with ⟨y, rfl⟩ | ⟨q, rfl⟩
    · rw [hext, hext] at h
      exact congrArg _ (Subtype.ext (he.injective (hlinj h)))
    · exact hmix x q h
    · exact (hmix y p h.symm).symm
    · rw [hnew, hnew] at h
      have h' := congrArg Subtype.val (hrinj h)
      exact congrArg _ (Prod.ext (Subtype.ext (Prod.ext_iff.1 h').2)
        (Circle.ext (Prod.ext_iff.1 h').1))
  have := t2Space_glued hQ hj hH isEmbedding_handleTorus
  refine ⟨eP, (eP.continuous.isClosedEmbedding hinj).isEmbedding, ?_, hext, hnew⟩
  rw [boundary_glued hQ hj hs hH isEmbedding_handleTorus range_handleTorus_subset,
    boundary_handle_diff]
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    rcases T.surgery_cases a with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · refine Or.inl ⟨_, ⟨heb.subset (mem_range_self _), ?_⟩, (hext x).symm⟩
      rintro ⟨⟨u, v⟩, hv, hx⟩
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
      have hx' : T 0 (t, v) = (x : Sphere₃) := by
        rw [← T.circleTubeMap_exp]; exact he.injective hx
      exact (not_le.2 hv) (T.apply_mem_exterior_iff.1 (hx'.symm ▸ x.2))
    · exact Or.inr ⟨_, Circle.norm_coe p.2, (hnew p).symm⟩
  · rintro (⟨q, ⟨hq, hn⟩, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨x, rfl⟩ := heb.superset hq
      have hx : x ∈ T.exterior := by
        by_contra hx
        rw [Tube.exterior, mem_compl_iff, not_not] at hx
        obtain ⟨i', ⟨t, v⟩, hv, rfl⟩ := mem_iUnion.1 hx
        obtain rfl : i' = 0 := Subsingleton.elim _ _
        exact hn ⟨(Circle.exp t, v), mem_ball_zero_iff.1 hv.2,
          by rw [comp_apply, T.circleTubeMap_exp]⟩
      exact ⟨_, hext ⟨x, hx⟩⟩
    · set u : Circle := ⟨p.1.1, mem_sphere_zero_iff_norm.2 hp⟩
      exact ⟨_, hnew (⟨p.1.2, mem_closedBall_zero_iff.2 (norm_snd_handle p)⟩, u)⟩

variable (e T)

/-- The surface made of a set and the core of the handle. -/
def traceSphere (D : Set Q) : Set (Glued (e ∘ T.circleTubeMap) handleTorus) :=
  inlMap _ _ '' D ∪ inrMap _ _ '' {p | p.1.1 = 0}

variable {e T}

omit [CompactSpace Q] in
/-- **The surface is flat, closed and in the interior.** -/
theorem hasFlatChartAt_traceSphere (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) {D : Set Q} {k : Fin 1 × Circle → Sphere₃}
    (hD : IsSliceDisc D (e '' range k)) (hk : ∀ i t, k (i, Circle.exp t) = L i t) :
    IsClosed (traceSphere T e D) ∧
      (∀ x ∈ traceSphere T e D, HasFlatChartAt 4 2 (traceSphere T e D) x) ∧
      Disjoint (traceSphere T e D) (boundary 4 (Glued (e ∘ T.circleTubeMap) handleTorus)) := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hH := isTopologicalManifold_handle
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l := isClosedEmbedding_inlMap hQ hj hH isEmbedding_handleTorus
  have hr : IsClosedEmbedding r := isClosedEmbedding_inrMap hQ hj hH isEmbedding_handleTorus
  set S := traceSphere T e D with hS
  have hDb : ∀ x, e x ∈ D ↔ ∃ u, T.circleTubeMap (u, 0) = x := fun x => by
    have hK := hD.boundary_eq_inter_boundary
    have hcore : ∀ u, T.circleTubeMap (u, 0) = k (0, u) := fun u => by
      rw [← Circle.exp_arg u, T.circleTubeMap_exp, T.core, hk]
    constructor
    · intro hx
      obtain ⟨-, ⟨⟨i', u⟩, rfl⟩, h⟩ := hK.superset ⟨hx, heb.subset (mem_range_self x)⟩
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      exact ⟨u, (hcore u).trans (he.injective h)⟩
    · rintro ⟨u, rfl⟩
      exact hD.subset ⟨_, ⟨(0, u), (hcore u).symm⟩, rfl⟩
  have hlr : ∀ {x p}, l x = r p ↔
      ∃ q, ‖q.2‖ ≤ 1 ∧ e (T.circleTubeMap q) = x ∧ handleTorus q = p := fun {x p} =>
    inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective
  have hseam0 : ∀ q : Circle × ℂ, ‖q.2‖ ≤ 1 →
      (e (T.circleTubeMap q) ∈ D ↔ (handleTorus q).1.1 = 0) := by
    intro q hq
    rw [hDb, handleTorus_of_norm_le hq]
    constructor
    · rintro ⟨u, hu⟩
      exact (Prod.ext_iff.1 (T.isOpenEmbedding_circleTubeMap.injective hu)).2.symm
    · exact fun h => ⟨q.1, congrArg T.circleTubeMap (Prod.ext rfl (Eq.symm h))⟩
  have hlS : ∀ x, l x ∈ S ↔ x ∈ D := fun x => by
    refine ⟨?_, fun h => Or.inl ⟨x, h, rfl⟩⟩
    rintro (⟨y, hy, h⟩ | ⟨p, hp, h⟩)
    · exact hl.injective h ▸ hy
    · obtain ⟨q, hq, rfl, rfl⟩ := hlr.1 h.symm
      exact (hseam0 q hq).2 hp
  have hrS : ∀ p, r p ∈ S ↔ p.1.1 = 0 := fun p => by
    refine ⟨?_, fun h => Or.inr ⟨p, h, rfl⟩⟩
    rintro (⟨y, hy, h⟩ | ⟨p', hp, h⟩)
    · obtain ⟨q, hq, rfl, rfl⟩ := hlr.1 h
      exact (hseam0 q hq).1 hy
    · exact hr.injective h ▸ hp
  -- the collar of the core and the tube in `Q`
  let Ψ : ℝ≥0 × (Circle × ℂ) → Handle := handleSwap ∘ handleCollar
  have hΨ : IsOpenEmbedding Ψ := handleSwap.isOpenEmbedding.comp isOpenEmbedding_handleCollar
  let g : Circle × ℂ → Q := e ∘ tubeInDisc T
  have hg : IsEmbedding g := he.comp (isOpenEmbedding_tubeInDisc T).isEmbedding
  have hgseam : ∀ q, r (Ψ (0, q)) = l (g q) := by
    intro q
    refine (hlr.2 ⟨(q.1, (Homeomorph.unitBall q.2 : ℂ)),
      (mem_ball_zero_iff.1 (Homeomorph.unitBall q.2).2).le, rfl, Subtype.ext ?_⟩).symm
    rw [handleTorus_of_norm_le (mem_ball_zero_iff.1 (Homeomorph.unitBall q.2).2).le]
    show _ = ((handleCollar (0, q)).1.2, (handleCollar (0, q)).1.1)
    simp [coe_handleCollar]
  have hΨ0 : ∀ p, r (Ψ p) ∈ range l → p.1 = 0 := by
    rintro p ⟨x, hx⟩
    obtain ⟨q, hq, -, hqp⟩ := hlr.1 hx
    refine (handleCollar_mem_face_iff p).1 ?_
    have h := congrArg (fun w : Handle => ‖w.1.2‖) hqp
    simp only [handleTorus_of_norm_le hq, Circle.norm_coe] at h
    exact h.symm
  have hopen : IsOpen (e '' (range (tubeInDisc T))ᶜ)ᶜ :=
    ((e.continuous.isClosedEmbedding he.injective).isClosedMap _
      (isOpenEmbedding_tubeInDisc T).isOpen_range.isClosed_compl).isOpen_compl
  have hknot : ∀ u, HasFlatChartAt 4 2 S (l (e (T.circleTubeMap (u, 0)))) := by
    intro u
    have hu : tubeInDisc T (u, 0) = T.circleTubeMap (u, 0) := by simp [tubeInDisc]
    have hxD : e (T.circleTubeMap (u, 0)) ∈ D := (hDb _).2 ⟨u, rfl⟩
    have hxK : e (T.circleTubeMap (u, 0)) ∈ e '' range k :=
      hD.boundary_eq_inter_boundary.superset ⟨hxD, heb.subset (mem_range_self _)⟩
    obtain ⟨-, Φ₀, hxΦ, h0, hΦD⟩ := (hD.mem_boundary_iff_hasBoundaryChartAt hxD).1 hxK
    set Φ := (Φ₀.transHomeomorph halfSplit).restrOpen _ hopen
    rw [← hu]
    refine hasFlatChartAt_seam hr hl ?_ hΨ hg hgseam hΨ0 Φ (fun b hb => ?_) (fun p => ?_)
      (fun b hb => ?_) (n₀ := (u, 0)) ⟨?_, ?_⟩
    · exact eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).symm.imp
        (fun ⟨q, hq⟩ => ⟨q, hq.symm⟩) fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
    · have hb' : b ∈ Φ₀.source := hb.1
      have hiff : b ∈ boundary 4 Q ↔ (Φ₀ b).1 0 = 0 := mem_boundary_iff_of_mem_source Φ₀ hb'
      constructor
      · intro h
        obtain ⟨y, rfl⟩ := heb.superset (hiff.2 (congrArg NNReal.toReal h))
        by_contra hy
        exact hb.2 ⟨y, fun ⟨n, hn⟩ => hy ⟨n, congrArg e hn⟩, rfl⟩
      · rintro ⟨n, rfl⟩
        exact NNReal.eq (hiff.1 (heb.subset (mem_range_self _)))
    · rw [hrS, ← hgseam, hrS]
      show (handleCollar p).1.2 = 0 ↔ (handleCollar (0, p.2)).1.2 = 0
      rw [snd_handleCollar_eq_zero_iff, snd_handleCollar_eq_zero_iff]
    · rw [hlS]
      show _ ↔ OnAxis (halfSplit (Φ₀ b)).2
      refine Iff.trans ?_ (mem_coordPlane_iff_onAxis (Φ₀ b).1)
      exact mem_iff_of_image_source_inter_eq Φ₀ hΦD hb.1
    · show g (u, 0) ∈ Φ₀.source
      rw [show g (u, 0) = e (T.circleTubeMap (u, 0)) from congrArg e hu]
      exact hxΦ
    · rintro ⟨y, hy, hye⟩
      exact hy ⟨(u, 0), (he.injective hye).symm⟩
  have hDint : ∀ x ∈ D, x ∉ range e → HasFlatChartAt 4 2 S (l x) := by
    intro x hx hxe
    have hout := GluedSpace.isOpenEmbedding_inl_compl (isClosedEmbedding_seam hj)
      (isClosedEmbedding_seam isEmbedding_handleTorus)
    have hxc : x ∈ (range (seam (e ∘ T.circleTubeMap)))ᶜ := fun ⟨q, hq⟩ =>
      hxe ⟨_, hq⟩
    have hflat : HasFlatChartAt 4 2 D x := (hD.1.2.2 x hx).resolve_right fun h =>
      hxe (heb.superset h.mem_boundary)
    have hop := (isClosedEmbedding_seam hj).isClosed_range.isOpen_compl
    refine HasFlatChartAt.of_isOpenEmbedding hout (x := ⟨x, hxc⟩) ?_
    refine HasFlatChartAt.of_image_of_isOpenEmbedding hop.isOpenEmbedding_subtypeVal ?_
    refine hflat.of_inter_eq hop hxc ?_
    ext y
    constructor
    · exact fun ⟨hy, hy'⟩ => ⟨⟨⟨y, hy'⟩, (hlS y).2 hy, rfl⟩, hy'⟩
    · rintro ⟨⟨w, hw, rfl⟩, hy'⟩
      exact ⟨(hlS w.1).1 hw, hy'⟩
  have hcore : ∀ p : Handle, p.1.1 = 0 → ‖p.1.2‖ < 1 → HasFlatChartAt 4 2 S (r p) := by
    intro p hp h1
    have hout := GluedSpace.isOpenEmbedding_inr_compl (isClosedEmbedding_seam hj)
      (isClosedEmbedding_seam isEmbedding_handleTorus)
    have hpc : p ∈ (range (seam handleTorus))ᶜ := by
      rintro ⟨q, rfl⟩
      rw [seam, handleTorus_of_norm_le (mem_closedBall_zero_iff.1 q.2.2), Circle.norm_coe] at h1
      exact lt_irrefl _ h1
    have hflat : HasFlatChartAt 4 2 {w : Handle | w.1.1 = 0} p := by
      have h := (hasFlatChartAt_core (p := handleSwap p) hp h1).image_homeomorph handleSwap
      have hset : handleSwap '' {w : Handle | w.1.2 = 0} = {w : Handle | w.1.1 = 0} := by
        ext w
        exact ⟨fun ⟨v, hv, hvw⟩ => hvw ▸ hv, fun hw => ⟨handleSwap w, hw, Subtype.ext rfl⟩⟩
      rw [hset] at h
      exact h
    have hop := (isClosedEmbedding_seam isEmbedding_handleTorus).isClosed_range.isOpen_compl
    refine HasFlatChartAt.of_isOpenEmbedding hout (x := ⟨p, hpc⟩) ?_
    refine HasFlatChartAt.of_image_of_isOpenEmbedding hop.isOpenEmbedding_subtypeVal ?_
    refine hflat.of_inter_eq hop hpc ?_
    ext y
    constructor
    · exact fun ⟨hy, hy'⟩ => ⟨⟨⟨y, hy'⟩, (hrS y).2 hy, rfl⟩, hy'⟩
    · rintro ⟨⟨w, hw, rfl⟩, hy'⟩
      exact ⟨(hrS w.1).1 hw, hy'⟩
  have hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨p, hp : p.1.1 = 0, rfl⟩)
    · by_cases hxe : x ∈ range e
      · obtain ⟨y, rfl⟩ := hxe
        obtain ⟨u, rfl⟩ := (hDb y).1 hx
        exact hknot u
      · exact hDint x hx hxe
    · rcases (norm_snd_handle p).lt_or_eq with h1 | h1
      · exact hcore p hp h1
      · set u : Circle := ⟨p.1.2, mem_sphere_zero_iff_norm.2 h1⟩
        have hrp : l (e (T.circleTubeMap (u, 0))) = r p :=
          hlr.2 ⟨(u, 0), by simp, rfl, Subtype.ext (by
            rw [handleTorus_of_norm_le (by simp)]; exact Prod.ext hp.symm rfl)⟩
        exact hrp ▸ hknot u
  refine ⟨(hl.isClosedMap _ hD.1.2.1).union
    (hr.isClosedMap _ (isClosed_eq (by fun_prop) continuous_const)), hflat, ?_⟩
  rw [disjoint_left]
  intro x hx
  obtain ⟨Φ, hΦ, -⟩ := hflat x hx
  exact notMem_boundary_of_mem_source Φ hΦ

end FarTopology.CG
