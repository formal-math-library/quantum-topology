/-
The sphere in the trace as a union of two discs.
-/
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Coefficients
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreePieces
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.TopManifold.OrientationCriterion

/-!
# The sphere in the trace as a union of two discs

The sphere in the trace consists of the slice disc and the core of the handle, two embedded discs
which meet in the knot.  It lies in the interior of the trace, where it is compact and flat.

## Main results

* `FarTopology.CG.exists_discs_traceSphere`: the two discs.
* `FarTopology.CG.exists_discs_of_isOpenEmbedding`: the two discs in an open part of the trace.
* `FarTopology.CG.traceSphere_interior`: the sphere is flat in an open part of the trace.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

/-- **The two discs**: the slice disc and the core of the handle, which meet in the knot. -/
theorem exists_discs_traceSphere (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) :
    ∃ j k : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Glued (e ∘ T.circleTubeMap) handleTorus),
      Injective j ∧ Injective k ∧ range j ∪ range k = traceSphere T e D ∧
        IsConnected (range j ∩ range k) := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hH := isTopologicalManifold_handle
  have hl := (isClosedEmbedding_inlMap hQ hj hH isEmbedding_handleTorus).injective
  have hr := (isClosedEmbedding_inrMap hQ hj hH isEmbedding_handleTorus).injective
  obtain ⟨d, -⟩ := hD.2
  let φ := Complex.orthonormalBasisOneI.repr
  let c : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Handle) :=
    ⟨fun z => ⟨(0, φ.symm z.1), by
      rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_zero, LinearIsometryEquiv.norm_map]
      exact max_le zero_le_one (mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  have hc : range c = {p : Handle | p.1.1 = 0} := by
    refine Subset.antisymm (by rintro _ ⟨z, rfl⟩; rfl) fun p hp => ?_
    refine ⟨⟨φ p.1.2, ?_⟩, Subtype.ext (Prod.ext (Eq.symm hp) (φ.symm_apply_apply _))⟩
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact norm_snd_handle p
  have hci : Injective c := fun z w h =>
    Subtype.ext (φ.symm.injective (congrArg (fun p : Handle => p.1.2) h))
  have hd : range (fun z => (d z : Q)) = D :=
    (range_comp Subtype.val d).trans (by rw [d.range_coe, image_univ, Subtype.range_coe])
  let l := inlMap (e ∘ T.circleTubeMap) handleTorus
  let r := inrMap (e ∘ T.circleTubeMap) handleTorus
  let j := l.comp ⟨fun z => (d z : Q), by fun_prop⟩
  have hjD : range j = l '' D := (range_comp l fun z => (d z : Q)).trans (congrArg _ hd)
  have hrc : range (r.comp c) = r '' {p | p.1.1 = 0} := (range_comp r c).trans (congrArg _ hc)
  refine ⟨j, r.comp c, hl.comp (Subtype.val_injective.comp d.injective), hr.comp hci, ?_, ?_⟩
  · rw [hjD, hrc]
    rfl
  · have hknot : l '' D ∩ r '' {p | p.1.1 = 0} =
        range fun u : Circle => l (e (T.circleTubeMap (u, 0))) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, -, rfl⟩, p, hp, h⟩
        obtain ⟨q, hq, rfl, rfl⟩ :=
          (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h.symm
        have hq0 : q.2 = 0 := by
          rwa [mem_ofPred_eq, handleTorus_of_norm_le hq] at hp
        exact ⟨q.1, congrArg (fun q => l (e (T.circleTubeMap q))) (Prod.ext rfl hq0.symm)⟩
      · rintro _ ⟨u, rfl⟩
        refine ⟨⟨_, (circleTubeMap_mem_disc_iff he heb hD (u, 0)).2 rfl, rfl⟩,
          handleTorus (u, 0), ?_, ((inlMap_eq_inrMap_iff hj.injective
            isEmbedding_handleTorus.injective).2 ⟨(u, 0), by simp, rfl, rfl⟩).symm⟩
        rw [mem_ofPred_eq, handleTorus_of_norm_le (by simp)]
    rw [hjD, hrc, hknot]
    exact ⟨range_nonempty _, isPreconnected_range (by fun_prop)⟩

/-- **The sphere in an open part of the trace** that contains it is a union of two embedded discs
with connected intersection. -/
theorem exists_discs_of_isOpenEmbedding (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) {Y : Type}
    [TopologicalSpace Y] {i : Y → Glued (e ∘ T.circleTubeMap) handleTorus} (hi : IsOpenEmbedding i)
    (hS : traceSphere T e D ⊆ range i) :
    ∃ j k : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Y), Injective j ∧ Injective k ∧
      range j ∪ range k = i ⁻¹' traceSphere T e D ∧ IsConnected (range j ∩ range k) := by
  obtain ⟨j, k, hj, hk, hjk, hc⟩ := exists_discs_traceSphere (T := T) hQ he heb hD
  have hlift : ∀ g : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Glued (e ∘ T.circleTubeMap) handleTorus), range g ⊆ traceSphere T e D →
      ∃ g' : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Y), i ∘ g' = g := fun g hg =>
    ⟨⟨fun z => hi.isEmbedding.toHomeomorph.symm ⟨g z, hS (hg ⟨z, rfl⟩)⟩, by fun_prop⟩,
      funext fun z => congrArg Subtype.val (hi.isEmbedding.toHomeomorph.apply_symm_apply ⟨g z, _⟩)⟩
  obtain ⟨j', hj'⟩ := hlift j (subset_union_left.trans hjk.subset)
  obtain ⟨k', hk'⟩ := hlift k (subset_union_right.trans hjk.subset)
  have hpre : ∀ {g' : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, Y)} {g}, i ∘ g' = g →
      range g' = i ⁻¹' range g := fun h => by
    rw [← h, range_comp, hi.injective.preimage_image]
  refine ⟨j', k', Injective.of_comp (hj' ▸ hj), Injective.of_comp (hk' ▸ hk), ?_, ?_⟩
  · rw [hpre hj', hpre hk', ← preimage_union, hjk]
  · rw [hpre hj', hpre hk', ← preimage_inter]
    have himage : i '' (i ⁻¹' (range j ∩ range k)) = range j ∩ range k :=
      image_preimage_eq_of_subset
        ((inter_subset_left.trans (subset_union_left.trans hjk.subset)).trans hS)
    rw [← himage] at hc
    exact ⟨image_nonempty.1 hc.nonempty, hi.isInducing.isPreconnected_image.1 hc.isPreconnected⟩

/-- **The sphere in the interior of the trace** is flat. -/
theorem traceSphere_interior (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) :
    traceSphere T e D ⊆ manifoldInterior 4 (Glued (e ∘ T.circleTubeMap) handleTorus) ∧
      ∀ {Y : Type} [TopologicalSpace Y] {i : Y → Glued (e ∘ T.circleTubeMap) handleTorus},
        IsOpenEmbedding i → traceSphere T e D ⊆ range i → ∀ x ∈ i ⁻¹' traceSphere T e D,
          HasFlatChartAt 4 2 (i ⁻¹' traceSphere T e D) x := by
  let k : Fin 1 × Circle → Sphere₃ := fun v => T.circleTubeMap (v.2, 0)
  have hk : ∀ i t, k (i, Circle.exp t) = L i t := fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show T.circleTubeMap (Circle.exp t, 0) = L 0 t
    rw [T.circleTubeMap_exp, T.core]
  rw [← range_eq_carrier_of_exp hk] at hD
  obtain ⟨-, hflat, hdisj⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb hD hk
  refine ⟨fun x hx _ => disjoint_left.1 hdisj hx, fun hi hS x hx => ?_⟩
  refine HasFlatChartAt.of_image_of_isOpenEmbedding hi ?_
  rw [image_preimage_eq_of_subset hS]
  exact hflat _ hx

end FarTopology.CG
