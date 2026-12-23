import Canon.Other.Proofs.Lemmas.Knot.GenusSum.ScaledInversion
import Canon.Other.Proofs.Lemmas.Manifold.CollaredDomain
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Congr
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.TQFT.Bordism

/-!
# A domain of space and its complement in the sphere

A compact collared domain of space that has the origin in its interior has a complement in the
three-sphere; read through the inversion it is again such a domain. The complement and the domain
are bordisms from the empty surface to the boundary and back, and their composite is the
three-sphere.

## Main definitions

* `Canon.Tie.farPoint`: inverse stereographic projection read through the inversion;
* `Canon.Manifold.CollaredDomain.outside`: the complement, read through the inversion;
* `Canon.Manifold.CollaredDomain.filling`, `cofilling`: the two bordisms;
* `Canon.Manifold.CollaredDomain.glueMap`: the map of their composite to the sphere.

## Main results

* `Canon.Manifold.CollaredDomain.exists_diffeomorph_sphere`: it is an orientation-preserving
  diffeomorphism.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Tie

open SphereThree GenusSum

/-- The inversion is a local diffeomorphism away from the origin. -/
theorem isLocalDiffeomorphAt_inversion {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ inversion p :=
  ⟨{ toFun := inversion
     invFun := inversion
     source := {0}ᶜ
     target := {0}ᶜ
     map_source' := fun _ h => inversion_ne_zero h
     map_target' := fun _ h => inversion_ne_zero h
     left_inv' := fun x _ => inversion_inversion x
     right_inv' := fun x _ => inversion_inversion x
     open_source := isOpen_compl_singleton
     open_target := isOpen_compl_singleton
     contMDiffOn_toFun := fun _ h => (contDiffAt_inversion h).contMDiffAt.contMDiffWithinAt
     contMDiffOn_invFun := fun _ h => (contDiffAt_inversion h).contMDiffAt.contMDiffWithinAt },
    hp, fun _ _ => rfl⟩

/-- The inversion preserves orientation away from the origin. -/
theorem preservesOrientationAt_inversion {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) inversion p := by
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos]
  show 0 < LinearMap.det (differential (𝓡 3) (𝓡 3) inversion p).toLinearMap
  rw [differential, mfderiv_eq_fderiv]
  exact det_fderiv_inversion_pos hp

/-- Inverse stereographic projection of the inverted point; the origin goes to the pole. -/
def farPoint (p : EuclideanSpace ℝ (Fin 3)) : SphereThree :=
  antiStereo (reflectX p)

/-- Away from the origin the far point of a point is the point of the sphere of its inversion. -/
theorem toSphereThree_inversion {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    toSphereThree (inversion p) = farPoint p := by
  have hn : sqLength (reflectX p) = ‖p‖ ^ 2 := by
    simp [sqLength, reflectX_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hne : reflectX p ≠ 0 := fun h => by
    have := hn.symm
    simp [h, sqLength] at this
    exact hp this
  rw [farPoint, ← toSphereThree_eq_antiStereo hne, hn, inversion, reflectX_apply]

/-- The far point of the origin is the pole. -/
theorem farPoint_zero : farPoint 0 = northPole := by
  refine (eq_northPole_iff _).2 ?_
  simp [farPoint, antiStereo, toSphereThree, mk', sqLength]

/-- Far points are local diffeomorphisms. -/
theorem isLocalDiffeomorph_farPoint : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ farPoint := fun p => by
  have hA : ∀ w, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ antiStereo w := fun w =>
    ⟨{ toPartialEquiv := antiStereoChart.symm.toPartialEquiv
       open_source := antiStereoChart.open_target
       open_target := antiStereoChart.open_source
       contMDiffOn_toFun := contMDiff_antiStereo.contMDiffOn
       contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas antiStereoChart_mem_maximalAtlas },
      mem_univ w, fun _ _ => rfl⟩
  have hr : ∀ x, reflectX (reflectX x) = x := fun x => by
    ext j; fin_cases j <;> simp [reflectX_apply]
  exact ((ContinuousLinearEquiv.equivOfInverse reflectX reflectX hr hr).toDiffeomorph
    |>.isLocalDiffeomorph p).comp _ _ (hA _)

/-- Far points preserve orientation. -/
theorem isOrientationPreserving_farPoint :
    IsOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) farPoint :=
  isOrientationPreserving_of_dense (dense_compl_singleton 0)
    (isLocalDiffeomorph_farPoint.contMDiff.of_le (by simp))
    (fun p => bijective_differential (isLocalDiffeomorph_farPoint p) (by simp))
    fun p hp => ((preservesOrientationAt_toSphereThree _).comp
      (preservesOrientationAt_inversion hp)
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_inversion hp).mdifferentiableAt (by simp))).congr
        (by filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
            using (toSphereThree_inversion hq).symm)

/-- The far point of the inversion of a point is the point of the sphere of the point. -/
theorem farPoint_inversion {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    farPoint (inversion p) = toSphereThree p := by
  rw [← toSphereThree_inversion (inversion_ne_zero hp), inversion_inversion]

end Canon.Tie

namespace Canon.Manifold.CollaredDomain

open Tie

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
  (D : CollaredDomain 2 T)

/-- The interior of the domain. -/
def inside : Set (EuclideanSpace ℝ (Fin 3)) :=
  D.carrier \ D.collarMap '' {p | p.2 = 0}

theorem collarMap_mem_inside_iff (p : T × ℝ) : D.collarMap p ∈ D.inside ↔ 0 < p.2 := by
  rw [inside, mem_sdiff, D.injective_collarMap.mem_set_image, D.mem_carrier_iff, mem_ofPred_eq,
    lt_iff_le_and_ne, ne_comm]

variable (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier)
  (h0' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range D.collarMap)

include h0 h0' in
theorem zero_mem_inside : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.inside :=
  ⟨h0, fun h => h0' (image_subset_range _ _ h)⟩

/-- The complement of the domain in the sphere, read through the inversion. -/
def outside : CollaredDomain 2 T where
  carrier := {q | q = 0 ∨ inversion q ∉ D.inside}
  collarMap p := inversion (D.collarMap (p.1, -p.2))
  isCompact_carrier := by
    have hcont : ContinuousOn inversion ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun q hq =>
      (contDiffAt_inversion (n := 0) hq).continuousAt.continuousWithinAt
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 D.isOpen_diff 0 (D.zero_mem_inside h0 h0')
    refine isCompact_of_isClosed_isBounded ?_ ((isBounded_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := ε⁻¹)).subset fun q hq => ?_)
    · rw [show {q : EuclideanSpace ℝ (Fin 3) | q = 0 ∨ inversion q ∉ D.inside} =
          ({0}ᶜ ∩ inversion ⁻¹' D.inside)ᶜ by
        ext q; simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_singleton_iff,
          mem_preimage]; tauto]
      exact (hcont.isOpen_inter_preimage isOpen_compl_singleton D.isOpen_diff).isClosed_compl
    · rw [mem_closedBall_zero_iff]
      rcases hq with rfl | hq
      · simpa using hε.le
      · rcases eq_or_ne q 0 with rfl | hne
        · simpa using hε.le
        · have : ε ≤ ‖inversion q‖ := not_lt.1 fun h => hq (hball (mem_ball_zero_iff.2 h))
          rw [norm_inversion] at this
          exact (le_inv_comm₀ hε (norm_pos_iff.2 hne)).1 this
  injective_collarMap p q h := by
    have h' := D.injective_collarMap
      ((inversion_inversion _).symm.trans ((congrArg inversion h).trans (inversion_inversion _)))
    exact Prod.ext (Prod.mk.inj h').1 (neg_injective (Prod.mk.inj h').2)
  isLocalDiffeomorph_collarMap p := by
    have hflip : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
        (Prod.map (id : T → T) fun s : ℝ => -s) p :=
      ((Diffeomorph.refl (𝓡 2) T ∞).isLocalDiffeomorph p.1).prodMap
        ((ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph p.2)
    exact (hflip.comp _ _ (D.isLocalDiffeomorph_collarMap _)).comp _ _
      (isLocalDiffeomorphAt_inversion fun h => h0' ⟨_, h⟩)
  mem_carrier_iff p := by
    have hne : D.collarMap (p.1, -p.2) ≠ 0 := fun h => h0' ⟨_, h⟩
    simp [inversion_ne_zero hne, inversion_inversion, D.collarMap_mem_inside_iff]
  isOpen_diff := by
    obtain ⟨r, hr⟩ := D.isCompact_carrier.isBounded.subset_closedBall 0
    have hcont : ContinuousOn inversion ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun q hq =>
      (contDiffAt_inversion (n := 0) hq).continuousAt.continuousWithinAt
    have e : ({q : EuclideanSpace ℝ (Fin 3) | q = 0 ∨ inversion q ∉ D.inside} \
        (fun p : T × ℝ => inversion (D.collarMap (p.1, -p.2))) '' {p | p.2 = 0}) =
        {0} ∪ ({0}ᶜ ∩ inversion ⁻¹' D.carrierᶜ) := by
      ext q
      rcases eq_or_ne q 0 with rfl | hq
      · simp only [mem_union, mem_singleton_iff, true_or, iff_true]
        refine ⟨.inl rfl, ?_⟩
        rintro ⟨p, -, hp⟩
        exact inversion_ne_zero (fun h => h0' ⟨_, h⟩) hp
      · simp only [mem_sdiff, mem_ofPred_eq, hq, false_or, mem_union, mem_singleton_iff,
          mem_inter_iff, mem_compl_iff, not_false_eq_true, mem_preimage, true_and, inside,
          not_and, not_not]
        refine ⟨fun ⟨h, h'⟩ hc => ?_, fun h => ⟨fun hc => absurd hc h, ?_⟩⟩
        · obtain ⟨⟨x, s⟩, hs, hp⟩ := h hc
          obtain rfl : s = 0 := hs
          exact h' ⟨(x, 0), rfl, by simp [hp, inversion_inversion]⟩
        · rintro ⟨⟨x, s⟩, hs, rfl⟩
          obtain rfl : s = 0 := hs
          exact h (by simp [inversion_inversion, D.mem_carrier_iff])
    rw [e, isOpen_iff_mem_nhds]
    rintro q (rfl | hq)
    · refine mem_nhds_iff.2 ⟨(|r| + 1)⁻¹, by positivity, fun v hv => ?_⟩
      rcases eq_or_ne v 0 with rfl | hv0
      · exact .inl rfl
      · refine .inr ⟨hv0, fun hc => ?_⟩
        have h1 := mem_closedBall_zero_iff.1 (hr hc)
        rw [norm_inversion] at h1
        have h2 := inv_anti₀ (norm_pos_iff.2 hv0) (mem_ball_zero_iff.1 hv).le
        rw [inv_inv] at h2
        linarith [le_abs_self r]
    · exact Filter.mem_of_superset ((hcont.isOpen_inter_preimage isOpen_compl_singleton
        D.isCompact_carrier.isClosed.isOpen_compl).mem_nhds hq) subset_union_right

end CollaredDomain

namespace CollaredDomain

open Tie

variable {S : ClosedOrientedManifold 2} (D : CollaredDomain 2 S.carrier)
  (hD : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
    (standardOrientation 3) D.collarMap)

theorem isOrientationPreserving_map_halfLineCoord :
    IsOrientationPreserving S.collarOrientation (S.orientation.prod ManifoldOrientation.real)
      (Prod.map id halfLineCoord) :=
  (isOrientationPreserving_id S.orientation).prodMap isOrientationPreserving_halfLineCoord
    mdifferentiable_id (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp))

include hD in
theorem isOrientationPreserving_collar :
    IsOrientationPreserving S.collarOrientation D.orientation D.collar := fun p =>
  PreservesOrientationAt.of_comp_left (g := D.val) (D.isOrientationPreserving_val _)
    (PreservesOrientationAt.comp (g := D.collarMap) (f := Prod.map id halfLineCoord)
      (hD _) (isOrientationPreserving_map_halfLineCoord p)
      ((D.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap
        ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)))
    ((D.contMDiff_val _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))

variable (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier)
  (h0' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range D.collarMap)

include hD in
theorem isOrientationReversing_outside_collarMap :
    IsOrientationReversing (S.orientation.prod ManifoldOrientation.real) (standardOrientation 3)
      (D.outside h0 h0').collarMap := fun p => by
  have hflip : PreservesOrientationAt (S.orientation.prod ManifoldOrientation.real)
      (-(S.orientation.prod ManifoldOrientation.real))
      (Prod.map (id : S.carrier → S.carrier) fun s : ℝ => -s) p := by
    rw [ManifoldOrientation.neg_prod_right]
    exact (isOrientationPreserving_id S.orientation).prodMap
      (show IsOrientationPreserving ManifoldOrientation.real (-ManifoldOrientation.real)
          (fun s : ℝ => -s) from fun s => preservesOrientationAt_line_of_deriv_neg (by simp))
      mdifferentiable_id ((contDiff_neg (n := ∞)).contMDiff.mdifferentiable (by simp)) p
  have hmd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ))
      (Prod.map (id : S.carrier → S.carrier) fun s : ℝ => -s) p :=
    mdifferentiableAt_id.prodMap ((contDiff_neg (n := ∞)).contMDiff.mdifferentiableAt (by simp))
  have hc : PreservesOrientationAt (-(S.orientation.prod ManifoldOrientation.real))
      (-standardOrientation 3) D.collarMap
      (Prod.map (id : S.carrier → S.carrier) (fun s : ℝ => -s) p) :=
    preservesOrientationAt_neg_neg_iff.2 (hD _)
  exact PreservesOrientationAt.comp (g := inversion)
    (f := D.collarMap ∘ Prod.map (id : S.carrier → S.carrier) fun s : ℝ => -s)
    (preservesOrientationAt_neg_neg_iff.2
      (preservesOrientationAt_inversion fun h => h0' ⟨_, h⟩))
    (hc.comp hflip ((D.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp)) hmd)
    ((isLocalDiffeomorphAt_inversion fun h => h0' ⟨_, h⟩).mdifferentiableAt (by simp))
    (((D.isLocalDiffeomorph_collarMap (Prod.map id (fun s : ℝ => -s) p)).mdifferentiableAt
      (by simp)).comp p hmd)

include hD in
theorem isOrientationReversing_outside_collar :
    IsOrientationReversing S.collarOrientation (D.outside h0 h0').orientation
      (D.outside h0 h0').collar := fun p =>
  PreservesOrientationAt.of_comp_left (g := (D.outside h0 h0').val)
    (o'' := -standardOrientation 3)
    (isOrientationPreserving_neg_neg_iff.2 (D.outside h0 h0').isOrientationPreserving_val _)
    (PreservesOrientationAt.comp (g := (D.outside h0 h0').collarMap)
      (f := Prod.map id halfLineCoord)
      (D.isOrientationReversing_outside_collarMap hD h0 h0' _)
      (isOrientationPreserving_map_halfLineCoord p)
      (((D.outside h0 h0').isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap
        ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)))
    (((D.outside h0 h0').contMDiff_val _).mdifferentiableAt (by simp))
    (((D.outside h0 h0').isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))

/-- The complement of the domain as a bordism from the empty surface to its boundary. -/
def filling : Bordism (ClosedOrientedManifold.empty 2) S where
  carrier := (D.outside h0 h0').Space
  orientation := (D.outside h0 h0').orientation
  inCollar := isEmptyElim
  outCollar := (D.outside h0 h0').collar
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := (D.outside h0 h0').isOpenEmbedding_collar
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar := (D.outside h0 h0').isLocalDiffeomorph_collar
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar := D.isOrientationReversing_outside_collar hD h0 h0'
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simp [(D.outside h0 h0').boundary_eq, Set.eq_empty_of_isEmpty]

/-- The domain as a bordism from its boundary to the empty surface. -/
def cofilling : Bordism S (ClosedOrientedManifold.empty 2) where
  carrier := D.Space
  orientation := D.orientation
  inCollar := D.collar
  outCollar := isEmptyElim
  isOpenEmbedding_inCollar := D.isOpenEmbedding_collar
  isOpenEmbedding_outCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isLocalDiffeomorph_inCollar := D.isLocalDiffeomorph_collar
  isLocalDiffeomorph_outCollar := isEmptyElim
  isOrientationPreserving_inCollar := D.isOrientationPreserving_collar hD
  isOrientationReversing_outCollar := isEmptyElim
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simp [D.boundary_eq, Set.eq_empty_of_isEmpty]

/-- The map to the sphere of the complement glued to the domain. -/
def glueMap : ((D.filling hD h0 h0').comp (D.cofilling hD)).carrier → SphereThree :=
  ((D.filling hD h0 h0').gluing (D.cofilling hD)).desc
    (fun z => farPoint ((D.outside h0 h0').val z)) (fun z => toSphereThree (D.val z)) fun y => by
    show farPoint (inversion (D.collarMap (y, -halfLineCoord 0))) =
      toSphereThree (D.collarMap (y, halfLineCoord 0))
    rw [farPoint_inversion fun h => h0' ⟨_, h⟩, halfLineCoord_eq_zero.2 rfl, neg_zero]

theorem glueMap_inl (z : (D.outside h0 h0').Space) :
    D.glueMap hD h0 h0' (((D.filling hD h0 h0').gluing (D.cofilling hD)).inl z) =
      farPoint ((D.outside h0 h0').val z) :=
  rfl

theorem glueMap_inr (z : D.Space) :
    D.glueMap hD h0 h0' (((D.filling hD h0 h0').gluing (D.cofilling hD)).inr z) =
      toSphereThree (D.val z) :=
  rfl

theorem glueMap_seam (p : S.carrier × ℝ) :
    D.glueMap hD h0 h0' (((D.filling hD h0 h0').gluing (D.cofilling hD)).seam p) =
      toSphereThree (D.collarMap p) := by
  rcases le_total p.2 0 with h | h
  · rw [CollarGluing.seam_of_nonpos _ h]
    show farPoint (inversion (D.collarMap (p.1, -halfLineCoord (halfLineMk (-p.2))))) = _
    rw [halfLineCoord_mk, max_eq_left (neg_nonneg.2 h), neg_neg,
      farPoint_inversion fun e => h0' ⟨_, e⟩]
  · rw [CollarGluing.seam_of_nonneg _ h]
    show toSphereThree (D.collarMap (p.1, halfLineCoord (halfLineMk p.2))) = _
    rw [halfLineCoord_mk, max_eq_left h]

/-- The glued map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_glueMap :
    IsLocalDiffeomorph (collarModel 2) (𝓡 3) ∞ (D.glueMap hD h0 h0') := by
  intro q
  set G := (D.filling hD h0 h0').gluing (D.cofilling hD)
  rcases G.exists_piece q with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨r, rfl⟩
  · refine (G.isLocalDiffeomorphAt_inl w.2).of_comp_right ?_
    exact ((D.outside h0 h0').isLocalDiffeomorphAt_val
      fun ⟨p, hp, e⟩ => w.2 ⟨p.1, by cases p; cases hp; exact e⟩).comp _ _
        (isLocalDiffeomorph_farPoint _)
  · refine (G.isLocalDiffeomorphAt_inr w.2).of_comp_right ?_
    exact (D.isLocalDiffeomorphAt_val
      fun ⟨p, hp, e⟩ => w.2 ⟨p.1, by cases p; cases hp; exact e⟩).comp _ _
        (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  · refine (G.isLocalDiffeomorph_seam r).of_comp_right ?_
    exact ((D.isLocalDiffeomorph_collarMap r).comp _ _
      (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)).congr_of_eventuallyEq
        (.of_forall fun p => D.glueMap_seam hD h0 h0' p)

/-- The glued map is bijective. -/
theorem bijective_glueMap : Bijective (D.glueMap hD h0 h0') := by
  set G := (D.filling hD h0 h0').gluing (D.cofilling hD)
  have key : ∀ (b : (D.outside h0 h0').Space) (a : D.Space),
      farPoint ((D.outside h0 h0').val b) = toSphereThree (D.val a) → G.inl b = G.inr a := by
    intro b a h
    rcases eq_or_ne ((D.outside h0 h0').val b) 0 with hb | hb
    · rw [hb, farPoint_zero] at h
      exact absurd h.symm (toSphereThree_ne_northPole _)
    rw [← toSphereThree_inversion hb] at h
    have ha := (toSphereThree_injective h).symm
    have hmem : inversion ((D.outside h0 h0').val b) ∉ D.inside :=
      ((D.outside h0 h0').val_mem b).resolve_left hb
    obtain ⟨⟨y, s⟩, hs, hy⟩ : D.val a ∈ D.collarMap '' {p | p.2 = 0} := by
      by_contra hc
      exact hmem (ha ▸ ⟨D.val_mem a, hc⟩)
    obtain rfl : s = 0 := hs
    refine G.inl_eq_inr_iff.2 ⟨y, (D.outside h0 h0').val_injective ?_, D.val_injective ?_⟩
    · show (D.outside h0 h0').val b = inversion (D.collarMap (y, -halfLineCoord 0))
      rw [halfLineCoord_eq_zero.2 rfl, neg_zero, hy, ha, inversion_inversion]
    · show D.val a = D.collarMap (y, halfLineCoord 0)
      rw [halfLineCoord_eq_zero.2 rfl, hy]
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · rcases G.exists_inl_or_inr p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases G.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · refine congrArg G.inl ((D.outside h0 h0').val_injective ?_)
      have hr : ∀ u, GenusSum.reflectX (GenusSum.reflectX u) = u := fun u => by
        ext j; fin_cases j <;> simp [GenusSum.reflectX_apply]
      exact (LeftInverse.injective hr) (antiStereoChart.symm.injOn (mem_univ _) (mem_univ _) h)
    · exact key a b h
    · exact (key b a h.symm).symm
    · exact congrArg G.inr (D.val_injective (toSphereThree_injective h))
  · rcases eq_or_ne q SphereThree.northPole with rfl | hq
    · exact ⟨G.inl ⟨0, .inl rfl⟩, farPoint_zero⟩
    rw [← toSphereThree_ofSphereThree hq]
    by_cases hp : ofSphereThree q ∈ D.carrier
    · exact ⟨G.inr ⟨_, hp⟩, rfl⟩
    · have hne : ofSphereThree q ≠ 0 := fun e => hp (e ▸ h0)
      refine ⟨G.inl ⟨inversion (ofSphereThree q), .inr ?_⟩, farPoint_inversion hne⟩
      rw [inversion_inversion]
      exact fun h => hp h.1

/-- A domain of space glued to its complement is the three-sphere. -/
theorem exists_diffeomorph_sphere :
    ∃ Ψ : ((D.filling hD h0 h0').comp (D.cofilling hD)).carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯
        SphereThree,
      ⇑Ψ = D.glueMap hD h0 h0' ∧
      IsOrientationPreserving ((D.filling hD h0 h0').comp (D.cofilling hD)).orientation
        (ManifoldOrientation.sphere 3) Ψ := by
  refine ⟨(D.isLocalDiffeomorph_glueMap hD h0 h0').diffeomorphOfBijective
    (D.bijective_glueMap hD h0 h0'), rfl, ?_⟩
  refine CollarGluing.isOrientationPreserving_of_away _
    (hc₁ := (D.filling hD h0 h0').isOrientationPreserving_gluing₁ _)
    (hc₂ := (D.filling hD h0 h0').isOrientationReversing_gluing₂ _)
    (D.isLocalDiffeomorph_glueMap hD h0 h0') (fun w hw => ?_) fun w hw => ?_
  · exact PreservesOrientationAt.comp (g := farPoint)
      (f := fun z : (D.filling hD h0 h0').carrier => (D.outside h0 h0').val z)
      (isOrientationPreserving_farPoint _)
      ((D.outside h0 h0').isOrientationPreserving_val w)
      (isLocalDiffeomorph_farPoint.mdifferentiable (by simp) _)
      (((D.outside h0 h0').contMDiff_val w).mdifferentiableAt (by simp))
  · exact (preservesOrientationAt_toSphereThree _).comp (D.isOrientationPreserving_val w)
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      ((D.contMDiff_val w).mdifferentiableAt (by simp))

end Canon.Manifold.CollaredDomain
