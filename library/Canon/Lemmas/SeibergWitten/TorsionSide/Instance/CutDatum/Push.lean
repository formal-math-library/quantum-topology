/-
A piece pushed below the height zero of its ends, along the coordinates of a datum.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndExtension
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndPush
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Cut
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.SeamPush

/-!
# Pushing a piece with a datum below its ends

In the linear coordinates of a datum every end is moved along its last coordinate by the push of
the line below zero, and the rest of the piece is fixed.  This is a diffeomorphism, preserving the
orientation, of the piece onto its inner part, homotopic to the identity.

## Main definitions

* `SeibergWitten.TorsionSide.seamLift`: the push in coordinates.
* `SeibergWitten.TorsionSide.TorusManifold.Data.push`: the map.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.range_push`: its image is the inner part.
* `SeibergWitten.TorsionSide.TorusManifold.Data.preservesAt_push`: it preserves the orientation.
* `SeibergWitten.TorsionSide.TorusManifold.Data.homotopic_push`: it is homotopic to the identity.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The push of the line applied to the last coordinate. -/
def seamLift (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  y + (seamPush (y 2) - y 2) • Pi.single 2 1

@[simp] theorem seamLift_two (y : Fin 3 → ℝ) : seamLift y 2 = seamPush (y 2) := by
  simp [seamLift]

theorem seamLift_apply_of_ne (y : Fin 3 → ℝ) {k : Fin 3} (hk : k ≠ 2) : seamLift y k = y k := by
  simp [seamLift, hk]

theorem contDiff_seamLift : ContDiff ℝ ∞ seamLift :=
  contDiff_id.add (((contDiff_seamPush.comp (contDiff_apply ℝ ℝ 2)).sub
    (contDiff_apply ℝ ℝ 2)).smul contDiff_const)

/-- The differential scales the last coordinate by the speed. -/
theorem fderiv_seamLift (y : Fin 3 → ℝ) (k : Fin 3) :
    fderiv ℝ seamLift y (Pi.single k 1) =
      (if k = 2 then deriv seamPush (y 2) else 1) • (Pi.single k 1 : Fin 3 → ℝ) := by
  set P : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hP : ∀ z : Fin 3 → ℝ, P z = z 2 := fun z => rfl
  have hd : HasFDerivAt seamLift (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) +
      (deriv seamPush (y 2) • P - P).smulRight (Pi.single 2 1)) y :=
    (hasFDerivAt_id y).add (((((contDiff_seamPush.differentiable (by simp)) (P y)).hasDerivAt
      |>.comp_hasFDerivAt y P.hasFDerivAt).sub P.hasFDerivAt).smul_const _)
  rw [hd.fderiv]
  by_cases hk : k = 2
  · subst hk
    simp [hP, sub_smul]
  · simp [hk, hP, Ne.symm hk]

/-- The push in coordinates is a local diffeomorphism. -/
theorem isLocalDiffeomorph_seamLift :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ seamLift := fun y => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall contDiff_seamLift.contMDiff) ?_
  rw [mfderiv_eq_fderiv]
  have hgen : ∀ T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ), Injective T → Bijective T := fun T hT =>
    ⟨hT, (LinearMap.injective_iff_surjective
      (f := (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))).1 hT⟩
  refine hgen _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  rw [pi_eq_sum_univ' v] at hv
  simp only [map_sum, map_smul, fderiv_seamLift, smul_smul] at hv
  funext j
  have h := congrFun hv j
  have hg := (deriv_seamPush_pos (y 2)).ne'
  simp only [Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_three, smul_eq_mul] at h
  fin_cases j <;> simpa [hg] using h

namespace TorusManifold.Data

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- The move of the thickened torus of an end, a fraction `c` of the way to the push. -/
private def endMove (i : Fin P.numEnds) (c : ℝ) (p : Torus × ℝ) : Torus × ℝ :=
  ((p.1.1 * Circle.exp (2 * Real.pi * (c * (seamPush p.2 - p.2) *
        d.endCoord i (Pi.single 2 1) 0)),
      p.1.2 * Circle.exp (2 * Real.pi * (c * (seamPush p.2 - p.2) *
        d.endCoord i (Pi.single 2 1) 1))),
    p.2 + c * (seamPush p.2 - p.2))

private theorem endMove_zero (i : Fin P.numEnds) (p : Torus × ℝ) : d.endMove i 0 p = p := by
  simp [endMove]

private theorem endMove_of_le (i : Fin P.numEnds) (c : ℝ) {p : Torus × ℝ} (hp : p.2 ≤ -23) :
    d.endMove i c p = p := by
  simp [endMove, seamPush_eq_self hp]

private theorem continuous_endMove (i : Fin P.numEnds) :
    Continuous fun x : ℝ × (Torus × ℝ) => d.endMove i x.1 x.2 := by
  have hg : Continuous seamPush := contDiff_seamPush.continuous
  unfold endMove
  fun_prop

private theorem endMove_torusCover (i : Fin P.numEnds) (y : Fin 3 → ℝ) :
    d.endMove i 1 (torusCover (d.endCoord i y)) = torusCover (d.endCoord i (seamLift y)) := by
  have h2 := d.endCoord_two i y
  have h2' := d.endCoord_two i (Pi.single 2 1)
  simp only [seamLift, map_add, map_smul, endMove, torusCover, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, one_mul, h2, h2', Pi.single_eq_same, mul_one, mul_add, Circle.exp_add]

open Classical in
/-- The piece moved a fraction `c` of the way. -/
private def move (c : ℝ) (x : P.carrier) : P.carrier :=
  if h : ∃ q : Fin P.numEnds × (Torus × ℝ), P.torusEnd q.1 q.2 = x then
    P.torusEnd h.choose.1 (d.endMove h.choose.1 c h.choose.2) else x

private theorem move_torusEnd (c : ℝ) (i : Fin P.numEnds) (p : Torus × ℝ) :
    d.move c (P.torusEnd i p) = P.torusEnd i (d.endMove i c p) := by
  have h : ∃ q : Fin P.numEnds × (Torus × ℝ), P.torusEnd q.1 q.2 = P.torusEnd i p := ⟨(i, p), rfl⟩
  simp only [move, dif_pos h]
  have hi : h.choose.1 = i := by
    by_contra hne
    exact disjoint_left.1 (P.disjoint_torusEnd hne) ⟨_, rfl⟩ ⟨p, h.choose_spec.symm⟩
  have key : ∀ j q, j = i → P.torusEnd j q = P.torusEnd i p →
      P.torusEnd j (d.endMove j c q) = P.torusEnd i (d.endMove i c p) := by
    rintro j q rfl e
    rw [(P.isOpenEmbedding_torusEnd j).injective e]
  exact key _ _ hi h.choose_spec

private theorem move_of_forall_notMem (c : ℝ) {x : P.carrier}
    (hx : ∀ i, x ∉ range (P.torusEnd i)) : d.move c x = x :=
  dif_neg fun ⟨q, hq⟩ => hx q.1 ⟨q.2, hq⟩

/-- The part where nothing moves. -/
private def still (P : TorusManifold) : Set P.carrier :=
  (⋃ i, P.torusEnd i '' {p | -23 ≤ p.2})ᶜ

private theorem isOpen_still : IsOpen (still P) :=
  (isClosed_iUnion_of_finite fun i => P.isClosed_image_torusEnd_of_le i
    (isClosed_le continuous_const continuous_snd) fun _ hp => hp).isOpen_compl

private theorem move_of_mem_still (c : ℝ) {x : P.carrier} (hx : x ∈ still P) : d.move c x = x := by
  by_cases h : ∃ i, x ∈ range (P.torusEnd i)
  · obtain ⟨i, p, rfl⟩ := h
    rw [d.move_torusEnd, d.endMove_of_le]
    exact (not_le.1 fun hp => hx (mem_iUnion.2 ⟨i, p, hp, rfl⟩)).le
  · exact d.move_of_forall_notMem c fun i hi => h ⟨i, hi⟩

private theorem mem_still_or (x : P.carrier) :
    x ∈ still P ∨ ∃ i p, P.torusEnd i p = x := by
  by_cases hx : x ∈ still P
  · exact Or.inl hx
  · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 (not_not.1 hx)
    exact Or.inr ⟨i, p, hp⟩

private theorem continuous_move : Continuous fun x : ℝ × P.carrier => d.move x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨c, x⟩ => ?_
  rcases mem_still_or x with hx | ⟨i, p, rfl⟩
  · refine (continuous_snd.continuousAt (x := (c, x))).congr ?_
    filter_upwards [(isOpen_univ.prod isOpen_still).mem_nhds (⟨mem_univ c, hx⟩ :
      (c, x) ∈ univ ×ˢ still P)] with q hq using (d.move_of_mem_still q.1 hq.2).symm
  · have hemb : Topology.IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (P.torusEnd i)) :=
      Topology.IsOpenEmbedding.id.prodMap (P.isOpenEmbedding_torusEnd i)
    refine (hemb.continuousAt_iff (x := (c, p))).1 ?_
    have he : (fun x : ℝ × P.carrier => d.move x.1 x.2) ∘ Prod.map id (P.torusEnd i) =
        fun q => P.torusEnd i (d.endMove i q.1 q.2) := funext fun q => d.move_torusEnd q.1 i q.2
    rw [he]
    exact ((P.torusEnd i).continuous.comp (d.continuous_endMove i)).continuousAt

/-- **The piece pushed below its ends.** -/
def push : C(P.carrier, P.carrier) :=
  ⟨fun x => d.move 1 x, d.continuous_move.comp (continuous_const.prodMk continuous_id)⟩

/-- **It is homotopic to the identity.** -/
theorem homotopic_push : (ContinuousMap.id P.carrier).Homotopic d.push :=
  ⟨{ toFun := fun x => d.move (x.1 : ℝ) x.2
     continuous_toFun := d.continuous_move.comp
       ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
     map_zero_left := fun x => by
       show d.move 0 x = x
       rcases mem_still_or x with hx | ⟨i, p, rfl⟩
       · exact d.move_of_mem_still 0 hx
       · rw [d.move_torusEnd, d.endMove_zero]
     map_one_left := fun x => rfl }⟩

/-- On an end it is the push in coordinates. -/
theorem push_endMap (i : Fin P.numEnds) (y : Fin 3 → ℝ) :
    d.push (P.endMap i (d.endCoord i) y) = P.endMap i (d.endCoord i) (seamLift y) := by
  show d.move 1 (P.torusEnd i (torusCover (d.endCoord i y))) = _
  rw [d.move_torusEnd, d.endMove_torusCover]
  rfl

/-- Off the ends it is the identity. -/
theorem push_of_forall_notMem {x : P.carrier} (hx : ∀ i, x ∉ range (P.torusEnd i)) :
    d.push x = x :=
  d.move_of_forall_notMem 1 hx

/-- A point is off the ends or on one in coordinates. -/
theorem forall_notMem_or_exists_endMap (x : P.carrier) :
    (∀ i, x ∉ range (P.torusEnd i)) ∨ ∃ i y, P.endMap i (d.endCoord i) y = x := by
  by_cases h : ∀ i, x ∉ range (P.torusEnd i)
  · exact Or.inl h
  · push Not at h
    obtain ⟨i, p, rfl⟩ := h
    obtain ⟨v, rfl⟩ := surjective_torusCover p
    exact Or.inr ⟨i, (d.endCoord i).symm v, by simp [endMap, endCollar]⟩

/-- **Its image is the inner part.** -/
theorem range_push : range d.push = P.inner := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    rcases d.forall_notMem_or_exists_endMap x with hx | ⟨i, y, rfl⟩
    · rw [d.push_of_forall_notMem hx]
      exact fun h => by
        obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
        exact hx i ⟨p, hp⟩
    · rw [d.push_endMap]
      refine (P.torusEnd_mem_inner_iff _ _).2 ?_
      show d.endCoord i (seamLift y) 2 < 0
      rw [d.endCoord_two, seamLift_two]
      exact seamPush_neg _
  · rcases d.forall_notMem_or_exists_endMap x with h | ⟨i, y, rfl⟩
    · exact ⟨x, d.push_of_forall_notMem h⟩
    · have hy : y 2 < 0 := by
        have h : d.endCoord i y 2 < 0 := (P.torusEnd_mem_inner_iff _ _).1 hx
        rwa [d.endCoord_two] at h
      obtain ⟨s, hs⟩ := exists_seamPush_eq hy
      refine ⟨P.endMap i (d.endCoord i) (Function.update y 2 s), ?_⟩
      rw [d.push_endMap]
      congr 1
      funext k
      by_cases hk : k = 2
      · subst hk
        simp [hs]
      · simp [seamLift_apply_of_ne _ hk, Function.update_of_ne hk]

/-- **It is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_push : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ d.push := fun x => by
  have hl : ∀ i (y : Fin 3 → ℝ), IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞
      (P.endMap i (d.endCoord i)) y := fun i y =>
    (P.isTorusCollar_endMap i (d.endCoord i) (d.endCoord_two i) (|y 2| + 1)).isLocalDiffeomorphAt
      (show |y 2| < |y 2| + 1 from lt_add_one _)
  rcases mem_still_or x with hx | ⟨i, p, hp⟩
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl (𝓡 3) P.carrier ∞).isLocalDiffeomorph x) ?_
    filter_upwards [isOpen_still.mem_nhds hx] with y hy using (d.move_of_mem_still 1 hy).symm
  · obtain h | ⟨i, y, rfl⟩ := d.forall_notMem_or_exists_endMap x
    · exact absurd ⟨p, hp⟩ (h i)
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (hl i y) ?_
      rw [show ⇑d.push ∘ P.endMap i (d.endCoord i) = P.endMap i (d.endCoord i) ∘ seamLift from
        funext (d.push_endMap i)]
      exact IsLocalDiffeomorphAt.comp (𝓡 3) P.carrier (isLocalDiffeomorph_seamLift y) (hl i _)

/-- **It is injective.** -/
theorem injective_push : Injective d.push := by
  intro x y he
  rcases d.forall_notMem_or_exists_endMap x with hx | ⟨i, u, rfl⟩ <;>
    rcases d.forall_notMem_or_exists_endMap y with hy | ⟨j, v, rfl⟩
  · rwa [d.push_of_forall_notMem hx, d.push_of_forall_notMem hy] at he
  · rw [d.push_of_forall_notMem hx, d.push_endMap] at he
    exact absurd ⟨_, he.symm⟩ (hx j)
  · rw [d.push_of_forall_notMem hy, d.push_endMap] at he
    exact absurd ⟨_, he⟩ (hy i)
  · rw [d.push_endMap, d.push_endMap] at he
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (P.disjoint_torusEnd hne) ⟨_, rfl⟩ ⟨_, he.symm⟩
    have hc := P.isTorusCollar_endMap i (d.endCoord i) (d.endCoord_two i)
    have hmem := sub_mem_periods hc he
    have h0 : v 2 = u 2 := strictMono_seamPush.injective (by
      have h := (hc 0).horizontal _ hmem
      rwa [Pi.sub_apply, sub_eq_zero, seamLift_two, seamLift_two] at h)
    have h1 : seamLift v - seamLift u = v - u := by simp [seamLift, h0]
    rw [h1] at hmem
    exact ((hc (|u 2| + 1)).eq_iff u (mem_slab.2 (lt_add_one _)) v (by rw [mem_slab, h0]; exact lt_add_one _)).2
      hmem

/-- It is an open embedding. -/
theorem isOpenEmbedding_push : Topology.IsOpenEmbedding d.push :=
  .of_continuous_injective_isOpenMap d.push.continuous d.injective_push
    d.isLocalDiffeomorph_push.isLocalHomeomorph.isOpenMap

/-- **It preserves the orientation.** -/
theorem preservesAt_push (x : P.carrier) : P.orientation.PreservesAt P.orientation d.push x := by
  have hid : ∀ y ∈ still P, P.orientation.PreservesAt P.orientation d.push y := fun y hy => by
    refine (Manifold.Orientation.preservesAt_id P.orientation y).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_still.mem_nhds hy] with z hz using (d.move_of_mem_still 1 hz).symm
  rcases mem_still_or x with hx | ⟨i, p, rfl⟩
  · exact hid x hx
  have hc : IsPreconnected (range (P.torusEnd i)) :=
    isPreconnected_range (P.torusEnd i).continuous
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg P.orientation P.orientation
    (n := ∞) (by simp) hc fun y _ => d.isLocalDiffeomorph_push y with h | h
  · exact h _ (mem_range_self p)
  · have hmem : P.torusEnd i (p.1, -24) ∈ still P := fun hm => by
      obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hm
      obtain rfl : j = i := by
        by_contra hne
        exact disjoint_left.1 (P.disjoint_torusEnd hne) ⟨q, rfl⟩ ⟨_, he.symm⟩
      obtain rfl := (P.isOpenEmbedding_torusEnd j).injective he
      exact absurd (show (-23 : ℝ) ≤ -24 from hq) (by norm_num)
    exact absurd (h _ (mem_range_self _)) (hid _ hmem).not_neg

end TorusManifold.Data

end SeibergWitten.TorsionSide

end
