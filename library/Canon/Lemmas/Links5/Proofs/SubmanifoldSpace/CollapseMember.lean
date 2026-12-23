import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.GraphMember
import Canon.CobordismProgram.Collapse.Proofs.PlaneMember
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.MixedCollapse
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Stabilise

/-!
# The collapse maps on members

The homotopy of collapse maps ends at the collapse map of the proof, and commutes with the structure
maps of the spectra, up to the change of the time.

## Main results

* `Links5.SubmanifoldSpace.toMember_mixCollapse_one`: the end of the homotopy.
* `Links5.SubmanifoldSpace.toMember_mixCollapse_structFun`: the structure maps go to scanning.
-/

open Set Filter Bundle CobordismProgram CobordismProgram.MadsenTillmann Metric Published5
open CobordismProgram.Submanifolds CobordismProgram.Theta
open scoped Topology unitInterval

noncomputable section

namespace Links5.SubmanifoldSpace

variable {n d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The columns of the value of a point carry the vectors of its plane to themselves. -/
theorem columnsMap_stageColumns {x : X} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ thetaPlane θ n x) :
    columnsMap (stageColumns θ n x) (TopCat.finiteCoordinates n u) = u := by
  ext i
  have h := DFunLike.congr_fun (Topological.linearCombination_projColumn (θ x) hu) (i : ℕ)
  rw [TopCat.finiteCoordinates_apply, dif_pos i.2] at h
  refine Eq.trans ?_ h
  simp [columnsMap, Finsupp.linearCombination_apply, Finsupp.sum, stageColumns]

/-- The coordinates of the two collapse maps correspond. -/
theorem footCoords_eq_mixVector {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ < 1) :
    Collapse.footCoords v = mixVector 1 (ballPoint v) := by
  ext i
  have hs : |v i / restRadius v i| < 1 := abs_div_restRadius_lt_one hv i
  have hr : 0 < restRadius v i := (abs_nonneg _).trans_lt (abs_lt_restRadius hv i)
  have h1 : Collapse.tailSq v (i + 1) = ∑ j ∈ Finset.Ioi i, v j ^ 2 := by
    rw [Collapse.tailSq, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have h2 : √(1 - Collapse.tailSq v (i + 1)) = restRadius v i := by rw [h1, restRadius]
  have h3 : restRadius v i ^ 2 = 1 - Collapse.tailSq v (i + 1) := by
    rw [← h2, Real.sq_sqrt]
    exact (sub_pos.2 (Collapse.tailSq_lt_one v hv _)).le
  have h4 : 0 < 1 - (v i / restRadius v i) ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hs)
  have h5 : 1 - Collapse.tailSq v i = restRadius v i ^ 2 * (1 - (v i / restRadius v i) ^ 2) := by
    rw [Collapse.tailSq_eq_add, mul_sub, ← mul_pow, mul_div_cancel₀ _ hr.ne', h3]
    ring
  change 4 * v i * √(1 - Collapse.tailSq v (i + 1)) / (1 - Collapse.tailSq v i) =
    mixPosition 1 (2 * Real.artanh (v i / restRadius v i))
  rw [mixPosition_one, Real.sinh_two_mul, Real.sinh_artanh (abs_lt.1 hs),
    Real.cosh_artanh (abs_lt.1 hs), h2, h5]
  have h6 : ∀ s : ℝ, 0 < 1 - s ^ 2 → 2 * (2 * (s / √(1 - s ^ 2)) * (1 / √(1 - s ^ 2))) =
      4 * s / (1 - s ^ 2) := fun s hs => by
    have h := Real.sqrt_pos.2 hs
    have h' := Real.mul_self_sqrt hs.le
    generalize √(1 - s ^ 2) = R at h h'
    rw [← h']
    field_simp
    ring
  rw [h6 _ h4]
  field_simp

/-- The affine plane of a point of the disc bundle has the member of the other collapse map. -/
theorem toMember_mixDisc_one {p : Disc θ n} (hp : ‖p.1.2‖ < 1) : toMember (mixDisc θ n (1, p)) =
    planeMember (euclideanPlaneMap θ n) (stageValue θ n ⟨p.1.1, p.2.1⟩)
      (Collapse.footAt θ 1 (stageValue θ n ⟨p.1.1, p.2.1⟩) p.1.2) := by
  set y := stageValue θ n ⟨p.1.1, p.2.1⟩
  have hfoot : Collapse.footAt θ 1 y p.1.2 = mixVector 1 (ballPoint p.1.2) -
      (euclideanPlaneMap θ n y).1 (mixVector 1 (ballPoint p.1.2)) := by
    simp [Collapse.footAt, footCoords_eq_mixVector hp]
  refine toMember_eq (Set.ext fun e => ?_) fun e y' hy => ?_
  · rw [mem_carrier_planeMember, mem_mixDisc, hfoot]
    refine Iff.trans ?_ (and_iff_right hp).symm
    change _ ↔ _ ∈ (θ p.1.1).1.comap (TopCat.finiteCoordinates n)
    rw [← planeMap_stageValue θ n ⟨p.1.1, p.2.1⟩, mem_toSubmodule_iff, map_sub,
      sub_eq_iff_eq_add, sub_add]
  · obtain rfl : y.1 = y' := Option.some_injective _ ((planeMember_of_mem _
      (Option.isSome_iff_exists.2 ⟨_, hy⟩)).symm.trans hy)
    refine ⟨(isThetaValue_stageColumns p.2.1).1, fun q _ => ?_⟩
    obtain ⟨-, h, hq⟩ := ManifoldSpace.mem_tangentVectors_of_translate q.2
    rw [show (mixDisc θ n (1, p)).toFun q = _ from hq]
    exact ⟨rfl, columnsMap_stageColumns (mem_tangentVectors_coe.1 h).2⟩

/-- The affine plane of a point of the Thom space has the member of the other collapse map. -/
theorem toMember_mixCollapse_one (z : ThomSpace θ n) : toMember (mixCollapse θ n (1, z)) =
    Collapse.collapseAt θ 1 (stageThom θ n z) := by
  have key : ∀ x o, thomKey (euclideanPlaneMap θ n) x = o → Collapse.collapseAt θ 1 x =
      Submanifolds.toMember (euclideanPlaneMap θ n)
        (o.map fun a => (a.1, Collapse.footAt θ (1 : I) a.1 a.2)) := by
    rintro x _ rfl
    rfl
  induction z using Quot.ind with
  | mk z =>
    rcases z with p | _
    swap
    · exact toMember_empty
    have hkey := thomKey_thomMk _ (stageNormalDisc θ n p)
    by_cases hp : ‖p.1.2‖ < 1
    · refine Eq.trans ?_ (key _ _ (hkey.trans (if_pos hp))).symm
      exact toMember_mixDisc_one hp
    · refine Eq.trans ?_ (key _ _ (hkey.trans (if_neg hp))).symm
      exact (congrArg toMember (mixDisc_eq_empty (p := ((1 : I), p))
        (p.2.2.2.antisymm (not_lt.1 hp)))).trans toMember_empty

/-- The collapse maps carry the structure maps, after the change of the times, to scanning. -/
theorem toMember_mixCollapse_structFun (u t : I) (z : ThomSpace θ n) :
    toMember (mixCollapse θ (n + 1) (u, structFun θ (unmixTime (u, t), z))) =
      Collapse.stepMember θ n t (toMember (mixCollapse θ n (u, z))) := by
  have hempty : Collapse.stepMember θ n t (toMember (.empty : ThetaSpace n θ)) = emptyMember _ :=
    (congrArg _ toMember_empty).trans (Collapse.stepMember_emptyMember θ n t)
  by_cases ht : (t : ℝ) ∈ Ioo 0 1
  · obtain ⟨c, hc⟩ : unmixTime (u, t) ∈ range unitInterval.sigmoid := by
      have h := mixTime_unmixTime u t
      rw [unitInterval.range_sigmoid]
      refine ⟨unitInterval.pos_iff_ne_zero.2 fun h0 => ?_,
        unitInterval.lt_one_iff_ne_one.2 fun h1 => ?_⟩
      · rw [h0, mixTime_zero_right] at h
        exact ht.1.ne (congrArg Subtype.val h)
      · rw [h1, mixTime_one_right] at h
        exact ht.2.ne' (congrArg Subtype.val h)
    rw [← hc]
    induction z using Quot.ind with
    | mk z =>
      rcases z with p | _
      · by_cases hp : ‖p.1.2‖ < 1
        · refine (congrArg toMember (mixDisc_raise u hp c)).trans ?_
          have hs : mixPosition u c = Stages.speed t := by
            rw [mixPosition, hc, mixTime_unmixTime]
          refine (toMember_translate _ _).trans ?_
          rw [toMember_stabilise, Collapse.stepMember, Stages.scan, if_pos ht, hs]
          exact congrArg (translate · _) (by ext i; simp)
        · have hp1 := p.2.2.2.antisymm (not_lt.1 hp)
          refine (congrArg toMember (mixDisc_eq_empty (p := (u, raise θ _ p))
            (norm_raise θ _ (.inl hp1)))).trans (toMember_empty.trans (hempty.symm.trans ?_))
          exact congrArg (fun M => Collapse.stepMember θ n t (toMember M))
            (mixDisc_eq_empty (p := (u, p)) hp1).symm
      · exact toMember_empty.trans hempty.symm
  · have h : unmixTime (u, t) = 0 ∨ unmixTime (u, t) = 1 := by
      rcases eq_or_lt_of_le t.2.1 with h | h
      · exact .inl (unmixTime_eq ((mixTime_zero_right u).trans (Subtype.ext h)))
      · exact .inr (unmixTime_eq ((mixTime_one_right u).trans
          (Subtype.ext (le_antisymm t.2.2 (not_lt.1 fun h' => ht ⟨h, h'⟩)).symm)))
    rw [structFun_eq_base θ _ h]
    exact toMember_empty.trans (if_neg ht).symm

end Links5.SubmanifoldSpace
