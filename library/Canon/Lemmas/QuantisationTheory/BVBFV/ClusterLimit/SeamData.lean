/-
The fields, motions and shears of the strata in coordinates at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CentredFactors
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FactorKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamStrata

/-!
# The data of a stratum at the seam

In coordinates at a seam the immersion near each place on the seam is straightened.  Its
differential at the seam point of a block, with the motions of its normal vectors and its shear
along that point, are the data with which the flat parts of all factors are stated.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.seamGraph`: the horizontal part at a place.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.seamField`, `seamMotion`, `seamShearing`:
  the differential, the motions and the shear at a stratum point.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.seamMotion_eq`, `seamShearing_eq`: at a
  collapsed pair they are those of its second point.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamParts_of_flatParts`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  (K : SeamCentring P seam W t c e s) (es : P.M → Coord N) (ν : Coord N)
  {z : ConfigurationVector (n + 1) k m}

/-- The horizontal part of the immersion in the straightened coordinates at the place of a
point. -/
def SeamCentring.seamGraph (p : Fin k ⊕ Fin m) : Coord (n + 2) → Coord N :=
  es ∘ (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ∘ (K.patch p).symm

/-- The differential of the immersion at the position of a point. -/
def SeamCentring.seamField (x : ConfigurationVector (n + 1) k m) (v : Fin k) :
    Coord (n + 2) →L[ℝ] Coord N :=
  seamDeriv (K.seamGraph es (Sum.inl v)) ν (coordsHeight n) (x.1 v)

open Classical in
/-- The motions of the normal vectors along a point on the seam, at a point of the stratum of
`z`. -/
def SeamCentring.seamMotion (z x : ConfigurationVector (n + 1) k m) (v : Fin k) :
    ConfigurationVector (n + 1) k m →L[ℝ] NormalMotions n N :=
  if K.base (Sum.inl v) ∈ seam ∧ x.1 v ∈ (K.patch (Sum.inl v)).target then
    baseMotion (K.patch (Sum.inl v)).target
      (seamDeriv (K.seamGraph es (Sum.inl v)) ν (coordsHeight n)) (x.1 v)
      (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z)
      (patchPosition (Sum.inl v))
  else 0

open Classical in
/-- The shear along a point on the seam, at a point of the stratum of `z`. -/
def SeamCentring.seamShearing (z x : ConfigurationVector (n + 1) k m) (v : Fin k) :
    Coord (n + 2) →L[ℝ] ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) :=
  if K.base (Sum.inl v) ∈ seam ∧ x.1 v ∈ (K.patch (Sum.inl v)).target then
    baseShear (seamDeriv (K.seamGraph es (Sum.inl v)) ν (coordsHeight n))
      (K.seamGraph es (Sum.inl v)) (x.1 v)
      (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z)
      (patchPosition (Sum.inl v))
  else 0

variable {K es ν}

/-- A point of the image with height zero is at a place on the seam, within its patch. -/
theorem SeamCentring.base_mem_of_mem_seamSet (hW : IsSeamHeight P seam W t)
    (hz : z ∈ K.coords '' s) {v : Fin k} (hv : v ∈ seamSet (coordsHeight n) z) :
    K.base (Sum.inl v) ∈ seam ∧ z.1 v ∈ (K.patch (Sum.inl v)).target := by
  obtain ⟨u, hu, rfl⟩ := hz
  have hm : chartPoint P c e u (Sum.inl v) ∈ seam :=
    (K.coords_zero_iff hW hu v).1 (mem_seamSet.1 hv)
  refine ⟨by_contra fun h => ((K.shift_patch _ h).2 u hu).1 hm, ?_⟩
  have h := K.patchPosition_coords hu (Sum.inl v)
  rw [show patchPosition (Sum.inl v) (K.coords u) = (K.coords u).1 v from rfl] at h
  exact h ▸ (K.patch _).map_source (K.mem_patch u hu _)

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}

/-- **The straightened immersion at a place on the seam.** -/
theorem SeamCentring.isSeamChart_seamGraph (hfr : IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν) {p : Fin k ⊕ Fin m} (hp : K.base p ∈ seam) :
    IsSeamChart (K.seamGraph es p) ν (coordsHeight n) (K.patch p).target := by
  have h := fun y (hy : y ∈ (K.patch p).target) =>
    K.seam_patch p hp _ ((K.patch p).map_target hy)
  exact isSeamChart_straightened hfr heW (K.centre p) (K.patch p).open_target
    (K.isPatch p).contDiffOn_symm (fun y hy => (K.isPatch p).injective_fderiv_symm hy)
    (fun y hy => (h y hy).1) (fun y hy => (h y hy).2.1) fun y hy => by
      rw [← (h y hy).2.2, (K.patch p).right_inv hy]
      rfl

/-- Points of one place have the same coordinates. -/
theorem SeamCentring.seamGraph_congr {p q : Fin k ⊕ Fin m} (h : K.base p = K.base q) :
    K.seamGraph es p = K.seamGraph es q := by
  rw [seamGraph, seamGraph, (K.patch_congr p q h).1, (K.patch_congr p q h).2]

/-- The differential at a point on the seam is immersive. -/
theorem SeamCentring.seamField_immersive (hfr : IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν) {x : ConfigurationVector (n + 1) k m} {v : Fin k}
    (hb : K.base (Sum.inl v) ∈ seam) (hx : x.1 v ∈ (K.patch (Sum.inl v)).target) :
    K.seamField es ν x v ∈ AngularForm.immersive :=
  (K.isSeamChart_seamGraph hfr heW hb).immersive _ hx

/-- Motions do not see the relative coordinates. -/
theorem SeamCentring.seamMotion_rel (x : ConfigurationVector (n + 1) k m) (v : Fin k)
    (w : ConfigurationVector (n + 1) k m) :
    K.seamMotion es ν z x v (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z w) = 0 := by
  rw [seamMotion]
  split_ifs
  · simp [baseMotion, stratumRel_stratumRel (coordsHeight_single n)]
  · rfl

/-- Motions are horizontal. -/
theorem SeamCentring.seamMotion_horizontal (hfr : IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (x : ConfigurationVector (n + 1) k m) (v : Fin k)
    (w : ConfigurationVector (n + 1) k m) (d : Coord N) :
    coordsHeight n (K.seamMotion es ν z x v w d) = 0 := by
  rw [seamMotion]
  split_ifs with h
  · exact (K.isSeamChart_seamGraph hfr heW h.1).normalMotion_horizontal h.2 _ _
  · simp

/-- Shears do not see the relative coordinates. -/
theorem SeamCentring.seamShearing_rel (x : ConfigurationVector (n + 1) k m) (v : Fin k)
    (d : Coord (n + 2)) (w : ConfigurationVector (n + 1) k m) :
    K.seamShearing es ν z x v d (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z w) = 0 := by
  rw [seamShearing]
  split_ifs
  · simp [baseShear, stratumRel_stratumRel (coordsHeight_single n)]
  · rfl

/-- Shears are horizontal. -/
theorem SeamCentring.seamShearing_horizontal (hfr : IsSeamFrame A es t ν W)
    (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (x : ConfigurationVector (n + 1) k m) (v : Fin k)
    (d : Coord (n + 2)) (w : ConfigurationVector (n + 1) k m) :
    coordsHeight n (K.seamShearing es ν z x v d w) = 0 := by
  rw [seamShearing]
  split_ifs with h
  · exact ((K.isSeamChart_seamGraph hfr heW h.1).seamShear_apply h.2 _ _).1
  · simp

section Pair

variable {a b : Fin k} {x : ConfigurationVector (n + 1) k m}
  (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z)

include hab

/-- The points of a collapsed pair move together on the stratum. -/
theorem SeamCentring.patchPosition_collapsed (w : ConfigurationVector (n + 1) k m) :
    patchPosition (Sum.inl a) (w - stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z w) =
      patchPosition (Sum.inl b) (w - stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z w) := by
  have h := sub_stratumRel (e := EuclideanSpace.single 0 (1 : ℝ)) w hab
  show w.1 a - _ = w.1 b - _
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact h.symm

/-- The second point of a collapsed pair stays on the seam on the stratum. -/
theorem SeamCentring.coordsHeight_collapsed (w : ConfigurationVector (n + 1) k m) :
    coordsHeight n (patchPosition (Sum.inl b) (w - stratumRel (coordsHeight n)
      (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z w)) = 0 := by
  show coordsHeight n (w.1 b - _) = 0
  rw [map_sub, height_stratumRel (coordsHeight_single n) _ (mem_collapsedPairs.1 hab).2.2.1,
    sub_self]

/-- The root of a collapsed pair is at the place of its second point. -/
theorem SeamCentring.root_collapsed :
    K.base (Sum.inl (blockRoot (fun v => K.base (Sum.inl v)) z a)) = K.base (Sum.inl b) ∧
      z.1 (blockRoot (fun v => K.base (Sum.inl v)) z a) = z.1 b := by
  obtain ⟨-, -, -, hc, hp⟩ := mem_collapsedPairs.1 hab
  obtain ⟨h1, h2⟩ := cls_blockRoot (cls := fun v => K.base (Sum.inl v)) (z := z) a
  exact ⟨h1.trans hc, h2.trans hp⟩

/-- On the stratum the root of a collapsed pair is at its second point. -/
theorem SeamCentring.root_position_collapsed (hx : stratumRel (coordsHeight n)
    (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z x = 0) :
    x.1 (blockRoot (fun v => K.base (Sum.inl v)) z a) = x.1 b := by
  obtain ⟨-, ha, hb, -, -⟩ := mem_collapsedPairs.1 hab
  rcases eq_or_ne (blockRoot (fun v => K.base (Sum.inl v)) z a) b with h | h
  · rw [h]
  · obtain ⟨hc, hp⟩ := SeamCentring.root_collapsed hab
    exact ((stratumRel_eq_zero_iff (coordsHeight_single n) x).1 hx).2
      (blockRoot (fun v => K.base (Sum.inl v)) z a, b) (mem_collapsedPairs.2 ⟨h,
        mem_seamSet.2 (hp ▸ mem_seamSet.1 hb), hb, hc, hp⟩)

/-- The root of a collapsed pair moves with its second point. -/
theorem SeamCentring.root_velocity_collapsed :
    (patchPosition (Sum.inl (blockRoot (fun v => K.base (Sum.inl v)) z a))).comp
        (ContinuousLinearMap.id ℝ (ConfigurationVector (n + 1) k m) - stratumRel (coordsHeight n)
          (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z) =
      (patchPosition (Sum.inl b)).comp
        (ContinuousLinearMap.id ℝ (ConfigurationVector (n + 1) k m) - stratumRel (coordsHeight n)
          (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z) := by
  obtain ⟨-, -, hb, -, -⟩ := mem_collapsedPairs.1 hab
  rcases eq_or_ne (blockRoot (fun v => K.base (Sum.inl v)) z a) b with h | h
  · rw [h]
  · obtain ⟨hc, hp⟩ := SeamCentring.root_collapsed hab
    exact ContinuousLinearMap.ext fun w => SeamCentring.patchPosition_collapsed
      (mem_collapsedPairs.2 ⟨h, mem_seamSet.2 (hp ▸ mem_seamSet.1 hb), hb, hc, hp⟩) w

/-- **At a collapsed pair the differential is that at its second point.** -/
theorem SeamCentring.seamField_eq (hx : stratumRel (coordsHeight n)
    (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z x = 0) :
    K.seamField es ν x (blockRoot (fun v => K.base (Sum.inl v)) z a) =
      seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n) (x.1 b) := by
  rw [seamField, SeamCentring.root_position_collapsed hab hx,
    K.seamGraph_congr (SeamCentring.root_collapsed hab).1]

/-- **At a collapsed pair the motions are those along its second point.** -/
theorem SeamCentring.seamMotion_eq (hx : stratumRel (coordsHeight n)
    (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z x = 0)
    (hb : K.base (Sum.inl b) ∈ seam) (hxb : x.1 b ∈ (K.patch (Sum.inl b)).target) :
    K.seamMotion es ν z x (blockRoot (fun v => K.base (Sum.inl v)) z a) =
      baseMotion (K.patch (Sum.inl b)).target
        (seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n)) (x.1 b)
        (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
          (fun v => K.base (Sum.inl v)) z) (patchPosition (Sum.inl b)) := by
  obtain ⟨hc, -⟩ := SeamCentring.root_collapsed hab
  rw [seamMotion, SeamCentring.root_position_collapsed hab hx, hc, (K.patch_congr _ _ hc).2,
    if_pos ⟨hb, hxb⟩, K.seamGraph_congr hc, baseMotion, baseMotion,
    SeamCentring.root_velocity_collapsed hab]

/-- **At a collapsed pair the shear is that along its second point.** -/
theorem SeamCentring.seamShearing_eq (hx : stratumRel (coordsHeight n)
    (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z x = 0)
    (hb : K.base (Sum.inl b) ∈ seam) (hxb : x.1 b ∈ (K.patch (Sum.inl b)).target) :
    K.seamShearing es ν z x (blockRoot (fun v => K.base (Sum.inl v)) z a) =
      baseShear (seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n))
        (K.seamGraph es (Sum.inl b)) (x.1 b)
        (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
          (fun v => K.base (Sum.inl v)) z) (patchPosition (Sum.inl b)) := by
  obtain ⟨hc, -⟩ := SeamCentring.root_collapsed hab
  rw [seamShearing, SeamCentring.root_position_collapsed hab hx, hc, (K.patch_congr _ _ hc).2,
    if_pos ⟨hb, hxb⟩, K.seamGraph_congr hc, baseShear, baseShear,
    SeamCentring.root_velocity_collapsed hab]

end Pair

/-- **Seam parts from flat parts of every factor** with the data of the stratum. -/
theorem SeamCentring.hasSeamParts_of_flatParts (hW : IsSeamHeight P seam W t)
    (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
    {T : Set (ConfigurationVector (n + 1) k m)} (hz : z ∈ K.coords '' s) {J : Type} {L : List J}
    {q : J → ℕ} {ends : J → Fin k × Fin k}
    {η : ∀ i, ℝ → ConfigurationVector (n + 1) k m →
      (ConfigurationVector (n + 1) k m × ℝ) [⋀^Fin (q i)]→L[ℝ] ℝ}
    (hloops : ∀ v ∈ seamSet (coordsHeight n) z,
      HasLowLoops L ends n (blockSet (coordsHeight n) (fun v => K.base (Sum.inl v)) z v))
    (hparts : ∀ i ∈ L, ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ T)
      (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) (ends i) (η i)) :
    HasSeamParts (fun v => K.base (Sum.inl v)) z T L q ends η := by
  classical
  choose! S hS hfl using hparts
  have hI : (⋂ i ∈ L.toFinset, S i) ∈ 𝓝 z :=
    (biInter_finset_mem L.toFinset).2 fun i hi => hS i (List.mem_toFinset.1 hi)
  have hV : {x : ConfigurationVector (n + 1) k m | ∀ v ∈ seamSet (coordsHeight n) z,
      x.1 v ∈ (K.patch (Sum.inl v)).target} ∈ 𝓝 z := by
    refine (eventually_all_finset _).2 fun v hv => ?_
    have hcont : Continuous fun x : ConfigurationVector (n + 1) k m => x.1 v := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds ((K.patch _).open_target.mem_nhds
      (K.base_mem_of_mem_seamSet hW hz hv).2)
  obtain ⟨C, hC, hCsub, hCc⟩ := local_compact_nhds (inter_mem hI hV)
  refine ⟨N, K.seamField es ν, K.seamMotion es ν z, K.seamShearing es ν z, C, hCc, hC,
    fun x hx _ v hv => K.seamField_immersive hfr heW (K.base_mem_of_mem_seamSet hW hz hv).1
      ((hCsub hx).2 v hv), K.seamMotion_rel, K.seamMotion_horizontal hfr heW,
    K.seamShearing_rel, K.seamShearing_horizontal hfr heW, hloops, fun i hi =>
      (hfl i hi).mono (inter_subset_inter_left _ fun x hx => ?_)⟩
  exact mem_iInter₂.1 (hCsub hx).1 i (List.mem_toFinset.2 hi)

end QuantisationTheory.BVBFV.ClusterLimit

end
