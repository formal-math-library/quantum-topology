import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceFrame
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceOfFrames
import Canon.Lemmas.Tangle.Higher.Colimit.Place.Point
import Canon.Lemmas.Tangle.Higher.Colimit.PlaceMoved

/-!
# The placed family of tangles of a tuple of bordisms

The placed family of bordisms of a tuple of framed bordisms carries the frames of the tuple, moved
by the derivative of placing and detoured through the coordinates from `q - k` to `q`, so it is a
family of framed tangles.  It depends only on the graphs of the tuple.

## Main definitions and results

* `HigherTangle.Bridge.placeTang`: the placed family of tangles.
* `HigherTangle.Bridge.placeTang_M`, `HigherTangle.Bridge.complPath_placeTang`: its points and the
  complements of its planes, in terms of the graphs.
-/

open Filter Topology Bundle ProjectionPath
open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

variable {M k l r q : ℕ} {K : Fin (M + k) → SimplexCategory} {p : LevelTuple K l}
  (hp : IsBoundedTuple r p) (hK : ∀ i : Fin M, q ≤ (i : ℕ) → (K (Fin.castAdd k i)).len = 1)
  (hqr : q + r ≤ M)

/-- The point of the union under a placed point. -/
noncomputable def placeSource (y : (placeBord hp hK hqr).M) : (placeUnion hp).M :=
  ⟨((placeBord_M_eq_image hp hK hqr).subset y.2).choose,
    ((placeBord_M_eq_image hp hK hqr).subset y.2).choose_spec.1⟩

/-- The placed point of the source is the point. -/
theorem placePoint_placeSource (y : (placeBord hp hK hqr).M) :
    placePoint q p (placeSource hp hK hqr y).1.toInf = y.1 :=
  ((placeBord_M_eq_image hp hK hqr).subset y.2).choose_spec.2

/-- The source of a placed point. -/
theorem placeSource_eq (x : (placeUnion hp).M) (y : (placeBord hp hK hqr).M)
    (hy : y.1 = placePoint q p x.1.toInf) : placeSource hp hK hqr y = x :=
  Subtype.ext (injOn_placePoint hp hqr (placeSource hp hK hqr y).2 x.2
    ((placePoint_placeSource hp hK hqr y).trans hy))

/-- The source depends continuously on the point. -/
theorem continuous_placeSource : Continuous (placeSource hp hK hqr) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun y => ?_)
  intro W hW
  set x := placeSource hp hK hqr y with hx
  have hev := (placeUnion hp).toPBordSimplex.isFamily.eventually_mem_image_move
    (fun z => placeHead q p z.toInf)
    (fun z hz => by
      obtain ⟨G, h1, h2, h3, -⟩ := exists_placeHead_local hp hqr hz
      exact ⟨G, h1, h2, h3⟩)
    (injOn_placeHead hp hqr) x.2 hW
  have hy : headTotal y.1 = (placeHead q p x.1.toInf, x.1.2) := by
    rw [← placePoint_placeSource hp hK hqr y, placePoint, headTotal_joinTotal]
    rfl
  rw [← hy] at hev
  refine mem_map.2 ?_
  filter_upwards [(continuous_headTotal.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
    hev] with y' hy'
  obtain ⟨z, ⟨hz, hzW⟩, hzy⟩ := hy'
    ⟨(placeSource hp hK hqr y').1, (placeSource hp hK hqr y').2, by
      rw [Function.comp_apply, ← placePoint_placeSource hp hK hqr y', placePoint,
        headTotal_joinTotal]
      rfl⟩
  have hsrc := placeSource_eq hp hK hqr ⟨z, hz⟩ y' (by
    refine ((congrArg joinTotal hzy).trans (joinTotal_headTotal y'.1)).symm.trans ?_
    rfl)
  rw [Set.mem_preimage, Function.comp_apply, hsrc]
  exact hzW

/-- The frame of the placed family at the start. -/
noncomputable def placeFrame (y : (placeBord hp hK hqr).M) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  entryFrame (placeUnion hp) M q squash 1 (placeSource hp hK hqr y)

/-- The frames at the start span the vertical planes. -/
theorem range_placeFrame (y : (placeBord hp hK hqr).M) :
    (placeFrame hp hK hqr y).range = verticalPlane (placeBord hp hK hqr).M y.1 := by
  have e := verticalPlane_placeBord hp hK hqr (placeSource hp hK hqr y).2
  rw [placePoint_placeSource] at e
  have hr : (entryVec (placeUnion hp) (placeSource hp hK hqr y)).range =
      verticalSpace (placeUnion hp).M (placeSource hp hK hqr y).1 := by
    refine le_antisymm ?_ fun v hv => exists_entryVec_eq _ _ hv
    rintro _ ⟨w, rfl⟩
    exact entryVec_mem _ _ w
  rw [e, ← hr, ← LinearMap.range_comp]
  rfl

/-- A vector of the graph over a point is sent by the frame to its moved vector. -/
theorem placeFrame_apply (y : (placeBord hp hK hqr).M)
    {β : Fin (DeltaN.numCells ((headIndex M k).obj K))}
    {z : GraphInf (EuclideanSpace ℝ (Fin k)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l}
    (hz : z ∈ p.1.2 β) (hy : placePoint q p z.1.1 = y.1) :
    placeFrame hp hK hqr y z.2.2 = placeVec M q z.1.1.1 z.1.2 := by
  have hz' : z ∈ (placeUnion hp).graphInf := by
    rw [placeUnion_graphInf hp]
    exact Set.mem_iUnion.2 ⟨β, hz⟩
  obtain ⟨v, rfl⟩ := hz'
  obtain ⟨w, hw⟩ := exists_entryVec_eq (placeUnion hp) ⟨v.1.1, v.2.1⟩ v.2.2
  have hv : (⟨v.1.2, v.2.2⟩ : verticalSpace (placeUnion hp).M v.1.1) =
      ((placeUnion hp).triv ⟨v.1.1, v.2.1⟩).symm w := Subtype.ext hw.symm
  rw [placeFrame, placeSource_eq hp hK hqr ⟨v.1.1, v.2.1⟩ y hy.symm]
  change entryFrame (placeUnion hp) M q squash 1 ⟨v.1.1, v.2.1⟩
    ((placeUnion hp).triv ⟨v.1.1, v.2.1⟩ ⟨v.1.2, v.2.2⟩) = _
  rw [hv, LinearEquiv.apply_symm_apply]
  refine (congrArg (fun u => shiftLin M k q 1 _ (padVec M r k u)) hw).trans ?_
  exact shiftLin_padVec_eq_placeVec v.1.1.1 v.1.2

/-- Over every point every vector occurs in the graphs. -/
theorem exists_graph_over (y : (placeBord hp hK hqr).M) (w : EuclideanSpace ℝ (Fin k)) :
    ∃ β, ∃ z ∈ p.1.2 β, placePoint q p z.1.1 = y.1 ∧ z.2.2 = w := by
  let x := placeSource hp hK hqr y
  let z : GraphInf (EuclideanSpace ℝ (Fin k))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin k))) k l :=
    ((x.1.toInf, (extendZero r (entryVec (placeUnion hp) x w).1, (entryVec (placeUnion hp) x w).2)),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) PUnit.unit w)
  have h : z ∈ (placeUnion hp).graphInf :=
    ⟨⟨(x.1, entryVec (placeUnion hp) x w), x.2, entryVec_mem _ x w⟩,
      Prod.ext rfl (congrArg (TotalSpace.mk' _ PUnit.unit)
        (((placeUnion hp).triv x).apply_symm_apply w))⟩
  rw [placeUnion_graphInf hp] at h
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 h
  exact ⟨β, z, hβ, placePoint_placeSource hp hK hqr y, rfl⟩

variable (hkq : k ≤ q)

/-- The frames of the placed family. -/
noncomputable def placeFrames (y : (placeBord hp hK hqr).M) (t : unitInterval) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)) :=
  entryPath (placeUnion hp) hkq ((Nat.le_add_right q r).trans hqr) (placeSource hp hK hqr y) t

/-- The frames are jointly continuous. -/
theorem continuous_placeFrames : Continuous fun z : (placeBord hp hK hqr).M × unitInterval =>
    placeFrames hp hK hqr hkq z.1 z.2 := by
  have h := (continuous_entryPath (placeUnion hp) hkq ((Nat.le_add_right q r).trans hqr)).comp
    (((continuous_placeSource hp hK hqr).comp continuous_fst).prodMk continuous_snd)
  exact h

/-- **The placed family of tangles.** -/
noncomputable def placeTang : TangSimplex 0 M k (fun i => (K i).len) l :=
  ofFrames (placeBord hp hK hqr) (placeFrames hp hK hqr hkq)
    (fun y t => injective_entryPath (placeUnion hp) hkq hqr (placeSource hp hK hqr y) t)
    (continuous_placeFrames hp hK hqr hkq)
    (fun y => by rw [placeFrames, entryPath, detour_zero]; exact range_placeFrame hp hK hqr y)
    (fun y => by rw [placeFrames, entryPath, detour_one])

/-- The intervals of the placed family. -/
theorem placeTang_I : (placeTang hp hK hqr hkq).I = placeIntervals p :=
  rfl

/-- **The points of the placed family** are the placed points of the supports of the entries. -/
theorem placeTang_M :
    (placeTang hp hK hqr hkq).M = placePoint q p '' ⋃ β, GraphInf.support _ _ (p.1.2 β) :=
  placeBord_M hp hK hqr

/-- **The complements of the planes** are the planes of the detour of any frame that sends the
vectors of the graphs over the point to their moved vectors. -/
theorem complPath_placeTang (y : (placeTang hp hK hqr hkq).M)
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (M + k)))
    (hA : ∀ β, ∀ z ∈ p.1.2 β, placePoint q p z.1.1 = y.1 →
      A z.2.2 = placeVec M q z.1.1.1 z.1.2) (t : unitInterval) :
    (placeTang hp hK hqr hkq).complPath y t = RangeProjection.proj
      (detour (auxIncl hkq ((Nat.le_add_right q r).trans hqr)) A
        (tailIncl M k).toContinuousLinearMap t) := by
  refine (complPath_ofFrames _ _ _ _ _ _ y t).trans ?_
  have e : A = placeFrame hp hK hqr y := ContinuousLinearMap.ext fun w => by
    obtain ⟨β, z, hz, hzy, rfl⟩ := exists_graph_over hp hK hqr y w
    rw [placeFrame_apply hp hK hqr y hz hzy]
    exact hA β z hz hzy
  rw [e]
  rfl

end HigherTangle.Bridge
