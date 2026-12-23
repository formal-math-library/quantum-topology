/-
Paths over marked surfaces that are regular for several data.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.SurfaceChanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.CommonPaths

/-!
# Regular paths over marked surfaces

Near every path of several data over a marked surface there is a path that is regular for all of
them, if they have a common larger open set about the diagonal for which the path is nearly
symmetric.  So any three data have a regular path in common, and along a curve of marked surfaces
any two data have continuous paths in common that are limits of common regular paths.

## Main results

* `RefinedNotions.SignedNaturality.exists_isSurfaceRegular_forall`: common regular paths near a path.
* `RefinedNotions.SignedNaturality.exists_isSurfaceRegular_common`: common regular paths.
* `RefinedNotions.SignedNaturality.exists_isContinuousCurve_common`: common paths along a curve.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {X : MarkedSurface D.Surface} {A B : AnalyticData D}
  {P : SurfacePath D X}

/-- The nearly symmetric paths of the data of two families are those of the diagram. -/
theorem isPath_surfaceData_iff : IsNearlySymmetricPathFor SymmetricProductSpace.mk
    (surfaceData X A).nearDiagonal (surfaceData X A).metric P ↔ (markedData X A).IsPath P :=
  isNearlySymmetricPathFor_markedMultiData (M := twoFamilies D) X (twoFamiliesData A) (i := 0)
    (j := 1) (by decide)

/-- A path of two data is a path of data with the union of their open sets. -/
theorem isPath_union {A' : AnalyticData D} (hV : B.nearDiagonal = A.nearDiagonal ∪ A'.nearDiagonal)
    (hg : B.metric = A.metric) (h : (markedData X A).IsPath P) (h' : (markedData X A').IsPath P) :
    (markedData X B).IsPath P := by
  have e : (markedData X B).nearDiagonal =
      (markedData X A).nearDiagonal ∪ (markedData X A').nearDiagonal := by
    rw [nearDiagonal_markedData, nearDiagonal_markedData, nearDiagonal_markedData, hV, image_union]
  refine ⟨h.1, fun s hs x hx => ?_, fun s hs p hp => ?_⟩
  · exact (e.le hx).elim (h.2.1 s hs x) (h'.2.1 s hs x)
  · rw [metric_markedData_congr hg]
    exact h.2.2 s hs p fun hp' => hp (e.ge (Or.inl hp'))

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Common regular paths near a path.** -/
theorem exists_isSurfaceRegular_forall {ι : Type*} [Finite ι] {A : ι → AnalyticData D}
    (hV : ∀ i, (A i).nearDiagonal ⊆ B.nearDiagonal) (hB : (markedData X B).IsPath P)
    (hA : ∀ i, (markedData X (A i)).IsPath P) {O : Set (SurfacePath D X)} (hO : O ∈ 𝓝 P) :
    ∃ Q ∈ O, ∀ i, IsSurfaceRegular (A i) Q := by
  have hsub : ∀ i, (markedData X (A i)).nearDiagonal ⊆ (markedData X B).nearDiagonal := fun i => by
    rw [nearDiagonal_markedData, nearDiagonal_markedData]
    exact image_mono (hV i)
  have hev := eventually_all.2 fun i => eventually_isPath_of_subset (hsub i) (hA i)
  obtain ⟨Q, ⟨hQO, hQ⟩, -, hreg⟩ := exists_mem_of_holdsForGenericPath
    ((surfaceData X B).pairData 0 1 (by decide)).toNearlySymmetricData
    ((surfaceData X B).holdsForGenericPath_isRegularPath (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top (by decide)) (isPath_surfaceData_iff.2 hB) (inter_mem hO hev)
  exact ⟨Q, hQO, fun i => isRegularPath_of_isNearlySymmetricPathFor hreg
    (isPath_surfaceData_iff.2 (hQ i (isPath_surfaceData_iff.1 hreg.path)))⟩

/-- **Common regular paths** of finitely many data. -/
theorem exists_isSurfaceRegular_common {ι : Type*} [Finite ι] (A : ι → AnalyticData D)
    (X : MarkedSurface D.Surface) : ∃ P : SurfacePath D X, ∀ i, IsSurfaceRegular (A i) P := by
  obtain ⟨B, hB⟩ := exists_forall_nearDiagonal_subset A
  obtain ⟨P, -, hP⟩ := exists_isSurfaceRegular_forall hB
    (markedData X B).isPath_complexStructurePath
    (fun i => (markedData X (A i)).isPath_complexStructurePath) univ_mem
  exact ⟨P, hP⟩

/-- **Common paths along a curve** of marked surfaces that are limits of common regular paths. -/
theorem exists_isContinuousCurve_common {S : Set D.Generator} (A A' : AnalyticData D)
    (hk : D.k = 1) (hS : FlavourLevels.IsClassClosed D S) (hord : HasDomainOrder D S)
    {c : ℝ → MarkedSurface D.Surface} (hc : IsSurfaceFamily univ fun t => (c t).map) :
    ∃ (r : ∀ t, LowPath A 3 S (c t)) (r' : ∀ t, LowPath A' 3 S (c t)),
      (IsContinuousCurve A.nearDiagonal c fun t => (r t).1) ∧
      (IsContinuousCurve A'.nearDiagonal c fun t => (r' t).1) ∧ ∀ t, (r t).1 = (r' t).1 ∧
        ∀ O ∈ 𝓝 (r t).1, ∃ P ∈ O, IsSurfaceRegular A P ∧ IsSurfaceRegular A' P := by
  obtain ⟨P, hP, hlow, hPc⟩ := exists_isPath_forall_curve (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top ![A, A'] hk (fun x hx y h => (hS x y h).1 hx) hord hc
  obtain ⟨B, -, hV, hg, -⟩ :=
    A.exists_refinement_union A'.toNearlySymmetricData A'.disjoint_closure
  refine ⟨fun t => ⟨P t, hP 0 t, hlow t⟩, fun t => ⟨P t, hP 1 t, hlow t⟩, hPc 0, hPc 1, fun t =>
    ⟨rfl, fun O hO => ?_⟩⟩
  obtain ⟨Q, hQ, h⟩ := exists_isSurfaceRegular_forall (A := ![A, A']) (B := B)
    (Fin.forall_fin_two.2 ⟨hV ▸ subset_union_left, hV ▸ subset_union_right⟩)
    (isPath_union hV hg (hP 0 t) (hP 1 t)) (hP · t) hO
  exact ⟨Q, hQ, h 0, h 1⟩

end RefinedNotions.SignedNaturality
