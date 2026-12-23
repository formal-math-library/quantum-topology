/-
Topological orientations of smooth manifolds with boundary.
-/
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.BoundaryCharts
import Canon.Published3.Manifold.TopologicalOrientation

/-!
# The topological orientation of a manifold with boundary

An orientation of the tangent spaces of a manifold with boundary has a topological orientation, and
embeddings that preserve the orientations of the tangent spaces preserve the topological
orientations.

## Main results

* `Published3.exists_isTopologicalOrientation`
* `Published3.IsTopologicalOrientation.map_eq`
-/

open AlgebraicTopology Module Set Topology TopManifold
open scoped Manifold

noncomputable section

namespace Published3

section Exists

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] [IsManifold I 1 X]

/-- An orientation of the tangent spaces of a manifold whose topological interior is open and
without boundary has a topological orientation. -/
theorem exists_isTopologicalOrientation_of_isOpen {m : ℕ} (hn : finrank ℝ E = m) (h0 : m ≠ 0)
    (hU : IsOpen (manifoldInterior m X)) (hI : manifoldInterior m X ⊆ I.interior X)
    (o : Manifold.Orientation I X) :
    ∃ μ : TopManifold.Orientation m X, IsTopologicalOrientation o μ := by
  subst hn
  let U : TopologicalSpace.Opens X := ⟨manifoldInterior _ X, hU⟩
  have : BoundarylessManifold I U :=
    ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hI x.2)⟩
  obtain ⟨ν, hν, -⟩ := SharedLemmasB.existsUnique_isHomologicalForm (M := U) h0 (o.restrictOpens U)
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  refine ⟨⟨fun x => ν.toFun x, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨e₀, he₀⟩ := SharedLemmasB.exists_euclideanChart (I := I) (M := U) x
    have : Nonempty U := ⟨x⟩
    obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ he₀
    obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
      ν.isLocallyConsistent (fun y => (ν.toFun y).span_eq_top) e hx
    exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩
  · obtain ⟨z, hz, hzx⟩ := exists_isLocalCycleAt_of_hasSimplexClass (M := U) (hν x)
    let i : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨singularChainPush _ i z, Manifold.IsLocalCycleAt.push (M := U) rfl i
      BoundarylessManifold.isInteriorPoint (hI x.2) ?_ (o.restrictOpens_preserves U x)
      (fun y h => Subtype.ext h) hz, ?_⟩
    · exact contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (n := 1) (by simp)
    · refine (map_relChainClass (S := {x}ᶜ) (T := {i x}ᶜ) i
        (fun q hq h => hq (Subtype.ext h)) ?_).symm.trans ?_
      · exact singularChainBoundary_mem_of_isLocalCycleAt (M := U) rfl hz
      · rw [hzx]
        rfl

end Exists

/-- The interior of a manifold with boundary. -/
theorem manifoldInterior_eq_interior (n : ℕ) [NeZero n] (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] : manifoldInterior n X = (𝓡∂ n).interior X := by
  rw [← ModelWithCorners.compl_boundary, ← Charts.boundary_eq_modelBoundary]
  exact Set.ext fun p => ⟨fun h => h, fun h _ => h⟩

/-- **An oriented manifold with boundary has a topological orientation.** -/
theorem exists_isTopologicalOrientation {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) 1 X]
    (o : Manifold.Orientation (𝓡∂ n) X) :
    ∃ μ : TopManifold.Orientation n X, IsTopologicalOrientation o μ := by
  have hint := manifoldInterior_eq_interior n X
  exact exists_isTopologicalOrientation_of_isOpen (by simp) (NeZero.ne n)
    (hint ▸ (𝓡∂ n).isOpen_interior (n := 1) (by simp)) hint.subset o

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Y : Type} [TopologicalSpace Y] [T1Space Y] [ChartedSpace H' Y]
  [IsManifold I' 1 Y]

/-- **An embedding that preserves the orientations of the tangent spaces preserves the topological
orientations.** -/
theorem IsTopologicalOrientation.map_eq {n : ℕ} (hn : finrank ℝ E = n) (hn' : finrank ℝ E' = n)
    {o : Manifold.Orientation I X} {o' : Manifold.Orientation I' Y}
    {μ : TopManifold.Orientation n X} {μ' : TopManifold.Orientation n Y}
    (hμ : IsTopologicalOrientation o μ) (hμ' : IsTopologicalOrientation o' μ')
    (hY : IsOpen (manifoldInterior n Y)) {f : C(X, Y)} (hf : Function.Injective f)
    {g : ↥(manifoldInterior n X) → ↥(manifoldInterior n Y)} (hg : Continuous g)
    (hgi : Function.Injective g) (hgf : ∀ q, (g q : Y) = f q) (p : ↥(manifoldInterior n X))
    (hp : I.IsInteriorPoint (p : X)) (hp' : I'.IsInteriorPoint (f p))
    (hfp : MDifferentiableAt I I' f p) (ho : o.PreservesAt o' f p) :
    (homologyAlong.map ℤ g hg hgi p n).hom (μ.toFun p).val = (μ'.toFun (g p)).val := by
  refine (homologyAlong.bijective_map ℤ Subtype.val hY.isOpenEmbedding_subtypeVal (g p) n).1 ?_
  obtain ⟨z, hz, hzμ⟩ := hμ p
  obtain ⟨z', hz', hzμ'⟩ := hμ' (g p)
  have hfg : MapsTo f {(p : X)}ᶜ {(g p : Y)}ᶜ := fun q hq h => hq (hf (h.trans (hgf p)))
  refine (relativeHomology.map_map_eq_map_map ℤ ⟨g, hg⟩ ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Subtype.val, continuous_subtype_val⟩ f (ContinuousMap.ext hgf) (subset_univ {p}ᶜ)
    (subset_univ {g p}ᶜ) (subset_univ {(p : X)}ᶜ) (subset_univ {(g p : Y)}ᶜ) (mapsTo_univ _ _)
    (fun _ hy h => hy (hgi h)) (mapsTo_univ _ _) (fun _ hy h => hy (Subtype.ext h))
    (mapsTo_univ _ _) (fun _ hy h => hy (Subtype.ext h)) (mapsTo_univ _ _) hfg n _).trans ?_
  refine (congrArg _ hzμ.symm).trans ((map_relChainClass f hfg
    (singularChainBoundary_mem_of_isLocalCycleAt hn hz)).trans (Eq.trans ?_ hzμ'))
  have h := hz.push hn f hp hp' hfp ho fun y h => hf h
  rw [← hgf p] at h hp'
  exact relChainClass_eq_of_isLocalCycleAt hn' hp' h hz'

end Published3
