import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.LevelEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TransverseSystem
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType

/-!
# Pointed diagrams from two cut systems

Two maximal cut systems of a surface, transverse to one another, and a point off both are a
pointed Heegaard diagram with one base point.

## Main definitions

* `CutVertex.diagram`: this diagram.

## Main results

* `SimpleClosedCurve.dense_compl_range`: a simple closed curve has dense complement;
* `CutVertex.exists_notMem`: off two systems lies a point.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A simple closed curve has dense complement. -/
theorem SimpleClosedCurve.dense_compl_range {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) (γ : SimpleClosedCurve (𝓡 2) F) : Dense γ.rangeᶜ := by
  obtain ⟨e, he, hcore⟩ := exists_annularBand o γ
  intro z
  by_cases hz : z ∈ γ.range
  · obtain ⟨t, rfl⟩ := hz
    have hlim : Tendsto (fun s : ℝ => e (t, s)) (𝓝[≠] 0) (𝓝 (γ t)) := by
      rw [← hcore t]
      exact ((he.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
        0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs => ?_)
    rintro ⟨u, hu⟩
    exact hs (he.injective_mod (u, 0) (t, s) ((hcore u).trans hu)).1.symm
  · exact subset_closure hz

/-- The range of a simple closed curve is a smoothly embedded circle. -/
theorem SimpleClosedCurve.exists_circle_range_eq {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ f : Circle → F, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ Set.range f = γ.range := by
  obtain ⟨f, hf, hft⟩ := γ.exists_isSmoothEmbedding_circle o
  refine ⟨f, hf, ?_⟩
  rw [← SimpleClosedCurve.ext_toFun (δ := γ) (γ := SimpleClosedCurve.ofCircle f hf)
    (funext hft), SimpleClosedCurve.range_ofCircle]

open Floer.Heegaard

namespace CutVertex

variable {g : ℕ} {F : ClosedOrientedManifold 2}

/-- Off the curves of two cut systems lies a point. -/
theorem exists_notMem [Nonempty F.carrier] (a b : CutVertex g F.carrier) :
    ∃ w : F.carrier, w ∉ ⋃ i, (a.curve i).range ∧ w ∉ ⋃ i, (b.curve i).range := by
  have hd : ∀ v : CutVertex g F.carrier, Dense (⋃ i, (v.curve i).range)ᶜ ∧
      IsOpen (⋃ i, (v.curve i).range)ᶜ := fun v => by
    rw [compl_iUnion]
    refine ⟨dense_iInter_of_isOpen (fun i => ?_) fun i => ?_,
      isOpen_iInter_of_finite fun i => (v.curve i).isCompact_range.isClosed.isOpen_compl⟩
    · exact (v.curve i).isCompact_range.isClosed.isOpen_compl
    · exact (v.curve i).dense_compl_range F.orientation
  obtain ⟨w, hwa, hwb⟩ := ((hd a).1.inter_of_isOpen_left (hd b).1 (hd a).2).nonempty
  exact ⟨w, hwa, hwb⟩

variable [ConnectedSpace F.carrier]

/-- The pointed diagram of two transverse maximal cut systems and a point off both, with the
orientation of the surface and the first system as the alpha circles. -/
def diagram (a b : CutVertex g F.carrier)
    (hab : ∀ i j, (a.curve i).IsTransverse (b.curve j)) (w : F.carrier)
    (hwa : w ∉ ⋃ i, (a.curve i).range) (hwb : w ∉ ⋃ i, (b.curve i).range) :
    PointedHeegaardDiagram where
  surface := F.carrier
  orientation := F.orientation
  genus := g
  numBasepoints := 1
  isSurfaceOfGenus :=
    (StandardSurface.isSurfaceOfType g).of_homeomorph
      a.exists_diffeomorph_standardSurface.choose.toHomeomorph.symm
  numBasepoints_pos := one_pos
  curves := ⟨fun i => (a.curve i).range, fun i => (b.curve i).range, fun _ => w⟩
  alpha_circle i := (a.curve i).exists_circle_range_eq F.orientation
  beta_circle i := (b.curve i).exists_circle_range_eq F.orientation
  alpha_disjoint := a.isCutSystem.1
  beta_disjoint := b.isCutSystem.1
  isTransverse := CurveSystem.isTransverse_of_curves F.orientation a.isCutSystem.1
    b.isCutSystem.1 (fun _ => rfl) (fun _ => rfl) hab
  base_mem_complement _ := fun h => h.elim hwa hwb
  existsUnique_base_alpha _ hz := ⟨0,
    a.isCutSystem.2.isPreconnected.subset_connectedComponentIn hz subset_rfl hwa,
    fun i _ => Subsingleton.elim (α := Fin 1) i 0⟩
  existsUnique_base_beta _ hz := ⟨0,
    b.isCutSystem.2.isPreconnected.subset_connectedComponentIn hz subset_rfl hwb,
    fun i _ => Subsingleton.elim (α := Fin 1) i 0⟩

end CutVertex

end Canon

end
