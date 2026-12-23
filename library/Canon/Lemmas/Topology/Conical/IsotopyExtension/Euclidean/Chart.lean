/-
The Euclidean factor of a chart.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Basic
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Read

/-!
# The Euclidean factor of a chart

In a chart `ℝ^i × C(L)` the first coordinate, its translations and the radius of the cone make a
Euclidean factor on the image of the chart.  Its points of height zero are those of the cone-locus.

## Main definitions

* `Topology.BasicChart.euclideanFactor hφ`.

## Main results

* `Topology.BasicChart.coord_map`, `Topology.BasicChart.height_map`, and
  `Topology.BasicChart.injOn_coord_bottom`.
-/

open Set Filter

noncomputable section

namespace Topology

variable {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

namespace BasicChart

/-- The inverse of the map of a chart on its image. -/
private def inv (φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace) :
    Y.carrier → EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier :=
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  Function.invFun φ.map

private theorem inv_map (hφ : φ ∈ Y.charts)
    (x : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) : φ.inv (φ.map x) = x :=
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  Function.leftInverse_invFun (Y.str.isOpenEmbedding_map hφ).injective x

private theorem map_inv {y : Y.carrier} (hy : y ∈ range φ.map) : φ.map (φ.inv y) = y :=
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  Function.invFun_eq hy

private theorem continuousOn_inv (hφ : φ ∈ Y.charts) : ContinuousOn φ.inv (range φ.map) := by
  rintro _ ⟨x, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (Y.str.isOpenEmbedding_map hφ).continuousAt_iff.1 ?_
  exact continuousAt_id.congr (Eventually.of_forall fun x => (inv_map hφ x).symm)

/-- The coordinates of the Euclidean part of a chart. -/
private def coordEquiv (φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace) :
    EuclideanSpace ℝ (Fin φ.dim) ≃L[ℝ] (Fin φ.dim → ℝ) :=
  EuclideanSpace.equiv (Fin φ.dim) ℝ

/-- The Euclidean factor on the image of a chart. -/
def euclideanFactor (hφ : φ ∈ Y.charts) : EuclideanFactor (Fin φ.dim → ℝ) Y where
  domain := range φ.map
  coord y := φ.coordEquiv (φ.inv y).1
  shift v y := φ.map ((φ.inv y).1 + φ.coordEquiv.symm v, (φ.inv y).2)
  height y := OpenCone.radius (φ.inv y).2
  isOpen_domain := (Y.str.isOpenEmbedding_map hφ).isOpen_range
  continuousOn_coord := φ.coordEquiv.continuous.comp_continuousOn (continuousOn_inv hφ).fst
  continuousOn_height := (NNReal.continuous_coe.comp OpenCone.continuous_radius).comp_continuousOn
    (continuousOn_inv hφ).snd
  shift_mem _ _ _ := mem_range_self _
  coord_shift v y _ := by rw [inv_map hφ, map_add, φ.coordEquiv.apply_symm_apply]
  height_shift v y _ := by rw [inv_map hφ]
  shift_zero hy := by rw [map_zero, add_zero]; exact map_inv hy
  shift_shift v w y _ := by rw [inv_map hφ, map_add, add_assoc, add_comm (φ.coordEquiv.symm w)]
  continuousOn_shift := by
    have h : ContinuousOn (fun q : (Fin φ.dim → ℝ) × Y.carrier => φ.inv q.2)
        (univ ×ˢ range φ.map) :=
      (continuousOn_inv hφ).comp continuousOn_snd fun q hq => hq.2
    exact (Y.str.isOpenEmbedding_map hφ).continuous.comp_continuousOn
      ((h.fst.add (φ.coordEquiv.symm.continuous.comp continuous_fst).continuousOn).prodMk h.snd)
  smooth_shift := by
    intro E _ _ S θ hS hθ
    refine isConicallySmoothFamilyOn_of_read hφ (fun z hz => ⟨trivial, hz.1⟩)
      (fun z _ => mem_range_self _) ?_
    have := Y.str.compactSpace_link hφ
    let j : E × EuclideanSpace ℝ (Fin φ.dim) → E × (Fin φ.dim → ℝ) :=
      fun p => (p.1, φ.coordEquiv p.2)
    have hj : ContDiff ℝ (⊤ : ℕ∞) j :=
      contDiff_fst.prodMk (φ.coordEquiv.contDiff.comp contDiff_snd)
    refine (Conical.smoothOn_base φ.str
      (u := fun p : E × EuclideanSpace ℝ (Fin φ.dim) => p.2 + φ.coordEquiv.symm (θ (j p)))
      (hS.preimage hj.continuous) (contDiff_snd.contDiffOn.add
        (φ.coordEquiv.symm.contDiff.comp_contDiffOn
          (hθ.comp hj.contDiffOn fun p hp => hp))) fun x hx => ?_).congr fun x hx => ?_
    · simpa [BasicChart.prodMap, inv_map hφ, j] using hx.2
    · exact φ.read_eq hφ (by simp [BasicChart.prodMap, inv_map hφ, j])
  isCompact_block B hB h := by
    have := Y.str.compactSpace_link hφ
    rcases lt_or_ge h 0 with hh | hh
    · convert isCompact_empty
      refine eq_empty_of_forall_notMem fun y hy => ?_
      exact absurd ((NNReal.coe_nonneg _).trans hy.2.2) (not_le.2 hh)
    · convert ((φ.coordEquiv.toHomeomorph.isCompact_preimage.2 hB).prod
        (OpenCone.isCompact_radius_le (X := φ.link.carrier) ⟨h, hh⟩)).image
          (Y.str.isOpenEmbedding_map hφ).continuous
      ext y
      constructor
      · rintro ⟨hy, hyB, hyh⟩
        exact ⟨φ.inv y, ⟨hyB, hyh⟩, map_inv hy⟩
      · rintro ⟨x, ⟨hxB, hxh⟩, rfl⟩
        exact ⟨mem_range_self _, by rw [inv_map hφ]; exact hxB, by rw [inv_map hφ]; exact hxh⟩

theorem euclideanFactor_domain (hφ : φ ∈ Y.charts) :
    (φ.euclideanFactor hφ).domain = range φ.map := rfl

theorem coord_map (hφ : φ ∈ Y.charts)
    (x : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :
    (φ.euclideanFactor hφ).coord (φ.map x) = EuclideanSpace.equiv (Fin φ.dim) ℝ x.1 :=
  congrArg φ.coordEquiv (congrArg Prod.fst (inv_map hφ x))

theorem height_map (hφ : φ ∈ Y.charts)
    (x : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :
    (φ.euclideanFactor hφ).height (φ.map x) = OpenCone.radius x.2 :=
  congrArg (fun c => ((OpenCone.radius c : NNReal) : ℝ)) (congrArg Prod.snd (inv_map hφ x))

/-- The coordinate tells apart the points of the cone-locus, which are those of height zero. -/
theorem injOn_coord_bottom (hφ : φ ∈ Y.charts) :
    InjOn (φ.euclideanFactor hφ).coord
      ((φ.euclideanFactor hφ).domain ∩ (φ.euclideanFactor hφ).height ⁻¹' Iic 0) := by
  rintro _ ⟨⟨x, rfl⟩, hx⟩ _ ⟨⟨x', rfl⟩, hx'⟩ h
  rw [mem_preimage, height_map hφ, mem_Iic, ← NNReal.coe_zero, NNReal.coe_le_coe, nonpos_iff_eq_zero,
    OpenCone.radius_eq_zero_iff] at hx hx'
  rw [coord_map hφ, coord_map hφ] at h
  exact congrArg φ.map (Prod.ext ((EuclideanSpace.equiv (Fin φ.dim) ℝ).injective h)
    (hx.trans hx'.symm))

end BasicChart

end Topology
