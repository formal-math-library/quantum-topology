/-
The fundamental class of an oriented closed smooth manifold of dimension three.
-/
import Canon.TopManifold.Orientation
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.TorusDegree
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.Boundary

/-!
# The fundamental class of a homological orientation

An orientation `o` of a compact connected manifold `Y` without boundary, given by local homology
classes, is the family of images of a single generator of the top homology group: the fundamental
class of `Y`.

## Main results

* `TopManifold.exists_fundamentalClass_of_orientation`: the fundamental class in dimension three.
-/

open Set Topology AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold

/-- **The fundamental class.** On a compact connected smooth manifold `Y` of dimension three
without boundary, the classes of an orientation are the images of a generator of `H₃(Y; ℤ)`. -/
theorem exists_fundamentalClass_of_orientation {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Orientation 3 Y) :
    ∃ z : (singularChainComplexB ℤ ↥(univ : Set Y)).homology 3, Submodule.span ℤ {z} = ⊤ ∧
      ∀ x : ↥(manifoldInterior 3 Y),
        (relativeHomology.fromAbsolute ℤ univ ({(x : Y)}ᶜ : Set Y) (subset_univ _) 3).hom z =
        (relativeHomology.map ℤ
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldInterior 3 Y), Y))
          (subset_univ ({x}ᶜ : Set ↥(manifoldInterior 3 Y)))
          (subset_univ ({(x : Y)}ᶜ : Set Y))
          (mapsTo_univ _ _) (fun _ hy hyx => hy (Subtype.ext hyx)) 3).hom (o.toFun x).val := by
  have : IsManifold (𝓡 3) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hchart : ∀ x : Y,
      ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), x ∈ e.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  have hmem : ∀ x : Y, x ∈ manifoldInterior 3 Y := fun x => by
    intro _
    rw [boundary_eq_empty_of_chartedSpace]
    exact notMem_empty x
  have hemb : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior 3 Y) → Y) := by
    refine IsOpen.isOpenEmbedding_subtypeVal ?_
    rw [eq_univ_of_forall hmem]
    exact isOpen_univ
  -- the classes of `o` as a locally consistent family of generators of `Y`
  set μ : ∀ x : Y, homologyAlong ℤ ({x} : Set Y) 3 := fun x =>
    (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective
      (⟨x, hmem x⟩ : ↥(manifoldInterior 3 Y)) 3).hom (o.toFun ⟨x, hmem x⟩).val
  have hμgen : ∀ x, Submodule.span ℤ {μ x} = ⊤ := fun x =>
    (span_singleton_apply_eq_top_iff _
      (homologyAlong.bijective_map ℤ Subtype.val hemb ⟨x, hmem x⟩ 3) _).2
      (o.toFun ⟨x, hmem x⟩).span_eq_top
  have hμ : IsLocallyConsistent ℤ 3 μ := by
    have h : IsLocallyConsistent ℤ 3 fun x => (o.toFun x).val := fun x => by
      obtain ⟨e, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
      exact ⟨e.symm '' Metric.ball (e x) r,
        e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
        ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, μB, hμB⟩
    exact h.of_map_eq_of_surjective Subtype.val hemb (fun x => ⟨⟨x, hmem x⟩, rfl⟩) fun _ => rfl
  -- a fundamental cycle of a smooth orientation
  have hsmooth : Manifold.IsOrientableB (𝓡 3) Y := by
    suffices key : ∀ (k : ℕ) (μ : ∀ x : Y, homologyAlong ℤ ({x} : Set Y) k),
        finrank ℝ (EuclideanSpace ℝ (Fin 3)) = k → (∀ x, Submodule.span ℤ {μ x} = ⊤) →
          IsLocallyConsistent ℤ k μ → Manifold.IsOrientableB (𝓡 3) Y from key 3 μ hfin hμgen hμ
    rintro k μ rfl hgen hμ
    exact Manifold.isOrientableB_iff_exists_isLocallyConsistent.2 ⟨μ, hgen, hμ⟩
  obtain ⟨oS⟩ := hsmooth
  obtain ⟨c, hc⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oS hfin
  have hc0 : singularChainBoundary Y (2 + 1) c = 0 := hc.boundary_eq_zero
  set z₀ : (singularChainComplexB ℤ ↥(univ : Set Y)).homology 3 :=
    (HomologicalComplex.homologyMap (singularChainMap ℤ (ZeroSetChart.toUniv Y)) 3).hom
      (cycleClass ℤ (singularChainComplexB ℤ Y) 3
        ((singularChainLinearEquivFinsupp ℤ Y 3).symm c))
  set ν : ∀ x : Y, homologyAlong ℤ ({x} : Set Y) 3 := fun x =>
    (relativeHomology.fromAbsolute ℤ univ ({x}ᶜ : Set Y) (subset_univ _) 3).hom z₀
  have hνgen : ∀ x, Submodule.span ℤ {ν x} = ⊤ := fun x => by
    have h := hc.span_relChainClass (j := 2) x
    rw [← ZeroSetChart.toRelative_cycleClass ({x}ᶜ : Set Y) 2 c hc0] at h
    exact h
  have hν : IsLocallyConsistent ℤ 3 ν := fun x =>
    ⟨univ, isOpen_univ, mem_univ x,
      (relativeHomology.fromAbsolute ℤ univ ((univ : Set Y)ᶜ) (subset_univ _) 3).hom z₀,
      fun y _ => congrArg (fun f => f.hom z₀) (relativeHomology.fromAbsolute_comp_map_id ℤ
        (subset_univ ((univ : Set Y)ᶜ)) (subset_univ ({y}ᶜ : Set Y)) (mapsTo_id _)
        (fun _ hx => compl_subset_compl.2 (subset_univ _) hx) 3)⟩
  obtain ⟨x₀⟩ : Nonempty Y := inferInstance
  -- the class generates, being detected at `x₀`
  have hhalf : ∀ y : Y, ∃ (U : Set Y) (φ : U → EuclideanHalfSpace 3),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := by
    intro y
    obtain ⟨e, hy⟩ := hchart y
    let L : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
      Homeomorph.addRight (EuclideanSpace.single 0 1 - e y)
    let e' := e.trans L.toOpenPartialHomeomorph
    let O : Set (EuclideanSpace ℝ (Fin 3)) := {v | 0 < v 0}
    have hO : IsOpen O := isOpen_lt continuous_const (by fun_prop)
    let U : Set Y := e'.source ∩ e' ⁻¹' O
    have hU : IsOpen U := e'.isOpen_inter_preimage hO
    refine ⟨U, fun u => ⟨e' u, u.2.2.le⟩, hU, ⟨⟨hy, mem_univ _⟩, ?_⟩, ?_⟩
    · show 0 < (e y + (EuclideanSpace.single 0 1 - e y) : EuclideanSpace ℝ (Fin 3)) 0
      simp
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((e'.continuousOn.mono inter_subset_left).domRestrict.subtype_mk _) ?_ ?_
      · intro u v h
        exact Subtype.ext (e'.injOn u.2.1 v.2.1 (congrArg Subtype.val h))
      · intro V hV
        have hV' : IsOpen (e' '' (Subtype.val '' V)) :=
          e'.isOpen_image_of_subset_source (hU.isOpenMap_subtype_val V hV) (by
            rintro _ ⟨u, -, rfl⟩
            exact u.2.1)
        refine (congrArg IsOpen ?_).mpr (hV'.preimage continuous_subtype_val)
        refine Set.ext fun w => ⟨?_, ?_⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, mem_image_of_mem _ hu, rfl⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
          exact ⟨u, hu, Subtype.ext h⟩
  have hspan : Submodule.span ℤ {z₀} = ⊤ := by
    rw [eq_top_iff]
    rintro w -
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hνgen x₀ ▸ Submodule.mem_top :
      (relativeHomology.fromAbsolute ℤ univ ({x₀}ᶜ : Set Y) (subset_univ _) 3).hom w ∈
        Submodule.span ℤ {ν x₀})
    have h : w - a • z₀ = 0 :=
      eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ hhalf x₀ _
        (by
          rw [map_sub, map_zsmul, sub_eq_zero]
          exact ha.symm.trans (int_smul_eq_zsmul _ _ _))
    rw [sub_eq_zero.1 h]
    exact zsmul_mem (Submodule.mem_span_singleton_self z₀) a
  -- the two families agree up to a sign
  have hcmp : μ x₀ = ν x₀ ∨ μ x₀ = -ν x₀ := by
    suffices key : ∀ (k : ℕ) (κ κ' : homologyAlong ℤ ({x₀} : Set Y) k),
        finrank ℝ (EuclideanSpace ℝ (Fin 3)) = k → Submodule.span ℤ {κ} = ⊤ →
          Submodule.span ℤ {κ'} = ⊤ → κ' = κ ∨ κ' = -κ from
      key 3 _ _ hfin (hνgen x₀) (hμgen x₀)
    rintro k κ κ' rfl hκ hκ'
    exact Manifold.eq_or_eq_neg_of_span_eq_top (I := 𝓡 3)
      BoundarylessManifold.isInteriorPoint hκ hκ'
  rcases hcmp with h₀ | h₀
  · exact ⟨z₀, hspan, fun x => (IsLocallyConsistent.eq_of_eq hchart hν hμ h₀.symm x.1)⟩
  · refine ⟨-z₀, by rwa [← neg_singleton, Submodule.span_neg], fun x => ?_⟩
    rw [map_neg]
    exact IsLocallyConsistent.eq_of_eq hchart hν.neg hμ h₀.symm x.1

end TopManifold
