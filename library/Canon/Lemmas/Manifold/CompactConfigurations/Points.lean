/-
The points of a configuration in the compactified space.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Central
import Canon.Lemmas.Manifold.CompactConfigurations.Space

/-!
# The points of a configuration in the compactified space

The configurations of distinct points are the interior of the compactified space: the smooth map
which takes a point of this space to its configuration is a diffeomorphism over them.

## Main definitions

* `Manifold.CompactConfigurations.points`: the configuration of a point of the space.

## Main results

* `Manifold.CompactConfigurations.contMDiff_points`: it depends smoothly on the point.
* `Manifold.CompactConfigurations.injOn_points`,
  `Manifold.CompactConfigurations.exists_section`: the map is a diffeomorphism over the
  configurations of distinct points.
-/

open Set Filter TopologicalSpace Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- A map out of a glued manifold is smooth if it is smooth on the pieces. -/
theorem GluingPieces.contMDiff_of_incl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] [T2Space H] {I : ModelWithCorners ℝ E H} {U : Type*}
    {P : GluingPieces.{u} H U} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace H' Z] {f : P.Space I → Z} {g : P.Index → H → Z}
    (hg : ∀ i, ContMDiffOn I J ∞ (g i) (P.dom i))
    (h : ∀ i (z : P.dom i), f (P.incl I i z) = g i z) : ContMDiff I J ∞ f := by
  intro x
  obtain ⟨z, hz⟩ := mem_range_pieceAt x
  have hx : x ∈ (P.chart I (P.pieceAt I x)).source := by
    rw [chart_source]
    exact ⟨z, hz⟩
  have h1 := (hg (P.pieceAt I x)).comp (contMDiffOn_of_mem_maximalAtlas
    (chart_mem_maximalAtlas (I := I) (P.pieceAt I x))) fun y hy => by
      rw [← chart_target (I := I)]
      exact (P.chart I _).map_source hy
  refine (h1.contMDiffAt ((P.chart I _).open_source.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [(P.chart I _).open_source.mem_nhds hx] with y hy
  rw [chart_source] at hy
  obtain ⟨w, rfl⟩ := hy
  rw [h, Function.comp_apply, chart_incl]

/-- The points of a piece depend smoothly on their coordinates. -/
theorem GluingPieces.contMDiffAt_chart_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] [T2Space H] {I : ModelWithCorners ℝ E H} {U : Type*}
    {P : GluingPieces.{u} H U} {i : P.Index} [Nonempty (P.dom i)] {z : H} (hz : z ∈ P.dom i) :
    ContMDiffAt I I ∞ (P.chart I i).symm z :=
  (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := I) i)).contMDiffAt
    ((P.chart I i).open_target.mem_nhds (by
      rw [chart_target]
      exact hz))

/-- A smooth map to the interior of a piece is a smooth map to the glued manifold. -/
theorem GluingPieces.contMDiffAt_chart_symm_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] [T2Space H] {I : ModelWithCorners ℝ E H}
    {U : Type*} {P : GluingPieces.{u} H U} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {i : P.Index} [Nonempty (P.dom i)] {ζ : W → E} {y : W} (hζ : ContDiffAt ℝ ∞ ζ y)
    (hr : range I ∈ 𝓝 (ζ y)) (hd : I.symm (ζ y) ∈ P.dom i) :
    ContMDiffAt 𝓘(ℝ, W) I ∞ (fun y => (P.chart I i).symm (I.symm (ζ y))) y :=
  (contMDiffAt_chart_symm hd).comp y ((I.contMDiffOn_symm.contMDiffAt hr).comp y hζ.contMDiffAt)

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]

namespace ConfigurationPiece

variable {P : ConfigurationPiece m M} {z : EuclideanSpace ℝ (Fin (3 * m))}

/-- The points are distinct exactly where all coordinates are positive. -/
theorem injective_points_iff (hz : z ∈ P.domain) (h0 : ∀ k, 0 ≤ z k) :
    Function.Injective (P.points z) ↔ ∀ k, 0 < z k := by
  refine ⟨fun h k => (h0 k).lt_of_ne fun hk => ?_, fun h i k hik => ?_⟩
  · by_cases hf : k ∈ range P.chart.face
    · obtain ⟨S, rfl⟩ := hf
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (P.family.two_le_card S.1 S.2)
      refine hij (h ?_)
      have h1 := ScreenFamily.placement_sub_placement (P.chart.isCoordinates z) i j
      rw [commonScale, Finset.prod_eq_zero (Finset.mem_univ S) (by
        rw [if_pos (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)),
          P.chart.scale_toFun, ← hk]), zero_smul, sub_eq_zero] at h1
      rw [points, points, h1, P.base_eq S.1 S.2 i hi j hj]
    · exact (hz.1 k hf).ne hk
  · by_contra hne
    refine points_ne hz hne (commonScale_pos (fun S => ?_) _).ne' hik
    rw [P.chart.scale_toFun]
    exact h _

end ConfigurationPiece

namespace CompactConfigurations

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- The point of the compactified space with given coordinates in a piece. -/
def ofPiece (P : ConfigurationPiece m M) (w : (configurationPieces m M).dom P) :
    CompactConfigurations m M :=
  (configurationPieces m M).incl _ P w

theorem continuousOn_param (P : ConfigurationPiece m M) :
    ContinuousOn ((configurationPieces m M).param P) ((configurationPieces m M).dom P) :=
  fun _ hz => ((ConfigurationPiece.continuousAt_points hz).comp
    continuous_subtype_val.continuousAt).continuousWithinAt

/-- The configuration of a point of the compactified space. -/
def points : CompactConfigurations m M → Fin m → M :=
  (configurationPieces m M).desc _ continuousOn_param

/-- The points of a configuration depend smoothly on the point of the compactified space. -/
theorem contMDiff_points (i : Fin m) : ContMDiff (configurationModel m) (𝓡 3) ∞
    fun x : CompactConfigurations m M => points x i :=
  GluingPieces.contMDiff_of_incl (g := fun P x => (P : ConfigurationPiece m M).points x.1 i)
    (fun _ z hz => ((ConfigurationPiece.contMDiffAt_points (hz.2.1 i)).comp z
      (configurationModel m).contMDiff.contMDiffAt).contMDiffWithinAt)
    fun _ _ => rfl

/-- A configuration of distinct points belongs to one point of the compactified space. -/
theorem injOn_points :
    InjOn points {x : CompactConfigurations m M | Function.Injective (points x)} := by
  intro x hx y hy h
  obtain ⟨P, z, rfl⟩ := GluingPieces.exists_incl_eq x
  obtain ⟨P', w, rfl⟩ := GluingPieces.exists_incl_eq y
  have hz : z.1 ∈ (configurationPieces m M).core P :=
    ⟨z.2, (ConfigurationPiece.injective_points_iff z.2 z.1.2).1 hx⟩
  have hw : w.1 ∈ (configurationPieces m M).core P' :=
    ⟨w.2, (ConfigurationPiece.injective_points_iff w.2 w.1.2).1 hy⟩
  refine GluingPieces.incl_eq_incl_iff.2 (glued_of_neBot ?_)
  refine (pure_neBot (a := points ((configurationPieces m M).incl _ P z))).mono (le_inf ?_ ?_)
  · exact (map_pure _ _).symm.le.trans (map_mono (pure_le_nhdsWithin hz))
  · rw [h]
    exact (map_pure _ _).symm.le.trans (map_mono (pure_le_nhdsWithin hw))

/-- **The compactified space contains the configurations of distinct points**, as a submanifold:
near such a configuration the map to the points has a smooth inverse. -/
theorem exists_section {x : Fin m → M} (hx : Function.Injective x) :
    ∃ σ : (Fin m → E3) → CompactConfigurations m M,
      ∀ᶠ y in 𝓝 fun i => extChartAt (𝓡 3) (x i) (x i),
        ContMDiffAt 𝓘(ℝ, Fin m → E3) (configurationModel m) ∞ σ y ∧
          points (σ y) = fun i => (extChartAt (𝓡 3) (x i)).symm (y i) := by
  have h : IsStratumPoint ∅ x fun S : ↥(∅ : Finset (Finset (Fin m))) =>
      absurd S.2 (Finset.notMem_empty _) :=
    ⟨fun S hS => absurd hS (Finset.notMem_empty S), fun S hS => absurd hS (Finset.notMem_empty S),
      fun i j => by simp [hx.eq_iff], fun S => absurd S.2 (Finset.notMem_empty _),
      fun S => absurd S.2 (Finset.notMem_empty _), fun S => absurd S.2 (Finset.notMem_empty _),
      fun S => absurd S.2 (Finset.notMem_empty _), fun S => absurd S.2 (Finset.notMem_empty _)⟩
  obtain ⟨χ, z, hz, hχ, hzx⟩ := h.exists_mem_domain_piece (c := x) (fun _ _ e => e)
    fun i => mem_chart_source E3 (x i)
  let P : ConfigurationPiece m M := h.piece (c := x) (fun _ _ e => e) χ
  let I := configurationModel m
  have hpos : ∀ k, 0 < z k := fun k => hz.1 k fun ⟨S, _⟩ => absurd S.2 (Finset.notMem_empty _)
  have hne : Nonempty ((configurationPieces m M).dom P) := ⟨⟨⟨z, fun k => (hpos k).le⟩, hz⟩⟩
  let ζ : (Fin m → E3) → EuclideanSpace ℝ (Fin (3 * m)) := fun y =>
    χ.invFun (y, fun S => absurd S.2 (Finset.notMem_empty _), 0)
  have hζ : ContDiff ℝ ∞ ζ := χ.contDiff_invFun.comp (contDiff_id.prodMk contDiff_const)
  have hζz : ζ (fun i => extChartAt (𝓡 3) (x i) (x i)) = z :=
    (congrArg χ.invFun hχ).symm.trans (χ.left_inv z)
  have hto : ∀ y, χ.toFun (ζ y) = (y, fun S => absurd S.2 (Finset.notMem_empty _), 0) := fun y =>
    χ.right_inv _ (h.isCoordinates (fun i j e => by rw [hx e]) 0)
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin (3 * m)) | ∀ k, 0 < v k} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  have hI : ∀ v : EuclideanSpace ℝ (Fin (3 * m)), (∀ k, 0 < v k) → I (I.symm v) = v := fun v hv =>
    I.right_inv ⟨⟨v, fun k => (hv k).le⟩, rfl⟩
  refine ⟨fun y => ((configurationPieces m M).chart I P).symm (I.symm (ζ y)), ?_⟩
  filter_upwards [hζ.continuous.continuousAt.eventually (hζz.symm ▸ P.isOpen_domain.mem_nhds hz),
    hζ.continuous.continuousAt.eventually (hζz.symm ▸ hopen.mem_nhds hpos)] with y hd hp
  have hmem : I.symm (ζ y) ∈ (configurationPieces m M).dom P := by
    show (I (I.symm (ζ y))) ∈ P.domain
    rw [hI _ hp]
    exact hd
  refine ⟨?_, ?_⟩
  · exact GluingPieces.contMDiffAt_chart_symm_comp hζ.contDiffAt (Filter.mem_of_superset
      (hopen.mem_nhds hp) fun v hv => ⟨⟨v, fun k => (hv k).le⟩, rfl⟩) hmem
  · refine (congrArg ((configurationPieces m M).desc I continuousOn_param)
      (GluingPieces.chart_symm (P := configurationPieces m M) P ⟨I.symm (ζ y), hmem⟩)).trans ?_
    refine (congrArg P.points (hI _ hp)).trans (funext fun i => ?_)
    show (extChartAt (𝓡 3) (x i)).symm (placement (χ.toFun (ζ y)) i) = _
    rw [hto, placement_zero]

end CompactConfigurations

end Manifold

end
