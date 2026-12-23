import Canon.Other.Proofs.Lemmas.Manifold.ThickenedOrientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Regular zero sets in space as smooth surfaces

The zero set of a smooth function on space whose differential vanishes nowhere on it is a smooth
surface, with charts by affine projections, and its inclusion in space is an immersion. A map into
it is smooth when its composite with the inclusion is.
-/

noncomputable section

open Set Filter Module
open scoped Manifold Topology ContDiff

namespace Canon

/-- A smooth function on space with no critical zero. -/
structure RegularFunction where
  /-- The function. -/
  toFun : EuclideanSpace ℝ (Fin 3) → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  fderiv_ne_zero : ∀ x, toFun x = 0 → fderiv ℝ toFun x ≠ 0

namespace RegularFunction

/-- The set of zeros, as a type. -/
def ZeroSet (f : RegularFunction) : Type := {x : EuclideanSpace ℝ (Fin 3) // f.toFun x = 0}

variable {f : RegularFunction}

instance : TopologicalSpace f.ZeroSet :=
  inferInstanceAs (TopologicalSpace {x : EuclideanSpace ℝ (Fin 3) // f.toFun x = 0})

instance : T2Space f.ZeroSet :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // f.toFun x = 0})

/-- The inclusion of the zero set in space. -/
def incl (x : f.ZeroSet) : EuclideanSpace ℝ (Fin 3) := x.1

/-- The inclusion is an embedding. -/
theorem isEmbedding_incl : Topology.IsEmbedding (incl (f := f)) := Topology.IsEmbedding.subtypeVal

/-- A bounded zero set is compact. -/
theorem compactSpace_zeroSet (h : Bornology.IsBounded {x | f.toFun x = 0}) :
    CompactSpace f.ZeroSet :=
  isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq f.contDiff.continuous continuous_const) h)

/-- The function completed by a linear projection to a map to `ℝ × ℝ²`. -/
def complete (f : RegularFunction)
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  (f.toFun y, L y)

/-- A projection completing the differential at a point of the zero set to an isomorphism. -/
theorem exists_completion (x : f.ZeroSet) :
    ∃ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)),
      (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)) =
        (fderiv ℝ f.toFun x.1).prod L := by
  set D := fderiv ℝ f.toFun x.1
  have hne : D.toLinearMap ≠ 0 := fun h =>
    f.fderiv_ne_zero x.1 x.2 (ContinuousLinearMap.ext fun u => LinearMap.congr_fun h u)
  obtain ⟨v, hv⟩ := LinearMap.surjective hne 1
  have hv : D v = 1 := hv
  have hker : finrank ℝ (LinearMap.ker D.toLinearMap) = 2 := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top,
      finrank_self, finrank_euclideanSpace_fin] at h
    omega
  let e₀ : LinearMap.ker D.toLinearMap ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker, finrank_euclideanSpace_fin])
  let p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] LinearMap.ker D.toLinearMap :=
    (LinearMap.id - D.toLinearMap.smulRight v).codRestrict _ fun u => by
      simp [hv]
  let L := (e₀.toLinearMap ∘ₗ p).toContinuousLinearMap
  have hinj : Function.Injective (D.prod L).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun u hu => by
      have h1 : D u = 0 := congrArg Prod.fst hu
      have h2 : p u = 0 := e₀.map_eq_zero_iff.1 (congrArg Prod.snd hu)
      have h3 : u - D u • v = 0 := congrArg Subtype.val h2
      simpa [h1] using h3
  exact ⟨L, (LinearMap.linearEquivOfInjective _ hinj (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin])).toContinuousLinearEquiv, rfl⟩

/-- Near a point of the zero set, the completed map is a diffeomorphism of open sets. -/
theorem exists_completeChart (x : f.ZeroSet) :
    ∃ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 2))),
      x.1 ∈ φ.source ∧ ⇑φ = f.complete L ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  obtain ⟨L, e, he⟩ := exists_completion x
  have hC : ContDiff ℝ ∞ (f.complete L) := f.contDiff.prodMk L.contDiff
  have hD : ∀ y, HasFDerivAt (f.complete L) ((fderiv ℝ f.toFun y).prod L) y := fun y =>
    ((f.contDiff.differentiable (by simp)) y).hasFDerivAt.prodMk L.hasFDerivAt
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | (fderiv ℝ f.toFun y).prod L ∈ Set.range fun e' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin 2) => (e' : EuclideanSpace ℝ (Fin 3) →L[ℝ] _)}
  have hU : IsOpen U := ContinuousLinearEquiv.isOpen.preimage
    (continuous_clm_apply.2 fun u => Continuous.prodMk
      ((f.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const) continuous_const)
  let φ := (hC.contDiffAt.toOpenPartialHomeomorph (f.complete L) (he ▸ hD x.1) (by simp)).restrOpen
    U hU
  refine ⟨L, φ, ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _, e, he⟩, rfl, fun w hw => ?_⟩
  obtain ⟨e', he'⟩ := (φ.map_target hw).2
  refine (φ.contDiffAt_symm (f₀' := e') hw ?_ hC.contDiffAt).contDiffWithinAt
  rw [show (e' : _ →L[ℝ] _) = (fderiv ℝ f.toFun (φ.symm w)).prod L from he']
  exact hD _

/-- The projection of the chart at a point. -/
def proj (x : f.ZeroSet) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (exists_completeChart x)

/-- The chart of space at a point of the zero set, straightening the zero set. -/
def spaceChart (x : f.ZeroSet) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  Classical.choose (Classical.choose_spec (exists_completeChart x))

/-- The defining properties of the straightening charts. -/
theorem spaceChart_spec (x : f.ZeroSet) :
    x.1 ∈ (spaceChart x).source ∧ ⇑(spaceChart x) = f.complete (proj x) ∧
      ContDiffOn ℝ ∞ (spaceChart x).symm (spaceChart x).target :=
  Classical.choose_spec (Classical.choose_spec (exists_completeChart x))

/-- The zeros are zeros. -/
theorem toFun_incl (y : f.ZeroSet) : f.toFun (incl y) = 0 := y.2

open scoped Classical in
/-- A point of space as a point of the zero set, with a default off it. -/
def ofPoint (x : f.ZeroSet) (p : EuclideanSpace ℝ (Fin 3)) : f.ZeroSet :=
  if h : f.toFun p = 0 then (⟨p, h⟩ : f.ZeroSet) else x

/-- A zero is sent to itself. -/
theorem incl_ofPoint (x : f.ZeroSet) {p : EuclideanSpace ℝ (Fin 3)} (h : f.toFun p = 0) :
    incl (ofPoint x p) = p := by
  exact congrArg incl (dif_pos h)

/-- Points straightened to height zero are zeros. -/
theorem toFun_spaceChart_symm (x : f.ZeroSet) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ((0 : ℝ), w) ∈ (spaceChart x).target) :
    f.toFun ((spaceChart x).symm (0, w)) = 0 ∧ proj x ((spaceChart x).symm (0, w)) = w := by
  have h := (spaceChart x).right_inv hw
  rw [(spaceChart_spec x).2.1] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Straightening sends a zero to height zero. -/
theorem spaceChart_incl (x y : f.ZeroSet) : spaceChart x (incl y) = (0, proj x (incl y)) := by
  rw [(spaceChart_spec x).2.1]
  exact Prod.ext (toFun_incl y) rfl

/-- The chart of the zero set at a point, by the projection. -/
def chart (x : f.ZeroSet) : OpenPartialHomeomorph f.ZeroSet (EuclideanSpace ℝ (Fin 2)) where
  toFun y := proj x (incl y)
  invFun w := ofPoint x ((spaceChart x).symm (0, w))
  source := incl ⁻¹' (spaceChart x).source
  target := (fun w => ((0 : ℝ), w)) ⁻¹' (spaceChart x).target
  map_source' y hy := by
    have h := (spaceChart x).map_source hy
    rwa [spaceChart_incl] at h
  map_target' w hw := by
    show incl (ofPoint x _) ∈ (spaceChart x).source
    rw [incl_ofPoint x (toFun_spaceChart_symm x hw).1]
    exact (spaceChart x).map_target hw
  left_inv' y hy := by
    apply isEmbedding_incl.injective
    have h := (spaceChart x).left_inv hy
    rw [spaceChart_incl] at h
    rw [h, incl_ofPoint x (toFun_incl y)]
  right_inv' w hw := by
    rw [incl_ofPoint x (toFun_spaceChart_symm x hw).1]
    exact (toFun_spaceChart_symm x hw).2
  open_source := (spaceChart x).open_source.preimage isEmbedding_incl.continuous
  open_target := (spaceChart x).open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := ((proj x).continuous.comp isEmbedding_incl.continuous).continuousOn
  continuousOn_invFun :=
    isEmbedding_incl.isInducing.continuousOn_iff.2
      (((spaceChart x).continuousOn_symm.comp
        (continuous_const.prodMk continuous_id).continuousOn fun w hw => hw).congr fun w hw =>
          incl_ofPoint x (toFun_spaceChart_symm x hw).1)

/-- On its target the inverse of a chart is the inverse of the chart of space. -/
theorem incl_chart_symm (x : f.ZeroSet) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ (chart x).target) :
    incl ((chart x).symm w) = (spaceChart x).symm (0, w) :=
  incl_ofPoint x (toFun_spaceChart_symm x hw).1

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) f.ZeroSet where
  atlas := Set.range chart
  chartAt := chart
  mem_chart_source x := (spaceChart_spec x).1
  chart_mem_atlas x := ⟨x, rfl⟩

/-- The inverse of a chart followed by the inclusion is smooth. -/
theorem contDiffOn_incl_chart_symm (x : f.ZeroSet) :
    ContDiffOn ℝ ∞ (incl ∘ (chart x).symm) (chart x).target :=
  ((spaceChart_spec x).2.2.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hw => hw).congr fun _ hw => incl_chart_symm x hw

instance : IsManifold (𝓡 2) ∞ f.ZeroSet :=
  isManifold_of_contDiffOn _ _ _ <| by
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
    refine (((proj x').contDiff.comp_contDiffOn
      ((contDiffOn_incl_chart_symm x).mono ?_))).congr fun w _ => rfl
    exact fun w hw => hw.1

/-- A map into the zero set is smooth when its composite with the inclusion is. -/
theorem contMDiff_of_incl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {g : M → f.ZeroSet} (hg : ContMDiff I (𝓡 3) ∞ (incl ∘ g)) :
    ContMDiff I (𝓡 2) ∞ g := fun m => by
  rw [contMDiffAt_iff_target]
  refine ⟨(isEmbedding_incl.isInducing.continuous_iff.2 hg.continuous).continuousAt, ?_⟩
  have h := ((proj (g m)).contDiff.contMDiff.comp hg).contMDiffAt (x := m)
  exact h.congr_of_eventuallyEq (.of_forall fun y => rfl)

/-- The inclusion is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡 2) (𝓡 3) ∞ (incl (f := f)) := fun y => by
  refine (contMDiffAt_iff_source (I := 𝓡 2) (x := y)).2 ?_
  simp only [extChartAt, modelWithCornersSelf_coe, range_id, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
  refine (((contDiffOn_incl_chart_symm y).contDiffAt ((chart y).open_target.mem_nhds
    ((chart y).map_source (spaceChart_spec y).1))).contMDiffAt).contMDiffWithinAt

/-- The inclusion is an immersion. -/
theorem injective_differential_incl (y : f.ZeroSet) :
    Function.Injective (differential (𝓡 2) (𝓡 3) (incl (f := f)) y) := by
  have hp : MDifferentiableAt (𝓡 3) (𝓡 2) (proj y) (incl y) :=
    (proj y).contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h := mfderiv_comp y hp (contMDiff_incl.mdifferentiableAt (by simp))
  rw [show ⇑(proj y) ∘ incl = ⇑(chartAt (EuclideanSpace ℝ (Fin 2)) y) from rfl] at h
  have hbij := (mdifferentiableAt_atlas (I := 𝓡 2)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) y)
    (mem_chart_source (EuclideanSpace ℝ (Fin 2)) y))
  intro v w hvw
  have hl : ∀ u, mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) y) y u =
      mfderiv (𝓡 3) (𝓡 2) (proj y) (incl y) (differential (𝓡 2) (𝓡 3) (incl (f := f)) y u) :=
    fun u => by rw [h]; rfl
  exact ((mdifferentiable_chart (I := 𝓡 2) y).mfderiv_injective
    (mem_chart_source (EuclideanSpace ℝ (Fin 2)) y))
      ((hl v).trans ((congrArg _ hvw).trans (hl w).symm))

end RegularFunction

end Canon

end
