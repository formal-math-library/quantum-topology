/-
Charts of the interior of a manifold with boundary into Euclidean space.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.TopManifold.Inversion
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Flat charts of the interior

For a smooth manifold `M` with boundary, a chart `e` of the maximal atlas restricts on the interior
to a partial diffeomorphism into `ℝⁿ`, and a partial diffeomorphism into the open half-space comes
from such a chart.  Vector fields are carried along a partial diffeomorphism into `ℝⁿ` and back.

## Main definitions and results

* `Manifold.interiorFlatChart`: the restriction of a chart to the interior.
* `Manifold.exists_mem_maximalAtlas_of_flat`: the chart given by a partial diffeomorphism.
* `Manifold.flatRead`, `Manifold.flatLift`: fields read in a flat chart and lifted from it.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

section Chart

variable (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))

/-- An interior point is sent to a positive first coordinate by any chart around it. -/
theorem isInteriorPoint_iff_pos {q : M} (hq : q ∈ e.source) :
    (𝓡∂ n).IsInteriorPoint q ↔ 0 < (e q).1 0 := by
  rw [Brouwer.isInteriorPoint_iff_of_mem_source (𝓡∂ n) e hq,
    interior_range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The restriction of a chart of the maximal atlas to the interior, into `ℝⁿ`. -/
def interiorFlatChart (he : e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M) :
    PartialDiffeomorph (𝓡∂ n) (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞ where
  toPartialEquiv := (e.trans (TopManifold.halfSpaceInteriorChart n)).toPartialEquiv
  open_source := (e.trans (TopManifold.halfSpaceInteriorChart n)).open_source
  open_target := (e.trans (TopManifold.halfSpaceInteriorChart n)).open_target
  contMDiffOn_toFun := by
    show ContMDiffOn _ _ _ (fun q => (e q).1) _
    exact (𝓡∂ n).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono fun q hq => hq.1)
  contMDiffOn_invFun := by
    have h : EqOn ((e.trans (TopManifold.halfSpaceInteriorChart n)).symm)
        (e.symm ∘ (𝓡∂ n).symm) (e.trans (TopManifold.halfSpaceInteriorChart n)).target :=
      fun z hz => congrArg e.symm (Subtype.ext <| ((TopManifold.halfSpaceInteriorChart n).right_inv
        hz.1).trans ((𝓡∂ n).right_inv (by
          rw [range_modelWithCornersEuclideanHalfSpace]
          exact le_of_lt (show (0 : ℝ) < z 0 from hz.1))).symm)
    refine ContMDiffOn.congr ?_ h
    refine (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((𝓡∂ n).contMDiffOn_symm.mono fun z hz => ?_) fun z hz => ?_
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact le_of_lt (show (0 : ℝ) < z 0 from hz.1)
    · have hz' : (TopManifold.halfSpaceInteriorChart n).symm z = (𝓡∂ n).symm z :=
        Subtype.ext <| ((TopManifold.halfSpaceInteriorChart n).right_inv hz.1).trans
          ((𝓡∂ n).right_inv (by
            rw [range_modelWithCornersEuclideanHalfSpace]
            exact le_of_lt (show (0 : ℝ) < z 0 from hz.1))).symm
      show (𝓡∂ n).symm z ∈ e.target
      rw [← hz']
      exact hz.2

variable {e} (he : e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M)

@[simp]
theorem interiorFlatChart_apply (q : M) : interiorFlatChart e he q = (e q).1 := rfl

theorem interiorFlatChart_source :
    (interiorFlatChart e he).source = e.source ∩ (𝓡∂ n).interior M := by
  ext q
  exact ⟨fun h => ⟨h.1, (isInteriorPoint_iff_pos e h.1).2 h.2⟩,
    fun h => ⟨h.1, (isInteriorPoint_iff_pos e h.1).1 h.2⟩⟩

theorem mem_interiorFlatChart_target {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ (interiorFlatChart e he).target ↔ ∃ y ∈ e.target, 0 < y.1 0 ∧ y.1 = z := by
  constructor
  · intro h
    exact ⟨_, h.2, (TopManifold.halfSpaceInteriorChart n).map_target h.1,
      (TopManifold.halfSpaceInteriorChart n).right_inv h.1⟩
  · rintro ⟨y, hy, hy0, rfl⟩
    exact ⟨hy0, by
      show (TopManifold.halfSpaceInteriorChart n).symm y.1 ∈ e.target
      rwa [show (TopManifold.halfSpaceInteriorChart n).symm y.1 = y from
        (TopManifold.halfSpaceInteriorChart n).left_inv hy0]⟩

theorem interiorFlatChart_symm_apply {y : EuclideanHalfSpace n} (hy : 0 < y.1 0) :
    (interiorFlatChart e he).symm y.1 = e.symm y :=
  congrArg e.symm ((TopManifold.halfSpaceInteriorChart n).left_inv hy)

variable [IsManifold (𝓡∂ n) ∞ M] in
/-- A partial diffeomorphism into `ℝⁿ` with positive first coordinate is a chart of the maximal
atlas. -/
theorem exists_mem_maximalAtlas_of_flat
    (Φ : PartialDiffeomorph (𝓡∂ n) (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hpos : ∀ z ∈ Φ.target, 0 < z 0) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M, e.source = Φ.source ∧
      (∀ q ∈ e.source, (e q).1 = Φ q) ∧ e.target = {y | y.1 ∈ Φ.target} ∧
        ∀ y : EuclideanHalfSpace n, e.symm y = Φ.symm y.1 := by
  let e := Φ.toOpenPartialHomeomorph.trans (TopManifold.halfSpaceInteriorChart n).symm
  have hsrc : e.source = Φ.source :=
    Set.ext fun q => ⟨fun h => h.1, fun h => ⟨h, hpos _ (Φ.map_source' h)⟩⟩
  have hap : ∀ q ∈ e.source, (e q).1 = Φ q := fun q hq =>
    (TopManifold.halfSpaceInteriorChart n).right_inv hq.2
  have htgt : e.target = {y | y.1 ∈ Φ.target} :=
    Set.ext fun y => ⟨fun h => h.2, fun h => ⟨hpos _ h, h⟩⟩
  refine ⟨e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, hsrc, hap, htgt,
    fun _ => rfl⟩
  · refine ((𝓡∂ n).contMDiffOn_symm.comp (Φ.contMDiffOn.mono hsrc.le) fun q hq => ?_).congr
      fun q hq => ?_
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hpos _ (Φ.map_source' hq.1)).le
    · refine Subtype.ext ((hap q hq).trans ((𝓡∂ n).right_inv ?_).symm)
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hpos _ (Φ.map_source' hq.1)).le
  · exact Φ.contMDiffOn_invFun.comp (𝓡∂ n).contMDiff.contMDiffOn fun y hy => htgt.le hy

end Chart

variable (Φ : PartialDiffeomorph (𝓡∂ n) (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞)

/-- The field `v` read in the flat chart `Φ`. -/
def flatRead (v : ∀ q : M, TangentSpace (𝓡∂ n) q) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  mfderiv (𝓡∂ n) (𝓡 n) Φ (Φ.symm z) (v (Φ.symm z))

/-- The vector `w` lifted to the point `q` by the flat chart `Φ`. -/
def flatLift (q : M) (w : EuclideanSpace ℝ (Fin n)) : TangentSpace (𝓡∂ n) q :=
  (mfderiv (𝓡∂ n) (𝓡 n) Φ q).inverse w

variable {Φ}

/-- A flat chart is defined on interior points only. -/
theorem isInteriorPoint_of_mem_flat_source {q : M} (hq : q ∈ Φ.source) :
    (𝓡∂ n).IsInteriorPoint q :=
  (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ n) q).2
    ⟨Φ.toOpenPartialHomeomorph, hq⟩

/-- The derivative of a flat chart undoes that of its inverse. -/
theorem mfderiv_flat_comp_symm {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Φ.target)
    (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡∂ n) (𝓡 n) Φ (Φ.symm z) (mfderiv (𝓡 n) (𝓡∂ n) Φ.symm z w) = w := by
  have hc := mfderiv_comp z (g := Φ) (f := Φ.symm)
    (Φ.mdifferentiableAt (by simp) (Φ.map_target' hz)) (Φ.symm.mdifferentiableAt (by simp) hz)
  have he : (Φ ∘ Φ.symm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᶠ[𝓝 z] id := by
    filter_upwards [Φ.open_target.mem_nhds hz] with y hy using Φ.right_inv' hy
  rw [he.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc w).symm

/-- The derivative of the inverse of a flat chart undoes that of the chart. -/
theorem mfderiv_symm_comp_flat {q : M} (hq : q ∈ Φ.source) (w : TangentSpace (𝓡∂ n) q) :
    mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ q) (mfderiv (𝓡∂ n) (𝓡 n) Φ q w) = w := by
  have hc := mfderiv_comp q (g := Φ.symm) (f := Φ)
    (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source' hq)) (Φ.mdifferentiableAt (by simp) hq)
  have he : (Φ.symm ∘ Φ : M → M) =ᶠ[𝓝 q] id := by
    filter_upwards [Φ.open_source.mem_nhds hq] with y hy using Φ.left_inv' hy
  rw [he.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc w).symm

/-- `mfderiv_flat_comp_symm`, at a point of the domain. -/
theorem mfderiv_flat_symm {q : M} (hq : q ∈ Φ.source) (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡∂ n) (𝓡 n) Φ q (mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ q) w) = w :=
  (congrArg (fun p => mfderiv (𝓡∂ n) (𝓡 n) Φ p (mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ q) w))
    (Φ.left_inv' hq)).symm.trans (mfderiv_flat_comp_symm (Φ.map_source' hq) w)

/-- The derivative of a flat chart is invertible. -/
theorem isInvertible_mfderiv_flat {q : M} (hq : q ∈ Φ.source) :
    (mfderiv (𝓡∂ n) (𝓡 n) Φ q).IsInvertible :=
  .of_inverse (g := mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ q))
    (ContinuousLinearMap.ext fun w => mfderiv_flat_symm hq w)
    (ContinuousLinearMap.ext fun w => mfderiv_symm_comp_flat hq w)

theorem flatRead_apply (v : ∀ q : M, TangentSpace (𝓡∂ n) q) {q : M} (hq : q ∈ Φ.source) :
    flatRead Φ v (Φ q) = mfderiv (𝓡∂ n) (𝓡 n) Φ q (v q) := by
  have h : Φ.symm (Φ q) = q := Φ.left_inv' hq
  simp only [flatRead]
  rw [h]

theorem mfderiv_flatLift {q : M} (hq : q ∈ Φ.source) (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡∂ n) (𝓡 n) Φ q (flatLift Φ q w) = w :=
  (isInvertible_mfderiv_flat hq).self_apply_inverse w

theorem flatLift_ne_zero {q : M} (hq : q ∈ Φ.source) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    flatLift Φ q w ≠ 0 := fun h => hw <| by
  have := mfderiv_flatLift hq w
  rw [h, map_zero] at this
  exact this.symm

theorem flatLift_flatRead (v : ∀ q : M, TangentSpace (𝓡∂ n) q) {q : M} (hq : q ∈ Φ.source) :
    flatLift Φ q (flatRead Φ v (Φ q)) = v q := by
  rw [flatRead_apply v hq]
  exact (isInvertible_mfderiv_flat hq).inverse_apply_self _

theorem flatRead_ne_zero {v : ∀ q : M, TangentSpace (𝓡∂ n) q} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ Φ.target) (hv : v (Φ.symm z) ≠ 0) : flatRead Φ v z ≠ 0 := fun h => hv <| by
  have hq : Φ.symm z ∈ Φ.source := Φ.map_target' hz
  have h' := flatLift_flatRead v hq
  rw [show Φ (Φ.symm z) = z from Φ.right_inv' hz, h] at h'
  simp only [flatLift] at h'
  erw [map_zero] at h'
  exact h'.symm

variable [IsManifold (𝓡∂ n) ∞ M]

/-- A continuous field reads continuously in a flat chart. -/
theorem continuousOn_flatRead {v : ∀ q : M, TangentSpace (𝓡∂ n) q} {s : Set M} (hs : s ⊆ Φ.source)
    (hv : ContinuousOn (fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ n) M)) s) :
    ContinuousOn (flatRead Φ v) (Φ.target ∩ Φ.symm ⁻¹' s) := by
  have h1 : ContinuousOn (tangentMapWithin (𝓡∂ n) (𝓡 n) Φ Φ.source)
      (Bundle.TotalSpace.proj ⁻¹' Φ.source) :=
    Φ.contMDiffOn.continuousOn_tangentMapWithin (by simp) Φ.open_source.uniqueMDiffOn
  have h2 : ContinuousOn (fun z => (⟨Φ.symm z, v (Φ.symm z)⟩ : TangentBundle (𝓡∂ n) M))
      (Φ.target ∩ Φ.symm ⁻¹' s) :=
    hv.comp (Φ.symm.contMDiffOn.continuousOn.mono inter_subset_left) fun z hz => hz.2
  refine ((((tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous.snd).comp_continuousOn
    (h1.comp h2 fun z hz => hs hz.2))).congr fun z hz => ?_
  simp only [Function.comp_apply, flatRead]
  rw [tangentMapWithin_eq_tangentMap (p := (⟨Φ.symm z, v (Φ.symm z)⟩ : TangentBundle (𝓡∂ n) M))
    (Φ.open_source.uniqueMDiffWithinAt (hs hz.2)) (Φ.mdifferentiableAt (by simp) (hs hz.2))]
  rfl

/-- A continuous family of vectors lifts continuously by a flat chart. -/
theorem continuousOn_flatLift {X : Type*} [TopologicalSpace X] {p : X → M}
    {w : X → EuclideanSpace ℝ (Fin n)} {S : Set X} (hp : ContinuousOn p S)
    (hpS : MapsTo p S Φ.source) (hw : ContinuousOn w S) :
    ContinuousOn (fun x => (⟨p x, flatLift Φ (p x) (w x)⟩ : TangentBundle (𝓡∂ n) M)) S := by
  have h1 : ContinuousOn (tangentMapWithin (𝓡 n) (𝓡∂ n) Φ.symm Φ.target)
      (Bundle.TotalSpace.proj ⁻¹' Φ.target) :=
    Φ.symm.contMDiffOn.continuousOn_tangentMapWithin (by simp) Φ.open_target.uniqueMDiffOn
  have h2 : ContinuousOn (fun x => (⟨Φ (p x), w x⟩ : TangentBundle (𝓡 n)
      (EuclideanSpace ℝ (Fin n)))) S :=
    (tangentBundleModelSpaceHomeomorph (𝓡 n)).symm.continuous.comp_continuousOn
      ((Φ.contMDiffOn.continuousOn.comp hp hpS).prodMk hw)
  refine (h1.comp h2 fun x hx => Φ.map_source' (hpS hx)).congr fun x hx => ?_
  have hq : p x ∈ Φ.source := hpS hx
  simp only [Function.comp_apply]
  rw [tangentMapWithin_eq_tangentMap
    (p := (⟨Φ (p x), w x⟩ : TangentBundle (𝓡 n) (EuclideanSpace ℝ (Fin n))))
    (Φ.open_target.uniqueMDiffWithinAt (Φ.map_source' hq))
    (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source' hq))]
  refine Bundle.TotalSpace.ext (Φ.left_inv' hq).symm ?_
  refine heq_of_eq ?_
  show (mfderiv (𝓡∂ n) (𝓡 n) Φ (p x)).inverse (w x) =
    mfderiv (𝓡 n) (𝓡∂ n) Φ.symm (Φ (p x)) (w x)
  exact (congrArg _ (mfderiv_flat_symm hq (w x))).symm.trans
    ((isInvertible_mfderiv_flat hq).inverse_apply_self _)

end Manifold
