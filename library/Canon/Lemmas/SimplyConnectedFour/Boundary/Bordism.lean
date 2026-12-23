/-
A manifold with oriented boundary as a bordism to a smooth copy of its boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OutwardMap
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts

/-!
# A manifold with oriented boundary as a bordism

An oriented boundary `i : M → X` is only asked to be of class `C¹`.  The boundary of `X`, with
the restricted charts and the orientation of `M`, is a smooth closed manifold whose inclusion is
smooth and is again an oriented boundary, so its collar makes `X` a bordism from the empty
manifold to it.

## Main results

* `SimplyConnectedFour.exists_bordism_of_isBoundary`: the bordism, with the `C¹` identification
  of `M` with the outgoing end.
-/

open Set Function Topology Module Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (3 + 1)) X]
  [IsManifold (𝓡∂ (3 + 1)) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The restricted charts of the boundary. -/
@[reducible] def boundaryCharts :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ (3 + 1)).boundary X) :=
  BoundaryChart.boundaryChartedSpace (3 + 1) X

attribute [local instance] boundaryCharts

local instance : IsManifold (𝓡 3) ∞ ((𝓡∂ (3 + 1)).boundary X) :=
  BoundaryChart.isManifold_boundary (3 + 1) X

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map of class `C¹` into the boundary is of class `C¹` for the restricted charts. -/
theorem contMDiff_one_of_val {e : M → (𝓡∂ (3 + 1)).boundary X}
    (h : ContMDiff (𝓡 3) (𝓡∂ (3 + 1)) 1 fun x => (e x : X)) :
    ContMDiff (𝓡 3) (𝓡 3) 1 e := by
  intro x
  have hc : Continuous e := h.continuous.subtype_mk _
  rw [contMDiffAt_iff]
  refine ⟨hc.continuousAt, ?_⟩
  obtain ⟨-, hd⟩ := contMDiffAt_iff.1 (h x)
  exact ((BoundaryChartChange.dropZeroL (3 + 1)).contDiff.contDiffAt.comp_contDiffWithinAt _ hd
    :)

/-- An orientation-compatible identification with the boundary makes the inclusion an oriented
boundary. -/
theorem isBoundary_subtypeVal {oM : Orientation (𝓡 3) M} {i : M → X}
    {oX : Orientation (𝓡∂ (3 + 1)) X} (hi : oM.IsBoundary i oX)
    (e : M ≃ₘ^1⟮𝓡 3, 𝓡 3⟯ ((𝓡∂ (3 + 1)).boundary X)) (he : ∀ x, (e x : X) = i x)
    {oN : Orientation (𝓡 3) ((𝓡∂ (3 + 1)).boundary X)} (ho : oM.Preserves oN e) :
    oN.IsBoundary (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) oX := by
  obtain ⟨hi1, -, hrange, hinj, hd, hor⟩ := hi
  have hval : ContMDiff (𝓡 3) (𝓡∂ (3 + 1)) ∞ (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) :=
    BoundaryChart.contMDiff_subtypeVal _ (BoundaryChart.chartsRestrict_boundaryChartedSpace _ _)
  refine Orientation.IsBoundary.of_forall_exists_basis (hval.of_le (by simp))
    IsEmbedding.subtypeVal Subtype.range_coe hd (fun y b hb => ?_)
    (fun h0 => absurd h0 (by simp))
  obtain ⟨x, rfl⟩ : ∃ x, e x = y := ⟨e.symm y, e.apply_symm_apply y⟩
  obtain ⟨A, hA, hAo⟩ := ho x
  let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x) :=
    b.map A.symm
  have hb₀ : b₀.orientation = oM.toFun x := by
    refine (_root_.Orientation.map _ A).injective ?_
    rw [← Basis.orientation_map]
    have : b₀.map A = b := Basis.eq_of_apply_eq fun k => A.apply_symm_apply (b k)
    rw [this, hb]
    exact hAo.symm.trans (DFunLike.congr_fun
      (_root_.Orientation.reindex_refl ℝ (EuclideanSpace ℝ (Fin 3))) _)
  have hib : (𝓡∂ (3 + 1)).IsBoundaryPoint (i x) :=
    show i x ∈ (𝓡∂ (3 + 1)).boundary X from hrange ▸ mem_range_self x
  obtain ⟨c, hc0, hci⟩ := exists_outward_basis ((hi1 x).mdifferentiableAt one_ne_zero)
    BoundarylessManifold.isInteriorPoint hib (hinj x) hd b₀
  have hcomp : mfderiv (𝓡 3) (𝓡∂ (3 + 1)) i x =
      (mfderiv (𝓡 3) (𝓡∂ (3 + 1)) (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) (e x)).comp
        (mfderiv (𝓡 3) (𝓡 3) e x) := by
    rw [← mfderiv_comp x ((hval _).mdifferentiableAt (by simp))
      ((e.contMDiff x).mdifferentiableAt one_ne_zero),
      show (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) ∘ e = i from funext he]
  have key : ∀ (z : X), z = i x →
      ∃ c' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))))) ℝ
        (EuclideanSpace ℝ (Fin (3 + 1))),
        (c'.orientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (3 + 1))) _) = oX.toFun z ∧
          IsOutwardPointing (𝓡∂ (3 + 1)) z (c' (Fin.cast hd 0)) ∧
          ∀ k, c' (Fin.cast hd k.succ) = mfderiv (𝓡 3) (𝓡∂ (3 + 1)) i x (b₀ k) := by
    rintro z rfl
    exact ⟨c, (hor x b₀ c hc0 hci).1 hb₀, hc0, hci⟩
  obtain ⟨c', hc'o, hc'0, hc'i⟩ := key _ (he x)
  refine ⟨c', hc'o, hc'0, fun k => (hc'i k).trans ?_⟩
  rw [hcomp]
  refine congrArg (mfderiv (𝓡 3) (𝓡∂ (3 + 1))
    (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) (e x)) ((hA (b₀ k)).symm.trans ?_)
  exact A.apply_symm_apply (b k)

variable [T2Space X] [CompactSpace X] [CompactSpace M]

/-- **A manifold with oriented boundary is a bordism** from the empty manifold to a smooth copy
of its boundary. -/
theorem exists_bordism_of_isBoundary {oM : Orientation (𝓡 3) M} {i : M → X}
    {oX : Orientation (𝓡∂ (3 + 1)) X} (hi : oM.IsBoundary i oX) :
    ∃ (N : BordismB.ClosedOrientedManifold 3)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) N)
      (e : M ≃ₘ^1⟮𝓡 3, 𝓡 3⟯ N.carrier) (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X),
      oM.Preserves N.orientation e ∧ W.orientation.Preserves oX ψ ∧
        ∀ x, ψ (W.outEnd (e x)) = i x := by
  obtain ⟨hi1, hemb, hrange, hinj, hd, -⟩ := id hi
  have hmem : ∀ x, i x ∈ (𝓡∂ (3 + 1)).boundary X := fun x => hrange ▸ mem_range_self x
  let e₀ : M → (𝓡∂ (3 + 1)).boundary X := fun x => ⟨i x, hmem x⟩
  have he₀ : ContMDiff (𝓡 3) (𝓡 3) 1 e₀ := contMDiff_one_of_val hi1
  have hval : ContMDiff (𝓡 3) (𝓡∂ (3 + 1)) ∞ (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) :=
    BoundaryChart.contMDiff_subtypeVal _ (BoundaryChart.chartsRestrict_boundaryChartedSpace _ _)
  have hbij : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡 3) e₀ x) := fun x => by
    let D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv (𝓡 3) (𝓡 3) e₀ x).toLinearMap
    have hD : Injective D := fun v w hvw => hinj x (by
      rw [show i = (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) ∘ e₀ from rfl,
        mfderiv_comp x ((hval _).mdifferentiableAt (by simp))
          ((he₀ x).mdifferentiableAt one_ne_zero)]
      exact congrArg (mfderiv (𝓡 3) (𝓡∂ (3 + 1))
        (Subtype.val : (𝓡∂ (3 + 1)).boundary X → X) (e₀ x)) hvw)
    exact ⟨hD, (LinearMap.injective_iff_surjective (f := D)).1 hD⟩
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) 1 e₀ := fun x =>
    isLocalDiffeomorphAt_of_bijective_mfderiv one_ne_zero BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => he₀ y) (hbij x)
  let e := hloc.diffeomorphOfBijective
    ⟨fun a b h => hemb.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := hrange.symm.subset y.2
      exact ⟨x, Subtype.ext hx⟩⟩
  let oN : Orientation (𝓡 3) ((𝓡∂ (3 + 1)).boundary X) :=
    oM.comap e.symm e.symm.contMDiff fun y =>
      (e.symm.isLocalDiffeomorph y).bijective_mfderiv one_ne_zero
  have ho : oM.Preserves oN e := fun x => by
    have hp : oN.PreservesAt oM e.symm (e x) := Orientation.preserves_comap oM e.symm
      e.symm.contMDiff
      (fun y => (e.symm.isLocalDiffeomorph y).bijective_mfderiv one_ne_zero) (e x)
    have hid : oN.PreservesAt oN (e ∘ e.symm) (e x) :=
      (oN.preservesAt_id _).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => (e.apply_symm_apply y).symm)
    have := Orientation.PreservesAt.of_comp_right hp hid
      ((e.contMDiff _).mdifferentiableAt one_ne_zero)
      ((e.symm.contMDiff _).mdifferentiableAt one_ne_zero)
    rwa [e.symm_apply_apply] at this
  have hb := isBoundary_subtypeVal hi e (fun x => rfl) ho
  have : CompactSpace ((𝓡∂ (3 + 1)).boundary X) := e.toHomeomorph.compactSpace
  obtain ⟨c, hc, hci, hc0, hrev⟩ := hb.exists_collar_reverses hval
  refine ⟨{ carrier := (𝓡∂ (3 + 1)).boundary X, orientation := oN },
    bordismOfCollar hc hci hc0 Subtype.range_coe hrev, e, Diffeomorph.refl (𝓡∂ (3 + 1)) X ∞, ho,
    fun z => oX.preservesAt_id z, fun x => hc0 (e x)⟩

end SimplyConnectedFour

end
