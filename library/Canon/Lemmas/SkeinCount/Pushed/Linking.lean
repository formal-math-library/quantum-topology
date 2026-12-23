/-
The linking numbers of a curve with a brane, by a shift of the curve off the Lagrangian.
-/
import Canon.Lemmas.SkeinCount.Pushed.Chain
import Canon.Lemmas.SkeinCount.Shift.Number
import Mathlib.Data.Finsupp.Weight

/-!
# The linking numbers by a shift

Let a curve be transverse to a radial brane and holomorphic along its boundary, for a tame and
compatible almost complex structure `J`.  Shift it near its boundary along `Jν`, where `ν` is
tangent to the Lagrangian and independent of the boundary and of the field.  The intersection
numbers of the shifted curve with the parts of the chain are the linking numbers.

## Main results

* `SkeinsOnBranes.NodalMap.IsTransverse.eventually_sum_eq_linkingNumber`: the shifted curve.
* `SkeinsOnBranes.NodalMap.IsTransverse.degree_linkingNumber`: the linking numbers add up to that
  with the whole chain, if its weights are one.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {s : ℝ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : NodalMap E X}

namespace NodalMap

omit [T2Space X] in
/-- Boundary points of a transverse curve have no sign. -/
theorem IsTransverse.intersectionSign_eq_zero (h : u.IsTransverse B.toBraneFamily s)
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J)
    {p : u.carrier} (hp : p ∈ (𝓡∂ 2).boundary u.carrier) (w : B.Chain) :
    Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation u.toFun
      (B.chainMap s) p w = 0 :=
  (h.fourChain hξ hJ hB).intersectionSign_eq_zero (B.isLagrangian s).1.isEmbedding
    (B.isLagrangian s).1.injective_mfderiv _ _ hp _

open Classical in
/-- The boundary points may be counted too. -/
theorem IsTransverse.linkingNumber_eq (h : u.IsTransverse B.toBraneFamily s)
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J)
    (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) :
    u.linkingNumber B s = ∑ᶠ q : u.carrier × B.Chain,
      Finsupp.single (B.chainComponent q.2) (B.chainWeight q.2 *
        Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation u.toFun
          (B.chainMap s) q.1 q.2) := by
  refine (h.leavesChain hB hu).linkingNumber_eq.trans (finsum_congr fun q => ?_)
  split_ifs with hq
  · rfl
  · have hp := ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q.1).resolve_left hq
    rw [h.intersectionSign_eq_zero hξ hJ hB hp, mul_zero, Finsupp.single_zero]

open Classical in
/-- **The linking numbers by a shift.** -/
theorem IsTransverse.eventually_sum_eq_linkingNumber (h : u.IsTransverse B.toBraneFamily s)
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J)
    (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    {Φ : ℝ × u.carrier → X} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ Φ)
    (hΦ0 : ∀ p, Φ (0, p) = u.toFun p)
    (hν : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∃ (m : M) (ν : F), B.map s m = u.toFun p ∧
      LinearIndependent ℝ ![u.partialDeriv p 1,
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m)),
        (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m ν)] ∧
      (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ (t, p)) 0 (1 : ℝ)) =
        J (B.map s m) (mfderiv IM 𝓘(ℝ, E) (B.map s) m ν))
    {K : Set u.carrier} (hK : IsClosed K)
    (hKu : ∀ p ∈ K, p ∈ (𝓡∂ 2).interior u.carrier → u.toFun p ∉ range (B.chainMap s))
    (hΦK : ∀ t, ∀ p ∉ K, Φ (t, p) = u.toFun p) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∑ᶠ q : u.carrier × B.Chain,
      Finsupp.single (B.chainComponent q.2) (B.chainWeight q.2 *
        Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation
          (fun p => Φ (t, p)) (B.chainMap s) q.1 q.2) = u.linkingNumber B s := by
  rw [h.linkingNumber_eq hξ hJ hB hu]
  filter_upwards [(h.fourChain hξ hJ hB).eventually_notMem_range hu hΦ hΦ0 hν hK hKu] with t ht
  refine finsum_congr fun q => ?_
  congr 2
  have h0 (f : u.carrier → X) (hf : f q.1 ∉ range (B.chainMap s)) :
      Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation f
        (B.chainMap s) q.1 q.2 = 0 := Manifold.intersectionSign_of_ne fun h' => hf ⟨q.2, h'.symm⟩
  by_cases hq : q.1 ∈ K
  · rw [h0 _ (ht q.1 hq)]
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q.1 with hp | hp
    · exact (h0 u.toFun (hKu q.1 hq hp)).symm
    · exact (h.intersectionSign_eq_zero hξ hJ hB hp _).symm
  · exact Manifold.intersectionSign_congr_of_eventuallyEq
      (eventually_of_mem (hK.isOpen_compl.mem_nhds hq) fun p hp => hΦK t p hp)

/-- A neighbourhood of the boundary in which the curves may be shifted exists. -/
theorem IsTransverse.exists_mem_nhdsSet (h : u.IsTransverse B.toBraneFamily s)
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J)
    (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) :
    ∃ K ∈ 𝓝ˢ ((𝓡∂ 2).boundary u.carrier), IsClosed K ∧
      ∀ p ∈ K, p ∈ (𝓡∂ 2).interior u.carrier → u.toFun p ∉ range (B.chainMap s) :=
  (h.fourChain hξ hJ hB).exists_mem_nhdsSet hu

/-- The interior of a transverse curve meets the chain in finitely many points. -/
theorem IsTransverse.finite_setOf_eq (h : u.IsTransverse B.toBraneFamily s)
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J)
    (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) :
    {q : u.carrier × B.Chain | q.1 ∈ (𝓡∂ 2).interior u.carrier ∧
      u.toFun q.1 = B.chainMap s q.2}.Finite := by
  refine (h.fourChain hξ hJ hB).finite_setOf_eq (B.isLagrangian s).1.isEmbedding
    (SkeinCount.eq_zero_of_isLagrangianEmbedding hJ (B.isLagrangian s)) ?_ hu
  obtain ⟨hF, -⟩ := B.isBoundary.2.2.2.2
  rw [finrank_euclideanSpace_fin] at hF
  have hE := (B.isLagrangian s).2.1
  omega

/-- **The linking numbers add up to that with the whole chain**, if its weights are one. -/
theorem IsTransverse.degree_linkingNumber (h : u.IsTransverse B.toBraneFamily s)
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J)
    (hu : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _))
    (hw : ∀ w, B.chainWeight w = 1) (ho : B.ambientOrientation =
      SkeinCount.almostComplexOrientation hJ.toIsAlmostComplexStructure) :
    Finsupp.degree (u.linkingNumber B s) =
      (B.fourChain hξ hJ hB).linkingNumber hJ.toIsAlmostComplexStructure u.toFun := by
  classical
  have hu' : u.orientation = SkeinCount.BorderedRiemannSurface.orientation u.carrier :=
    Manifold.Orientation.ext u.orientation_eq
  rw [h.linkingNumber_eq hξ hJ hB hu, AddMonoidHom.map_finsum]
  · refine finsum_congr fun q => ?_
    rw [hw, one_mul, Finsupp.degree_single, hu', ho]
    rfl
  · refine (h.finite_setOf_eq hξ hJ hB hu).subset fun q hq => ?_
    have h0 : Manifold.intersectionSign u.orientation B.chainOrientation B.ambientOrientation
        u.toFun (B.chainMap s) q.1 q.2 ≠ 0 := fun h0 =>
      hq (show Finsupp.single _ (_ * _) = _ by rw [h0, mul_zero, Finsupp.single_zero])
    exact ⟨((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q.1).resolve_right fun hp =>
      h0 (h.intersectionSign_eq_zero hξ hJ hB hp _), (Manifold.intersectionSign_ne_zero_iff.1 h0).1⟩

end NodalMap

end SkeinsOnBranes
