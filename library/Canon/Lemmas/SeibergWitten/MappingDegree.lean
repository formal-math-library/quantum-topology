/-
The class of a vector field on a framed three-manifold, by mapping degrees.
-/
import Canon.Lemmas.Links3.Bordism.CircleLoop
import Canon.Lemmas.Manifold.CrossFundamentalCycle
import Canon.Lemmas.Manifold.FundamentalCocycle
import Canon.Lemmas.FurtherNotions.DirectionClass.Closed

/-!
# The class of a vector field by mapping degrees

Let `u` be a smooth vector field without zeros on a closed oriented three-manifold `M` with a
positive frame, let `n` be its direction, a map to the unit sphere, and let `θ` be a map to the
circle.  The definition of the class of `u` in first homology takes for the degree of
`(θ, n) : M → S¹ × S²` an integral over `M`.  It is the mapping degree: `(θ, n)` carries the
fundamental class of `M` to the multiple of that of `S¹ × S²` by it.

## Main results

* `SeibergWitten.isTuraevClass_iff_mappingDegree`: `g` is the class of `u` exactly when the mapping
  degree of `(θ, n)` is the value of `θ` on `g`, for every smooth `θ`.
-/

open AlgebraicTopology Manifold Set Module Metric SpinorCocycle
open FurtherNotions.DirectionClass
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

namespace IsTuraevClass

/-- The integral turns of the circle have the value one on its fundamental class. -/
theorem linearCombination_factorCochain_circle {w : singularChain Circle 1}
    (hw : IsFundamentalCycle Surface.circleOrientation w) :
    Finsupp.linearCombination ℤ (factorCochain fun z : Circle => (z : ℂ)) w = 1 := by
  have : SimplyConnectedSpace (stdSimplex ℝ (Fin 2)) := simplyConnectedSpace_stdSimplex 1
  have hco : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  obtain ⟨c, hc⟩ :=
    Published3.Links.CircleFamily.isFundamentalCycle_circleLoop.exists_boundary_eq_sub hw
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 1
    (factorCochain fun z : Circle => (z : ℂ)) c
  rw [singularCoboundary_factorCochain hco Circle.coe_ne_zero, hc, map_sub, eq_comm] at h
  rw [sub_eq_zero.1 (h.trans (Finsupp.linearCombination_zero_apply ..)),
    Finsupp.linearCombination_single, one_smul]
  apply Int.cast_injective (α := ℝ)
  have hl : Continuous fun t : stdSimplex ℝ (Fin 2) => ((t.1 1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)
  have hL (t : stdSimplex ℝ (Fin 2)) : (Published3.Links.CircleFamily.circleLoop t : ℂ) =
      Complex.exp (2 * Real.pi * t.1 1 * Complex.I) := by
    rw [show Published3.Links.CircleFamily.circleLoop t =
      AddCircle.homeomorphCircle one_ne_zero ((t.1 1 : ℝ) : UnitAddCircle) from rfl,
      AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp
  rw [cast_factorCochain (hco.comp (ContinuousMap.continuous _)) fun t => Circle.coe_ne_zero _,
    SingularSimplex.toMap_ofMap, logTurn_eq
      (f := (fun z : Circle => (z : ℂ)) ∘ Published3.Links.CircleFamily.circleLoop)
      ((continuous_const.mul hl).mul continuous_const) fun t => (hL t).symm, hL, hL]
  simp

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}
  {o : Manifold.Orientation I M} {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace I x}

/-- The degree is the multiple of the fundamental class of `S¹ × S²` to which the map carries that
of the manifold. -/
theorem degree_eq_of_push
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {f : C(M, Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hf : ContMDiff I (𝓡 1) ∞ fun x => (f x).1)
    (hfu : ∀ x i, ((f x).2 : EuclideanSpace ℝ (Fin 3)) i = direction he u x i)
    {z : singularChain M 3} (hz : HasSmoothCycle o z) (hz0 : singularChainBoundary M 3 z = 0)
    {w : singularChain (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3}
    (hw : IsFundamentalCycle (Surface.circleOrientation.prod (sphereOrientation 2)) w)
    {d : ℤ} {c : singularChain (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4}
    (hc : singularChainBoundary _ 4 c = singularChainPush 3 f z - d • w) :
    degree o he (fun x => ((f x).1 : ℂ)) u = d := by
  have : ConnectedSpace S2 := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  obtain ⟨φ, hφ⟩ := exists_fundamentalCocycle (sphereOrientation 2) (d := 1) (by simp)
  obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace (sphereOrientation 2) (n := 2)
    (by simp)
  set ν := factorCochain fun z : Circle => (z : ℂ)
  have hν : ν ∈ singularCocyclesB ℤ Circle ℤ 1 :=
    singularCoboundary_factorCochain continuous_subtype_val Circle.coe_ne_zero
  set χ := cochainCup (LinearMap.mul ℤ ℤ) 1 2
    (singularCochainMap ℤ ℤ 1 (⟨Prod.fst, continuous_fst⟩ : C(Circle × S2, Circle)) ν)
    (singularCochainMap ℤ ℤ 2 (⟨Prod.snd, continuous_snd⟩ : C(Circle × S2, S2))
      (φ : singularCochain S2 ℤ 2))
  have hχ0 : singularCoboundary ℤ (Circle × S2) ℤ 3 χ = 0 := cochainCup_mem_singularCocycles _
    (singularCocycleMap ℤ ℤ 1 (⟨Prod.fst, continuous_fst⟩ : C(Circle × S2, Circle)) ⟨ν, hν⟩).2
    (singularCocycleMap ℤ ℤ 2 (⟨Prod.snd, continuous_snd⟩ : C(Circle × S2, S2)) φ).2
  have hL := Published3.Links.CircleFamily.isFundamentalCycle_circleLoop
  have hχ : Finsupp.linearCombination ℤ χ w = 1 :=
    (hL.linearCombination_cochainCup_prod hy hw hν φ.2).trans (by
      rw [linearCombination_factorCochain_circle hL, hφ y hy, mul_one])
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 3 χ c
  rw [hχ0, hc, map_sub, map_zsmul, hχ, eq_comm] at h
  have h2 := sub_eq_zero.1 (h.trans (Finsupp.linearCombination_zero_apply ..))
  rw [← linearCombination_singularCochainMap_eq (R := ℤ), singularCochainMap_cochainCup,
    smul_eq_mul, mul_one] at h2
  refine (degree_eq_cochainCup he hu hu0 hz hz0 (φ := φ)
    (fun y hy => (kronecker_mk_cycleClass_symm φ y hy.boundary_eq_zero).trans (hφ y hy))
    (contMDiff_circle_coe.comp hf) fun x => Circle.norm_coe _).trans
      (congrArg Int.cast (Eq.trans ?_ h2))
  rw [show directionMap he hu.continuous hu0 =
      (⟨Prod.snd, continuous_snd⟩ : C(Circle × S2, S2)).comp f from
    ContinuousMap.ext fun x => Subtype.ext (PiLp.ext fun i => (hfu x i).symm),
    singularCochainMap_comp]
  rfl

end IsTuraevClass

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}
  {o : Manifold.Orientation I M} {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  (hpos : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
  {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle I M)))
  (hu0 : ∀ x, u x ≠ 0) {n : C(M, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
  (hn : ∀ x i, (n x : EuclideanSpace ℝ (Fin 3)) i = direction he u x i)
  {g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}

include hpos hu hu0 hn in
/-- **The class of a vector field by mapping degrees.**  On a closed three-manifold `M` with a
positive frame, let `u` be a smooth field without zeros with direction `n : M → S²`.  The homology
class `g` is the class of `u` exactly when, for every smooth map `θ : M → S¹`, the value `θ_* g` is
the mapping degree of `(θ, n) : M → S¹ × S²`: this map carries the fundamental class of `M` to
`θ_* g` times that of `S¹ × S²`. -/
theorem isTuraevClass_iff_mappingDegree {z : singularChain M 3} (hz : IsFundamentalCycle o z)
    {w : singularChain (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3}
    (hw : IsFundamentalCycle (Surface.circleOrientation.prod (sphereOrientation 2)) w) :
    IsTuraevClass o he u g ↔
      ∀ (θ : C(M, Circle)) α, ContMDiff I (𝓡 1) ∞ θ → IsWindingHom (θ ·) α →
        ∃ c, singularChainBoundary _ 4 c = singularChainPush 3 (θ.prodMk n) z - α g • w := by
  constructor
  · intro h θ α hθ hα
    have : ConnectedSpace S2 := isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
    obtain ⟨d, c, hc⟩ := hw.exists_boundary_eq_sub_zsmul
      (c := singularChainPush 3 (θ.prodMk n) z) (by
        rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero])
    obtain rfl : α g = d := Int.cast_injective ((h.2.2.2.2.2 _ α (contMDiff_circle_coe.comp hθ)
      hα).symm.trans (IsTuraevClass.degree_eq_of_push (f := θ.prodMk n) hu hu0 hθ hn
        (hasSmoothCycle hz) hz.boundary_eq_zero hw hc))
    exact ⟨c, hc⟩
  · intro h
    have := Complex.finrank_real_complex_fact
    refine ⟨inferInstance, inferInstance, hpos, hu, hu0, fun θ α hθ hα => ?_⟩
    have hθ1 (x : M) := mem_sphere_zero_iff_norm.2 (hα.2.1 x)
    let θ' : C(M, Circle) := ⟨fun x => ⟨θ x, hθ1 x⟩, hα.1.subtype_mk _⟩
    have hθ' : ContMDiff I (𝓡 1) ∞ θ' := hθ.codRestrict_sphere (n := 1) hθ1
    obtain ⟨c, hc⟩ := h θ' α hθ' hα
    exact IsTuraevClass.degree_eq_of_push (f := θ'.prodMk n) hu hu0 hθ' hn (hasSmoothCycle hz)
      hz.boundary_eq_zero hw hc

end SeibergWitten
