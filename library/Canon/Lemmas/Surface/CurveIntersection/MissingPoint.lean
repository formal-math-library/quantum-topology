/-
The cup product of two maps of a surface to the circle that together miss a point of the torus.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.TorusDegree

/-!
# Two maps to the circle that miss a point of the torus

Two maps to the circle give a map to the torus, and the cup product of their classes takes on a
2-cycle the degree of this map.  So it is zero when the map misses a point.

## Main results

* `Surface.CurveIntersection.cupValue_eq_intCast`: the value is the degree.
* `Surface.CurveIntersection.cupValue_eq_zero`: the value when a point is missed.
-/

open AlgebraicTopology BordismPresentation.SignatureLayer Manifold
open scoped Manifold

noncomputable section

namespace Surface.CurveIntersection

variable {X : Type} [TopologicalSpace X]

/-- The value of two classes is the multiple of the fundamental cycle of the torus that the image of
the cycle is homologous to. -/
theorem cupValue_eq_intCast {σ : singularChain X 2}
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ)
    (a q : C(X, UnitAddCircle)) {k : ℤ} {w : singularChain (FlatTorus 2) 3}
    (hw : singularChainBoundary (FlatTorus 2) 3 w =
      singularChainPush 2 (FlatTorus.ofProd.comp (a.prodMk q)) σ -
        k • FlatTorus.fundamentalCycle) :
    B (circleClass a) (circleClass q) = k := by
  let f : C(X, FlatTorus 2) := FlatTorus.ofProd.comp (a.prodMk q)
  have key : ∀ v v', B (singularCohomologyB.map ℝ ℝ 1 f v) (singularCohomologyB.map ℝ ℝ 1 f v') =
      k * FlatTorus.periodForm ℝ v v' := by
    intro v v'
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ v'
    rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, hB, coe_singularCocycleMap,
      coe_singularCocycleMap, cochainCup_eq_cochainCupAux, ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq, FlatTorus.periodForm_mk_mk,
      cochainCup_eq_cochainCupAux]
    have h0 := linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
      (p := 1) (q := 1) (N := 3) rfl φ.1 ψ.1 w
    rw [show singularCoboundary ℝ (FlatTorus 2) ℝ 1 φ.1 = 0 from LinearMap.mem_ker.1 φ.2,
      show singularCoboundary ℝ (FlatTorus 2) ℝ 1 ψ.1 = 0 from LinearMap.mem_ker.1 ψ.2, hw] at h0
    simp only [map_zero, Finsupp.linearCombination_zero, LinearMap.zero_apply,
      smul_zero, add_zero, map_sub, sub_eq_zero, map_zsmul] at h0
    rw [h0, zsmul_eq_mul]
  have h₁ : circleClass a = singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassOne ℝ) := by
    rw [show a = fstMap.comp (a.prodMk q) from rfl, circleClass_comp, circleClass_fst,
      show a.prodMk q = FlatTorus.toProd.comp f from rfl, singularCohomologyB.map_comp]
    rfl
  have h₂ : circleClass q = singularCohomologyB.map ℝ ℝ 1 f (FlatTorus.windingClassTwo ℝ) := by
    rw [show q = sndMap.comp (a.prodMk q) from rfl, circleClass_comp, circleClass_snd,
      show a.prodMk q = FlatTorus.toProd.comp f from rfl, singularCohomologyB.map_comp]
    rfl
  rw [h₁, h₂, key, FlatTorus.periodForm_windingClassOne_windingClassTwo, mul_one]

/-- **Two circle classes whose map to the torus misses a point** have cup product zero. -/
theorem cupValue_eq_zero {σ : singularChain X 2} (hc : singularChainBoundary X 2 σ = 0)
    {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ X ℝ 1)}
    (hB : ∀ φ ψ : singularCocyclesB ℝ X ℝ 1,
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ)
    (a q : C(X, UnitAddCircle)) (s t : UnitAddCircle) (h : ∀ x, q x = t → a x ≠ s) :
    B (circleClass a) (circleClass q) = 0 := by
  let f : C(X, FlatTorus 2) := FlatTorus.ofProd.comp (a.prodMk q)
  let p : FlatTorus 2 := FlatTorus.ofProd (s, t)
  have hf : ∀ x, f x ∈ ({p}ᶜ : Set (FlatTorus 2)) := fun x hx => h x
    (congrArg (fun t => FlatTorus.toProd t |>.2) hx) (congrArg (fun t => FlatTorus.toProd t |>.1) hx)
  have hcf : singularChainBoundary (FlatTorus 2) 2 (singularChainPush 2 f σ) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨k, w, hw⟩ :=
    FlatTorus.isFundamentalCycle_fundamentalCycle.exists_boundary_eq_sub_zsmul (d := 1) hcf
  have hk : k = 0 := by
    by_contra hk
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1) finrank_euclideanSpace_fin
      (isInteriorPoint_flatTorus p) ((isFundamentalCycle_iff.1
        FlatTorus.isFundamentalCycle_fundamentalCycle).2.2 p (isInteriorPoint_flatTorus p)) hk ?_
    refine ⟨w, -singularChainPush 2 f σ, Submodule.neg_mem _
      (singularChainPush_mem_singularChainsIn_of_forall 2 f hf σ), ?_⟩
    rw [hw]
    abel
  rw [cupValue_eq_intCast hB a q hw, hk, Int.cast_zero]

end Surface.CurveIntersection

end
