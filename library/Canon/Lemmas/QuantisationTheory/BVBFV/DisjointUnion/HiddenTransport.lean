/-
Hidden faces over an open piece.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.HiddenIntegrable
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.HiddenLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SliceTransport

/-!
# The fibre integral over an open piece

For constant coefficients the fibre integral of a collapse at a point of an open piece, in the
charts of the whole, is a sign times that of the piece at the changed base vectors, the sign being
that of the change of charts for each relative position.

## Main results

* `QuantisationTheory.BVBFV.Union.integrableOn_interiorFaceValue`: integrability for all base vectors.
* `QuantisationTheory.BVBFV.Union.hiddenFaceIntegral_changeOfChart`: **the transport.**
-/

open Set Filter MeasureTheory Module Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n j : ℕ} {ι : Type}

/-- An extension and the point give the limit forms of the edges in the chart at the point. -/
theorem tendsto_edge_self {A : PolarisedManifold n} {x : A.M} {m : ℕ} {η : A.PairForm m}
    {F : NearbyPair n → NearbyPair n [⋀^Fin m]→L[ℝ] ℝ} (hF : IsNearbyExtension A x η F)
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) (ε : ℝ) (u : ConfigurationVector n j 1)
    {a b : Fin (j + 2)} (hab : interiorRelative ε u a ≠ interiorRelative ε u b) :
    Tendsto (fun t =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ
        from η (interiorPoints x ε t (0, u) a, interiorPoints x ε t (0, u) b)
        ).compContinuousLinearMap
        ((show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z a)
            (0, u)).prod
        (show InteriorSpace n j →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, InteriorSpace n j) (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z b)
            (0, u))))
      (𝓝[>] 0)
      (𝓝 ((edgeLimitForm F (extChartAt (𝓡∂ (n + 1)) x x)
          (interiorRelative ε u b - interiorRelative ε u a)).compContinuousLinearMap
        (interiorEdgeDeriv a b))) := by
  set X := extChartAt (𝓡∂ (n + 1)) x x
  have hd : fderiv ℝ (id : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) X =
      ContinuousLinearMap.id ℝ _ := fderiv_id
  have h := tendsto_edge_chartChange (η := η) hF hx hx (ψ := id) contDiff_id rfl
    (by rw [hd]; exact injective_id)
    (Eventually.of_forall fun z _ => by
      rw [Prod.map_id, fderiv_id]
      exact (ContinuousAlternatingMap.ext fun _ => rfl))
    one_pos ε u hab
  have hc : changedEdgeDeriv (id : EuclideanSpace ℝ (Fin (n + 1)) → _) X 1 ε u a b =
      interiorEdgeDeriv a b := by
    have hdd : fderiv ℝ (fderiv ℝ
        (id : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))) X = 0 := by
      rw [show fderiv ℝ (id : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) =
        fun _ => ContinuousLinearMap.id ℝ _ from funext fun _ => fderiv_id]
      simp
    ext z <;> simp [changedEdgeDeriv, interiorEdgeDeriv, hdd]
  rw [hc, inv_one, one_smul, hd] at h
  exact h

/-- **Integrability for all base vectors**, from the basis vectors. -/
theorem integrableOn_interiorFaceValue
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    {ε K : ℝ} {es : List (Fin (j + 2) × Fin (j + 2))} {s : Set (ConfigurationVector n j 1)} {q : ℕ}
    (h : ∀ i : Fin q → Fin (n + 1), IntegrableOn (fun u => K * interiorFaceValue α ε es
      (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) u) s)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    IntegrableOn (fun u => K * interiorFaceValue α ε es v u) s := by
  classical
  set b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have key : ∀ u, K * interiorFaceValue α ε es v u = ∑ i : Fin q → Fin (n + 1),
      (∏ a, b.repr (v a) (i a)) * (K * interiorFaceValue α ε es (fun a => b (i a)) u) := by
    intro u
    let M : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ :=
      fibreContraction q (interiorFrame n j) (es.map (interiorEdgeForm α ε u))
    have hM : ∀ w, interiorFaceValue α ε es w u = M w := fun w =>
      (fibreContraction_apply _ _ _).symm
    simp only [hM]
    have hv : M v = ∑ i : Fin q → Fin (n + 1), (∏ a, b.repr (v a) (i a)) • M fun a => b (i a) := by
      conv_lhs => rw [show v = fun a => ∑ k, b.repr (v a) k • b k from
        funext fun a => (b.sum_repr (v a)).symm]
      refine (M.toContinuousMultilinearMap.toMultilinearMap.map_sum _).trans
        (Finset.sum_congr rfl fun i _ => ?_)
      exact M.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ _ _
    rw [hv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
  refine Integrable.congr ?_ (Eventually.of_forall fun u => (key u).symm)
  exact integrable_finsetSum _ fun i _ => (h i).const_mul _

variable {P A : PolarisedManifold n} {V : Interaction n P.M ι} {V' : Interaction n A.M ι}
  {G : GaugeData n P.M P.N} {G' : GaugeData n A.M A.N}

/-- **The fibre integral in the charts of the whole.** -/
theorem hiddenFaceIntegral_changeOfChart {c : V.Monomial → ℝ} {c' : V'.Monomial → ℝ}
    (hc : ∀ t x, V.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c t)⟩)
    (hc' : ∀ t x, V'.coeffAt t x =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin 0) (c' t)⟩)
    {τ : Fin (j + 2) → V.Monomial} {τ' : Fin (j + 2) → V'.Monomial}
    {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
      Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
    {Q' : HalfEdge V' G' τ' ([] : List (G'.variables ι).Point) →
      Option (HalfEdge V' G' τ' ([] : List (G'.variables ι).Point))}
    (hQ : IsJoining V G τ [] Q) (hQ' : IsJoining V' G' τ' [] Q')
    (he : joinEdges τ Q = joinEdges τ' Q') (hk : ∀ w, c (τ w) = c' (τ' w))
    (hincl : G'.incl = A.incl) (heta : IsSmoothOnTwoPoints A G'.eta)
    {x : P.M} {a : A.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    (ha : (𝓡∂ (n + 1)).IsInteriorPoint a)
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : ContDiff ℝ ∞ ψ)
    (hψx : ψ (extChartAt (𝓡∂ (n + 1)) x x) = extChartAt (𝓡∂ (n + 1)) a a)
    (hinj : Injective (fderiv ℝ ψ (extChartAt (𝓡∂ (n + 1)) x x)))
    (hread : ∀ᶠ z in 𝓝 (extChartAt (𝓡∂ (n + 1)) x x, extChartAt (𝓡∂ (n + 1)) x x), z.1 ≠ z.2 →
      Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) G.eta z =
        (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (a, a) G'.eta
          (Prod.map ψ ψ z)).compContinuousLinearMap (fderiv ℝ (Prod.map ψ ψ) z))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral V G τ Q x v =
      (SignType.sign (LinearMap.det
          (fderiv ℝ ψ (extChartAt (𝓡∂ (n + 1)) x x)).toLinearMap) : ℝ) ^ (j + 1) *
        hiddenFaceIntegral V' G' τ' Q' a
          (fun i => fderiv ℝ ψ (extChartAt (𝓡∂ (n + 1)) x x) (v i)) := by
  obtain ⟨F, hF⟩ := heta.2 a
  set X := extChartAt (𝓡∂ (n + 1)) x x
  set B := fderiv ℝ ψ X
  set α := edgeLimitForm F (extChartAt (𝓡∂ (n + 1)) a a)
  have hα : ∀ w, w ≠ 0 → ∀ (z : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (r : ℝ), z i = (0, r • w) → α w z = 0 :=
    fun w hw z i r hz => nearbyExtension_radial_eq_zero A hF ha hw z i r hz
  set es := joinEdges τ Q
  set K := ((List.finRange (j + 2)).map fun w => c (τ w)).prod
  have hlimA : ∀ δ, ∀ u ∈ interiorDomain (n := n) (j := j) δ, ∀ {r : ℕ}
      (z : Fin r → EuclideanSpace ℝ (Fin (n + 1))),
      (limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V' G' τ' Q' a δ z t u) =
        K * interiorFaceValue α δ es z u := fun δ u hu r z => by
    rw [limUnder_hiddenFaceIntegrand hc' hQ' hu
      (β := fun e => (interiorEdgeForm α δ u e).2)
      (fun p q hpq => tendsto_edge_self hF ha δ u hpq) z,
      ← he]
    refine congrArg₂ (· * ·) ?_ rfl
    simp only [K, hk]
  have hmeas : ∀ δ, MeasurableSet (interiorDomain (n := n) (j := j) δ) := fun δ =>
    (isOpen_interiorSliceDomain δ).measurableSet
  let f : ℝ → ConfigurationVector n j 1 → ℝ := fun δ u =>
    K * interiorFaceValue α δ es (fun i => B (v i)) u
  have hf : ∀ δ : ℝ, δ * δ = 1 → IntegrableOn (f δ) (interiorDomain δ) := fun δ _ =>
    integrableOn_interiorFaceValue (fun i => ((integrableOn_hiddenFace hincl heta hQ' ha δ i
      ).congr_fun (fun u hu => hlimA δ u hu _) (hmeas δ))) _
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (LinearEquiv.ofInjectiveEndo B.toLinearMap hinj).toContinuousLinearEquiv
  have heB : (e : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) = B :=
    ContinuousLinearMap.ext fun _ => rfl
  have hmain := integral_interiorDomain_change e
    (F := fun δ u => limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ Q x δ v t u) hf
    fun δ δ' hδ hδ' u hu => by
      rw [heB] at hu ⊢
      set ρ := sliceChangeScale B δ δ' u
      have hρ : ρ ≠ 0 := hu.2.ne'
      rw [limUnder_hiddenFaceIntegrand hc hQ hu.1
        (β := fun p => (α (ρ⁻¹ • B (interiorRelative δ u p.2 - interiorRelative δ u p.1))
          ).compContinuousLinearMap (changedEdgeDeriv ψ X ρ δ u p.1 p.2))
        (fun p q hpq => tendsto_edge_chartChange hF hx ha hψ hψx hinj hread hu.2 δ u hpq) v,
        wedgeValue_changedEdge hα hinj hδ' hρ es
          (fun p hp => hu.1.ne (joinEdges_loopless hQ p hp)) v]
      simp only [f]
      ring
  rw [heB] at hmain
  rw [hiddenFaceIntegral, hmain, hiddenFaceIntegral]
  congr 2 <;> exact setIntegral_congr_fun (hmeas _) fun u hu => (hlimA _ u hu _).symm

end QuantisationTheory.BVBFV.Union
