/-
The faces of one edge between two bulk points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SingleEdge
import Canon.Lemmas.Supplements.BVBFV.EdgeFactors
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.Faces
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceFactorisation
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.PointPair
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace.EdgeLimit

/-!
# Where two bulk points joined by one edge meet

The integrand is a propagator at two bulk points, times a form at each of them, of top degree
together.  Where the points meet at the boundary the two forms see in the limit only the directions
along the boundary, too few for their degree, so this face vanishes.  Where they meet in the
interior the propagator has integral one over the directions, and what is left is minus the
integral of the product of the two forms.

## Main results

* `Supplements.boundaryClusterFace_edgeFactors`: the face at the boundary.
* `Supplements.interiorClusterFace_edgeFactors`: the face in the interior.
* `Supplements.sum_stratumFace_edgeFactors`: **the sum of the faces.**
-/

open BVBFV Filter MeasureTheory
open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.TwoVertexThree
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n q p : ℕ} {P : PolarisedManifold n} {η : P.PairForm n}
  {u : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
  {v : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ}

section Faces

variable (hη : IsSmoothOnTwoPoints P η) (hu : Manifold.IsSmoothForm (𝓡∂ (n + 1)) u)
  (hv : Manifold.IsSmoothForm (𝓡∂ (n + 1)) v) (hqp : q + p = n + 1)

include hu hv hqp

/-- **The product at two points that come together**: the forms at the single points move with the
point of collapse alone. -/
theorem tendsto_wedgeValue_edgeFactors {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {l : Filter ℝ} {x : ℝ → Fin 2 → P.M}
    {y : Fin 0 → P.N} {D : ℝ → X × U →L[ℝ] ConfigurationVector n 2 0} {c : P.M}
    {A : X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ a, TendstoWithDeriv (𝓡∂ (n + 1)) l (fun t => x t a)
      (fun t => (bulkProjection n a).comp (D t)) c (A.comp (ContinuousLinearMap.fst ℝ X U)))
    {α : (X × U) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : Tendsto (fun t => (show (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from
      η (x t 0, x t 1)).compContinuousLinearMap
        (((bulkProjection n 0).comp (D t)).prod ((bulkProjection n 1).comp (D t)))) l (𝓝 α))
    {N : ℕ} (w : Fin N → X × U) :
    Tendsto (fun t => wedgeValue (valueList (edgeData P η) (edgeFactors η u v) (x t) y) (D t ∘ w)) l
      (𝓝 (wedgeValue (((formsAt [⟨q, u⟩, ⟨p, v⟩] c).map (·.comp A)).map
        (·.comp (ContinuousLinearMap.fst ℝ X U)) ++ [⟨n, α⟩]) w)) := by
  let A' := A.comp (ContinuousLinearMap.fst ℝ X U)
  let single {r : ℕ} (f : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ) (z : P.M)
      (B : X × U →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) : (X × U) [⋀^Fin r]→L[ℝ] ℝ :=
    (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin r]→L[ℝ] ℝ from f z).compContinuousLinearMap B
  have hform : ∀ {r : ℕ} {f : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) f → ∀ a,
        Tendsto (fun t => single f (x t a) ((bulkProjection n a).comp (D t))) l
          (𝓝 (single f c A')) :=
    fun hf a => (hx a).tendsto_pullback (((hf c).continuousOn _
      (mem_extChartAt_target c)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin c))
  have h := tendsto_wedgeValue_map (l := l) [(0 : Fin 3), 1, 2]
    (f := fun t => ![⟨q, single u (x t 0) ((bulkProjection n 0).comp (D t))⟩,
      ⟨p, single v (x t 1) ((bulkProjection n 1).comp (D t))⟩, ⟨n, _⟩])
    (H := ![⟨q, single u c A'⟩, ⟨p, single v c A'⟩, ⟨n, α⟩])
    (fun j _ => by
      fin_cases j
      · exact tendstoFactor_mk (hform hu 0)
      · exact tendstoFactor_mk (hform hv 1)
      · exact tendstoFactor_mk hα) w
  refine h.congr fun t => ?_
  -- the edge passes the two forms without a sign
  have hsign : (-1 : ℝ) ^ (n * (q + p)) = 1 := by
    rw [hqp]
    exact (Nat.even_mul_succ_self n).neg_one_pow
  have hmove := wedgeValue_move_block
    (valueList (edgeData P η) [.pair (Sum.inl 0) (Sum.inl 1) n η] (x t) y)
    (valueList (edgeData P η) [.point (Sum.inl 0) q u, .point (Sum.inl 1) p v] (x t) y) []
    (D t ∘ w)
  refine Eq.trans ?_ (hmove.trans ((congrArg (· * _) hsign).trans (one_mul _))).symm
  exact wedgeValue_map_comp (valueList (edgeData P η) [.point (Sum.inl 0) q u,
    .point (Sum.inl 1) p v, .pair (Sum.inl 0) (Sum.inl 1) n η] (x t) y) (D t) w

include hη

/-- **The face at the boundary vanishes**: in the limit the forms at the single points see the
directions along the boundary alone. -/
theorem boundaryClusterFace_edgeFactors {k' o m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin o ≃ Fin 2)
    (π : Fin m' ⊕ Fin mOut ≃ Fin 0) (ho : o = 0) (x' : Fin o → P.M) (y' : Fin (mOut + 1) → P.N)
    (w : Fin (o * (n + 1) + (mOut + 1) * n) → ConfigurationVector n o (mOut + 1)) :
    boundaryClusterFace (edgeData P η) σ π P.boundaryOrientation
      (valueList (edgeData P η) (edgeFactors η u v)) x' y' w = 0 := by
  subst ho
  obtain rfl : k' = 1 := by simpa using Fintype.card_congr σ
  obtain ⟨rfl, rfl⟩ : m' = 0 ∧ mOut = 0 := by simpa using Fintype.card_congr π
  unfold boundaryClusterFace
  rw [setIntegral_congr_fun (g := fun _ => 0) isOpen_relativeDomain.measurableSet fun r hr => ?_,
    integral_zero, mul_zero]
  refine Tendsto.limUnder_eq ?_
  -- the points of the cluster and their velocities
  choose i hi using fun a : Fin 2 => show ∃ i, σ (Sum.inl i) = a from by
    obtain ⟨i | i, hi⟩ := σ.surjective a
    · exact ⟨i, hi⟩
    · exact i.elim0
  set G := edgeData P η
  set y := y' 0
  let A : (ConfigurationVector n 0 1 × ConfigurationVector n 1 0) →L[ℝ] FaceSpace n 1 0 :=
    ((boundaryProjection n 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)
  let B : ℝ → Fin 2 → FaceSpace n 1 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun t a =>
    mfderiv 𝓘(ℝ, FaceSpace n 1 0) (𝓡∂ (n + 1)) (collapseMap y G t (Sum.inl (i a)))
      ((0 : EuclideanSpace ℝ (Fin n)), r)
  have hpoint : ∀ t a, (boundaryClusterPoints G σ π x' y' t r).1 a =
      collapseMap y G t (Sum.inl (i a)) ((0 : EuclideanSpace ℝ (Fin n)), r) := fun t a => by
    conv_lhs => rw [← hi a]
    simp [boundaryClusterPoints, collapseMap, FaceGraph.movingPoint, y]
  have hderiv : ∀ t a, (bulkProjection n a).comp (boundaryClusterDeriv G σ π y t r) =
      (B t a).comp A := fun t a => by
    refine ContinuousLinearMap.ext fun z => ?_
    conv_lhs => rw [← hi a]
    simp [boundaryClusterDeriv, A, B]
    rfl
  -- the limit of the propagator
  have hne : i 0 ≠ i 1 := fun h =>
    zero_ne_one ((hi 0).symm.trans ((congrArg (fun a => σ (Sum.inl a)) h).trans (hi 1)))
  obtain ⟨F, hF⟩ := hη.2 (P.incl y)
  let Γ : FaceGraph 1 0 P :=
    { coeffDeg := fun _ => 0
      coeff := fun _ _ => 0
      smooth_coeff := fun _ => Manifold.isSmoothForm_zero
      fieldDeg := fun b => b.elim0
      field := fun b => b.elim0
      smooth_field := fun b => b.elim0
      edgeCount := 1
      ends := fun _ => (Sum.inl (i 0), Sum.inl (i 1))
      edge_ne := fun _ h => hne (Sum.inl.inj h)
      edge_bulk := fun _ b => b.elim0
      edgeDeg := fun _ => n
      eta := fun _ => η
      smooth_eta := fun _ => hη }
  obtain ⟨α, hα⟩ := exists_tendsto_actualForm (G := G) (y := y) rfl hr.1 Γ (F := fun _ => F)
    (fun _ => hF) (fun _ h => hne (hr.2.1 h)) (Sum.inr (Sum.inr 0))
  have h := tendsto_wedgeValue_edgeFactors (η := η) hu hv hqp (l := 𝓝[>] (0 : ℝ))
    (x := fun t => (boundaryClusterPoints G σ π x' y' t r).1) (y := Fin.elim0)
    (D := fun t => boundaryClusterDeriv G σ π y t r) (c := P.incl y)
    (A := (inclDeriv P y).comp (boundaryProjection n 0)) (fun a => ?_)
    (α := α.compContinuousLinearMap A) ?_
    (Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))
  · have hdeg : 0 * (n + 1) + (0 + 1) * n < q + (p + 0) := by simp; omega
    rw [wedgeValue_append_frame_eq_zero _ _ hdeg] at h
    refine h.congr fun t => ?_
    rw [Subsingleton.elim (boundaryClusterPoints G σ π x' y' t r).2 Fin.elim0]
  · simp only [hpoint, hderiv]
    exact (tendstoWithDeriv_collapse (G := G) (y := y) rfl hr.1 (Sum.inl (i a))).comp A
  · refine (tendsto_compContinuousLinearMap hα tendsto_const_nhds).congr fun t => ?_
    simp only [hderiv]
    exact congrArg (fun z : P.M × P.M => (show (EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from η z).compContinuousLinearMap
        (((B t 0).comp A).prod ((B t 1).comp A)))
      (congrArg₂ Prod.mk (hpoint t 0).symm (hpoint t 1).symm)

open FieldTheoryResults.BVBFV FieldTheoryResults.BVBFV.BulkFaceExample in
/-- **The face in the interior** is minus the product of the forms at the single points. -/
theorem interiorClusterFace_edgeFactors (σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2)
    (hσ : ∀ a, σ (Sum.inl a) = a) {x' : Fin (0 + 1) → P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint (x' 0)) (hη1 : IsNormalisedAt η (x' 0)) (y : Fin 0 → P.N)
    (w : Fin ((0 + 1) * (n + 1) + 0 * n) → ConfigurationVector n (0 + 1) 0) :
    interiorClusterFace σ P.orientation (valueList (edgeData P η) (edgeFactors η u v)) x' y w =
      -wedgeValue (formsAt [⟨q, u⟩, ⟨p, v⟩] (x' 0)) fun a => (w a).1 0 := by
  obtain ⟨α, hα, hone⟩ := exists_edgeLimit hη hx hη1
  set K := wedgeValue (formsAt [⟨q, u⟩, ⟨p, v⟩] (x' 0)) fun a => (w a).1 0
  have hpart : ∀ ε : ℝ, ε ≠ 0 → ∀ r, limUnder (𝓝[>] 0) (fun t => wedgeValue
      (valueList (edgeData P η) (edgeFactors η u v) (interiorClusterPoints σ x' ε t r) y)
        (interiorClusterDeriv σ (x' 0) ε t r ∘ Fin.append (fun i => (w i, 0))
          fun i => (0, interiorFrame n 0 i))) = K * α ε r fun i => (0, edgeFrame n i) := by
    intro ε hε r
    let A : (ConfigurationVector n (0 + 1) 0 × ConfigurationVector n 0 1) →L[ℝ]
        InteriorSpace n 0 :=
      ((bulkProjection n 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _)
    let B : ℝ → Fin 2 → InteriorSpace n 0 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun t a =>
      mfderiv 𝓘(ℝ, InteriorSpace n 0) (𝓡∂ (n + 1)) (fun z => interiorPoints (x' 0) ε t z a) (0, r)
    have hpoint : ∀ t a, interiorClusterPoints σ x' ε t r a =
        interiorPoints (x' 0) ε t (0, r) a := fun t a => by
      conv_lhs => rw [← hσ a]
      simp [interiorClusterPoints]
    have hderiv : ∀ t a, (bulkProjection n a).comp (interiorClusterDeriv σ (x' 0) ε t r) =
        (B t a).comp A := fun t a => by
      refine ContinuousLinearMap.ext fun z => ?_
      conv_lhs => rw [← hσ a]
      simp [interiorClusterDeriv, A, B]
    have h := tendsto_wedgeValue_edgeFactors (η := η) hu hv hqp (l := 𝓝[>] (0 : ℝ))
      (x := fun t => interiorClusterPoints σ x' ε t r) (y := y)
      (D := fun t => interiorClusterDeriv σ (x' 0) ε t r) (c := x' 0) (A := bulkProjection n 0)
      (fun a => ?_) (α := (α ε r).compContinuousLinearMap A) ?_
      (Fin.append (fun i => (w i, 0)) fun i => (0, interiorFrame n 0 i))
    · refine h.limUnder_eq.trans ?_
      rw [wedgeValue_fst_append _ _ (by simp [degreeSum]), wedgeValue_map_comp,
        wedgeValue_congr_cast _ (show n = 0 * (n + 1) + 1 * n by omega),
        wedgeValue_singleton_apply]
      rfl
    · simp only [hpoint, hderiv]
      exact (tendstoWithDeriv_interiorPoints hx ε r a).comp A
    · simp only [hderiv]
      refine (tendsto_compContinuousLinearMap (hα ε r hε) tendsto_const_nhds).congr' ?_
      filter_upwards [eventually_pullback_interiorPoints η hx ε r 0 1] with t ht
      rw [← ht]
      exact congrArg (fun z : P.M × P.M => (show (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from η z).compContinuousLinearMap
          (((B t 0).comp A).prod ((B t 1).comp A)))
        (congrArg₂ Prod.mk (hpoint t 0).symm (hpoint t 1).symm)
  have hint : ∀ ε : ℝ, ε ≠ 0 → ∫ r in interiorDomain ε, limUnder (𝓝[>] 0) (fun t => wedgeValue
      (valueList (edgeData P η) (edgeFactors η u v) (interiorClusterPoints σ x' ε t r) y)
        (interiorClusterDeriv σ (x' 0) ε t r ∘ Fin.append (fun i => (w i, 0))
          fun i => (0, interiorFrame n 0 i))) =
      K * ∫ r in interiorDomain ε, α ε r fun i => (0, edgeFrame n i) := fun ε hε => by
    simp only [hpart ε hε]
    exact integral_const_mul K _
  have hsign : ((sortingSign (interiorClusterOrder (n := n) (m := 0) σ) : ℤˣ) : ℤ) =
      (-1) ^ (n + 1) := by
    simpa [sortingSign, sortingParity, interiorClusterOrder, hσ] using
      Int.coe_negOnePow_natCast (n + 1)
  have h : interiorClusterFace σ P.orientation (valueList (edgeData P η) (edgeFactors η u v)) x' y
      w = (-1) ^ (n * 0 + 1) *
        (((sortingSign (interiorClusterOrder (n := n) (m := 0) σ) : ℤˣ) : ℤ) : ℝ) *
        chartSign P (x' 0) ^ (0 + 1) * (K * (∫ r in interiorDomain 1, α 1 r fun i =>
          (0, edgeFrame n i)) - K * ∫ r in interiorDomain (-1), α (-1) r fun i =>
            (0, edgeFrame n i)) := by
    rw [← hint 1 one_ne_zero, ← hint (-1) (by norm_num)]
    rfl
  have hsq : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [h, hsign]
  push_cast
  simp only [Nat.mul_zero, Nat.zero_add, pow_one]
  linear_combination (-(-1) ^ (n + 1) * K) * hone - K * hsq

end Faces

/-- Two frames are oriented alike if an oriented map carries one to a positive multiple of the
other. -/
private theorem exists_basis_iff_of_det_pos {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] (A : V ≃ₗ[ℝ] W)
    {o : _root_.Orientation ℝ V ι} {o' : _root_.Orientation ℝ W ι}
    (ho : _root_.Orientation.map ι A o = o') (b : Module.Basis ι ℝ V) {f : ι → V}
    (hb : ∀ a, b a = f a) (b' : Module.Basis ι ℝ W) {f' : ι → W} (hb' : ∀ a, b' a = f' a)
    {g : ι → W} (hg : ∀ a, A (f a) = g a) (hdet : 0 < b'.det g) :
    (∃ d : Module.Basis ι ℝ V, ⇑d = f ∧ d.orientation = o) ↔
      ∃ d : Module.Basis ι ℝ W, ⇑d = f' ∧ d.orientation = o' := by
  obtain rfl : ⇑b = f := funext hb
  obtain rfl : ⇑b' = f' := funext hb'
  obtain rfl : ⇑(b.map A) = g := funext hg
  have h : b'.orientation = _root_.Orientation.map ι A b.orientation :=
    ((b'.orientation_eq_iff_det_pos (b.map A)).2 hdet).trans (b.orientation_map A)
  constructor
  · rintro ⟨d, hd, hdo⟩
    have hdb : d = b := DFunLike.coe_injective hd
    rw [hdb] at hdo
    exact ⟨b', rfl, by rw [h, hdo, ho]⟩
  · rintro ⟨d, hd, hdo⟩
    have hdb : d = b' := DFunLike.coe_injective hd
    rw [hdb] at hdo
    exact ⟨b, rfl, (_root_.Orientation.map ι A).injective (by rw [← h, hdo, ho])⟩

/-- Whether the frame of a chart is oriented does not change near a point of the chart. -/
private theorem eventually_chartFrame_iff {c x₀ : P.M}
    (hx₀ : x₀ ∈ (extChartAt (𝓡∂ (n + 1)) c).source)
    (s : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))))
    {e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → EuclideanSpace ℝ (Fin (n + 1))}
    (hs : ∀ a, s a = e a) :
    ∀ᶠ x in 𝓝 x₀,
      ((∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
          (TangentSpace (𝓡∂ (n + 1)) x),
        (⇑b = fun a => tangentCoordChange (𝓡∂ (n + 1)) c x x (e a)) ∧
          b.orientation = P.orientation.toFun x) ↔
      ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
          (TangentSpace (𝓡∂ (n + 1)) x₀),
        (⇑b = fun a => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x₀ (e a)) ∧
          b.orientation = P.orientation.toFun x₀) := by
  obtain rfl : ⇑s = e := funext hs
  have hinv : ∀ {x y y' : P.M}, x ∈ (extChartAt (𝓡∂ (n + 1)) y).source →
      x ∈ (extChartAt (𝓡∂ (n + 1)) y').source → ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        tangentCoordChange (𝓡∂ (n + 1)) y' y x (tangentCoordChange (𝓡∂ (n + 1)) y y' x v) = v :=
    fun h h' v => Eq.trans (tangentCoordChange_comp ⟨⟨h, h'⟩, h⟩) (tangentCoordChange_self h)
  have hL : ∀ x y : P.M, x ∈ (extChartAt (𝓡∂ (n + 1)) c).source →
      x ∈ (extChartAt (𝓡∂ (n + 1)) y).source →
      ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
          (EuclideanSpace ℝ (Fin (n + 1))),
        ∀ a, b a = tangentCoordChange (𝓡∂ (n + 1)) c y x (s a) := fun x y hc hy =>
    ⟨s.map (LinearEquiv.ofLinear (tangentCoordChange (𝓡∂ (n + 1)) c y x).toLinearMap
      (tangentCoordChange (𝓡∂ (n + 1)) y c x).toLinearMap
      (LinearMap.ext fun v => hinv hy hc v) (LinearMap.ext fun v => hinv hc hy v)),
      fun _ => rfl⟩
  obtain ⟨b₀, hb₀⟩ := hL x₀ x₀ hx₀ (mem_extChartAt_source x₀)
  have hdet : ∀ᶠ x in 𝓝 x₀,
      0 < b₀.det fun a => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x (s a) := by
    have hmul : ∀ x : P.M, (b₀.det fun a => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x (s a)) =
        (tangentCoordChange (𝓡∂ (n + 1)) c x₀ x).det * b₀.det s := fun x =>
      b₀.det_comp (tangentCoordChange (𝓡∂ (n + 1)) c x₀ x).toLinearMap s
    have hT : ContinuousAt (fun x : P.M => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x) x₀ :=
      (continuousOn_tangentCoordChange (I := 𝓡∂ (n + 1)) c x₀).continuousAt
        (Filter.inter_mem (extChartAt_source_mem_nhds' hx₀) (extChartAt_source_mem_nhds x₀))
    have hD : Continuous fun f : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) => f.det := ContinuousLinearMap.continuous_det
    have hcont : ContinuousAt (fun x : P.M =>
        (tangentCoordChange (𝓡∂ (n + 1)) c x₀ x).det * b₀.det s) x₀ :=
      (hD.continuousAt.comp hT).mul continuousAt_const
    have h0 : (fun a => tangentCoordChange (𝓡∂ (n + 1)) c x₀ x₀ (s a)) = ⇑b₀ :=
      funext fun a => (hb₀ a).symm
    have h1 : 0 < (tangentCoordChange (𝓡∂ (n + 1)) c x₀ x₀).det * b₀.det s := by
      rw [← hmul x₀, h0, b₀.det_self]
      exact zero_lt_one
    exact (hcont.tendsto.eventually (lt_mem_nhds h1)).mono fun x hx => hx.trans_eq (hmul x).symm
  filter_upwards [hdet, P.orientation.locally_const x₀, extChartAt_source_mem_nhds' hx₀,
    extChartAt_source_mem_nhds (I := 𝓡∂ (n + 1)) x₀] with x hpos hloc hxc hx
  obtain ⟨A, hA, ho⟩ := hloc
  obtain ⟨b, hb⟩ := hL x x hxc (mem_extChartAt_source x)
  have hcomp : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      tangentCoordChange (𝓡∂ (n + 1)) x x₀ x (tangentCoordChange (𝓡∂ (n + 1)) c x x v) =
        tangentCoordChange (𝓡∂ (n + 1)) c x₀ x v := fun v =>
    tangentCoordChange_comp ⟨⟨hxc, mem_extChartAt_source x⟩, hx⟩
  have hg : ∀ a, A (tangentCoordChange (𝓡∂ (n + 1)) c x x (s a)) =
      tangentCoordChange (𝓡∂ (n + 1)) c x₀ x (s a) := fun a =>
    Eq.trans (hA (tangentCoordChange (𝓡∂ (n + 1)) c x x (s a))) (hcomp (s a))
  exact exists_basis_iff_of_det_pos A ho b hb b₀ hb₀ hg hpos

/-- **The faces of one edge between two bulk points** add up to minus the integral of the product
of the forms at the single points. -/
theorem sum_stratumFace_edgeFactors {repA repB} (h : IsPropagator P repA repB η)
    (hu : Manifold.IsSmoothForm (𝓡∂ (n + 1)) u) (hv : Manifold.IsSmoothForm (𝓡∂ (n + 1)) v)
    (hqp : q + p = n + 1) :
    ∑ T ∈ Finset.univ.filter (fun T : Stratum 2 0 => Sum.inl 0 ∈ stratumMembers T ∧
        Sum.inl 1 ∈ stratumMembers T),
      stratumFace (edgeData P η) (edgeFactors η u v) T (fun _ => 1) =
        -(P.wedgeIntegral u v : ℂ) := by
  have huniv : ∀ S : Finset (Fin 2), 0 ∈ S → 1 ∈ S → S = Finset.univ := fun S h0 h1 =>
    Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption
  have hbd : ∀ T : BoundaryStratum 2 0, 0 ∈ T.1.1 → 1 ∈ T.1.1 →
      stratumFace (edgeData P η) (edgeFactors η u v) (Sum.inl T) (fun _ => 1) = 0 := by
    intro T h0 h1
    have ho : (T.1.1ᶜ).card = 0 := by rw [huniv _ h0 h1, Finset.compl_univ, Finset.card_empty]
    simp only [stratumFace, boundaryClusterFace_edgeFactors h.1 hu hv hqp T.bulk T.side ho]
    simp [configurationIntegral, configurationIntegrand]
  have hone : configurationIntegral (k := 1) (m := 0) P.orientation P.boundaryOrientation
      (oneListIntegrand [⟨q, u⟩, ⟨p, v⟩]) = (P.wedgeIntegral u v : ℂ) := by
    obtain ⟨β, hβ⟩ : ∃ β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ,
        β = fun x => wedgeForm (n + 1) (formsAt [⟨q, u⟩, ⟨p, v⟩] x) := ⟨_, rfl⟩
    have h1 := configurationIntegral_oneBulkPoint (P := P) (fun x =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)).compContinuousAlternatingMap (β x))
    rw [Manifold.integral_compReal, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Complex.real_smul, mul_one] at h1
    rw [← productIntegral_pair]
    subst hβ
    refine Eq.trans ?_ (h1 ?_)
    swap
    · have key : ∀ (N : ℕ) (hN : n + 1 = N)
          (γ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℂ),
          ∃ Ω : ConfigurationVector n 1 0 [⋀^Fin N]→L[ℝ] ℂ,
            ∀ w : Fin N → ConfigurationVector n 1 0,
              γ (fun a => (w (Fin.cast hN a)).1 0) = Ω w := by
        rintro _ rfl γ
        exact ⟨γ.compContinuousLinearMap (bulkProjection n 0), fun _ => rfl⟩
      constructor
      · intro x y _ _ _
        first
          | exact key _ (by omega) _
          | exact (key _ (by omega) _).elim fun Ω hΩ => ⟨Ω.toAlternatingMap, hΩ⟩
      · intro c e
        -- the integrand is continuous, and zero off a compact part of the chart
        let ρ := (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c 0)
        have hρ : tsupport ρ ⊆ (extChartAt (𝓡∂ (n + 1)) (c 0)).source := by
          rw [extChartAt_source]
          exact (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).2 (c 0)
        let π : ((Fin 1 → EuclideanSpace ℝ (Fin (n + 1))) × (Fin 0 → EuclideanSpace ℝ (Fin n))) ≃ᵐ
            EuclideanSpace ℝ (Fin (n + 1)) :=
          { toFun := fun z => z.1 0
            invFun := fun z => (fun _ => z, Fin.elim0)
            left_inv := fun z => Prod.ext
              (funext fun i => congrArg z.1 (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
            right_inv := fun _ => rfl
            measurable_toFun := (measurable_pi_apply 0).comp measurable_fst
            measurable_invFun :=
              (measurable_pi_lambda _ fun _ => measurable_id).prodMk measurable_const }
        have hπ : MeasurePreserving π volume volume := by
          have hfst : MeasurePreserving (Prod.fst : (Fin 1 → EuclideanSpace ℝ (Fin (n + 1))) ×
              (Fin 0 → EuclideanSpace ℝ (Fin n)) → _) volume volume := by
            refine ⟨measurable_fst, ?_⟩
            rw [Measure.volume_eq_prod, Measure.map_fst_prod]
            simp [volume_pi]
          exact (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (n + 1)))).comp hfst
        have ht : configurationTarget (M := P.M) (N := P.N) c e =
            π ⁻¹' (extChartAt (𝓡∂ (n + 1)) (c 0)).target := by
          ext z
          exact ⟨fun hz => hz.1 0, fun hz => ⟨fun a => (Subsingleton.elim 0 a) ▸ hz,
            fun a => a.elim0, Function.injective_of_subsingleton _,
            Function.injective_of_subsingleton _⟩⟩
        have hpull : ∀ (f : (Fin 1 → EuclideanSpace ℝ (Fin (n + 1))) ×
            (Fin 0 → EuclideanSpace ℝ (Fin n)) → ℂ) (s : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            IntegrableOn (fun z => f (fun _ => z, Fin.elim0)) s → IntegrableOn f (π ⁻¹' s) := by
          intro f s hf
          have hcomp : f = (fun z => f (π.symm z)) ∘ π :=
            funext fun z => congrArg f (π.symm_apply_apply z).symm
          rw [hcomp]
          exact (hπ.integrableOn_comp_preimage π.measurableEmbedding).2 hf
        have hK : IsCompact (extChartAt (𝓡∂ (n + 1)) (c 0) '' tsupport ρ) :=
          (isClosed_tsupport _).isCompact.image_of_continuousOn
            ((continuousOn_extChartAt _).mono hρ)
        have hsub : extChartAt (𝓡∂ (n + 1)) (c 0) '' tsupport ρ ⊆
            (extChartAt (𝓡∂ (n + 1)) (c 0)).target := by
          rintro _ ⟨x, hx, rfl⟩
          exact (extChartAt (𝓡∂ (n + 1)) (c 0)).map_source (hρ hx)
        rw [ht]
        refine hpull _ _ (IntegrableOn.of_forall_diff_eq_zero
          (ContinuousOn.integrableOn_compact hK (ContinuousOn.mono ?_ hsub)) ?_ ?_)
        · refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) ?_
          · refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
            · refine continuousOn_finset_prod _ fun a _ => ?_
              obtain rfl : a = 0 := Subsingleton.elim _ _
              exact ρ.contMDiff.continuous.comp_continuousOn (continuousOn_extChartAt_symm (c 0))
            · exact continuousOn_finset_prod _ fun a _ => a.elim0
            · simp only [configurationSign, Finset.univ_unique, Finset.prod_singleton,
                Finset.univ_eq_empty, Finset.prod_empty, mul_one]
              simp only [Manifold.frameSign]
              intro z hz
              have hframe := eventually_chartFrame_iff (P := P)
                ((extChartAt (𝓡∂ (n + 1)) (c 0)).map_target hz)
                ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
                  (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).symm))
                (e := fun a => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)
                (fun a => by simp)
              have hsymm := continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) (c 0) z hz
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hsymm.tendsto.eventually hframe] with z' h'
              classical
              exact if_congr h'.symm rfl rfl
          · simp only [configurationFrame]
            -- in the chart the two forms are continuous, and so is their product
            let D : EuclideanSpace ℝ (Fin (n + 1)) →
                EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun z =>
              tangentCoordChange (𝓡∂ (n + 1)) (c 0) ((extChartAt (𝓡∂ (n + 1)) (c 0)).symm z)
                ((extChartAt (𝓡∂ (n + 1)) (c 0)).symm z)
            let pull {r : ℕ} (f : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin r]→L[ℝ] ℝ)
                (z : EuclideanSpace ℝ (Fin (n + 1))) :
                EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin r]→L[ℝ] ℝ :=
              (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin r]→L[ℝ] ℝ from
                f ((extChartAt (𝓡∂ (n + 1)) (c 0)).symm z)).compContinuousLinearMap (D z)
            have hN : n + 1 = 1 * (n + 1) + 0 * n := by omega
            have hidx : ∀ a : Fin (n + 1), ∃ b : Fin (n + 1),
                coordinateIndex n 1 0 (Fin.cast hN a) = Sum.inl (0, b) := fun a => by
              rcases coordinateIndex n 1 0 (Fin.cast hN a) with ⟨i, b⟩ | ⟨i, b⟩
              · exact ⟨b, by rw [Subsingleton.elim i 0]⟩
              · exact i.elim0
            choose b hb using hidx
            let w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun a =>
              EuclideanSpace.single (b a) 1
            have hval : ∀ (x : P.M) (w' : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))),
                ((wedgeValue (formsAt [⟨q, u⟩, ⟨p, v⟩] x) w' : ℝ) : ℂ) =
                  ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)).compContinuousAlternatingMap
                    (wedgeForm (n + 1) (formsAt [⟨q, u⟩, ⟨p, v⟩] x)) w' := fun x w' => by
              have hr : ∀ r : ℝ, (r : ℂ) = r • (1 : ℂ) := fun r => by
                rw [Complex.real_smul, mul_one]
              refine (congrArg Complex.ofReal
                (wedgeForm_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ _).symm).trans ?_
              exact hr _
            refine ContinuousOn.congr (f := fun z => ((wedgeValue
              ((formsAt [⟨q, u⟩, ⟨p, v⟩] ((extChartAt (𝓡∂ (n + 1)) (c 0)).symm z)).map
                (·.comp (D z))) w : ℝ) : ℂ)) ?_ fun z _ => Eq.symm ?_
            · refine Complex.continuous_ofReal.comp_continuousOn fun z hz => ?_
              exact tendsto_wedgeValue_map (l := 𝓝[(extChartAt (𝓡∂ (n + 1)) (c 0)).target] z)
                [(0 : Fin 2), 1] (f := fun z => ![⟨q, pull u z⟩, ⟨p, pull v z⟩])
                (H := ![⟨q, pull u z⟩, ⟨p, pull v z⟩])
                (fun j _ => by
                  fin_cases j
                  · exact tendstoFactor_mk ((hu (c 0)).continuousOn z hz)
                  · exact tendstoFactor_mk ((hv (c 0)).continuousOn z hz)) w
            · refine (congrArg Complex.ofReal (wedgeValue_map_comp (formsAt [⟨q, u⟩, ⟨p, v⟩]
                ((extChartAt (𝓡∂ (n + 1)) (c 0)).symm z)) (D z) w)).trans ?_
              refine (hval _ _).trans (congrArg _ (funext fun a => ?_))
              simp only [hb, Pi.single_eq_same, Function.comp_apply, D, w]
        · rw [extChartAt_target]
          exact (((chartAt _ (c 0)).open_target.preimage
            (𝓡∂ (n + 1)).continuous_symm).measurableSet).inter
              (𝓡∂ (n + 1)).isClosed_range.measurableSet
        · rintro z ⟨hz, hzK⟩
          have h0 : ρ ((extChartAt (𝓡∂ (n + 1)) (c 0)).symm z) = 0 := by
            by_contra hne
            exact hzK ⟨_, subset_tsupport _ hne,
              (extChartAt (𝓡∂ (n + 1)) (c 0)).right_inv hz⟩
          refine mul_eq_zero_of_left (Complex.ofReal_eq_zero.2 ?_) _
          refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
          exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    have hr : ∀ r : ℝ, (r : ℂ) = r • (1 : ℂ) := fun r => by rw [Complex.real_smul, mul_one]
    change ((wedgeValue (formsAt [⟨q, u⟩, ⟨p, v⟩] (x 0)) fun a => (w a).1 0 : ℝ) : ℂ) = _
    rw [wedgeValue_congr_cast _ (show n + 1 = 1 * (n + 1) + 0 * n by omega)]
    refine (congrArg Complex.ofReal
      (wedgeForm_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ _).symm).trans ?_
    exact hr _
  have hint : ∀ {j o : ℕ} (_ : j = 0) (_ : o = 0) (σ : Fin (j + 2) ⊕ Fin o ≃ Fin 2),
      (∀ i, (σ (Sum.inl i)).1 = i.1) → configurationIntegral P.orientation P.boundaryOrientation
        (fun x' y w => (interiorClusterFace σ P.orientation
          (valueList (edgeData P η) (edgeFactors η u v)) x' y w : ℂ)) =
        -(P.wedgeIntegral u v : ℂ) := by
    rintro _ _ rfl rfl σ hσ
    refine (configurationIntegral_congr
      (F' := fun x' y w => -1 * oneListIntegrand [⟨q, u⟩, ⟨p, v⟩] x' y w)
      fun x' y _ _ hx w => ?_).2.trans ?_
    · rw [interiorClusterFace_edgeFactors h.1 hu hv hqp σ (fun i => Fin.ext (hσ i)) (hx 0)
        (h.2.2.2.2 _ (hx 0)) y w]
      push_cast
      exact (neg_one_mul _).symm
    · rw [configurationIntegral_mul_left, neg_one_mul]
      exact congrArg Neg.neg hone
  rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.sum_eq_zero fun T _ => ?_, zero_add,
    Finset.sum_eq_single (⟨Finset.univ, le_rfl⟩ : InteriorStratum 2)]
  · rw [if_pos (by simp [stratumMembers])]
    simp only [stratumFace, Complex.ofReal_one, one_mul]
    refine hint (by simp) (by simp) _ fun i => ?_
    rw [InteriorStratum.points, finSumEquivOfFinset_inl]
    exact congrArg Fin.val (congrFun (Finset.orderEmbOfFin_unique (f := Fin.cast (by simp)) _
      (fun i => Finset.mem_univ _) fun a b h => h) i).symm
  · refine fun T _ hT => if_neg fun hmem => hT (Subtype.ext (huniv _ ?_ ?_))
    · simpa [stratumMembers] using hmem.1
    · simpa [stratumMembers] using hmem.2
  · exact fun hne => absurd (Finset.mem_univ _) hne
  · split_ifs with hmem
    · exact hbd T (by simpa [stratumMembers] using hmem.1) (by simpa [stratumMembers] using hmem.2)
    · rfl

end Supplements
