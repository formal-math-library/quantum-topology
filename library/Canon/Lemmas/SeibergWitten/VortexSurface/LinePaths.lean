/-
The linearised monopole equations on test fields as operators on paths.
-/
import Canon.Lemmas.MonopoleFloer.Signs.GreenLines
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexLineBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnStructure

/-!
# Test fields as paths

The linearised monopole equations along a path of fields are an operator `1 + b R` on square
integrable paths of triples over the slice.  On test fields it is the differential operator in terms
of quaternions, up to the derivative of the perturbation.  The same is true for its adjoint, and
there are sufficiently many test fields.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.squarePath V`: a variation given by quaternions, as a
  path.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_greenOperator_sub_le`: **the equations along
  a path of fields** on test fields.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_greenOperator_adjoint_sub_le`: **the adjoint
  equations** on test fields.
-/

open Manifold MeasureTheory MonopoleFloer Set UniformSpace
open SeibergWitten SeibergWitten.VortexSurface
open FurtherProofs.InstantonKnot
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

/-- The formal adjoint of an invertible operator is onto. -/
theorem FurtherProofs.PropertyP.IsAdjointPair.surjective {X Y F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {j : X →L[ℝ] F} {T : X →L[ℝ] G} {j' : Y →L[ℝ] G} {T' : Y →L[ℝ] F}
    (hT : IsAdjointPair j T j' T') (h : T.IsInvertible) : Function.Surjective T' := by
  intro k
  obtain ⟨e, rfl⟩ := h
  obtain ⟨y, -, hy⟩ := hT.exists_eq (adjoint (j ∘L e.symm.toContinuousLinearMap) k) k fun x => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
  exact ⟨y, hy⟩

/-- Isometries and differences. -/
private theorem norm_sub_le_of_eq {X Y : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    [SeminormedAddCommGroup Y] [Module ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) {g r : Y} {x y z : X} (hg : g = e x)
    (hr : r = e z) {c : ℝ} (h : ‖x - y‖ ≤ c * ‖z‖) : ‖g - e y‖ ≤ c * ‖r‖ := by
  rwa [hg, hr, ← map_sub, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- An evolution operator and its formal adjoint. -/
private theorem FurtherProofs.InstantonKnot.IsParallelSymbol.isAdjointPair_evolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
    {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {τ : ℝ × N → ℝ} (hτ : FurtherProofs.PropertyP.IsExhaustion T.cylinder.frame τ) :
    FurtherProofs.PropertyP.IsAdjointPair F.cylinder.jetValue (F.evolution β B)
      F.cylinder.jetValue (F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm B)) := by
  have h2 : F.evolution β B = F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm B) := by
    ext1 J
    rw [MetricBundle.diracOperator_eq_add, MetricBundle.evolution, add_apply]
    rfl
  obtain ⟨K, hK⟩ := F.exists_isCurvatureBound_cylinder
  rw [h2]
  exact h.cylinder.isAdjointPair (isDiracSymbol_cylinderSymbol hs hcl) hτ hK _

section Adjoint

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Vectors whose products with a dense set are small. -/
private theorem norm_le_of_dense {x r : P} {C : ℝ} {S : Set P} (hS : Dense S)
    (h : ∀ v ∈ S, |⟪x, v⟫| ≤ C * ‖r‖ * ‖v‖) : ‖x‖ ≤ C * ‖r‖ := by
  have h1 (v : P) : |⟪x, v⟫| ≤ C * ‖r‖ * ‖v‖ :=
    hS.induction (P := fun v => |⟪x, v⟫| ≤ C * ‖r‖ * ‖v‖) h
      (isClosed_le (by fun_prop) (by fun_prop)) v
  have h2 : ‖x‖ * ‖x‖ ≤ C * ‖r‖ * ‖x‖ := by
    have h3 := (le_abs_self _).trans (h1 x)
    rwa [real_inner_self_eq_norm_mul_norm] at h3
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]
    have h3 := (abs_nonneg _).trans (h1 r)
    rcases (norm_nonneg r).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]
    · exact nonneg_of_mul_nonneg_left h3 h4
  · exact le_of_mul_le_mul_right h2 h0

variable [CompleteSpace P] {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {j : X →L[ℝ] F} {T : X →L[ℝ] F} {j' : Y →L[ℝ] F} {T' : Y →L[ℝ] F}

/-- The adjoint of the inverse of an operator. -/
private theorem adjoint_apply_eq (hT : FurtherProofs.PropertyP.IsAdjointPair j T j' T')
    (h : T.IsInvertible) (Φ : F ≃ₗᵢ[ℝ] P) {R : P →L[ℝ] P} (hR : ∀ x, R (Φ (T x)) = Φ (j x))
    (y : Y) : adjoint R (Φ (T' y)) = Φ (j' y) := by
  refine ext_inner_right ℝ fun g => ?_
  obtain ⟨x, rfl⟩ := (Φ.surjective.comp h.surjective) g
  rw [ContinuousLinearMap.adjoint_inner_left, Function.comp_apply, hR, Φ.inner_map_map,
    Φ.inner_map_map, real_inner_comm, ← hT.inner_eq, real_inner_comm]

/-- The adjoint of the inverse of an operator, in other terms. -/
private theorem surjective_and_adjoint_apply_eq [CompleteSpace F] {A G : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hT : FurtherProofs.PropertyP.IsAdjointPair j T j' T') (h : T.IsInvertible)
    (a : A ≃L[ℝ] X) (p : G ≃L[ℝ] F) (Φ : F ≃ₗᵢ[ℝ] P) (Ψ : G → P) (hΨ : ∀ g, Ψ g = Φ (p g))
    {L v : A →L[ℝ] G} (hL : ∀ x, T (a x) = p (L x)) (hv : ∀ x, j (a x) = p (v x)) {R : P →L[ℝ] P}
    (hR : ∀ x, R (Ψ (L x)) = Ψ (v x)) :
    Function.Surjective T' ∧ ∀ y, adjoint R (Φ (T' y)) = Φ (j' y) := by
  refine ⟨hT.surjective h, adjoint_apply_eq hT h Φ fun x => ?_⟩
  obtain ⟨x, rfl⟩ := a.surjective x
  rw [hL, hv, ← hΨ, ← hΨ, hR]

/-- The adjoint of an operator `1 + b R` by its products with a dense set. -/
private theorem norm_greenOperator_adjoint_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
    {f y : SquarePaths H} {c : ℝ} {S : Set (SquarePaths H)} (hS : Dense S)
    (h : ∀ v ∈ S, ∃ x l, R x = v ∧ ‖greenOperator R b x - l‖ ≤ c * ‖R x‖ ∧
      ⟪l, adjoint R f⟫ = ⟪v, y⟫) :
    ‖greenOperator (adjoint R) (adjointTerm b) f - y‖ ≤ c * ‖adjoint R f‖ := by
  refine norm_le_of_dense hS fun v hv => ?_
  obtain ⟨x, l, rfl, h1, h2⟩ := h v hv
  have h3 : greenOperator (adjoint R) (adjointTerm b) f =
      f + adjoint (FloerAnalysis.fibreMul volume 2 b) (adjoint R f) := by
    rw [adjoint_fibreMul]
    rfl
  have h4 : ⟪greenOperator (adjoint R) (adjointTerm b) f - y, R x⟫ =
      ⟪adjoint R f, greenOperator R b x - l⟫ := by
    have h5 : greenOperator R b x = x + FloerAnalysis.fibreMul volume 2 b (R x) := rfl
    rw [h3, inner_sub_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left, h5,
      inner_sub_right, inner_add_right, ContinuousLinearMap.adjoint_inner_left R x f,
      real_inner_comm l, h2, real_inner_comm y]
  rw [h4]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq
    (by ring))

end Adjoint

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- A square integrable variation given by quaternions, as a path of triples. -/
def squarePath (V : ℝ → D.Slice → SpinorPair) : SquarePaths (Completion (SmoothSection D.pairs)) :=
  D.paths (D.quaternionLp V)

variable {D}

/-- Products of test fields. -/
theorem inner_squarePath {V W : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
    (hW : IsTestField univ W) : ⟪D.squarePath V, D.squarePath W⟫ =
      ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume D.frame)) := by
  refine (D.paths.inner_map_map _ _).trans ?_
  exact inner_quaternionLp (IsTestField.isCompactPath hV) (IsTestField.isCompactPath hW)

/-- Test fields are dense in the square integrable paths. -/
theorem dense_squarePath : Dense (D.squarePath '' {V | IsTestField univ V}) := by
  refine (D.paths.surjective.denseRange.dense_image D.paths.continuous
    (dense_quaternionLp (D := D))).mono ?_
  rintro _ ⟨_, ⟨V, hV, rfl⟩, rfl⟩
  exact ⟨V, hV, rfl⟩

/-- Fields of class `L²_1` whose values are test fields are dense. -/
private theorem dense_jets : Dense {J : D.spinc.pairs.jets | ∃ V, IsTestField univ V ∧
    D.spinc.pairs.jetValue J = D.quaternionLp V} := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  refine fun J =>
    MetricBundle.jets_induction isClosed_closure (fun J w hw hJ => subset_closure ?_) J
  obtain ⟨V, hV, rfl⟩ := exists_isTestField hU hJ.isSmooth hw
  exact ⟨V, hV, Lp.ext (hJ.fst_ae_eq.trans (coeFn_quaternionLp hU
    (IsTestField.isCompactPath hV)).symm)⟩

/-- Test fields are values of fields of class `L²_1`. -/
private theorem exists_jetValue_eq {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ J, D.spinc.pairs.jetValue J = D.quaternionLp V := by
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  obtain ⟨h1, h2⟩ := isSmooth_section hU hV
  obtain ⟨J, hJ⟩ := h1.exists_isJet h2
  exact ⟨J, Lp.ext (hJ.fst_ae_eq.trans (coeFn_quaternionLp hU
    (IsTestField.isCompactPath hV)).symm)⟩

/-- The formal adjoint of an operator over the cylinder. -/
private theorem exists_isAdjointPair (B : ℝ →ᵇ D.ZeroTerm) : ∃ T' : D.pairs.cylinder.jets →L[ℝ]
    Lp SlicePair 2 D.metric.cylinder.volume, PropertyP.IsAdjointPair D.pairs.cylinder.jetValue
      (D.pairs.evolution slicePairSymbol B) D.pairs.cylinder.jetValue T' :=
  ⟨_, D.isParallelSymbol_slicePairSymbol.isAdjointPair_evolution inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol D.cylinder.isEndSystem.isExhaustion⟩

variable {a : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsSmoothFamily z) {B : ℝ →ᵇ D.ZeroTerm}
  (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hz t)) {η : ℝ}
  (hq : ∀ t h, IsSmoothField h → fieldNorm D.frame 0
    (fieldDerivative (D.perturbation - fun _ => a) ![h] (z t)) ≤ η * fieldNorm D.frame 0 h)

include hB hq in
/-- The equations along a path of fields on test fields. -/
private theorem exists_norm_line_sub_le {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ J : D.spinc.pairs.jets, D.spinc.pairs.jetValue J = D.quaternionLp V ∧
      ‖D.line B J - D.quaternionLp (pathHessian D.isLocalFrameOn D.field 1
        (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V)‖ ≤
          2 * η * ‖D.spinc.pairs.jetValue J‖ := by
  obtain ⟨G, hG, hv⟩ := D.exists_isTurnStructure (v := fun _ => Pi.single 0 1) contMDiff_const
    fun _ => by simp
  have h1 := exists_norm_line_deformedPath_sub_le hG hv hz hB hq (θ := fun _ => 0) contDiff_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) 0 hV
  have h2 : deformedPath hG 0 (fun _ => 0) B = B := BoundedContinuousFunction.ext fun t => by
    rw [deformedPath_apply hG continuous_const (C := 0) (fun _ => by simp), zero_smul, add_zero]
  have h3 (A φ : ℝ → D.Slice → ℍ[ℝ]) : VortexSurface.deformedHessian D.isLocalFrameOn D.field
      (fun _ => fun _ => Pi.single 0 1) 1 A φ (fun _ => 0) 0 V =
        pathHessian D.isLocalFrameOn D.field 1 A φ V := funext₂ fun t y => by
    rw [VortexSurface.deformedHessian, zero_smul, sub_zero]
  rwa [h2, h3] at h1

variable {β : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)

include hβ

/-- The Green operator has the test fields as values on a dense set. -/
theorem dense_green : Dense {f | ∃ V, IsTestField univ V ∧ D.green β f = D.squarePath V} := by
  obtain ⟨e, he⟩ := hβ
  have h1 : Dense ((fun J => D.paths (e J)) '' {J : D.spinc.pairs.jets | ∃ V, IsTestField univ V ∧
      D.spinc.pairs.jetValue J = D.quaternionLp V}) :=
    (D.paths.surjective.comp e.surjective).denseRange.dense_image (by fun_prop) dense_jets
  refine h1.mono ?_
  rintro _ ⟨J, ⟨V, hV, h2⟩, rfl⟩
  refine ⟨V, hV, Eq.trans ?_ (congrArg D.paths h2)⟩
  rw [← green_paths ⟨e, he⟩ J, ← he]
  rfl

include hB hq in
/-- **The linearised equations** along a path of fields as an operator `1 + b R`: they are the
differential operator on test fields, up to the derivative of the perturbation. -/
theorem exists_norm_greenOperator_sub_le {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ f, D.green β f = D.squarePath V ∧
      ‖greenOperator (D.green β) (B - .const ℝ β) f -
        D.squarePath (pathHessian D.isLocalFrameOn D.field 1
          (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V)‖ ≤ 2 * η * ‖D.green β f‖ := by
  obtain ⟨J, h1, h2⟩ := exists_norm_line_sub_le hz hB hq hV
  exact ⟨_, (green_paths hβ J).trans (congrArg _ h1),
    norm_sub_le_of_eq D.paths (greenOperator_green hβ B J) (green_paths hβ J) h2⟩

/-- The adjoint of the Green operator on the values of the formal adjoint. -/
private theorem exists_adjoint_green : ∃ T' : D.pairs.cylinder.jets →L[ℝ]
    Lp SlicePair 2 D.metric.cylinder.volume, Function.Surjective T' ∧
      ∀ K, adjoint (D.green β) (D.pairs.sliceEquiv (T' K)) =
        D.pairs.sliceEquiv (D.pairs.cylinder.jetValue K) := by
  refine (exists_isAdjointPair (D := D) (.const ℝ β)).elim fun T' hT' => ?_
  exact ⟨T', surjective_and_adjoint_apply_eq (P := SquarePaths (Completion (SmoothSection D.pairs)))
    hT' ((isInvertible_line_iff _).1 hβ) D.pairJets D.pairLp D.pairs.sliceEquiv D.paths paths_apply
      (evolution_pairJets (.const ℝ β)) jetValue_pairJets (R := D.green β) (green_paths hβ)⟩

/-- The adjoint of the Green operator has the test fields as values on a dense set. -/
theorem dense_adjoint_green :
    Dense {f | ∃ V, IsTestField univ V ∧ adjoint (D.green β) f = D.squarePath V} := by
  refine (exists_adjoint_green hβ).elim fun T' h => ?_
  have h1 := h.1
  have h2 := h.2
  have h3 := (D.pairs.sliceEquiv.surjective.comp (h1.comp D.pairJets.surjective)).denseRange
  refine (h3.dense_image (by fun_prop) (dense_jets (D := D))).mono ?_
  rintro _ ⟨J, ⟨V, hV, h4⟩, rfl⟩
  exact ⟨V, hV, (h2 _).trans (congrArg D.pairs.sliceEquiv
    ((jetValue_pairJets J).trans (congrArg D.pairLp h4)))⟩

/-- Each test field is a value of the adjoint of the Green operator. -/
private theorem exists_adjoint_green_eq {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ f, adjoint (D.green β) f = D.squarePath V := by
  refine (exists_adjoint_green hβ).elim fun T' h1 => (exists_jetValue_eq hV).elim fun J hJ => ?_
  exact ⟨D.pairs.sliceEquiv (T' (D.pairJets J)), (h1.2 _).trans (congrArg D.pairs.sliceEquiv
    ((jetValue_pairJets J).trans (congrArg D.pairLp hJ)))⟩

include hB hq in
/-- **The adjoint of the linearised equations** along a path of fields as an operator `1 + b R`. -/
theorem exists_norm_greenOperator_adjoint_sub_le {V : ℝ → D.Slice → SpinorPair}
    (hV : IsTestField univ V) :
    ∃ f, adjoint (D.green β) f = D.squarePath V ∧
      ‖greenOperator (adjoint (D.green β)) (adjointTerm (B - .const ℝ β)) f -
        D.squarePath (pathHessian D.isLocalFrameOn D.field (-1)
          (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) V)‖ ≤
            2 * η * ‖adjoint (D.green β) f‖ := by
  refine (exists_adjoint_green_eq hβ hV).elim fun f hf => ⟨f, hf, ?_⟩
  have hess {W : ℝ → D.Slice → SpinorPair} (hW : IsTestField univ W) (s : ℝ) :=
    IsTestField.pathHessian (he := D.isLocalFrameOn) D.contMDiff_field D.field_ne_zero
      (A := fun t y => imQ ((z t).1 y)) (φ := fun t => (z t).2) (imQCLM.contMDiff.comp hz.1)
        hz.2 hW s
  refine norm_greenOperator_adjoint_sub_le (H := Completion (SmoothSection D.pairs))
    dense_squarePath ?_
  rintro _ ⟨W, hW, rfl⟩
  refine (exists_norm_greenOperator_sub_le hz hB hq hβ hW).elim fun x hx =>
    ⟨x, _, hx.1, hx.2, ?_⟩
  rw [hf, inner_squarePath (hess hW 1) hV, inner_squarePath hW (hess hV (-1))]
  exact integral_inner_pathHessian D.contMDiff_field D.field_ne_zero (imQCLM.contMDiff.comp hz.1)
    hz.2 hW hV 1

end FurtherProofs.MonopoleKnot.SliceDatum
