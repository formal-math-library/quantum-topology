/-
Steps in the comparison of the regulator with the Cheeger–Chern–Simons invariant.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.BoundaryReduction
import Canon.Lemmas.Ptolemy.BoundaryCosets
import Canon.Lemmas.Ptolemy.DecorationCoordinates
import Canon.Lemmas.Ptolemy.TupleTarget

/-!
# Steps in the proof of the regulator formula

* A connection with strictly upper triangular values has cubic form zero.
* The tuples of cosets of a generic decoration are in the system of tuples in general position.
* An equivariant map whose coset is locally constant near the boundary, and is the boundary coset
  of a decoration there, has on every ball the coset of its ideal point.
-/

noncomputable section

open Set Topology Filter CuspChains TetrahedralGluing
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

universe u v w w'

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- Strictly upper triangular values have cubic form zero. -/
theorem cubicFormOf_eq_zero_of_strictUpper {A : Connection I M (specialLinearMker n)} {x : M}
    (hA : ∀ (v : TangentSpace I x) (i j : Fin n), j ≤ i → A x ![v] i j = 0) :
    A.cubicFormOf (traceCLM n) x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl,
    A.cubicFormOf_apply traceCLM_mul_comm, traceCLM_apply, trace_mul_strictUpper (hA _) ?_,
    smul_zero]
  · rfl
  intro i j h
  rw [Matrix.sub_apply,
    strictUpper_mul_upper (hA _) (fun a b hab => hA _ a b (le_of_lt hab)) h,
    strictUpper_mul_upper (hA _) (fun a b hab => hA _ a b (le_of_lt hab)) h, sub_zero]

end Gauge

namespace Ptolemy.DecoratedRepresentation

/-- The tuples of cosets of a generic decoration are in general position. -/
theorem cosetTuples_mem_of_isGeneric {G : Type*} [Group G] {n : ℕ}
    [MulAction G (Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)]
    {hG : ∀ p : G, ∃ a : Matrix.SpecialLinearGroup (Fin n) ℂ,
      ∀ y : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n, p • y = a • y}
    {Y : Type u} [TopologicalSpace Y] {τ : Type v} {g : TetrahedralGluing τ}
    {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y} {d : DecoratedRepresentation g ι y₀ n}
    (hd : d.IsGeneric) (t : τ) (ξ : Path.Homotopic.Quotient y₀ (ι (g.centre t))) :
    (cosetTuples hG).mem 3 (d.coset t ξ) :=
  (cosetTuples_mem_three_iff _).2 fun p hp => isGeneric_iff.1 hd t ξ p hp

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] {x₀ : M} {τ : Type v}
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}
  {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices} {n : ℕ}
  {d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n}
  {H : Type w} {P : Type w'} [TopologicalSpace H] [MulAction (FundamentalGroup M x₀) H]
  [MulAction (FundamentalGroup M x₀) P] {S : BallSystem (FundamentalGroup M x₀) H P}
  {j : H → UniversalCover M x₀} {cone : P → BoundaryCollapse M}

/-- **The coset on a ball.** A map into `SL(n, ℂ)` whose coset is locally constant over `U` and
is the boundary coset of the decoration on the boundary has on each ball the coset of the ideal
point, when every point of a ball is joined over `U` to a boundary point beside that ball. -/
theorem mk_eq_ballCoset (hS : IsCollarSystem S j cone)
    {v : P → Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hv : ∀ q, ∀ᶠ z in deepFilter S j cone q, d.HasCoset (j z) (v q))
    {D : UniversalCover M x₀ → Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hD : ∀ w, w.proj ∈ (𝓡∂ 3).boundary M → d.IsBoundaryCoset w (D w))
    {U : Set M} {F : UniversalCover M x₀ → Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hF : IsLocallyConstant (fun z : UniversalCover.proj ⁻¹' U =>
      ((F z.1 : Matrix.SpecialLinearGroup (Fin n) ℂ) : _ ⧸ unipotentSubgroup n)))
    (hFD : ∀ w, w.proj ∈ (𝓡∂ 3).boundary M →
      ((F w : Matrix.SpecialLinearGroup (Fin n) ℂ) : _ ⧸ unipotentSubgroup n) = D w)
    {q : P} {z : H}
    (hz : ∃ w, w.proj ∈ (𝓡∂ 3).boundary M ∧ JoinedIn (UniversalCover.proj ⁻¹' U) (j z) w ∧
      (Quot.mk _ w.proj : BoundaryCollapse M) = cone q ∧
      ∀ᶠ z' in comap j (𝓝 w), z' ∈ S.ball q) :
    ((F (j z) : Matrix.SpecialLinearGroup (Fin n) ℂ) : _ ⧸ unipotentSubgroup n) = v q := by
  obtain ⟨w, hw, ⟨γ, hγ⟩, hq, hball⟩ := hz
  let γ' : C(unitInterval, UniversalCover.proj ⁻¹' U) :=
    ⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk hγ⟩
  have e := (hF.comp_continuous γ'.continuous).apply_eq_of_preconnectedSpace 0 1
  simp only [Function.comp_apply, γ', ContinuousMap.coe_mk, γ.source, γ.target] at e
  rw [e, hFD w hw, (hD w hw).unique (d.isBoundaryCoset_of_ball hS hv hq hball)]

end Ptolemy.DecoratedRepresentation

end
