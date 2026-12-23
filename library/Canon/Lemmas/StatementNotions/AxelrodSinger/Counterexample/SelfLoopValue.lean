/-
The integral of the dumbbell of a developed flat bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.ContractionPrimitive
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DevelopedForms
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FrameIntegral
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.RightForm
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Turn
import Canon.Lemmas.StatementNotions.AxelrodSinger.OrderOne

/-!
# The dumbbell of a developed flat bundle

If the contraction of the propagator with the bracket has at the diagonal the constant value
`κ r₁ r₂` in the right-invariant coframe, with values along the axis of the fibres, then the graphs
with an edge from a vertex to itself contribute in order one minus a multiple of `κ²` that depends
on the base only.

* `StatementNotions.AxelrodSinger.bracketContraction_smul`: the contraction turns with the point of
  the fibre.
* `StatementNotions.Berger.loopContribution_sub_looplessContribution_of_fibre`: the value.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger FurtherNotions.SelfLoops
open scoped Quaternion Manifold ContDiff Topology Matrix

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {J : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] ℝ)}

/-- **The contraction with the bracket turns with the point of the fibre.** -/
theorem bracketContraction_smul (hL : IsPropagatorKernel Θ g o B L)
    (hJ : IsBracketContraction Θ B L J) (a : G) (p : P.E) (v w : EuclideanSpace ℝ (Fin 3))
    (ξ : E) : J (op a • p) ![v, w] ξ = J p ![v, w] (LieGroup.adjoint I G a ξ) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨b, hb⟩ := exists_basis_orthonormal hL.1.1 hL.1.2.1
  obtain ⟨U, s, -, hpU, hs, hsp⟩ := exists_isParallelSection Θ p isOpen_univ trivial
  have := neBot_punctured_nhds (P.proj p)
  have hker : ∀ x : E, adjointMap I a x = 0 → x = 0 := fun x hx => by
    by_contra h
    refine (hL.1.2.1 x h).ne ((hL.1.2.2 a x x).symm.trans ?_).symm
    rw [show LieGroup.adjoint I G a x = 0 from hx]
    exact map_zero _
  let A : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo (adjointMap I a).toLinearMap
    ((injective_iff_map_eq_zero _).2 hker)
  let b' := b.map A
  have hA : ∀ x, A x = LieGroup.adjoint I G a x := fun x => rfl
  have hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0 := fun i j =>
    (hL.1.2.2 a (b i) (b j)).trans (hb i j)
  have hadj : ∀ y z : E, modelBracket (E := E) I G (LieGroup.adjoint I G a y)
      (LieGroup.adjoint I G a z) = LieGroup.adjoint I G a (modelBracket (E := E) I G y z) :=
    fun y z => (LieGroup.adjoint_lie I a y z).symm
  have hpair : ∀ i x y, pairContraction I B b L (fun y => op a • s y) i x y v w =
      pairContraction I B b' L s i x y v w := by
    intro i x y
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg₂ (· * ·) ?_ ?_
    · rw [structureConstant_eq, structureConstant_eq]
      exact ((congrArg (B (A (b i))) (hadj (b c) (b d))).trans (hL.1.2.2 a _ _)).symm
    · exact hL.2.1 a a _ _ _ _ _
  have hbi : ∀ i, J (op a • p) ![v, w] (b i) = J p ![v, w] (LieGroup.adjoint I G a (b i)) := by
    intro i
    have h1 := hJ b hb U _ (hs.smul a) _ hpU i v w
    have h2 := hJ b' hb' U s hs _ hpU i v w
    rw [hsp] at h1 h2
    exact tendsto_nhds_unique (h1.congr fun y => hpair i _ y) h2
  exact congrArg (fun T : E →ₗ[ℝ] ℝ => T ξ) (b.ext hbi :
    (J (op a • p) ![v, w]).toLinearMap = (J p ![v, w]).toLinearMap ∘ₗ A.toLinearMap)

end StatementNotions.AxelrodSinger

namespace StatementNotions.Berger

open StatementNotions.AxelrodSinger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- The vector of the Lie algebra along the fibres `e^{iθ} x`. -/
def fibreVector : EuclideanSpace ℝ (Fin 3) := rightFrame (1 : S3) (EuclideanSpace.single 0 1)

/-- The component along the fibres, as a multiple of the vector along the fibres. -/
def fibreMap (c : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (c • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight fibreVector

theorem fibreMap_apply (c : ℝ) (a : EuclideanSpace ℝ (Fin 3)) :
    fibreMap c a = (c * a 0) • fibreVector :=
  rfl

/-- The component along the fibres of the right-invariant form. -/
def fibreForm (c : ℝ) :
    (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fun x => (fibreMap c).compContinuousAlternatingMap (rightForm x)

theorem fibreForm_rightFrame (c : ℝ) (x : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    fibreForm c x ![rightFrame x a] = (c * a 0) • fibreVector :=
  congrArg (fibreMap c) ((rightCoord x).apply_symm_apply a)

theorem isSmoothForm_fibreForm (c : ℝ) : Manifold.IsSmoothForm (𝓡 3) (fibreForm c) := fun x => by
  unfold fibreForm
  rw [Manifold.formInChartB_comp_continuousLinearMap]
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3)) _ _
    (Fin 1) (fibreMap c)).contDiff.comp_contDiffOn (isSmoothForm_rightForm x)

theorem extDeriv_fibreForm (c : ℝ) (x : S3) (a b : EuclideanSpace ℝ (Fin 3)) :
    Manifold.extDeriv (𝓡 3) (fibreForm c) x ![rightFrame x a, rightFrame x b] =
      (2 * c * (a.ofLp ⨯₃ b.ofLp) 0) • fibreVector := by
  have h := Manifold.extDeriv_comp_apply (fibreMap c)
    ((isSmoothForm_rightForm.contDiffWithinAt x).differentiableWithinAt (by simp))
  refine (congrArg (fun T => T ![rightFrame x a, rightFrame x b]) h).trans
    ((congrArg (fibreMap c) (extDeriv_rightForm x a b)).trans ?_)
  rw [fibreMap_apply]
  congr 1
  simp
  ring

/-- A rotation that keeps the axis of the fibres acts on the component along it by the same
sign. -/
theorem turn_apply_zero {γ : S3} {ε : ℝ}
    (h : turn γ (EuclideanSpace.single 0 1) = ε • EuclideanSpace.single 0 1)
    (a : EuclideanSpace ℝ (Fin 3)) : turn γ a 0 = ε * a 0 := by
  have h0 : ∀ b : EuclideanSpace ℝ (Fin 3), inner ℝ (EuclideanSpace.single 0 1) b = b 0 := fun b =>
    by simp [EuclideanSpace.inner_single_left]
  have h1 := (turnEquiv γ).inner_map_map (EuclideanSpace.single 0 1) a
  have h2 := (turnEquiv γ).inner_map_map (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  rw [turnEquiv_apply, turnEquiv_apply, h, inner_smul_left, h0, h0] at h1
  rw [turnEquiv_apply, h, inner_smul_left, inner_smul_right, h0] at h2
  simp at h1 h2
  rw [← h1, ← mul_assoc, h2, one_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP} {Γ : Subgroup S3}
  {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
  {J : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}

/-- The component along the fibres is equivariant if the holonomy turns the axis of the fibres as
the covering does. -/
theorem isEquivariantForm_fibreForm
    (hΓ : ∀ γ ∈ Γ, ∃ ε : ℝ, turn γ (EuclideanSpace.single 0 1) = ε • EuclideanSpace.single 0 1 ∧
      turn (ρ γ) (EuclideanSpace.single 0 1) = ε • EuclideanSpace.single 0 1) (c : ℝ) :
    IsEquivariantForm Γ ρ (fibreForm c) := by
  intro γ hγ x v
  obtain ⟨ε, h1, h2⟩ := hΓ γ hγ
  obtain ⟨a, ha⟩ := (rightFrame x).surjective (v 0)
  obtain rfl : v = ![rightFrame x a] := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact ha.symm
  rw [fibreForm_rightFrame]
  have h3 : (fun i => mfderiv (𝓡 3) (𝓡 3) (fun y => γ * y) x (![rightFrame x a] i)) =
      ![rightFrame (γ * x) (turn γ a)] := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact mfderiv_mul_left_rightFrame γ x a
  rw [h3, fibreForm_rightFrame, turn_apply_zero h1]
  have h4 : LieGroup.adjoint (𝓡 3) S3 (ρ γ) fibreVector = ε • fibreVector :=
    (adjoint_rightFrame (ρ γ) (EuclideanSpace.single 0 1)).trans
      ((congrArg (rightFrame (1 : S3)) h2).trans (map_smul (rightFrame (1 : S3)) _ _))
  refine Eq.trans ?_ (map_smul (LieGroup.adjoint (𝓡 3) S3 (ρ γ)) (c * a 0) fibreVector).symm
  refine Eq.trans ?_ ((congrArg ((c * a 0) • ·) h4).trans (smul_smul _ _ _)).symm
  congr 1
  ring

/-- **The difference of the contribution and the contribution without self-loops** of order one, for
a contraction with the bracket that is constant along the right-invariant frame. -/
theorem loopContribution_sub_looplessContribution_of_fibre (hd : IsDevelopment Θ Γ ρ π σ)
    (hΓ : ∀ γ ∈ Γ, ∃ ε : ℝ, turn γ (EuclideanSpace.single 0 1) = ε • EuclideanSpace.single 0 1 ∧
      turn (ρ γ) (EuclideanSpace.single 0 1) = ε • EuclideanSpace.single 0 1)
    {V : ℝ} (hV : ∀ (β : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ) (c : ℝ),
      Manifold.IsSmoothForm (𝓡 3) β → HasFrameValue π β c →
        Manifold.integral (𝓡 3) o β = c * V)
    {a r κ : ℝ} (ha : IsLoopContribution Θ g o bilin 1 a)
    (hr : IsLooplessContribution Θ g o bilin 1 r) (hL : IsPropagatorKernel Θ g o bilin L)
    (hJ : IsBracketContraction Θ bilin L J)
    (hJσ : ∀ x a b c, J (σ x) ![mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a),
      mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x b)] (rightFrame (1 : S3) c) =
        κ * (a.ofLp ⨯₃ b.ofLp) 0 * c 0) :
    a - r = κ ^ 2 / 16 * V := by
  have hα := isEquivariantForm_fibreForm hΓ (κ / 2)
  have hη := hd.isAdjointForm_descend hα (isSmoothForm_fibreForm _)
  have hj := isTwistedDeriv_twistedDeriv hη
  have hja := isAdjointForm_twistedDeriv hη
  have hηl := hd.liftForm_descend hα
  have hjl := hd.liftForm_twistedDeriv hη
  rw [hηl] at hjl
  set η := hd.descend (fibreForm (κ / 2)) with hηdef
  set j := twistedDeriv Θ η with hjdef
  have hB : ∀ c : EuclideanSpace ℝ (Fin 3), bilin fibreVector (rightFrame (1 : S3) c) = c 0 :=
    fun c => (bilin_rightFrame _ c).trans (by simp [EuclideanSpace.inner_single_left])
  have hff : ∀ s t : ℝ, bilin (s • fibreVector) (t • fibreVector) = s * t := fun s t => by
    have h : bilin fibreVector fibreVector = 1 :=
      (hB (EuclideanSpace.single 0 1)).trans (by simp)
    rw [map_smul, map_smul, LinearMap.smul_apply, h, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have hησ : ∀ x a, η (σ x) ![mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a)] =
      (κ / 2 * a 0) • fibreVector := fun x a => by
    rw [← fibreForm_rightFrame (κ / 2) x a, ← hηl]
    exact congrArg (η (σ x)) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  have hjσ : ∀ x a b, j (σ x) ![mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a),
      mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x b)] =
        (κ * (a.ofLp ⨯₃ b.ofLp) 0) • fibreVector := fun x a b => by
    have h := extDeriv_fibreForm (κ / 2) x a b
    rw [← hjl, mul_div_cancel₀ _ two_ne_zero] at h
    rw [← h]
    exact congrArg (j (σ x)) (funext fun i => by fin_cases i <;> rfl)
  have hjJ : ∀ p v w ξ, bilin (j p ![v, w]) ξ = J p ![v, w] ξ := by
    intro p v w ξ
    obtain ⟨x, b, rfl⟩ := hd.exists_smul_eq p
    have hvw : ∀ v : EuclideanSpace ℝ (Fin 3),
        ∃ a, mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a) = v := fun v =>
      ⟨(rightFrame x).symm ((hd.derivEquiv x).symm v),
        (congrArg (mfderiv (𝓡 3) (𝓡 3) π x) ((rightFrame x).apply_symm_apply _)).trans
          ((hd.derivEquiv x).apply_symm_apply v)⟩
    obtain ⟨a, ha⟩ := hvw v
    obtain ⟨a', ha'⟩ := hvw w
    obtain ⟨c, hc⟩ := (rightFrame (1 : S3)).surjective (LieGroup.adjoint (𝓡 3) S3 b ξ)
    have h1 : J (op b • σ x) ![v, w] ξ = κ * (a.ofLp ⨯₃ a'.ofLp) 0 * c 0 :=
      (bracketContraction_smul hL hJ b (σ x) v w ξ).trans
        ((congrArg (J (σ x) ![v, w]) hc.symm).trans
          ((congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 3) =>
            J (σ x) ![v, w] (rightFrame (1 : S3) c)) ha ha').symm.trans (hJσ x a a' c)))
    have h2 : j (σ x) ![v, w] = (κ * (a.ofLp ⨯₃ a'.ofLp) 0) • fibreVector :=
      (congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 3) => j (σ x) ![v, w]) ha ha').symm.trans
        (hjσ x a a')
    have h3 : ∀ y : EuclideanSpace ℝ (Fin 3), LieGroup.adjoint (𝓡 3) S3 b
        (LieGroup.adjoint (𝓡 3) S3 b⁻¹ y) = y := fun y => by
      refine (LieGroup.adjoint_mul_apply (𝓡 3) b b⁻¹ y).symm.trans ?_
      rw [mul_inv_cancel]
      exact adjointMap_one_apply (𝓡 3) y
    have h4 : j (op b • σ x) ![v, w] = LieGroup.adjoint (𝓡 3) S3 b⁻¹ (j (σ x) ![v, w]) :=
      hja.1 b (σ x) ![v, w]
    refine (congrArg (fun y => bilin y ξ) h4).trans (((hL.1.2.2 b _ ξ).symm.trans
      (congrArg₂ (fun y z => bilin y z) ((h3 _).trans h2) hc.symm)).trans ?_)
    rw [map_smul, h1]
    exact congrArg (κ * (a.ofLp ⨯₃ a'.ofLp) 0 * ·) (hB c)
  rw [loopContribution_sub_looplessContribution ha hr hL hJ hη hj hjJ, hV _ (κ ^ 2 / 2)]
  · ring
  · exact isSmoothForm_adjointPairing hL.1.2.2 hη hja
  · intro x
    rw [adjointPairing_eq hL.1.2.2 hη.1 hja.1 (hd.proj x)]
    refine (pairAt_one_two bilin (η (σ x)) (j (σ x)) _).trans ?_
    simp only [hησ, hjσ, hff]
    simp [cross_apply]
    ring

end StatementNotions.Berger

end
