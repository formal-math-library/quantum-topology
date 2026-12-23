/-
Monopoles in Coulomb gauge with bounded harmonic part have convergent subsequences.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.SplitFibrewise
import Canon.Lemmas.Manifold.HodgeDecomposition.SelfDualPairing
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.SpinorBound
import Canon.Lemmas.Manifold.SpincFour.Operator.InnerForms
import Canon.Lemmas.SeibergWitten.Four.Slice.Monopole

/-!
# Compactness on the slice

Let `A` be a connection and `(A + aₙ, φₙ)` monopoles for perturbations bounded with all their
derivatives, with `d*aₙ = 0` and bounded harmonic part of `aₙ`.  The spinors are bounded pointwise,
so `(d aₙ)⁺` is, and with it `aₙ` in square mean, because the symmetric operator of `A` is bounded
below orthogonally to its kernel.  The equation is split by the projection to the spinors, so a
subsequence converges in every order of the scale.

## Main results

* `Manifold.SpincStructureFour.DeterminantConnection.exists_bound_slicePoint`: the bound in square
  mean.
* `Manifold.SpincStructureFour.DeterminantConnection.exists_subseq_tendsto_embed_slicePoint`: the
  subsequence.
-/

open Module Set Filter Matrix MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix

noncomputable section

namespace DiracSystem.Readings.IsDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}

/-- Sections with readings bounded on compact sets are bounded in square mean. -/
theorem exists_norm_le_of_read_bound (h : X.IsDirac bas T a b) {α : Type*} {p : α → S}
    (hp : ∀ c K, IsCompact K → K ⊆ X.domain c →
      ∃ C, ∀ n, ∀ x ∈ K, ‖X.read c (p n) x‖ ≤ C) : ∃ C, ∀ n, ‖p n‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_norm_pow_le_of_read (m := 0) (p := p) fun c =>
    ⟨fun n => X.contDiffOn_read c _,
      isLocBdd_of_bound (fun n => (X.contDiffOn_read c _).continuousOn) (hp c)⟩
  exact ⟨C, fun n => by simpa using hC n⟩

/-- A section is bounded by its products with the kernel and by its image. -/
theorem exists_norm_le_add_of_inner_ker (h : X.IsDirac bas T a b) :
    ∃ m, 0 < m ∧ ∀ v R, 0 ≤ R → (∀ k, T k = 0 → |⟪v, k⟫| ≤ R * ‖k‖) →
      ‖v‖ ≤ ‖T v‖ / m + R := by
  obtain ⟨m, hm, hb⟩ :=
    h.solvableOperator.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  have : FiniteDimensional ℝ (LinearMap.ker T) := h.finiteDimensional_ker
  refine ⟨m, hm, fun v R hR hv => ?_⟩
  obtain ⟨k, hk, r, hr, rfl⟩ := (LinearMap.ker T).exists_add_mem_mem_orthogonal v
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · rw [le_div_iff₀ hm, mul_comm, map_add, LinearMap.mem_ker.1 hk, zero_add]
    simpa using hb r (by simpa using hr)
  · have h2 := (le_abs_self _).trans (hv k hk)
    rw [inner_add_left, real_inner_self_eq_norm_sq,
      Submodule.inner_left_of_mem_orthogonal hk hr, add_zero, sq] at h2
    rcases (norm_nonneg k).eq_or_lt with hk' | hk'
    · linarith
    · exact le_of_mul_le_mul_right h2 hk'

end DiracSystem.Readings.IsDirac

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The model of a spinor and a one-form, or of a spinor with a self-dual form and a number. -/
private abbrev F2 : Type := WithLp 2 (EuclideanSpace ℂ (Fin 2) × E4)

/-- The projection of a spinor and a form to the spinor. -/
def spinorPart : F2 →L[ℝ] F2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2)) E4).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℂ (Fin 2)) E4 ∘L
      WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) E4

/-- The value of the projection. -/
theorem spinorPart_apply (u : F2) : spinorPart u = WithLp.toLp 2 (u.fst, 0) :=
  rfl

/-- The projection to the spinor parts of the unknowns and of the equations. -/
def spinorProjection : WithLp 2 (F2 × F2) →L[ℝ] WithLp 2 (F2 × F2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F2 F2).symm.toContinuousLinearMap ∘L
    (spinorPart ∘L WithLp.fstL 2 ℝ F2 F2).prod (spinorPart ∘L WithLp.sndL 2 ℝ F2 F2)

/-- The value of the projection. -/
theorem spinorProjection_apply (u : WithLp 2 (F2 × F2)) :
    spinorProjection u = WithLp.toLp 2 (spinorPart u.fst, spinorPart u.snd) :=
  rfl

/-- The projection is symmetric. -/
theorem adjoint_spinorPart : ContinuousLinearMap.adjoint spinorPart = spinorPart := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_).symm
  simp [spinorPart_apply, WithLp.prod_inner_apply]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The projection commutes with the symbol of the operator. -/
theorem spinorPart_operatorSymbol (c : S.Cover) (i : Fin 4) (y : E4) :
    spinorPart ∘L S.operatorSymbol c i y = S.operatorSymbol c i y ∘L spinorPart := by
  refine ContinuousLinearMap.ext fun u => ?_
  simp [spinorPart_apply, operatorSymbol]

/-- The projection commutes with the symbol of the symmetric operator. -/
theorem spinorProjection_offDiagonalSymbol (c : S.Cover) (i : Fin 4) (y : E4)
    (u : WithLp 2 (F2 × F2)) :
    spinorProjection (DiracSystem.SectionCharts.offDiagonalSymbol S.operatorSymbol c i y u) =
      DiracSystem.SectionCharts.offDiagonalSymbol S.operatorSymbol c i y (spinorProjection u) := by
  have h := spinorPart_operatorSymbol c i y
  have h' : spinorPart ∘L ContinuousLinearMap.adjoint (S.operatorSymbol c i y) =
      ContinuousLinearMap.adjoint (S.operatorSymbol c i y) ∘L spinorPart := by
    have h2 := congrArg ContinuousLinearMap.adjoint h
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_spinorPart] at h2
    exact h2.symm
  have e1 : spinorPart (S.operatorSymbol c i y u.fst) =
      S.operatorSymbol c i y (spinorPart u.fst) := congrArg (fun f => f u.fst) h
  have e2 : spinorPart (ContinuousLinearMap.adjoint (S.operatorSymbol c i y) u.snd) =
      ContinuousLinearMap.adjoint (S.operatorSymbol c i y) (spinorPart u.snd) :=
    congrArg (fun f => f u.snd) h'
  simp [spinorProjection_apply, DiracSystem.SectionCharts.offDiagonalSymbol,
    DiracSystem.offDiagonal_apply, DiracSystem.SectionCharts.adjointSymbol, e1, e2]

/-- The coefficient of the quadratic term. -/
theorem fibreCoeff₂_quadAt_apply (c : S.Cover) (y : E4) (u v : WithLp 2 (F2 × F2)) :
    S.sliceCharts.fibreCoeff₂ S.quadAt c y u v = WithLp.toLp 2 (0, WithLp.toLp 2
      (S.minusCharts.coord c ((extChartAt (𝓡 4) c).symm y) ((Complex.I / 2) •
          (S.oneFormAction (S.indexAt ((extChartAt (𝓡 4) c).symm y).base)
            ((extChartAt (𝓡 4) c).symm y).base
            (S.oneFormCharts.vector c ((extChartAt (𝓡 4) c).symm y) u.fst.snd) *ᵥ
              S.plusCharts.vector c ((extChartAt (𝓡 4) c).symm y) v.fst.fst)),
        S.selfDualCharts.coord c ((extChartAt (𝓡 4) c).symm y)
          (-S.spinorTwoForm (S.indexAt ((extChartAt (𝓡 4) c).symm y).base)
            ((extChartAt (𝓡 4) c).symm y).base
            (S.plusCharts.vector c ((extChartAt (𝓡 4) c).symm y) u.fst.fst)
            (S.plusCharts.vector c ((extChartAt (𝓡 4) c).symm y) v.fst.fst), 0))) := by
  show WithLp.toLp 2 (WithLp.toLp 2 (S.plusCharts.coord c _ 0, S.oneFormCharts.coord c _ 0),
    WithLp.toLp 2 (_, _)) = _
  rw [map_zero, map_zero]
  rfl

/-- The quadratic term is split by the projection to the spinors. -/
theorem spinorProjection_fibreCoeff₂_quadAt (c : S.Cover) (y : E4) (v : WithLp 2 (F2 × F2)) :
    spinorProjection (S.sliceCharts.fibreCoeff₂ S.quadAt c y v v) =
        spinorProjection (S.sliceCharts.fibreCoeff₂ S.quadAt c y v (spinorProjection v)) ∧
      S.sliceCharts.fibreCoeff₂ S.quadAt c y v v -
          spinorProjection (S.sliceCharts.fibreCoeff₂ S.quadAt c y v v) =
        S.sliceCharts.fibreCoeff₂ S.quadAt c y (spinorProjection v) (spinorProjection v) -
          spinorProjection (S.sliceCharts.fibreCoeff₂ S.quadAt c y
            (spinorProjection v) (spinorProjection v)) := by
  simp only [fibreCoeff₂_quadAt_apply, spinorProjection_apply, spinorPart_apply]
  constructor <;> simp [← WithLp.toLp_sub]

namespace DeterminantConnection

variable [T2Space M] [CompactSpace M] (A : DeterminantConnection S)

/-- The one-form of a section of unknowns in the kernel is harmonic. -/
theorem sliceForm_mem_harmonicForms {k : S.sliceCharts.sections}
    (hk : A.sliceOperator k = 0) : S.sliceForm k ∈ harmonicForms g o 1 := by
  have ha := S.isSmoothForm_sliceForm k
  have h0 : A.sliceOperator (S.slicePoint (S.sliceSpinor k) ha) = 0 := by
    have h1 := A.fstGrading_sliceOperator (k - S.domainCharts.fstGrading S.codomainCharts k)
    have h2 := A.fstGrading_sliceOperator k
    rw [map_sub, hk, map_zero] at h2
    rw [zero_sub] at h2
    exact neg_eq_zero.1 h2.symm
  have hpt : ∀ x : M, selfDualPart g o (extDeriv (𝓡 4) (S.sliceForm k)) x = 0 ∧
      codifferentialOne g o (S.sliceForm k) x = 0 := fun x => by
    have h1 := A.sliceOperator_slicePoint (S.sliceSpinor k) ha (Refined.toBase.symm x)
    rw [h0] at h1
    exact Prod.ext_iff.1 (congrArg (fun r => r.2.2) h1.symm)
  have hd : extDeriv (𝓡 4) (S.sliceForm k) = 0 := by
    refine eq_zero_of_formInner_self (g := g) (o := o) ha.extDeriv ?_
    rw [← formInner_selfDualPart_extDeriv ha, show selfDualPart g o (extDeriv (𝓡 4)
      (S.sliceForm k)) = 0 from funext fun x => (hpt x).1, formInner_zero_left, mul_zero]
  have hc : codiff g o 0 (S.sliceForm k) = 0 := funext fun x =>
    ContinuousAlternatingMap.ext fun v => by
      rw [Subsingleton.elim v ![]]
      exact (hpt x).2
  exact ⟨ha, hd, extDeriv_hodgeStar_eq_zero hc⟩

/-- The inner product of a one-form with a section, as a point of the unknowns. -/
theorem inner_slicePoint_zero_left {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (k : S.sliceCharts.sections) :
    ⟪S.slicePoint 0 ha, k⟫ = formInner g o a (S.sliceForm k) := by
  refine Eq.trans ?_ (S.sectionInner_oneFormCharts ha (S.isSmoothForm_sliceForm k))
  show S.sliceCharts.sectionInner volume _ _ = _
  rw [S.domainCharts.sectionInner_prod S.codomainCharts volume rfl,
    S.plusCharts.sectionInner_prod S.oneFormCharts volume rfl]
  have hz : ∀ {W : S.Cover → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] {F : Type}
      [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (X : DiracSystem.SectionCharts (𝓡 4) S.Cover W F) (p : ∀ x, W x),
      X.sectionInner volume 0 p = 0 := fun X p => Finset.sum_eq_zero fun c _ => by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    show _ • (_ * ⟪X.coord _ _ 0, _⟫) = 0
    rw [map_zero, inner_zero_left, mul_zero, smul_zero]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hz S.plusCharts _) rfl)
    (hz S.codomainCharts _)).trans ?_
  rw [zero_add, add_zero]
  rfl

/-- The kernel sees only the harmonic part of a one-form. -/
theorem abs_inner_slicePoint_zero_left_le {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) {R : ℝ} (hR : 0 ≤ R)
    (haR : ∀ h ∈ harmonicForms g o 1, |formInner g o a h| ≤ R * Real.sqrt (formInner g o h h))
    {k : S.sliceCharts.sections} (hk : A.sliceOperator k = 0) :
    |⟪S.slicePoint 0 ha, k⟫| ≤ R * ‖k‖ := by
  have hh := A.sliceForm_mem_harmonicForms hk
  rw [inner_slicePoint_zero_left ha]
  refine (haR _ hh).trans (mul_le_mul_of_nonneg_left ?_ hR)
  rw [← inner_slicePoint_zero_left hh.1]
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  have e : ⟪S.slicePoint 0 hh.1, S.slicePoint 0 hh.1⟫ = ⟪S.slicePoint 0 hh.1, k⟫ := by
    rw [inner_slicePoint_zero_left hh.1, inner_slicePoint_zero_left hh.1, sliceForm_slicePoint]
  have h1 := real_inner_le_norm (S.slicePoint 0 hh.1) k
  rw [← e, real_inner_self_eq_norm_sq] at h1
  rw [← e, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (S.slicePoint 0 hh.1), norm_nonneg k]

variable {a : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
  (ha : ∀ n, IsSmoothForm (𝓡 4) (a n)) {φ : ℕ → S.plusSections}

omit [T2Space M] [CompactSpace M] in
/-- A bound on the spinor bounds its readings. -/
theorem norm_spinorProjection_reading_le {ψ : S.plusSections}
    {b : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hb : IsSmoothForm (𝓡 4) b) {B : ℝ}
    (hB : ∀ x, ∑ i, ‖ψ.1 x i‖ ^ 2 ≤ B) (c : S.Cover) {y : E4}
    (hy : y ∈ (extChartAt (𝓡 4) c).target) :
    ‖spinorProjection (S.sliceCharts.reading c (S.slicePoint ψ hb).1 y)‖ ≤ Real.sqrt B := by
  have hx := (extChartAt (𝓡 4) c).map_target hy
  set x := (extChartAt (𝓡 4) c).symm y
  refine Real.le_sqrt_of_sq_le ?_
  simp only [spinorProjection_apply, spinorPart_apply, WithLp.prod_norm_sq_eq_of_L2]
  show ‖(WithLp.toLp 2 (S.plusCoord (S.indexAt c.base) ψ.1 x.base) :
      EuclideanSpace ℂ (Fin 2))‖ ^ 2 + ‖(0 : E4)‖ ^ 2 +
    (‖(S.minusCharts.coord c x) 0‖ ^ 2 + ‖(0 : E4)‖ ^ 2) ≤ B
  rw [map_zero, norm_zero, norm_zero, EuclideanSpace.norm_sq_eq]
  simp only [zero_pow (two_ne_zero), add_zero]
  exact (sum_norm_sq_plusCoord (Cover.mem_baseSet hx) ψ.1).trans_le (hB x.base)

omit [T2Space M] [CompactSpace M] in
/-- The reading of a spinor alone is in the projection. -/
theorem norm_reading_slicePoint_spinor_le {ψ : S.plusSections} {B : ℝ}
    (hB : ∀ x, ∑ i, ‖ψ.1 x i‖ ^ 2 ≤ B) (c : S.Cover) {y : E4}
    (hy : y ∈ (extChartAt (𝓡 4) c).target) :
    ‖S.sliceCharts.reading c (S.slicePoint ψ isSmoothForm_zero).1 y‖ ≤ Real.sqrt B := by
  have e : spinorProjection (S.sliceCharts.reading c (S.slicePoint ψ isSmoothForm_zero).1 y) =
      S.sliceCharts.reading c (S.slicePoint ψ isSmoothForm_zero).1 y := by
    rw [spinorProjection_apply, spinorPart_apply, spinorPart_apply]
    show WithLp.toLp 2 (WithLp.toLp 2 (_, 0), WithLp.toLp 2 (_, 0)) =
      WithLp.toLp 2 (WithLp.toLp 2 (_, S.oneFormCharts.coord _ _ 0),
        WithLp.toLp 2 (_, S.selfDualCharts.coord _ _ 0))
    rw [map_zero, map_zero]
    rfl
  rw [← e]
  exact norm_spinorProjection_reading_le isSmoothForm_zero hB c hy

include A in
/-- The quadratic terms of bounded spinors are bounded. -/
theorem exists_norm_sliceQuad_le {B : ℝ} (hφ : ∀ n x, ∑ i, ‖(φ n).1 x i‖ ^ 2 ≤ B) :
    ∃ C, ∀ n, ‖A.sliceQuad (S.slicePoint (φ n) isSmoothForm_zero)
      (S.slicePoint (φ n) isSmoothForm_zero)‖ ≤ C :=
  S.sliceCharts.exists_norm_apply₂_le_of_reading_bound volume A.isDirac_sliceOperator A.sliceQuad
    S.quadAt A.sliceQuad_apply (R := Real.sqrt B)
    fun c n _ hy => norm_reading_slicePoint_spinor_le (hφ n) (c : S.Cover) hy

include A in
/-- The operator on the one-form of a zero. -/
theorem sliceOperator_slicePoint_zero {ψ : S.plusSections}
    {b : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (hb : IsSmoothForm (𝓡 4) b)
    {ζ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hζ : IsSmoothForm (𝓡 4) ζ)
    (hsd : IsSelfDual g o ζ)
    (heq : selfDualPart g o (extDeriv (𝓡 4) b) - S.spinorTwoFormField ψ.1 ψ.1 + ζ = 0)
    (hco : codifferentialOne g o b = 0) :
    A.sliceOperator (S.slicePoint 0 hb) =
      -A.sliceQuad (S.slicePoint ψ isSmoothForm_zero) (S.slicePoint ψ isSmoothForm_zero) -
        S.sliceValue 0 hζ hsd := by
  refine Subtype.ext <| funext fun x => ?_
  have h1 := congrFun heq x.base
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1
  show (A.sliceOperator (S.slicePoint 0 hb)).1 x =
    -(A.sliceQuad (S.slicePoint ψ isSmoothForm_zero) (S.slicePoint ψ isSmoothForm_zero)).1 x -
      (((0, 0), (0, (ζ x.base, 0))) : S.SliceFibre x)
  rw [A.sliceOperator_slicePoint, congrFun hco x.base, A.sliceQuad_apply,
    show selfDualPart g o (extDeriv (𝓡 4) b) x.base =
      S.spinorTwoFormField ψ.1 ψ.1 x.base - ζ x.base from
        eq_sub_of_add_eq (eq_of_sub_eq_zero (by rw [← h1]; abel))]
  show (((0, 0), ((A.diracPlus 0).1 x.base, (_, 0))) : S.SliceFibre x) =
    -((0, 0), ((Complex.I / 2) • (S.oneFormAction (S.indexAt x.base) x.base 0 *ᵥ ψ.1 x.base),
      (-_, 0))) - ((0, 0), (0, (ζ x.base, 0)))
  simp [oneFormAction, spinorTwoFormField, Prod.ext_iff]
  rfl

include A in
/-- **The bound in square mean.**  Monopoles on the slice with bounded spinors, perturbations and
harmonic parts are bounded. -/
theorem exists_bound_slicePoint {B R : ℝ} (hR : 0 ≤ R)
    (hφ : ∀ n x, ∑ i, ‖(φ n).1 x i‖ ^ 2 ≤ B)
    (haR : ∀ n, ∀ h ∈ harmonicForms g o 1,
      |formInner g o (a n) h| ≤ R * Real.sqrt (formInner g o h h))
    {ξ : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hξ : ∀ n, IsSmoothForm (𝓡 4) (ξ n)) (hsd : ∀ n, IsSelfDual g o (ξ n))
    (hξb : ∃ C, ∀ n, ‖S.sliceValue 0 (hξ n) (hsd n)‖ ≤ C)
    (heq : ∀ n, selfDualPart g o (extDeriv (𝓡 4) (a n)) -
      S.spinorTwoFormField (φ n).1 (φ n).1 + ξ n = 0)
    (hco : ∀ n, codifferentialOne g o (a n) = 0) :
    ∃ C, ∀ n, ‖S.slicePoint (φ n) (ha n)‖ ≤ C := by
  obtain ⟨Cs, hCs⟩ := A.isDirac_sliceOperator.exists_norm_le_of_read_bound
    (p := fun n => S.slicePoint (φ n) isSmoothForm_zero) fun c K _ hK =>
      ⟨Real.sqrt B, fun n y hy => norm_reading_slicePoint_spinor_le (hφ n) _ (hK hy)⟩
  obtain ⟨Cx, hCx⟩ := hξb
  obtain ⟨Cq, hCq⟩ := A.exists_norm_sliceQuad_le hφ
  obtain ⟨m, hm, hb⟩ := A.isDirac_sliceOperator.exists_norm_le_add_of_inner_ker
  refine ⟨Cs + ((Cq + Cx) / m + R), fun n => ?_⟩
  have hsum : S.slicePoint (φ n) (ha n) =
      S.slicePoint (φ n) isSmoothForm_zero + S.slicePoint 0 (ha n) :=
    Subtype.ext <| funext fun x => by
      show ((((φ n).1 x.base, a n x.base), (0, (0, 0))) : S.SliceFibre x) =
        (((φ n).1 x.base + 0, 0 + a n x.base), (0 + 0, (0 + 0, 0 + 0)))
      simp
  rw [hsum]
  refine (norm_add_le _ _).trans (add_le_add (hCs n) ?_)
  refine (hb _ R hR fun k hk => A.abs_inner_slicePoint_zero_left_le (ha n) hR (haR n) hk).trans
    (add_le_add (div_le_div_of_nonneg_right ?_ hm.le) le_rfl)
  rw [A.sliceOperator_slicePoint_zero (ha n) (hξ n) (hsd n) (heq n) (hco n)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hCx n))
  rw [norm_neg]
  exact hCq n

set_option maxHeartbeats 400000 in -- the instance of the general theorem on nested sums
/-- **Compactness on the slice.**  Monopoles `(A + aₙ, φₙ)` in Coulomb gauge with bounded spinors
and harmonic parts, for perturbations bounded in every order, have a subsequence converging in
every order. -/
theorem exists_subseq_tendsto_embed_slicePoint {B R : ℝ} (hR : 0 ≤ R)
    (hφ : ∀ n x, ∑ i, ‖(φ n).1 x i‖ ^ 2 ≤ B)
    (haR : ∀ n, ∀ h ∈ harmonicForms g o 1,
      |formInner g o (a n) h| ≤ R * Real.sqrt (formInner g o h h))
    {ξ : ℕ → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hξ : ∀ n, IsSmoothForm (𝓡 4) (ξ n)) (hsd : ∀ n, IsSelfDual g o (ξ n))
    (hξb : ∀ m, ∃ C, ∀ n,
      ‖(A.solvable_sliceOperator.shiftEquiv ^ m) (S.sliceValue 0 (hξ n) (hsd n))‖ ≤ C)
    (hzero : ∀ n, A.sliceOperator (S.slicePoint (φ n) (ha n)) +
      A.sliceQuad (S.slicePoint (φ n) (ha n)) (S.slicePoint (φ n) (ha n)) +
        S.sliceValue 0 (hξ n) (hsd n) = 0) :
    ∃ (ψ : ℕ → ℕ) (q : S.sliceCharts.sections), StrictMono ψ ∧ ∀ m, Tendsto
      (fun n => A.solvable_sliceOperator.embed m (S.slicePoint (φ (ψ n)) (ha (ψ n)))) atTop
      (𝓝 (A.solvable_sliceOperator.embed m q)) := by
  have hz := fun n => (A.sliceEquation_eq_zero_iff (hξ n) (hsd n) (φ n) (ha n)).1 (hzero n)
  have hb := A.exists_bound_slicePoint ha hR hφ haR hξ hsd (by simpa using hξb 0)
    (fun n => (hz n).2.1) fun n => (hz n).2.2
  have hP : ∀ v : WithLp 2 (F2 × F2), spinorProjection (spinorProjection v) = spinorProjection v :=
    fun v => by simp [spinorProjection_apply, spinorPart_apply]
  have hPp : ∀ (c : DiracSystem.SectionCharts.chartIndex (𝓡 4) S.Cover) (K : Set E4),
      IsCompact K → K ⊆ (extChartAt (𝓡 4) (c : S.Cover)).target → ∃ C, ∀ n, ∀ y ∈ K,
        ‖spinorProjection (S.sliceCharts.reading (c : S.Cover)
          (S.slicePoint (φ n) (ha n)).1 y)‖ ≤ C := fun c K _ hK =>
    ⟨Real.sqrt B, fun n y hy =>
      norm_spinorProjection_reading_le (ha n) (hφ n) (c : S.Cover) (hK hy)⟩
  obtain ⟨ψ, q, hψ, hq⟩ :=
    S.sliceCharts.exists_subseq_tendsto_embed_of_fibrewise volume finrank_euclideanSpace_fin
    A.isDirac_sliceOperator A.sliceQuad S.quadAt A.sliceQuad_apply spinorProjection hP
    (fun c i y _ v => spinorProjection_offDiagonalSymbol (c : S.Cover) i y v)
    (fun c y _ v => spinorProjection_fibreCoeff₂_quadAt (c : S.Cover) y v) hb hPp hξb hzero
  exact ⟨ψ, q, hψ, hq⟩

end DeterminantConnection

end Manifold.SpincStructureFour
