/-
The difference of the Chern-Weil forms of two connections is exact.
-/
import Canon.Lemmas.Manifold.ChernWeil.Closed
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear

/-!
# The Chern-Weil classes do not depend on the connection

Two connections `∇₀` and `∇₁` on a bundle over `M` are joined by the connections
`(1 - t) ∇₀ + t ∇₁`.  Together these make up a two-form on `M × ℝ` with values in the endomorphisms.
The value of an invariant polynomial at it is a closed form, whose slices at the times `0` and `1`
are the Chern-Weil forms of the two connections.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology IsMulCommutative

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernWeil

section Matrix

variable {𝕂 E ι : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype ι] (θ₀ θ₁ : ι → ι → E → E →L[ℝ] 𝕂)

/-- The matrix of one-forms `(1 - t) θ₀ + t θ₁` on the product with the line. -/
def mixedMatrix (i j : ι) (z : E × ℝ) : E × ℝ →L[ℝ] 𝕂 :=
  ((1 - z.2) • θ₀ i j z.1 + z.2 • θ₁ i j z.1).comp (ContinuousLinearMap.fst ℝ E ℝ)

variable {θ₀ θ₁} {N : Set E}

omit [Fintype ι] in
/-- The matrix is smooth. -/
theorem contDiffOn_mixedMatrix (h₀ : ∀ i j, ContDiffOn ℝ ∞ (θ₀ i j) N)
    (h₁ : ∀ i j, ContDiffOn ℝ ∞ (θ₁ i j) N) (i j : ι) :
    ContDiffOn ℝ ∞ (mixedMatrix θ₀ θ₁ i j) (N ×ˢ univ) := by
  have h : ∀ {θ : E → E →L[ℝ] 𝕂}, ContDiffOn ℝ ∞ θ N →
      ContDiffOn ℝ ∞ (fun z : E × ℝ => θ z.1) (N ×ˢ univ) := fun hθ =>
    hθ.comp contDiff_fst.contDiffOn fun z hz => hz.1
  exact (((contDiff_const.sub contDiff_snd).contDiffOn.smul (h (h₀ i j))).add
    (contDiff_snd.contDiffOn.smul (h (h₁ i j)))).clm_comp contDiffOn_const

/-- The curvature of the matrix. -/
theorem curvatureEntry_mixedMatrix {y : E} (h₀ : ∀ i j, DifferentiableAt ℝ (θ₀ i j) y)
    (h₁ : ∀ i j, DifferentiableAt ℝ (θ₁ i j) y) (ij : ι × ι) (t : ℝ) (v w : E × ℝ) :
    curvatureEntry (mixedMatrix θ₀ θ₁) ij (y, t) v w =
      curvatureEntry (fun i j y => (1 - t) • θ₀ i j y + t • θ₁ i j y) ij y v.1 w.1 +
        v.2 • (θ₁ ij.1 ij.2 y w.1 - θ₀ ij.1 ij.2 y w.1) := by
  have hs : HasFDerivAt (fun z : E × ℝ => z.2) (ContinuousLinearMap.snd ℝ E ℝ) (y, t) :=
    hasFDerivAt_snd
  have hθ : ∀ {θ : E → E →L[ℝ] 𝕂}, DifferentiableAt ℝ θ y → HasFDerivAt (fun z : E × ℝ => θ z.1)
      ((fderiv ℝ θ y).comp (ContinuousLinearMap.fst ℝ E ℝ)) (y, t) := fun h =>
    HasFDerivAt.comp (g := _) (y, t) h.hasFDerivAt hasFDerivAt_fst
  have h := ((((hasFDerivAt_const (1 : ℝ) ((y, t) : E × ℝ)).fun_sub hs).fun_smul
    (hθ (h₀ ij.1 ij.2))).fun_add (hs.fun_smul (hθ (h₁ ij.1 ij.2))))
  let R := (ContinuousLinearMap.compL ℝ (E × ℝ) E 𝕂).flip (ContinuousLinearMap.fst ℝ E ℝ)
  have h2 : HasFDerivAt (mixedMatrix θ₀ θ₁ ij.1 ij.2) _ (y, t) :=
    R.hasFDerivAt.comp (y, t) h
  have h3 : HasFDerivAt (fun y => (1 - t) • θ₀ ij.1 ij.2 y + t • θ₁ ij.1 ij.2 y) _ y :=
    ((h₀ ij.1 ij.2).hasFDerivAt.fun_const_smul (1 - t)).fun_add
      ((h₁ ij.1 ij.2).hasFDerivAt.fun_const_smul t)
  simp only [curvatureEntry, h2.fderiv, h3.fderiv]
  simp [R, mixedMatrix, smul_sub]
  abel

end Matrix

variable {𝕂 : Type*} [NontriviallyNormedField 𝕂] [NormedAlgebra ℝ 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕂 F] [IsScalarTower ℝ 𝕂 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕂 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕂 F V]
  [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul 𝕂 (V x)] [∀ x, IsScalarTower ℝ 𝕂 (V x)]

section Mixed

variable (cov₀ cov₁ : CovariantDerivative I F V)

/-- The connection `(1 - t) ∇₀ + t ∇₁`. -/
def mixedConnection (t : ℝ) : CovariantDerivative I F V :=
  cov₁.affineCombination cov₀ fun _ => t

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] in
/-- The covariant derivatives of the connection. -/
theorem mixedConnection_apply (t : ℝ) (σ : (x : M) → V x) (x : M) (v : TangentSpace I x) :
    mixedConnection cov₀ cov₁ t σ x v = (1 - t) • cov₀ σ x v + t • cov₁ σ x v := by
  rw [add_comm]
  rfl

variable {cov₀ cov₁}

omit [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ F V I] in
/-- The connection is smooth. -/
theorem contMDiff_mixedConnection (h₀ : CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞)
    (h₁ : CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞) (t : ℝ) :
    CovariantDerivative.ContMDiffCovariantDerivative (mixedConnection cov₀ cov₁ t) ∞ :=
  .affineCombination cov₁ cov₀ contMDiff_const h₁ h₀

omit [NormedSpace 𝕂 F] [IsScalarTower ℝ 𝕂 F] [VectorBundle 𝕂 F V]
  [∀ (x : M), ContinuousSMul 𝕂 (V x)] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] in
/-- The connection satisfies the Leibniz rule. -/
theorem HasLeibniz.mixedConnection (h₀ : HasLeibniz 𝕂 cov₀) (h₁ : HasLeibniz 𝕂 cov₁) (t : ℝ) :
    HasLeibniz 𝕂 (mixedConnection cov₀ cov₁ t) := fun hσ hf v => by
  rw [mixedConnection_apply, mixedConnection_apply, h₀ hσ hf, h₁ hσ hf]
  simp only [← algebraMap_smul 𝕂 (1 - t), ← algebraMap_smul 𝕂 t, map_sub, map_one]
  module

omit [VectorBundle 𝕂 F V] [∀ (x : M), ContinuousSMul 𝕂 (V x)]
  [∀ (x : M), IsScalarTower ℝ 𝕂 (V x)] in
omit [(x : M) → Module 𝕂 (V x)] [ContMDiffVectorBundle ∞ F V I] in
/-- The matrix of the connection. -/
theorem connectionMatrix_mixedConnection {ι : Type*} (tr : Trivialization F (π F V))
    [MemTrivializationAtlas tr] (b : Basis ι 𝕂 F) (x₀ : M) (t : ℝ) (i j : ι) (y : E) :
    connectionMatrix (ChernWeil.mixedConnection cov₀ cov₁ t) tr b x₀ i j y =
      (1 - t) • connectionMatrix cov₀ tr b x₀ i j y + t • connectionMatrix cov₁ tr b x₀ i j y := by
  ext v
  let f : V ((extChartAt I x₀).symm y) →ₗ[ℝ] 𝕂 :=
    (b.coord j).restrictScalars ℝ ∘ₗ tr.linearMapAt ℝ ((extChartAt I x₀).symm y)
  change f (ChernWeil.mixedConnection cov₀ cov₁ t _ _ _) =
    (1 - t) • f (cov₀ _ _ _) + t • f (cov₁ _ _ _)
  rw [mixedConnection_apply, map_add, map_smul, map_smul]

variable [T2Space M] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [∀ (x : M), ContinuousSMul 𝕂 (V x)]
  [∀ (x : M), IsScalarTower ℝ 𝕂 (V x)] [T2Space M] in
/-- The difference of two connections is a one-form with values in the endomorphisms. -/
theorem exists_difference (h₀ : HasLeibniz 𝕂 cov₀) (h₁ : HasLeibniz 𝕂 cov₁) :
    ∃ D : (x : M) → TangentSpace I x → V x →ₗ[𝕂] V x,
      (∀ x v z, D x v z = cov₁.difference cov₀ x z v) ∧ ∀ x (σ : (x : M) → V x),
        MDiffAt (T% σ) x → ∀ v, D x v (σ x) = cov₁ σ x v - cov₀ σ x v := by
  have hd : ∀ x (σ : (x : M) → V x), MDiffAt (T% σ) x → ∀ v,
      cov₁.difference cov₀ x (σ x) v = cov₁ σ x v - cov₀ σ x v := fun x σ hσ v => by
    have h := cov₁.isCovariantDerivativeOnUniv.difference_apply cov₀.isCovariantDerivativeOnUniv
      (mem_univ x) hσ
    exact congrArg (fun L => L v) h
  refine ⟨fun x v => ⟨⟨fun z => cov₁.difference cov₀ x z v, fun z z' => ?_⟩, fun c z => ?_⟩,
    fun _ _ _ => rfl, hd⟩
  · rw [map_add]
    rfl
  · obtain ⟨a, ha, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I F z
    have hσ : MDiffAt (T% (FiberBundle.extend F z)) x :=
      (hs.contMDiffAt ha).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt I 𝓘(ℝ, 𝕂) (fun _ : M => c) x := mdifferentiableAt_const
    have h2 := hd x ((fun _ => c) • FiberBundle.extend F z) (mdifferentiableAt_smul_section hc hσ) v
    have h3 := hd x _ hσ v
    have h4 : mvfderiv I (fun _ : M => c) x v = 0 := by
      rw [mvfderiv_const]
      rfl
    rw [h₀ hσ hc, h₁ hσ hc, h4] at h2
    simp only [Pi.smul_apply', FiberBundle.extend_apply_self, zero_smul, add_zero,
      ← smul_sub] at h2 h3
    rw [← h3] at h2
    exact h2

end Mixed

/-- The form `B (v, w) + a f w - b f v` of two vectors `(v, a)` and `(w, b)`. -/
def cylinderForm {T : Type*} [AddCommGroup T] [Module ℝ T] (B : T →ₗ[ℝ] T →ₗ[ℝ] 𝕂)
    (f : T →ₗ[ℝ] 𝕂) : T × ℝ →ₗ[ℝ] T × ℝ →ₗ[ℝ] 𝕂 :=
  LinearMap.mk₂ ℝ (fun v w => B v.1 w.1 + (v.2 • f w.1 - w.2 • f v.1))
    (fun v v' w => by simp [add_smul]; abel) (fun r v w => by simp [smul_sub, smul_smul, mul_comm])
    (fun v w w' => by simp [add_smul]; abel) (fun r v w => by simp [smul_sub, smul_smul, mul_comm])

/-- An alternating form on a space of finite dimension is continuous. -/
theorem exists_continuousAlternatingMap {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {q : ℕ} (f : T [⋀^Fin q]→ₗ[ℝ] 𝕂) :
    ∃ a : T [⋀^Fin q]→L[ℝ] 𝕂, ∀ v, a v = f v := by
  classical
  let b := finBasis ℝ T
  have h : ⇑f = fun m => ∑ r : Fin q → Fin (finrank ℝ T),
      (∏ i, b.equivFunL (m i) (r i)) • f fun i => b (r i) := by
    funext m
    conv_lhs => rw [show m = fun i => ∑ j, b.equivFunL (m i) j • b j from
      funext fun i => (b.sum_repr (m i)).symm]
    change f.toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => f.toMultilinearMap.map_smul_univ _ _
  refine ⟨⟨⟨f.toMultilinearMap, ?_⟩, f.map_eq_zero_of_eq'⟩, fun v => rfl⟩
  change Continuous ⇑f
  rw [h]
  fun_prop

/-- The values of a polynomial at elements of even degree are those of a form. -/
theorem exists_polynomialForm {T σ : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (P : MvPolynomial σ 𝕂)
    (W : σ → CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂))) (q : ℕ) :
    ∃ a : T [⋀^Fin q]→L[ℝ] 𝕂, ∀ v, a v = polynomialValue P W v := by
  obtain ⟨a, ha⟩ := exists_continuousAlternatingMap (alternatingValue q (MvPolynomial.aeval W P :
    CliffordAlgebra.even (0 : QuadraticForm 𝕂 (T →ₗ[ℝ] 𝕂))).1)
  refine ⟨a, fun v => ?_⟩
  rw [ha, alternatingValue_apply]
  rfl

variable {cov₀ cov₁ : CovariantDerivative I F V} [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ 𝕂] {ι : Type*} [Fintype ι] {P : MvPolynomial (ι × ι) 𝕂}

/-- The forms of the connections `(1 - t) ∇₀ + t ∇₁` are the slices of a closed form. -/
theorem exists_closed_interpolation [FiniteDimensional ℝ F] (hP : Matrix.IsInvariantPolynomial P)
    (hL₀ : HasLeibniz 𝕂 cov₀) (hL₁ : HasLeibniz 𝕂 cov₁)
    (h₀ : CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞)
    (h₁ : CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞)
    {K : ℝ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[𝕂] V x)}
    (hK : ∀ t, IsCurvature (mixedConnection cov₀ cov₁ t) (K t))
    (s : ∀ x, Basis ι 𝕂 (V x)) (r : ℕ) :
    ∃ Ξ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin r]→L[ℝ] 𝕂,
      Manifold.IsSmoothForm (I.prod 𝓘(ℝ)) Ξ ∧ Manifold.extDeriv (I.prod 𝓘(ℝ)) Ξ = 0 ∧
        ∀ t x (e : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) v,
          Ξ (x, t) (fun i => ((v i, 0) : E × ℝ)) = chernWeilValue P e (s x) (K t x) v := by
  obtain ⟨D, hD, hD'⟩ := exists_difference hL₀ hL₁
  let β : (x : M) → ℝ → ι × ι → E × ℝ →ₗ[ℝ] E × ℝ →ₗ[ℝ] 𝕂 := fun x t ij =>
    cylinderForm (bilinearForm (K t x) (entryMap (s x) ij.1 ij.2))
      (((s x).coord ij.2).restrictScalars ℝ ∘ₗ (cov₁.difference cov₀ x (s x ij.1)).toLinearMap)
  let e := finBasis ℝ (E × ℝ)
  have hex : ∀ p : M × ℝ, ∃ a : (E × ℝ) [⋀^Fin r]→L[ℝ] 𝕂, ∀ v, a v = polynomialValue P
      (fun ij => twoFormElement e fun v w => 2⁻¹ * β p.1 p.2 ij v w) v := fun p =>
    exists_polynomialForm P _ r
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin r]→L[ℝ] 𝕂,
      ∀ p (v : Fin r → E × ℝ), Ξ p v = polynomialValue P
        (fun ij => twoFormElement e fun v w => 2⁻¹ * β p.1 p.2 ij v w) v := Classical.skolem.1 hex
  have hβ : ∀ x t i j (v w : E × ℝ), β x t (i, j) v w = (s x).repr
      (K t x ![v.1, w.1] (s x i) + (v.2 • D x w.1 (s x i) - w.2 • D x v.1 (s x i))) j := by
    intro x t i j v w
    let f : V x →ₗ[ℝ] 𝕂 := ((s x).coord j).restrictScalars ℝ
    have hDe : ∀ (v : E) z, D x v z = cov₁.difference cov₀ x z v := hD x
    change f (K t x ![v.1, w.1] (s x i)) + (v.2 • f (cov₁.difference cov₀ x (s x i) w.1) -
      w.2 • f (cov₁.difference cov₀ x (s x i) v.1)) = f _
    rw [map_add, map_sub, map_smul, map_smul, hDe, hDe]
  have hlocal : Manifold.IsSmoothForm (I.prod 𝓘(ℝ)) Ξ ∧ Manifold.extDeriv (I.prod 𝓘(ℝ)) Ξ = 0 := by
    refine isSmoothForm_and_extDeriv_eq_zero_of_local hP ?_
    rintro ⟨x₀, t₀⟩ ⟨y, t⟩ hy
    have hy' : y ∈ (extChartAt I x₀).target := by
      rw [Manifold.extChartAt_cylinder_target] at hy
      exact hy.1
    let q := (extChartAt I x₀).symm y
    let tr := trivializationAt F V q
    have hq : q ∈ tr.baseSet := mem_baseSet_trivializationAt F V q
    let b : Basis ι 𝕂 F := (s q).map (tr.linearEquivAt 𝕂 q hq)
    refine ⟨frameDomain tr x₀ I ×ˢ univ, mixedMatrix (connectionMatrix cov₀ tr b x₀)
      (connectionMatrix cov₁ tr b x₀), (isOpen_frameDomain tr x₀).prod isOpen_univ,
      ⟨⟨hy', hq⟩, mem_univ _⟩, contDiffOn_mixedMatrix (contDiffOn_connectionMatrix cov₀ tr b x₀ h₀)
        (contDiffOn_connectionMatrix cov₁ tr b x₀ h₁), ?_⟩
    rintro ⟨z, t⟩ ⟨hz, -⟩ v
    let p := (extChartAt I x₀).symm z
    have hp : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz.1
    have hsymm : (extChartAt (I.prod 𝓘(ℝ)) (x₀, t₀)).symm (z, t) = (p, t) := by
      rw [Manifold.extChartAt_cylinder]
      rfl
    let g : E × ℝ →ₗ[ℝ] E × ℝ := (tangentCoordChange I x₀ p p).toLinearMap.prodMap LinearMap.id
    have h1 : Manifold.formInChartB (I.prod 𝓘(ℝ)) (x₀, t₀) Ξ (z, t) v = Ξ (p, t) (g ∘ v) := by
      rw [Manifold.formInChartB, hsymm]
      exact congrArg (Ξ (p, t)) (funext fun i =>
        Manifold.tangentCoordChange_cylinder hp t₀ t (v i))
    refine (h1.trans (hΞ (p, t) _)).trans (polynomialValue_endomorphisms hP g e
      (finBasis ℝ (E × ℝ)) (s p) (frameBasis tr b hz.2)
      (B := fun v w => (K t p ![v.1, w.1]).toLinearMap + (v.2 • D p w.1 - w.2 • D p v.1))
      (β := β p t) (fun i j v w => hβ p t i j v w) (Ω := fun ij => curvatureEntry
        (mixedMatrix (connectionMatrix cov₀ tr b x₀) (connectionMatrix cov₁ tr b x₀)) ij (z, t))
      (fun i j v w => ?_) v)
    have hd : ∀ {cov : CovariantDerivative I F V},
        CovariantDerivative.ContMDiffCovariantDerivative cov ∞ → ∀ i j,
          DifferentiableAt ℝ (connectionMatrix cov tr b x₀ i j) z := fun hc i j =>
      ((contDiffOn_connectionMatrix _ tr b x₀ hc i j).contDiffAt
        ((isOpen_frameDomain tr x₀).mem_nhds hz)).differentiableAt (by simp)
    have hm : (fun i j y => (1 - t) • connectionMatrix cov₀ tr b x₀ i j y +
        t • connectionMatrix cov₁ tr b x₀ i j y) =
          connectionMatrix (mixedConnection cov₀ cov₁ t) tr b x₀ :=
      funext fun i => funext fun j => funext fun y =>
        (connectionMatrix_mixedConnection tr b x₀ t i j y).symm
    have hk := repr_apply_frameSection (hL₀.mixedConnection hL₁ t)
      (contMDiff_mixedConnection h₀ h₁ t) (hK t) tr b hp hz.2 i j v.1 w.1
    rw [(extChartAt I x₀).right_inv hz.1] at hk
    have hσ : MDiffAt (T% (frameSection tr b i)) p :=
      ((contMDiffOn_frameSection tr b i).contMDiffAt (tr.open_baseSet.mem_nhds hz.2)
        ).mdifferentiableAt (by simp)
    have hdiff : ∀ u : E, (frameBasis tr b hz.2).repr
        (D p (chartField I x₀ u p) (frameBasis tr b hz.2 i)) j =
          connectionMatrix cov₁ tr b x₀ i j z u - connectionMatrix cov₀ tr b x₀ i j z u := by
      intro u
      rw [frameBasis_apply, hD' p _ hσ, map_sub]
      exact congrArg₂ (· - ·) (connectionForm_apply cov₁ tr b x₀ i j hz.2 u).symm
        (connectionForm_apply cov₀ tr b x₀ i j hz.2 u).symm
    let f : V p →ₗ[ℝ] 𝕂 := ((frameBasis tr b hz.2).coord j).restrictScalars ℝ
    change f (K t p ![chartField I x₀ v.1 p, chartField I x₀ w.1 p] (frameBasis tr b hz.2 i) +
      (v.2 • D p (chartField I x₀ w.1 p) (frameBasis tr b hz.2 i) -
        w.2 • D p (chartField I x₀ v.1 p) (frameBasis tr b hz.2 i))) = _
    rw [map_add, map_sub, map_smul, map_smul, curvatureEntry_mixedMatrix (hd h₀) (hd h₁),
      curvatureEntry_mixedMatrix (hd h₀) (hd h₁), hm]
    refine (congrArg₂ (· + ·) hk (congrArg₂ (· - ·) (congrArg (v.2 • ·) (hdiff w.1))
      (congrArg (w.2 • ·) (hdiff v.1)))).trans ?_
    abel
  refine ⟨Ξ, hlocal.1, hlocal.2, fun t x e' v => ?_⟩
  refine (hΞ (x, t) _).trans ((polynomialValue_comp P (LinearMap.inl ℝ E ℝ) e e'
    (fun ij => (2⁻¹ : 𝕂) • β x t ij) v).trans ?_)
  have h : ∀ ij (v w : E), β x t ij (v, 0) (w, 0) = (s x).repr (K t x ![v, w] (s x ij.1)) ij.2 := by
    intro ij v w
    refine (hβ x t ij.1 ij.2 (v, 0) (w, 0)).trans ?_
    rw [zero_smul, zero_smul, sub_zero, add_zero]
  simp only [LinearMap.smul_apply, LinearMap.inl_apply, h, smul_eq_mul]
  rfl

omit [T2Space M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] in
/-- At the time `0` the connection is the first one. -/
theorem mixedConnection_zero : mixedConnection cov₀ cov₁ 0 = cov₀ := by
  refine CovariantDerivative.ext (funext₂ fun σ x => ContinuousLinearMap.ext fun v => ?_)
  exact (mixedConnection_apply cov₀ cov₁ 0 σ x v).trans (by simp)

omit [T2Space M] [I.Boundaryless] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] in
/-- At the time `1` the connection is the second one. -/
theorem mixedConnection_one : mixedConnection cov₀ cov₁ 1 = cov₁ := by
  refine CovariantDerivative.ext (funext₂ fun σ x => ContinuousLinearMap.ext fun v => ?_)
  exact (mixedConnection_apply cov₀ cov₁ 1 σ x v).trans (by simp)

/-- **The Chern-Weil classes do not depend on the connection.** -/
theorem sub_mem_exactForms [FiniteDimensional ℝ F] [FiniteDimensional 𝕂 F] [CompleteSpace 𝕂]
    (hP : Matrix.IsInvariantPolynomial P)
    (hL₀ : HasLeibniz 𝕂 cov₀) (hL₁ : HasLeibniz 𝕂 cov₁)
    (h₀ : CovariantDerivative.ContMDiffCovariantDerivative cov₀ ∞)
    (h₁ : CovariantDerivative.ContMDiffCovariantDerivative cov₁ ∞)
    {K₀ K₁ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[𝕂] V x)}
    (hK₀ : IsCurvature cov₀ K₀) (hK₁ : IsCurvature cov₁ K₁)
    (e : ∀ x, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (s : ∀ x, Basis ι 𝕂 (V x)) {r : ℕ}
    {η₀ η₁ : (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] 𝕂}
    (hη₀ : ∀ x v, η₀ x v = chernWeilValue P (e x) (s x) (K₀ x) v)
    (hη₁ : ∀ x v, η₁ x v = chernWeilValue P (e x) (s x) (K₁ x) v) (L : 𝕂 →L[ℝ] ℝ) :
    ((fun x => L.compContinuousAlternatingMap (η₁ x)) -
      fun x => L.compContinuousAlternatingMap (η₀ x)) ∈ Manifold.exactForms I M r := by
  choose K' hK' using fun t : ℝ => exists_isCurvature (hL₀.mixedConnection hL₁ t)
    (contMDiff_mixedConnection h₀ h₁ t)
  let K := Function.update (Function.update K' 0 K₀) 1 K₁
  obtain ⟨Ξ, hΞ, hd, h⟩ := exists_closed_interpolation hP hL₀ hL₁ h₀ h₁ (K := K) (fun t => by
    rcases eq_or_ne t 1 with rfl | ht1
    · rw [mixedConnection_one]
      simpa [K] using hK₁
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [mixedConnection_zero]
      simpa [K] using hK₀
    · simpa [K, ht0, ht1] using hK' t) s r
  have h2 := Manifold.pullback_slice_sub_mem_exactForms
    (τ := fun p => L.compContinuousAlternatingMap (Ξ p))
    (Manifold.IsSmoothForm.clm_comp contMDiff_const hΞ) (by
      funext p
      rw [Manifold.extDeriv_comp_continuousLinearMap L hΞ, hd]
      ext v
      exact map_zero L) 0 1
  have h3 : ∀ t (η : (x : M) → TangentSpace I x [⋀^Fin r]→L[ℝ] 𝕂),
      (∀ x v, η x v = chernWeilValue P (e x) (s x) (K t x) v) →
      Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, t))
        (fun p => L.compContinuousAlternatingMap (Ξ p)) =
          fun x => L.compContinuousAlternatingMap (η x) := fun t η hη => by
    funext x
    ext v
    rw [Manifold.pullback_slice_apply]
    exact congrArg L ((h t x (e x) v).trans (hη x v).symm)
  rwa [h3 1 η₁ (by simpa [K] using hη₁), h3 0 η₀ (by simpa [K] using hη₀)] at h2

end ChernWeil
