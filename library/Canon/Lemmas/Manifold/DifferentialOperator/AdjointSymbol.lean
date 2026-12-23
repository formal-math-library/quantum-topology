/-
The order and the principal symbol of a formal adjoint.
-/
import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.Manifold.DifferentialOperator.Algebra
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm
import Canon.Lemmas.Manifold.SobolevSection.Pairing
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The order and the symbol of a formal adjoint

A formal adjoint of `D` turns the commutator with a real function into minus the commutator, so
it has the order of `D`, and its principal symbol of degree `m` is `(-1)ᵐ` times the adjoint of
that of `D`; in particular it is elliptic with `D`.

## Main results

* `Manifold.IsFormalAdjoint.isDifferentialOperator`: the order of a formal adjoint.
* `Manifold.IsFormalAdjoint.isPrincipalSymbol_adjoint`: its symbol.
* `Manifold.IsFormalAdjoint.isEllipticOperator`: it is elliptic with the operator.
-/

open Bundle MeasureTheory EllipticPatch Filter
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]
  {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
  {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The `j`-fold commutator with one function lowers the order by `j`. -/
theorem IsDifferentialOperator.iterate_commutatorFun {m : ℕ} (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∀ {j : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W},
      IsDifferentialOperator (j + m) D →
        IsDifferentialOperator m ((fun A => commutatorFun A f)^[j] D)
  | 0, D, h => by simpa using h
  | j + 1, D, h => by
    rw [Function.iterate_succ_apply]
    exact iterate_commutatorFun f (show IsDifferentialOperator (j + m) (commutatorFun D f) from
      (show IsDifferentialOperator (j + m + 1) D by rwa [add_right_comm] at h) f)

omit [IsManifold (𝓡 n) ∞ M] in
/-- At a zero of `f` the `j`-fold commutator with `f` is `D (fʲ • s)`. -/
theorem iterate_commutatorFun_apply_of_eq_zero {f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯} {x : M}
    (hf : f x = 0) : ∀ (j : ℕ) (D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W)
      (s : contMDiffSections (𝓡 n) 𝕜 F V),
      (((fun A => commutatorFun A f)^[j] D) s).1 x =
        (D (contMDiffSections.smulFun (f ^ j) s)).1 x
  | 0, D, s => by
    rw [Function.iterate_zero_apply, show contMDiffSections.smulFun (f ^ 0) s = s from
      Subtype.ext (funext fun y => by simp)]
  | j + 1, D, s => by
    rw [Function.iterate_succ_apply, iterate_commutatorFun_apply_of_eq_zero hf j]
    have e : contMDiffSections.smulFun f (contMDiffSections.smulFun (f ^ j) s) =
        contMDiffSections.smulFun (f ^ (j + 1)) s :=
      Subtype.ext (funext fun y => by simp [smul_smul, pow_succ, mul_comm])
    simp [commutatorFun, hf, e]

section Fibre

variable [T2Space M] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
/-- The fibres of a bundle with finite-dimensional model fibre are finite-dimensional. -/
theorem finiteDimensional_fibre [FiniteDimensional 𝕜 F] (x : M) : FiniteDimensional 𝕜 (V x) :=
  ((trivializationAt F V x).linearEquivAt 𝕜 x
    (mem_baseSet_trivializationAt F V x)).symm.finiteDimensional

/-- Every vector of a fibre is the value of a smooth section. -/
theorem exists_smoothSection_apply_eq (x : M) (v : V x) :
    ∃ s : contMDiffSections (𝓡 n) 𝕜 F V, s.1 x = v := by
  set e := trivializationAt F V x
  obtain ⟨P, hx, hP⟩ := exists_patch (n := n) x
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x))
  obtain ⟨ψ, hψ, hc, hs, h1⟩ := exists_patchCutoff P (P.chart.map_source hx)
  refine ⟨cutSection P e hP hψ hc hs (fun _ => (e ⟨x, v⟩).2) contDiffOn_const, ?_⟩
  show P.unread e (fun z => ψ z • (e ⟨x, v⟩).2) x = v
  rw [P.unread_of_mem _ hx, h1.self_of_nhds, one_smul, e.symm_apply_apply_mk (hP hx)]

/-- Two vectors of a fibre with equal products against the values of all sections are equal. -/
theorem eq_of_forall_inner_section_eq {x : M} {a b : V x}
    (h : ∀ s : contMDiffSections (𝓡 n) 𝕜 F V, ⟪s.1 x, a⟫_𝕜 = ⟪s.1 x, b⟫_𝕜) : a = b := by
  refine ext_inner_left 𝕜 fun v => ?_
  obtain ⟨s, rfl⟩ := exists_smoothSection_apply_eq (n := n) (F := F) (V := V) (𝕜 := 𝕜) x v
  exact h s

end Fibre

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- A real function may be moved across the `L²` product. -/
theorem sectionInner_smulFun (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g (contMDiffSections.smulFun f s) t = sectionInner g s (contMDiffSections.smulFun f t) :=
  integral_congr_ae (.of_forall fun x => by
    simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal])

/-- The `L²` product of a difference on the left. -/
theorem sectionInner_sub_left (s s' t : contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g (s - s') t = sectionInner g s t - sectionInner g s' t := by
  simp only [sectionInner, Submodule.coe_sub, Pi.sub_apply, inner_sub_left]
  exact integral_sub (integrable_inner_section g s t) (integrable_inner_section g s' t)

/-- The `L²` product of a difference on the right. -/
theorem sectionInner_sub_right (s t t' : contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g s (t - t') = sectionInner g s t - sectionInner g s t' := by
  simp only [sectionInner, Submodule.coe_sub, Pi.sub_apply, inner_sub_right]
  exact integral_sub (integrable_inner_section g s t) (integrable_inner_section g s t')

/-- The `L²` product is additive on the right. -/
theorem sectionInner_add_right (s t t' : contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g s (t + t') = sectionInner g s t + sectionInner g s t' := by
  simp only [sectionInner, Submodule.coe_add, Pi.add_apply, inner_add_right]
  exact integral_add (integrable_inner_section g s t) (integrable_inner_section g s t')

/-- The `L²` product is linear on the right. -/
theorem sectionInner_smul_right (c : 𝕜) (s t : contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g s (c • t) = c * sectionInner g s t := by
  simp only [sectionInner, Submodule.coe_smul, Pi.smul_apply, inner_smul_right]
  exact integral_const_mul _ _

/-- The `L²` product with a finite sum on the right. -/
theorem sectionInner_sum_right {κ : Type*} (s : contMDiffSections (𝓡 n) 𝕜 F V) (S : Finset κ)
    (t : κ → contMDiffSections (𝓡 n) 𝕜 F V) :
    sectionInner g s (∑ k ∈ S, t k) = ∑ k ∈ S, sectionInner g s (t k) := by
  simp only [sectionInner, Submodule.coe_sum, Finset.sum_apply, inner_sum]
  exact integral_finsetSum _ fun k _ => integrable_inner_section g s (t k)

namespace IsFormalAdjoint

/-- A formal adjoint of the zero operator is zero. -/
theorem eq_zero (h : IsFormalAdjoint g
    (0 : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W) D') : D' = 0 :=
  LinearMap.ext fun t => eq_zero_of_sectionInner_self g _ <| by
    rw [← h (D' t) t]
    simp [sectionInner]

/-- The formal adjoint of a commutator is minus the commutator of the adjoint. -/
theorem commutatorFun_neg (h : IsFormalAdjoint g D D') (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsFormalAdjoint g (commutatorFun D f) (-commutatorFun D' f) := fun s t => by
  have e : (-commutatorFun D' f) t =
      contMDiffSections.smulFun f (D' t) - D' (contMDiffSections.smulFun f t) :=
    neg_sub (D' (contMDiffSections.smulFun f t)) (contMDiffSections.smulFun f (D' t))
  rw [e, sectionInner_sub_right, commutatorFun, LinearMap.sub_apply, sectionInner_sub_left,
    LinearMap.comp_apply, LinearMap.comp_apply, h, sectionInner_smulFun, sectionInner_smulFun, h]

/-- A formal adjoint has the order of the operator. -/
theorem isDifferentialOperator {m : ℕ} (h : IsFormalAdjoint g D D')
    (hD : IsDifferentialOperator m D) : IsDifferentialOperator m D' := by
  induction m generalizing D D' with
  | zero =>
    intro f
    refine LinearMap.ext fun t => ?_
    exact neg_eq_zero.1 (LinearMap.congr_fun (eq_zero (hD f ▸ h.commutatorFun_neg f)) t)
  | succ m ih =>
    intro f
    have e := (ih (h.commutatorFun_neg f) (hD f)).const_smul (-1 : 𝕜)
    rwa [show (-1 : 𝕜) • -commutatorFun D' f = commutatorFun D' f from LinearMap.ext fun t =>
      (neg_one_smul 𝕜 _).trans (neg_neg (commutatorFun D' f t))] at e

/-- The iterated commutators of an operator and of a formal adjoint are adjoint up to sign. -/
theorem iterate_commutatorFun (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∀ {j : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
      {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V},
      IsFormalAdjoint g D D' →
        IsFormalAdjoint g ((fun A => commutatorFun A f)^[j] D)
          ((-1 : 𝕜) ^ j • (fun A => commutatorFun A f)^[j] D')
  | 0, D, D', h => by simpa using h
  | j + 1, D, D', h => by
    simp only [Function.iterate_succ_apply]
    have e := iterate_commutatorFun f (j := j) (h.commutatorFun_neg f)
    have hneg : ∀ A : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V,
        (fun A => commutatorFun A f)^[j] (-A) = -(fun A => commutatorFun A f)^[j] A := by
      intro A
      clear e
      induction j generalizing A with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
        congr 1
        simp only [commutatorFun, LinearMap.neg_comp, LinearMap.comp_neg]
        abel
    rw [hneg] at e
    have e' : ∀ A : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V,
        (-1 : 𝕜) ^ (j + 1) • A = (-1 : 𝕜) ^ j • -A := fun A => LinearMap.ext fun t => by
      simp [pow_succ]
    rwa [e']

/-- An adjoint pair of operators of order zero is adjoint at every point. -/
theorem inner_apply_eq (h : IsFormalAdjoint g D D') (hD : IsDifferentialOperator 0 D)
    (s : contMDiffSections (𝓡 n) 𝕜 F V) (t : contMDiffSections (𝓡 n) 𝕜 F' W) (x : M) :
    ⟪(D s).1 x, t.1 x⟫_𝕜 = ⟪s.1 x, (D' t).1 x⟫_𝕜 := by
  have := Riemannian.volumeMeasure_isFiniteMeasure g
  have := Riemannian.volumeMeasure_isOpenPosMeasure g
  set k : M → 𝕜 := fun y => ⟪(D s).1 y, t.1 y⟫_𝕜 - ⟪s.1 y, (D' t).1 y⟫_𝕜
  have hk : Continuous k :=
    (continuous_inner_section (D s) t).sub (continuous_inner_section s (D' t))
  have hkd : ContMDiff (𝓡 n) 𝓘(ℝ, 𝕜) ∞ k :=
    (IsSmoothHermitianBundle.contMDiff_inner (D s) t).sub
      (IsSmoothHermitianBundle.contMDiff_inner s (D' t))
  have hint : ∀ φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∫ y, (φ y : 𝕜) * k y ∂Riemannian.volumeMeasure g = 0 := fun φ => by
    have e := h (contMDiffSections.smulFun φ s) t
    rw [sectionInner, sectionInner] at e
    simp only [isDifferentialOperator_zero_iff.1 hD, contMDiffSections.smulFun_apply, inner_smul_left,
      RCLike.conj_ofReal] at e
    simp only [k, mul_sub]
    rw [integral_sub, e, sub_self] <;>
      exact ((RCLike.continuous_ofReal.comp φ.contMDiff.continuous).mul
        (continuous_inner_section _ _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have hzero : ∀ L : 𝕜 →L[ℝ] ℝ, L (k x) = 0 := fun L => by
    have e := L.integral_comp_comm (φ := fun y => ((L (k y) : ℝ) : 𝕜) * k y)
      (((RCLike.continuous_ofReal.comp (L.continuous.comp hk)).mul
        hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          (μ := Riemannian.volumeMeasure g))
    have e0 : ∫ y, ((L (k y) : ℝ) : 𝕜) * k y ∂Riemannian.volumeMeasure g = 0 :=
      hint ⟨fun y => L (k y), L.contDiff.comp_contMDiff hkd⟩
    rw [e0, map_zero] at e
    simp only [← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul] at e
    have hc : Continuous fun y => L (k y) * L (k y) :=
      (L.continuous.comp hk).mul (L.continuous.comp hk)
    have h0 := (integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 e
    exact mul_self_eq_zero.1 (congrFun
      ((hc.ae_eq_iff_eq (Riemannian.volumeMeasure g) continuous_const).1 h0) x)
  refine sub_eq_zero.1 (RCLike.ext ?_ ?_)
  · exact (hzero RCLike.reCLM).trans (map_zero _).symm
  · exact (hzero RCLike.imCLM).trans (map_zero _).symm

/-- The symbol of a formal adjoint is `(-1)ᵐ` times the adjoint of the symbol, at every point of
the cotangent space met by the differential of a function. -/
theorem inner_symbol_eq {m : ℕ} {σ : ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}
    (h : IsFormalAdjoint g D D') (hD : IsDifferentialOperator m D) (hσ : IsPrincipalSymbol m D σ)
    {x : M} (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) (s : contMDiffSections (𝓡 n) 𝕜 F V)
    (t : contMDiffSections (𝓡 n) 𝕜 F' W) :
    (m.factorial : 𝕜) * ⟪σ x (mvfderiv (𝓡 n) f x) (s.1 x), t.1 x⟫_𝕜 =
      (-1 : 𝕜) ^ m * ⟪s.1 x, (D' (contMDiffSections.smulFun (f ^ m) t)).1 x⟫_𝕜 := by
  have e := (h.iterate_commutatorFun f (j := m)).inner_apply_eq
    (IsDifferentialOperator.iterate_commutatorFun (m := 0) f (j := m) (by simpa using hD)) s t x
  simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, inner_smul_right,
    iterate_commutatorFun_apply_of_eq_zero hf] at e
  rwa [hσ x f hf s, inner_smul_left, map_natCast] at e

variable [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [∀ x, FiniteDimensional 𝕜 (V x)]
  [∀ x, FiniteDimensional 𝕜 (W x)]

/-- The principal symbol of a formal adjoint. -/
theorem isPrincipalSymbol_adjoint {m : ℕ}
    {σ : ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}
    (h : IsFormalAdjoint g D D') (hD : IsDifferentialOperator m D)
    (hσ : IsPrincipalSymbol m D σ) :
    IsPrincipalSymbol m D' fun x ξ => (-1 : 𝕜) ^ m • LinearMap.adjoint (σ x ξ) := by
  intro x f hf t
  refine eq_of_forall_inner_section_eq (n := n) (𝕜 := 𝕜) (F := F) fun s => ?_
  have e := congrArg ((-1 : 𝕜) ^ m * ·) (h.inner_symbol_eq hD hσ f hf s t)
  simp only [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at e
  simp only [inner_smul_right, LinearMap.smul_apply, LinearMap.adjoint_inner_right]
  rw [← e]
  ring

/-- A formal adjoint of an elliptic operator is elliptic. -/
theorem isEllipticOperator {m : ℕ} (h : IsFormalAdjoint g D D') (hD : IsEllipticOperator m D) :
    IsEllipticOperator m D' := by
  obtain ⟨hD, σ, hσ, hell⟩ := hD
  refine ⟨h.isDifferentialOperator hD, _, h.isPrincipalSymbol_adjoint hD hσ, fun x ξ hξ => ?_⟩
  set A : W x →ₗ[𝕜] V x := LinearMap.adjoint (σ x ξ)
  set E := LinearEquiv.ofBijective (σ x ξ) (hell x ξ hξ)
  have hA : Function.Injective A := (injective_iff_map_eq_zero A).2 fun w hw => by
    refine ext_inner_left 𝕜 fun z => ?_
    obtain ⟨v, rfl⟩ := (hell x ξ hξ).2 z
    rw [← LinearMap.adjoint_inner_right, show A w = 0 from hw, inner_zero_right, inner_zero_right]
  have hA' : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank E.finrank_eq.symm).1 hA
  have hc : ((-1 : 𝕜) ^ m) ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  exact ⟨fun a b hab => hA (smul_right_injective (V x) hc hab),
    fun v => (hA' (((-1 : 𝕜) ^ m)⁻¹ • v)).imp fun w hw => by
      simp [LinearMap.smul_apply, show A w = _ from hw, smul_smul, A]⟩

end IsFormalAdjoint

end Manifold
