import Canon.Lemmas.MainEquivalence.Nilpotency.TangentMatrix
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.TraceForm

/-!
# The trace form in matrices

The trace form `tr (v w)` of a generating representation of a reductive group is nondegenerate on
the Lie algebra, so linear forms on the Lie algebra are tangent vectors.

## Main results

* `HopfAlgebra.IsReductive.eq_zero_of_forall_trace`: the trace form is nondegenerate.
* `HopfAlgebra.IsReductive.exists_forall_eq_trace`: linear forms are given by tangent vectors.
-/

noncomputable section

universe u

open TensorProduct Matrix

/-- The matrix of the action of a linear form. -/
theorem FDComod.toMatrix_act {k H : Type*} [Field k] [Ring H] [Bialgebra k H] (M : FDComod k H)
    {n : ℕ} (b : Module.Basis (Fin n) k M) (φ : H →ₗ[k] k) :
    LinearMap.toMatrix b b (act φ M) = Matrix.of fun i j ↦ φ (coeff M b i j) := by
  ext i j
  rw [LinearMap.toMatrix_apply, act_apply, coact_basis M b]
  simp [Finsupp.single_apply]

/-- A matrix of coefficients is that of a comodule. -/
theorem FDComod.exists_coeff_eq {k H : Type u} [Field k] [Ring H] [Bialgebra k H] {n : ℕ}
    {c : Fin n → Fin n → H} (hc : IsComatrix (k := k) c) :
    ∃ (M : FDComod.{u, u} k H) (b : Module.Basis (Fin n) k M), coeff M b = c := by
  let M := ofMatrix c hc
  let b : Module.Basis (Fin n) k M := Pi.basisFun k _
  have hb (i) : b i = Pi.single i (1 : k) := Pi.basisFun_apply k _ i
  refine ⟨M, b, funext₂ fun i j ↦ ?_⟩
  rw [FDComod.coeff, hb, FDComod.ofMatrix_coact_single, map_sum]
  exact (Finset.sum_congr rfl fun l _ => by
    rw [← hb, FDComod.coordTensor_basis_tmul]).trans (by simp)

/-- Dual families for a nondegenerate form. -/
theorem exists_forall_sum_eq {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {B : W →ₗ[k] Module.Dual k W} (hB : Function.Injective B) :
    ∃ (m : ℕ) (e f : Fin m → W), ∀ w, ∑ i, B (f i) w • e i = w := by
  let e := Module.finBasis k W
  choose f hf using fun i ↦ (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hB (e.coord i)
  exact ⟨_, e, f, fun w ↦ by simp only [hf, e.coord_apply, e.sum_repr]⟩

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section TraceForm

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

/-- The trace form of a representation given by a matrix. -/
theorem traceForm_eq_trace {n : ℕ} (M : FDComod k H)
    (b : Module.Basis (Fin n) k M) (ξ η : PointDerivation k H) :
    LieModule.traceForm k (PointDerivation k H) M ξ η =
      (Matrix.of (fun i j ↦ PointDerivation.toForm k H ξ (FDComod.coeff M b i j)) *
        Matrix.of fun i j ↦ PointDerivation.toForm k H η (FDComod.coeff M b i j)).trace := by
  rw [← FDComod.toMatrix_act, ← FDComod.toMatrix_act, ← LinearMap.toMatrix_mul,
    LieModule.traceForm_apply_apply]
  exact LinearMap.trace_eq_matrix_trace k b _

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} {V : WeightRep T n}

/-- **The trace form of a generating representation is nondegenerate.** -/
theorem IsReductive.eq_zero_of_forall_trace (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {v : tangentSpace k H k}
    (hv : ∀ w : tangentSpace k H k, (V.tangentMat v * V.tangentMat w).trace = 0) : v = 0 := by
  obtain ⟨M, b, hM⟩ := FDComod.exists_coeff_eq V.isComatrix
  obtain ⟨X', _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  have h := hG.eq_zero_of_forall_traceForm hφ (M := M) (by
      rw [FDComod.coeffSpan_eq_span_of_basis M b _ (FDComod.coact_basis M b), hM,
        Algebra.adjoin_span, hV])
    (fun ξ ↦ hG.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax)
    (ξ := PointDerivation.mk (v : H →ₗ[k] k) v.2) fun η ↦ by
      rw [traceForm_eq_trace M b, hM]
      exact hv ⟨PointDerivation.toForm k H η, fun a b ↦ PointDerivation.toForm_mul η a b⟩
  exact Subtype.ext (congrArg (PointDerivation.toForm k H) h)

end TraceForm

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} {V : WeightRep T n}

/-- Dual families for the trace form. -/
theorem IsReductive.exists_forall_sum_trace_eq (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) :
    ∃ (m : ℕ) (e f : Fin m → tangentSpace k H k), ∀ w : tangentSpace k H k,
      ∑ i, (V.tangentMat (f i) * V.tangentMat w).trace • e i = w := by
  let B : tangentSpace k H k →ₗ[k] Module.Dual k (tangentSpace k H k) :=
    LinearMap.mk₂ k (fun v w ↦ (V.tangentMat v * V.tangentMat w).trace)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [mul_add])
      (fun _ _ _ ↦ by simp)
  have hB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv ↦ hG.eq_zero_of_forall_trace hV fun w ↦ LinearMap.congr_fun hv w
  have : FiniteDimensional k (tangentSpace k H k) :=
    .of_injective (V.tangentMat (R := k)) (by
      rw [injective_iff_map_eq_zero]
      exact fun v hv ↦ hG.eq_zero_of_forall_trace hV fun w ↦ by rw [hv, zero_mul, trace_zero])
  exact exists_forall_sum_eq (W := tangentSpace k H k) (B := B) hB

/-- Every linear form on the Lie algebra is given by the trace form. -/
theorem IsReductive.exists_forall_eq_trace (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {R : Type*} [CommRing R] [Algebra k R] (θ : tangentSpace k H k →ₗ[k] R) :
    ∃ v : tangentSpace k H R, ∀ w : tangentSpace k H k,
      θ w = (V.tangentMat v * (V.tangentMat w).map (algebraMap k R)).trace := by
  obtain ⟨m, e, f, h⟩ := hG.exists_forall_sum_trace_eq hV
  refine ⟨∑ i, θ (e i) • tangentBaseChange (Algebra.ofId k R) (f i), fun w ↦ ?_⟩
  conv_lhs => rw [← h w, map_sum]
  rw [map_sum, Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h' : ((V.tangentMat (f i)).map (algebraMap k R) *
      (V.tangentMat w).map (algebraMap k R)).trace =
        algebraMap k R (V.tangentMat (f i) * V.tangentMat w).trace := by
    rw [← Matrix.map_mul]
    exact (AddMonoidHom.map_trace (algebraMap k R : k →+ R) _).symm
  rw [map_smul, map_smul, Matrix.smul_mul, trace_smul, V.map_tangentMat, smul_eq_mul, mul_comm,
    Algebra.smul_def]
  exact congrArg (· * θ (e i)) h'.symm

end HopfAlgebra
