import Canon.Lemmas.MainEquivalence.Separated.FamilyDictionary
import Canon.Lemmas.MainEquivalence.Slice.FamilySums
import Canon.Lemmas.MainEquivalence.Slice.InexactForms

/-!
# A connection plus a multiple of a central vector

An invariant vector of the Lie algebra and a regular form on the curve give a form with values in
the adjoint bundle of every torsor.  It can be added to a connection.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_add_at`: sums at a rational point.
* `MainEquivalence.exists_twist`: the sum for an invariant vector.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct TrivSqZeroExt
open ClassicalLanglands.BunG
open ClassicalLanglands.BunG.TwoChartTorsor (FamilyConnection)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve (IsFunctionField)
open KaehlerDifferential (D)
open MainEquivalence PositiveGradedBialgebra
open scoped KaehlerDifferential

universe u

attribute [local instance] AffineTorsor.rowsModule

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} {E : C.CoordinateFields} [Field F] [Algebra k F]
  {T : TwoChartTorsor H C k} {n : ℕ} {e : Basis (Fin n) k (adjointComodule k H)}
  {d : Derivation k F F}

/-- **A connection plus a form** with values in the adjoint bundle, at a point. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.FamilyConnection.exists_add_at
    (K : FamilyConnection E T) {v : T.P₀.rows (adjointCoeff e) × T.P₁.rows (adjointCoeff e)}
    (hv : T.scaledCech (adjointCoeff e) E.g v = 0) {x : T.P →ₐ[k] F}
    {c : Points k H (DualNumber F)} (hc : IsConnectionAt T.P.isAlgebraCoaction K.conn d x c) :
    ∃ (K' : FamilyConnection E T) (c' : Points k H (DualNumber F)),
      IsConnectionAt T.P.isAlgebraCoaction K'.conn d x c' ∧ ∀ a, (pointHom c' a).snd =
        (pointHom c a).snd + ∑ i, x (T.ι₁.toAlgHom ((v.2 : Fin n → T.P₁) i)) *
          algebraMap k F (PointDerivation.toForm k H (e i) a) := by
  obtain ⟨K', hK'⟩ := K.exists_add hv
  obtain ⟨c', hc', h⟩ := hc.exists_add T.P.isTorsor
    (RightComodule.isPointedDerivation_formOfRow (b := e) (T.ι₁.mapRows v.2 : Fin n → T.P)) hK'
  refine ⟨K', c', hc', fun a ↦ ?_⟩
  refine (h a).trans (congrArg (_ + ·) (((congrArg x (RightComodule.formOfRow_apply _ _ a)).trans
    (map_sum x _ _)).trans (Finset.sum_congr rfl fun i _ ↦ ?_)))
  rw [map_smul, Algebra.smul_def, mul_comm]
  rfl

omit [Algebra.FiniteType k H] in
/-- The coordinates of an invariant vector of a comodule. -/
theorem FDComod.sum_repr_smul_coeff {M : FDComod k H} (b : Basis (Fin n) k M) {z : M}
    (hz : M.coact z = z ⊗ₜ 1) (j : Fin n) :
    ∑ i, b.repr z i • FDComod.coeff M b j i = b.repr z j • (1 : H) := by
  rw [← FDComod.coordTensor_tmul b j z (1 : H), ← hz]
  conv_rhs => rw [← b.sum_repr z, map_sum, map_sum]
  simp [FDComod.coeff]

/-- **The row of an invariant vector** of the Lie algebra. -/
theorem HopfAlgebra.AffineTorsor.algebraMap_repr_mem_rows {B : Type u} [CommRing B] [Algebra k B]
    (P : AffineTorsor k H B) {z : PointDerivation k H} (hz : adjointCoact k H z = z ⊗ₜ 1) :
    (fun i ↦ algebraMap k P (e.repr z i)) ∈ P.rows (adjointCoeff e) := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have h1 := congrArg (antipode k) (FDComod.sum_repr_smul_coeff (M := adjointComodule k H) e hz j)
  simp only [map_sum, map_smul, antipode_one] at h1
  have h2 (r : k) (a : H) : algebraMap k P r ⊗ₜ[k] a = (1 : P) ⊗ₜ[k] (r • a) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul]
  simp only [h2, ← tmul_sum, h1]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, P.isAlgebraCoaction.coact_one, tmul_smul]
  rfl

namespace MainEquivalence

variable [CharZero k] [IsAlgClosed k] [IsCurveField k F] {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **A connection plus a multiple of a central vector.** -/
theorem exists_twist (hψ : IsFunctionField ψ) (hd : ∀ a, d (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
    (hE : E.IsDual) (K : FamilyConnection E T) (p : T.RationalPoint ψ)
    {c : Points k H (DualNumber F)} (hc : IsConnectionAt T.P.isAlgebraCoaction K.conn d p.eval c)
    {z : PointDerivation k H} (hz : adjointCoact k H z = z ⊗ₜ 1) {y f : F} (hy : d y = 1)
    (hf : ∀ x, f • D k F y ∈ regularForms x) :
    ∃ (K' : FamilyConnection E T) (c' : Points k H (DualNumber F)),
      IsConnectionAt T.P.isAlgebraCoaction K'.conn d p.eval c' ∧ ∀ a, (pointHom c' a).snd =
        (pointHom c a).snd + f * algebraMap k F (PointDerivation.toForm k H z a) := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨⟨φ₀, -, hy₀⟩, ⟨φ₁, -, hy₁⟩⟩ := hE
  have hη := hψ.smul_D_mem_regularForms hd hy₀ hy₁ hy
  have hg : ψ (1 ⊗ₜ E.g) ≠ 0 := ((E.g.isUnit.map
    (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A)).map ψ).ne_zero
  obtain ⟨a₁, ha₁⟩ := (hψ.mem_range_iff₁ f).2 fun x hx ↦ ((hη x f).1 hx).1 (hf x)
  obtain ⟨a₀, ha₀⟩ := (hψ.mem_range_iff₀ (f * (ψ (1 ⊗ₜ E.g))⁻¹)).2 fun x hx ↦
    ((hη x _).2 hx).1 (by rw [inv_mul_cancel_right₀ hg]; exact hf x)
  let e := Module.finBasis k (adjointComodule k H)
  let v : T.P₀.rows (adjointCoeff e) × T.P₁.rows (adjointCoeff e) :=
    (a₀ • ⟨_, T.P₀.algebraMap_repr_mem_rows hz⟩, a₁ • ⟨_, T.P₁.algebraMap_repr_mem_rows hz⟩)
  have hv : T.scaledCech (adjointCoeff e) E.g v = 0 := by
    have h : (1 ⊗ₜ E.g : k ⊗[k] C.A) * C.res₀ k a₀ = C.res₁ k a₁ := hψ.injective (by
      rw [map_mul]
      exact (congrArg (_ * ·) ha₀).trans ((mul_comm _ _).trans
        ((inv_mul_cancel_right₀ hg f).trans ha₁.symm)))
    rw [TwoChartTorsor.scaledCech_apply, sub_eq_zero]
    refine Subtype.ext (funext fun j ↦ ?_)
    change (1 ⊗ₜ E.g : k ⊗[k] C.A) • T.ι₀.toAlgHom (a₀ • algebraMap k T.P₀ (e.repr z j)) =
      T.ι₁.toAlgHom (a₁ • algebraMap k T.P₁ (e.repr z j))
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
      T.ι₀.map_algebraMap, T.ι₁.map_algebraMap, AlgHom.commutes, AlgHom.commutes, ← mul_assoc,
      ← map_mul]
    exact congrArg (algebraMap _ T.P · * _) h
  obtain ⟨K', c', hc', h⟩ := K.exists_add_at hv hc
  refine ⟨K', c', hc', fun a ↦ (h a).trans (congrArg (_ + ·) ?_)⟩
  have h1 (i) : p.eval (T.ι₁.toAlgHom ((v.2 : _ → T.P₁) i)) = f * algebraMap k F (e.repr z i) := by
    change p.eval (T.ι₁.toAlgHom (a₁ • algebraMap k T.P₁ (e.repr z i))) = _
    rw [Algebra.smul_def, map_mul, map_mul, T.ι₁.map_algebraMap, p.eval_algebraMap,
      AlgHom.commutes, AlgHom.commutes]
    exact congrArg (· * _) ha₁
  let e' : Basis _ k (PointDerivation k H) := e
  have h2 : ∑ i, e'.repr z i * PointDerivation.toForm k H (e' i) a =
      PointDerivation.toForm k H z a := by
    conv_rhs => rw [← e'.sum_repr z, map_sum, LinearMap.sum_apply]
    simp
  rw [← h2, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h1, mul_assoc, map_mul]; rfl

end MainEquivalence
