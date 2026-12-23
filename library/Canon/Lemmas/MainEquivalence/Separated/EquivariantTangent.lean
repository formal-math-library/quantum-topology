import Canon.Lemmas.LanglandsSpectral.LS.HorizontalOrbitType
import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint
import Canon.Lemmas.MainEquivalence.Nilpotency.Power
import Canon.Lemmas.MainEquivalence.Nilpotency.RootDecomposition
import Canon.Lemmas.SatakeTheory.Parabolic.Layer

/-!
# The matrix of an equivariant map from the Lie algebra

Let `T` be an algebra with a coaction of a reductive group and let `c` be a linear map from its Lie
algebra to `T`.  The trace form of a faithful representation turns `c` into a tangent vector with
values in `T`, so into a matrix.  If `c` is equivariant, the matrices at two points that differ by
an element of the group are conjugate; if a derivation of `T` kills the values of `c`, it kills the
entries of the matrix.

## Main results

* `HopfAlgebra.IsReductive.exists_tangent_eq`: the tangent vector.
* `HopfAlgebra.IsReductive.tangentBaseChange_act`: it is equivariant.
* `HopfAlgebra.IsReductive.derivation_tangent`: its entries are constant.
-/

noncomputable section

universe u

open TensorProduct Matrix WithConv SatakeTheory.Parabolic

namespace HopfAlgebra

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]

/-- The adjoint coaction at a point is the adjoint action on tangent vectors. -/
theorem tangentAdjoint_toTangent [Algebra.FiniteType k H] (g : WithConv (H →ₐ[k] B))
    (ξ : PointDerivation k H) (f : H) :
    (tangentAdjoint (Points.ofAlgHom k H g.ofConv)
      (tangentBaseChange (Algebra.ofId k B) (toTangent ξ)) : H →ₗ[k] B) f =
      g.ofConv (evalTensor k H H (adjointCoact k H ξ) f) := by
  rw [tangentAdjoint_apply, evalTensor_adjointCoact, conjugatedForm_apply,
    conjugationAlgHom_eq_conjugationCoaction]
  induction conjugationCoaction k H f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
  | tmul a b =>
    simp only [Algebra.TensorProduct.lift_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      Algebra.smul_def]
    simp
    rfl

variable {X : Type u} {ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
  {n : ℕ} (V : WeightRep D.torus n)

/-- The trace form moves the adjoint coaction to the other side. -/
theorem WeightRep.lift_adjointCoact [Algebra.FiniteType k H] (g : WithConv (H →ₐ[k] B))
    {χ : PointDerivation k H →ₗ[k] B} {v : tangentSpace k H B}
    (hχ : ∀ ξ, χ ξ = (V.tangentMat v *
      V.tangentMat (tangentBaseChange (Algebra.ofId k B) (toTangent ξ))).trace)
    (ξ : PointDerivation k H) :
    TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ g.ofConv.toLinearMap)
      (adjointCoact k H ξ) =
      (V.tangentMat (tangentAdjoint (Points.ofAlgHom k H g.ofConv)⁻¹ v) *
        V.tangentMat (tangentBaseChange (Algebra.ofId k B) (toTangent ξ))).trace := by
  have h1 : ∀ z : PointDerivation k H ⊗[k] H,
      TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ g.ofConv.toLinearMap) z =
        (V.tangentMat v * of fun i j => g.ofConv (evalTensor k H H z (V.c i j))).trace := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [Matrix.trace, mul_apply]
    | add x y hx hy =>
      rw [map_add, hx, hy, ← trace_add, ← mul_add]
      congr 2
      ext i j
      simp
    | tmul ξ a =>
      have h2 : (of fun i j => g.ofConv (evalTensor k H H (ξ ⊗ₜ a) (V.c i j))) =
          g.ofConv a • V.tangentMat (tangentBaseChange (Algebra.ofId k B) (toTangent ξ)) := by
        ext i j
        simp [Algebra.smul_def, mul_comm]
        rfl
      rw [h2, Matrix.mul_smul, trace_smul, ← hχ]
      simp [mul_comm]
  rw [h1, ← V.trace_tangentMat_mul_tangentAdjoint]
  congr 2
  ext i j
  exact (tangentAdjoint_toTangent g ξ _).symm

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite ι] [Module.Finite ℤ X] {V}

omit [CommRing B] [Algebra k B] in
include D in
/-- Tangent vectors with values in an algebra are determined by the trace form. -/
theorem IsReductive.eq_of_forall_trace (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {R : Type*} [CommRing R] [Algebra k R] {v w : tangentSpace k H R}
    (h : ∀ ξ : PointDerivation k H,
      (V.tangentMat v * V.tangentMat (tangentBaseChange (Algebra.ofId k R) (toTangent ξ))).trace =
      (V.tangentMat w * V.tangentMat (tangentBaseChange (Algebra.ofId k R) (toTangent ξ))).trace) :
    v = w := by
  obtain ⟨m, e, f, hef⟩ := hG.exists_forall_sum_trace_smul_eq (D := D) hV R
  rw [← hef v, ← hef w]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h (PointDerivation.mk (f i : H →ₗ[k] k) (f i).2)
  have hf : toTangent (PointDerivation.mk (f i : H →ₗ[k] k) (f i).2) = f i := rfl
  rw [hf] at hi
  rw [Matrix.trace_mul_comm, hi, Matrix.trace_mul_comm]

section Torsor

variable {T : Type u} [CommRing T] [Algebra k T]

omit [Finite ι] [Module.Finite ℤ X] in
/-- A linear map from the Lie algebra is given by a tangent vector. -/
theorem IsReductive.exists_tangent_eq (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    (c : PointDerivation k H →ₗ[k] T) :
    ∃ v : tangentSpace k H T, ∀ ξ, c ξ = (V.tangentMat v *
      V.tangentMat (tangentBaseChange (Algebra.ofId k T) (toTangent ξ))).trace := by
  obtain ⟨v, hv⟩ := hG.exists_forall_eq_trace hV (R := T)
    { toFun := fun v => c (PointDerivation.mk (v : H →ₗ[k] k) v.2)
      map_add' := fun v w => (congrArg c (PointDerivation.ext fun f => rfl)).trans
        (c.map_add (PointDerivation.mk (v : H →ₗ[k] k) v.2)
          (PointDerivation.mk (w : H →ₗ[k] k) w.2))
      map_smul' := fun a v => (congrArg c (PointDerivation.ext fun f => rfl)).trans
        (c.map_smul a (PointDerivation.mk (v : H →ₗ[k] k) v.2)) }
  exact ⟨v, fun ξ => hv (toTangent ξ)⟩

variable {ρ : RightComodule k H T} {hρ : ρ.IsAlgebraCoaction} {c : PointDerivation k H →ₗ[k] T}
  (hc : ∀ ξ, ρ.coact (c ξ) = c.rTensor H (show PointDerivation k H ⊗[k] H from
    (adjointComodule k H).toRightComodule.coact ξ)) {v : tangentSpace k H T}
  (hv : ∀ ξ, c ξ = (V.tangentMat v *
    V.tangentMat (tangentBaseChange (Algebra.ofId k T) (toTangent ξ))).trace)

include hv in
omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Finite ι] [Module.Finite ℤ X] in
/-- The trace form at a point. -/
theorem WeightRep.apply_eq_trace (x : T →ₐ[k] B) (ξ : PointDerivation k H) :
    x (c ξ) = (V.tangentMat (tangentBaseChange x v) *
      V.tangentMat (tangentBaseChange (Algebra.ofId k B) (toTangent ξ))).trace := by
  have h : V.tangentMat (tangentBaseChange (Algebra.ofId k B) (toTangent ξ)) =
      (V.tangentMat (tangentBaseChange (Algebra.ofId k T) (toTangent ξ))).map x := by
    rw [← V.map_tangentMat, tangentBaseChange_comp]
    congr 2
    exact Subsingleton.elim _ _
  rw [h, V.map_tangentMat, ← Matrix.map_mul, hv]
  exact AddMonoidHom.map_trace (x : T →+ B) _

include hc hv in
/-- **The tangent vector of an equivariant map is equivariant.** -/
theorem IsReductive.tangentBaseChange_act (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    (x : T →ₐ[k] B) (g : WithConv (H →ₐ[k] B)) :
    tangentBaseChange (hρ.act x g) v =
      tangentAdjoint (Points.ofAlgHom k H g.ofConv)⁻¹ (tangentBaseChange x v) :=
  hG.eq_of_forall_trace hV fun ξ => by
    rw [← WeightRep.apply_eq_trace hv, LanglandsSpectral.act_apply_of_equivariant hc]
    exact V.lift_adjointCoact g (χ := x.toLinearMap ∘ₗ c) (WeightRep.apply_eq_trace hv x) ξ

include hv in
/-- **The tangent vector of a constant map is constant.** -/
theorem IsReductive.derivation_tangent (hG : IsReductive k H)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
    {δ : Derivation k T T} (hδ : ∀ ξ, δ (c ξ) = 0) (i j : Fin n) :
    δ (V.tangentMat v i j) = 0 := by
  have h : tangentCompose (δ : T →ₗ[k] T) v = 0 := hG.eq_of_forall_trace hV fun ξ => by
    rw [map_zero, zero_mul, trace_zero, ← hδ ξ, hv, V.tangentMat_tangentCompose]
    simp only [Matrix.trace, diag_apply, mul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz]
    have h : δ (V.tangentMat (tangentBaseChange (Algebra.ofId k T) (toTangent ξ)) j i) = 0 :=
      δ.map_algebraMap _
    rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]
    rfl
  have h' := congrFun₂ (congrArg V.tangentMat h) i j
  rwa [V.tangentMat_tangentCompose, map_zero] at h'

end Torsor

end HopfAlgebra
