/-
Equivariant polynomial maps of the Lie algebra of a maximal torus to itself.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Regular
import Canon.Lemmas.StatementNotions.Transporter.InvariantForms

/-!
# Equivariant polynomial maps on a torus

A polynomial map of the Lie algebra of a maximal torus to itself that commutes with the Weyl group
is a combination of the gradients of invariant polynomial functions on the Lie algebra of the group,
with such functions as coefficients.  The Killing form turns the map into a differential form that
the Weyl group fixes, so that this is Solomon's theorem.

## Main results

* `StatementNotions.exists_sum_gradient`: the theorem.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R) [IsKilling k (PointDerivation k H)]

include F

/-- The gradient of an invariant function at a vector of the torus lies in the torus. -/
theorem exists_map_eq_gradient_map {P : PointDerivation k H → k}
    (hP : P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    ∃ z, PointDerivation.map φ z = gradient P (PointDerivation.map φ x) := by
  obtain ⟨y, hy⟩ := exists_regular_integral k R
  refine F.isRootSpanned.mem_of_lie_eq_zero (h := ⟨PointDerivation.map φ y, y, rfl⟩) (fun i ↦ ?_) ?_
  · obtain ⟨n, hn, h⟩ := hy _
    rw [Function.comp_apply, F.rootForm_map, h]
    exact Int.cast_ne_zero.2 hn
  · rw [← lie_skew, lie_gradient_eq_zero hP (lie_map_map φ y x), neg_zero]

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Equivariant polynomial maps on a torus** are combinations of gradients of invariants with
invariant coefficients. -/
theorem exists_sum_gradient
    {l : PointDerivation k (AddMonoidAlgebra k X) → PointDerivation k (AddMonoidAlgebra k X)}
    (hl : IsPolynomialMap k l) (hlW : ∀ w ∈ torusWeylGroup φ, ∀ x, l (w x) = w (l x)) :
    ∃ (n : ℕ) (q P : Fin n → PointDerivation k H → k),
      (∀ j, q j ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions ∧
        P j ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions) ∧
      ∀ x, PointDerivation.map φ (l x) =
        ∑ j, q j (PointDerivation.map φ x) • gradient (P j) (PointDerivation.map φ x) := by
  have := finite_torusWeylGroup F.surjective
  obtain ⟨E, hE, -⟩ := F.exists_restrictionEquiv
  obtain ⟨-, P, -, hP⟩ := F.exists_invariant_generators
  let res : (lieAdjointRepresentation k H).polynomialInvariantFunctions →ₐ[k]
      FunctionRing k (PointDerivation k (AddMonoidAlgebra k X)) :=
    { toFun := fun P ↦ ⟨P.1 ∘ PointDerivation.map φ,
        comp_mem_polynomialFunctions P.2.1 (PointDerivation.map φ).toLinearMap⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hres (g : FunctionRing k (PointDerivation k (AddMonoidAlgebra k X)))
      (hg : ∀ w : torusWeylGroup φ, w • g = g) : ∃ P, res P = g := by
    obtain ⟨P, hP⟩ := E.surjective ⟨_, g.2, fun w x ↦ by
      conv_lhs => rw [← hg w]
      exact congrArg g (inv_smul_smul w x)⟩
    exact ⟨P, FunctionRing.ext fun x ↦ (hE P x).symm.trans (congrArg (·.1 x) hP)⟩
  obtain ⟨s, hs⟩ := F.exists_isReflectionFamily
  obtain ⟨q, hq, h⟩ := exists_eq_sum_derivative hs
    (finBasisOfFinrankEq k _ (Subspace.dual_finrank_eq.trans finrank_pointDerivation_torus))
    (f := fun i ↦ res (P i)) (fun i w ↦ FunctionRing.ext fun x ↦
      polynomialInvariantFunctions_map_apply_torusWeylGroup (P i).2 (w⁻¹).2 x) (fun g hg ↦ by
        obtain ⟨g, rfl⟩ := hres g hg
        obtain ⟨m, rfl⟩ := hP.surjective g
        rw [Algebra.adjoin_range_eq_range_aeval, MvPolynomial.comp_aeval_apply]
        exact ⟨m, rfl⟩)
    (ω :=
      { toFun := fun v ↦ ⟨fun x ↦ torusKilling φ (l x) v, hl ((torusKilling φ).flip v)⟩
        map_add' := fun v v' ↦ FunctionRing.ext fun x ↦ (torusKilling φ (l x)).map_add v v'
        map_smul' := fun r v ↦ FunctionRing.ext fun x ↦ (torusKilling φ (l x)).map_smul r v })
    fun w v ↦ FunctionRing.ext fun x ↦ by
      change torusKilling φ (l (w⁻¹ • x)) v = torusKilling φ (l x) (w • v)
      rw [← torusKilling_smul_smul w, ← smul_inv_smul w (l x)]
      exact congrArg (fun z ↦ torusKilling φ (w • z) (w • v)) (hlW _ (w⁻¹).2 x)
  choose Q hQ using fun i ↦ hres (q i) (hq i)
  refine ⟨_, fun i ↦ Q i, fun i ↦ P i, fun i ↦ ⟨(Q i).2, (P i).2⟩, fun x ↦ ?_⟩
  choose z hz using fun i ↦ exists_map_eq_gradient_map F (P i).2 x
  have hlx : l x = ∑ i, (Q i).1 (PointDerivation.map φ x) • z i := by
    refine sub_eq_zero.1 (torusKilling_separatingLeft F _ fun v ↦ ?_)
    have hd (i) : FunctionRing.derivative k _ v (res (P i)) x = torusKilling φ (z i) v := by
      rw [torusKilling_apply, hz, killingForm_gradient, FunctionRing.derivative_apply]
      exact differential_comp_linear (P i).2.1 (PointDerivation.map φ).toLinearMap x v
    have h1 := congrArg (fun g : FunctionRing k _ ↦ g x) (h v)
    simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, hd, ← hQ] at h1
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply]
    refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul]
    rfl
  rw [hlx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hz]

end StatementNotions
