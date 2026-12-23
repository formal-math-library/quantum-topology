/-
The derivative of a family of regular elements with constant invariants.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Invariant
import Canon.Lemmas.StatementNotions.RegularSlice.RegularConjugate
import Canon.Lemmas.StatementNotions.Transporter.ConstantRank
import Canon.Lemmas.StatementNotions.Transporter.Time

/-!
# The connection of a family of regular elements

The centraliser of a regular element of a semisimple Lie algebra consists of gradients of invariant
functions.  So the derivative of a polynomial family of regular elements along which the invariant
functions are constant is orthogonal to the centralisers, and it is the bracket with a polynomial
family of elements.

## Main results

* `StatementNotions.exists_eq_gradient`: the centraliser of a regular element.
* `StatementNotions.exists_connection`: the derivative is a bracket.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module TensorProduct WithConv

universe u

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In a Lie algebra with non-degenerate Killing form the elements orthogonal to the centraliser of
`x` are brackets with `x`. -/
theorem mem_range_ad {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
    [IsKilling k L] {x y : L} (h : ∀ z, ⁅x, z⁆ = 0 → killingForm k L z y = 0) :
    y ∈ LinearMap.range (ad k L x) := by
  by_contra hy
  obtain ⟨l, hly, hl⟩ := Submodule.exists_le_ker_of_notMem hy
  have hK := IsKilling.killingForm_nondegenerate k L
  obtain ⟨z, rfl⟩ := ((killingForm k L).toDual hK).surjective l
  refine hly (h z (hK.1 _ fun w ↦ ?_))
  rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply, neg_eq_zero]
  exact hl ⟨w, rfl⟩

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

include t he

/-- The centraliser of a regular element consists of gradients of invariant functions. -/
theorem exists_eq_gradient {x z : PointDerivation k H}
    (hx : finrank k (LinearMap.ker (ad k (PointDerivation k H) x)) ≤ rank k (PointDerivation k H))
    (hz : ⁅x, z⁆ = 0) :
    ∃ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, z = gradient P x := by
  obtain ⟨g, s, hs, hg⟩ := exists_adjoint_eq_add t he hx
  have hgz : ⁅e + s, lieAdjointRepresentation k H g z⁆ = 0 := by
    rw [← hg]
    exact (PointDerivation.adjoint_bracket g.ofConv x z).symm.trans (by rw [hz, map_zero])
  have hP := sliceInvariant_mem t he (killingForm k _ (lieAdjointRepresentation k H g z))
  refine ⟨_, hP, ((lieAdjointRepresentation k H).apply_bijective g).1 ?_⟩
  rw [← gradient_adjoint hP, hg]
  exact eq_gradient_of_lie_eq_zero t he hs hgz

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **The connection.**  The derivative of a polynomial family of regular elements along which the
invariant functions are constant is a bracket with the family. -/
theorem exists_connection {m : FunctionRing k (k × V) ⊗[k] PointDerivation k H}
    (hreg : ∀ s v, finrank k (LinearMap.ker (ad k (PointDerivation k H) (valueAt (s, v) m))) =
      rank k (PointDerivation k H))
    (hP : ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, ∀ s v,
      P (valueAt (s, v) m) = P (valueAt (0, v) m)) :
    ∃ a : FunctionRing k (k × V) ⊗[k] PointDerivation k H,
      derive _ (timeDerivation k V) m = ⁅a, m⁆ := by
  have hr (p q : k × V) :
      finrank k (LinearMap.range (ad k (PointDerivation k H) (valueAt p m))) ≤
        finrank k (LinearMap.range (ad k (PointDerivation k H) (valueAt q m))) := by
    have hp := (ad k (PointDerivation k H) (valueAt p m)).finrank_range_add_finrank_ker
    have hq := (ad k (PointDerivation k H) (valueAt q m)).finrank_range_add_finrank_ker
    have := (hreg p.1 p.2).trans (hreg q.1 q.2).symm
    rw [Prod.mk.eta, Prod.mk.eta] at this
    omega
  have hl (l : FunctionRing k (k × V) →ₗ[k] k) :
      TensorProduct.rid k _ (l.lTensor _ (TensorProduct.comm k _ _ m)) =
        TensorProduct.lid k (PointDerivation k H) (l.rTensor _ m) := by
    clear hreg hP hr
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add m m' h h' => simp only [map_add, h, h']
    | tmul q x => simp
  obtain ⟨a, ha⟩ := exists_apply_eq (T := ad (FunctionRing k (k × V)) _ m)
    (T' := fun p ↦ ad k _ (valueAt p m)) (fun p ↦ valueAt_lie p m) hr
    (b := derive _ (timeDerivation k V) m) fun p ↦ mem_range_ad fun z hz ↦ by
      obtain ⟨P, hP', rfl⟩ := exists_eq_gradient t he (hreg p.1 p.2).le hz
      rw [killingForm_gradient]
      obtain ⟨a, ha⟩ := exists_chainRule hP'.1 (TensorProduct.comm k _ _ m)
      have h1 := (ha (evalAt p)).2 ((evalAt p).toLinearMap ∘ₗ (timeDerivation k V : _ →ₗ[k] _))
        fun a b ↦ by simp [mul_comm]
      have h2 := evalAt_timeDerivation_congr (p := a) (v := p.2) (x := p.2)
        (p' := algebraMap k _ (P (valueAt (0, p.2) m))) (fun s ↦ by
          rw [(ha _).1, hl, AlgHom.commutes]
          exact hP P hP' s p.2) p.1
      rw [hl, hl, LinearMap.rTensor_comp_apply] at h1
      rw [Derivation.map_algebraMap, map_zero] at h2
      exact h1.symm.trans h2
  exact ⟨-a, by rw [neg_lie, lie_skew, ← ha, ad_apply]⟩

end StatementNotions
