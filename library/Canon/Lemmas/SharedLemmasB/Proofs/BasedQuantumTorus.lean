import Canon.Bridge.Proofs.MullerSkein.Fractions
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Skein.BasedQuantumTorus

/-!
# The two definitions of a based quantum torus agree

`Skein.BasedQuantumTorus` is made from a commutative group with a biadditive integer form,
`Canon.BasedQuantumTorus` from an integer square matrix. The second notion is the first one for the
free groups `ι → ℤ` of finite rank: every form on such a group has exactly one matrix and every
matrix belongs to exactly one form, and then the algebras are isomorphic by exactly one isomorphism
that sends monomials to monomials.

## Main results

* `SharedLemmasB.existsUnique_form_of_matrix`: the forms and the matrices.
* `SharedLemmasB.existsUnique_basedQuantumTorus_algEquiv`: the isomorphism.
-/

namespace SharedLemmasB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A biadditive form on `ι → ℤ` is given by the matrix of its values on the unit vectors. -/
theorem form_eq_dotProduct {form : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {L : Matrix ι ι ℤ}
    (h : ∀ i j, form (Pi.single i 1) (Pi.single j 1) = L i j) (a b : ι → ℤ) :
    form a b = a ⬝ᵥ L.mulVec b := by
  have hs (i : ι) (n : ℤ) : (Pi.single i n : ι → ℤ) = n • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [← Finset.univ_sum_single a, ← Finset.univ_sum_single b]
  simp only [map_sum, AddMonoidHom.finsetSum_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_comm.trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [hs i, hs j, map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, h]
  simp only [smul_eq_mul]
  ring

/-- Every integer matrix is the matrix of exactly one biadditive form on `ι → ℤ`. -/
theorem existsUnique_form_of_matrix (L : Matrix ι ι ℤ) :
    ∃! form : (ι → ℤ) →+ (ι → ℤ) →+ ℤ,
      ∀ i j, form (Pi.single i 1) (Pi.single j 1) = L i j := by
  refine ⟨AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => a ⬝ᵥ L.mulVec b) fun b c => by
    rw [Matrix.mulVec_add, dotProduct_add]) fun a b => by
      ext c
      exact add_dotProduct a b _, fun i j => by simp, fun f hf => ?_⟩
  exact AddMonoidHom.ext fun a => AddMonoidHom.ext fun b => form_eq_dotProduct hf a b

/-- The based quantum torus of a biadditive form on `ι → ℤ` is that of the matrix of the form, by
exactly one isomorphism that sends every element of the first basis to the monomial with the same
exponent. -/
theorem existsUnique_basedQuantumTorus_algEquiv {R : Type*} [CommRing R] (u : Rˣ)
    {form : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {L : Matrix ι ι ℤ}
    (h : ∀ i j, form (Pi.single i 1) (Pi.single j 1) = L i j) :
    ∃! e : Skein.BasedQuantumTorus R u form ≃ₐ[R] Canon.BasedQuantumTorus u L,
      ∀ a, e (Skein.BasedQuantumTorus.X u form a) = Canon.BasedQuantumTorus.monomial u L a := by
  let f : Skein.QuantumTorus R u form →ₐ[R] Canon.BasedQuantumTorus u L :=
    Skein.QuantumTorus.lift (Canon.BasedQuantumTorus.monomial u L)
      (fun a b => by rw [Canon.BasedQuantumTorus.monomial_mul_monomial, form_eq_dotProduct h])
      (Canon.BasedQuantumTorus.monomial_zero u L)
  let g : Canon.BasedQuantumTorus u L →ₐ[R] Skein.QuantumTorus R u form :=
    Canon.BasedQuantumTorus.lift (Skein.QuantumTorus.e u form) Skein.QuantumTorus.e_zero
      fun a b => by rw [Skein.QuantumTorus.e_mul_e, form_eq_dotProduct h]
  have hf (a) : f (Skein.QuantumTorus.e u form a) = Canon.BasedQuantumTorus.monomial u L a :=
    Skein.QuantumTorus.lift_e _ _ _ a
  have hg (a) : g (Canon.BasedQuantumTorus.monomial u L a) = Skein.QuantumTorus.e u form a :=
    Canon.BasedQuantumTorus.lift_monomial _ _ _ a
  refine ⟨AlgEquiv.ofAlgHom f g (Canon.BasedQuantumTorus.algHom_ext fun a => ?_)
    (Skein.QuantumTorus.algHom_ext fun a => ?_), hf, fun e he => ?_⟩
  · exact (congrArg f (hg a)).trans (hf a)
  · exact (congrArg g (hf a)).trans (hg a)
  · refine AlgEquiv.coe_toAlgHom_injective (Skein.QuantumTorus.algHom_ext fun a => ?_)
    exact (he a).trans (hf a).symm

end SharedLemmasB
