import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.NotCoboundary
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.InvariantForms

/-!
# The degree of a bundle as a sum of residues

If a bundle on a curve has local connections that differ from one connection of the generic fibre by
linear maps, the residues of the traces of these maps add up to the degree.

## Main results

* `Derivation.apply_det`: Jacobi's formula for the derivative of a determinant.
* `CurveField.IsLatticeFamily.finsum_placeResidue_trace`
-/

open AlgebraicSet KaehlerDifferential Matrix Module

/-- **Jacobi's formula** for the derivative of a determinant. -/
theorem Derivation.apply_det {R A n : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype n]
    [DecidableEq n] (D : Derivation R A A) (M : Matrix n n A) :
    D M.det = (M.adjugate * M.map D).trace := by
  have h (i : n) : (M.adjugate * M.map D) i i = (M.updateCol i fun j ↦ D (M j i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [Matrix.trace, diag_apply, h, det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, map_zsmul, SatakeTheory.CoarseFunctor.Lambda.derivation_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), updateCol_self, smul_eq_mul,
    mul_comm]
  congr 2
  exact Finset.prod_congr rfl fun j hj ↦ (updateCol_ne (Finset.ne_of_mem_erase hj)).symm

/-- The trace of a derivation in a basis, in terms of the determinant of the change of the basis. -/
theorem Module.Basis.sum_repr_derivation {R K V ι : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι] (δ : Derivation R K K)
    (b c : Basis ι K V) :
    ∑ i, c.repr (∑ j, δ (b.repr (c i) j) • b j) i = (b.det c)⁻¹ * δ (b.det c) := by
  have h : c.toMatrix b * b.toMatrix c = 1 := c.toMatrix_mul_toMatrix_flip b
  have h' : (b.toMatrix c).adjugate = (b.toMatrix c).det • c.toMatrix b := by
    rw [← one_mul (adjugate _), ← h, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  rw [b.det_apply, δ.apply_det, h', smul_mul, trace_smul, smul_eq_mul, inv_mul_cancel_left₀
    (b.det_apply c ▸ (b.isUnit_det c).ne_zero)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, mul_apply, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rfl

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V}

/-- **The degree of a bundle as a sum of residues**: those of the traces of local corrections of a
connection of the generic fibre. -/
theorem IsLatticeFamily.finsum_placeResidue_trace (hL : IsLatticeFamily L) {δ : Derivation k K K}
    {D : V →+ V} (hD : ∀ (f : K) v, D (f • v) = δ f • v + f • D v) {A : Place k K → End K V}
    (hA : ∀ x, ∀ v ∈ L x, D v + A x v ∈ L x) {η : Ω[K⁄k]}
    (hδ : ∀ f, δ f • η = KaehlerDifferential.D k K f) (hη : ∀ x, η ∈ regularForms x) :
    ∑ᶠ x, placeResidue x (LinearMap.trace K V (A x) • η) =
      ((chi L - finrank K V * (1 - genus k K) : ℤ) : k) := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  choose c hc using hL.exists_basis
  obtain ⟨-, h1, h2⟩ := chi_eq b c hc hb
  let E : End K V :=
    { toFun v := D v - ∑ i, δ (b.repr v i) • b i
      map_add' v w := by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' f v := by
        have h : ∑ i, δ (b.repr (f • v) i) • b i = δ f • v + f • ∑ i, δ (b.repr v i) • b i := by
          conv_rhs => rw [← b.sum_repr v]
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Derivation.leibniz, add_smul,
            Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Basis.repr_sum_self]
          rw [add_comm]
          simp only [mul_comm]
        rw [hD, h, RingHom.id_apply, smul_sub]
        abel }
  have h3 (x : Place k K) : placeResidue x (LinearMap.trace K V (A x) • η) =
      -placeResidue x (LinearMap.trace K V E • η) - (ord x (b.det (c x)) : k) := by
    have h0 : b.det (c x) ≠ 0 := (b.isUnit_det (c x)).ne_zero
    have h4 : LinearMap.trace K V (A x) + LinearMap.trace K V E +
        (b.det (c x))⁻¹ * δ (b.det (c x)) ∈ x.ring := by
      rw [← b.sum_repr_derivation δ (c x), ← map_add, LinearMap.trace_eq_matrix_trace K (c x),
        Matrix.trace, ← Finset.sum_add_distrib]
      refine sum_mem fun i _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← Finsupp.add_apply, ← map_add]
      have h5 : (A x + E) (c x i) + ∑ j, δ (b.repr (c x i) j) • b j = D (c x i) + A x (c x i) := by
        simp only [LinearMap.add_apply, E, LinearMap.coe_mk, AddHom.coe_mk]
        abel
      rw [h5]
      exact mem_basisLattice.1 (hc x ▸ hA x _ (hc x ▸ self_mem_basisLattice (c x) x i)) i
    have h5 := placeResidue_eq_zero (smul_mem_regularForms h4 (hη x))
    rw [add_smul, add_smul, mul_smul, hδ, map_add, map_add, placeResidue_inv_smul_D_eq_ord x h0]
      at h5
    linear_combination h5
  have h4 : (Function.support fun x ↦ -placeResidue x (LinearMap.trace K V E • η)).Finite :=
    (finite_setOf_placeResidue_ne_zero (LinearMap.trace K V E • η)).subset fun x hx h ↦
      hx (neg_eq_zero.2 h)
  rw [finsum_congr h3, finsum_sub_distrib h4 (h1.subset fun x hx h ↦ hx (by simp [h])),
    finsum_neg_distrib, finsum_placeResidue_eq_zero, h2, Fintype.card_fin, sub_right_comm, sub_self,
    zero_sub, neg_zero, zero_sub, Int.cast_neg]
  exact congrArg _ ((Int.castAddHom k).map_finsum h1).symm

end CurveField
