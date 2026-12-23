/-
The directions of a slice that consists of conjugates of the points of a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Section
import Canon.Lemmas.StatementNotions.SliceTransport.Conjugates
import Canon.Lemmas.StatementNotions.SliceTransport.Derivatives

/-!
# Directions of a slice

Let the points of an affine space `S` of linear forms be represented by the conjugates `κ v` of the
points of a Kostant slice by a polynomial family of points of the group.  As `κ` has a polynomial
left inverse, the directions of `S` are the derivatives of `κ` at each point.

## Main results

* `StatementNotions.exists_direction`: the directions of `S`.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module Polynomial TensorProduct WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f) {g : SliceSpace f → PointGroup G}
  (hg : IsPolynomialFamily g) {κ : SliceSpace f → G.LieAlg}
  (hκ : ∀ v : SliceSpace f, lieAdjointRepresentation ℂ G.functions (g v) (e + v) = κ v)
  {A : SliceSpace f → SliceSpace f →ₗ[ℂ] G.LieAlg}
  (hA : ∀ (φ : G.functions) v w, differential (fun u ↦ (g u).ofConv φ) v w =
    unitDerivative (A v w) fun k ↦ (k * g v).ofConv φ)
  {S : AffineSubspace ℂ (Dual ℂ G.LieAlg)}
  (hS : (S : Set (Dual ℂ G.LieAlg)) = Set.range fun v ↦ killingForm ℂ G.LieAlg (κ v))

include hehf hg hκ hA hS in
/-- The directions of the slice at each of its points. -/
theorem exists_direction [ConnectedSpace (PrimeSpectrum G.functions)]
    [Algebra.Smooth ℂ G.functions] (v : SliceSpace f) {d : Dual ℂ G.LieAlg} (hd : d ∈ S.direction) :
    ∃ w : SliceSpace f, d = killingForm ℂ G.LieAlg
      (lieAdjointRepresentation ℂ G.functions (g v) w + ⁅A v w, κ v⁆) := by
  let b := finBasis ℂ (SliceSpace f)
  choose P hP hPκ using fun i ↦ exists_forall_apply_conjugates_eq hκ hehf (b.coord i)
  -- the slice contains the line through the point in this direction
  have hline (t : ℂ) : ∃ u, κ u = κ v + t • killingVector d := by
    have h : t • d + killingForm ℂ G.LieAlg (κ v) ∈ (S : Set (Dual ℂ G.LieAlg)) :=
      S.vadd_mem_of_mem_direction (S.direction.smul_mem t hd) (hS.ge ⟨v, rfl⟩)
    obtain ⟨u, hu⟩ := hS.le h
    refine ⟨u, killingVector.symm.injective ?_⟩
    rw [map_add, map_smul, LinearEquiv.symm_apply_apply, add_comm]
    exact hu
  choose u hu using hline
  choose p hp using fun i ↦
    (isDifferential_differential (hP i) (κ v) (killingVector d)).imp fun _ h ↦ h.1
  have hpu (t : ℂ) : ∑ i, (p i).eval t • b i = u t := by
    rw [← b.sum_repr (u t)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp, ← hu, hPκ]; rfl
  refine ⟨∑ i, (p i).coeff 1 • b i, LinearMap.ext fun η ↦ ?_⟩
  rw [← differential_killingForm hg hκ hA]
  obtain ⟨a, ha⟩ := exists_chainRule (P := fun u ↦ killingForm ℂ G.LieAlg (κ u) η)
    (isPolynomialMap_conjugates hκ hg ((killingForm ℂ G.LieAlg).flip η)) (∑ i, b i ⊗ₜ[ℂ] p i)
  have hval (φ : ℂ[X] →ₗ[ℂ] ℂ) : TensorProduct.rid ℂ (SliceSpace f)
      (φ.lTensor _ (∑ i, b i ⊗ₜ[ℂ] p i)) = ∑ i, φ (p i) • b i := by simp
  have ha' : a = C (killingForm ℂ G.LieAlg (κ v) η) + C (d η) * X := Polynomial.funext fun t ↦ by
    have h := (ha (aeval t)).1
    simp only [hval, AlgHom.toLinearMap_apply, coe_aeval_eq_eval, hpu, hu] at h
    rw [h, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, killingForm_killingVector,
      eval_add, eval_mul, eval_C, eval_C, eval_X, smul_eq_mul, mul_comm]
  have h0 : u 0 = v := b.ext_elem fun i ↦ by
    have h := hPκ i (u 0)
    rw [hu, zero_smul, add_zero, hPκ] at h
    exact h.symm
  have h1 := (ha (aeval 0)).2 (lcoeff ℂ 1) fun a b ↦ by
    simp [mul_coeff_one, coeff_zero_eq_eval_zero]
  simpa only [hval, AlgHom.toLinearMap_apply, coe_aeval_eq_eval, hpu, lcoeff_apply, h0, ha',
    coeff_add, coeff_C_succ, zero_add, coeff_C_mul, coeff_X_one, mul_one] using h1

end StatementNotions
