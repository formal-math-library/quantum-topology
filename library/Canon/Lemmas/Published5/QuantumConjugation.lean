import Canon.Lemmas.QuantumTeichmuller.InnerGenerators
import Canon.Lemmas.QuantumTeichmuller.MappingClassAction
import Canon.Lemmas.QuantumTeichmuller.QuantumTeichmullerSpace
import Canon.Lemmas.QuantumTeichmuller.Shadow.FlipShadow
import Canon.Lemmas.QuantumTorus.AntiInvolution
import Canon.QuantumTeichmuller.PolynomialCore

/-!
# The conjugation of the quantum Teichmüller space

An involution `σ` of the scalars with `σ κ = κ⁻¹` extends to the fraction algebras of the ideal
triangulations of a surface: there is an antiautomorphism, semilinear over `σ`, that fixes the
generators.  The coordinate changes commute with it, so that the quantum Teichmüller space has a
conjugation.

## Main definitions

* `Published5.innerConj`: the conjugation of the fraction algebra of a triangulation.

## Main results

* `Published5.apply_innerConj`: coordinate changes commute with the conjugation.
* `Published5.innerConj_mem`, `Published5.innerConj_mem_polynomialCore`: the quantum Teichmüller
  space and the Chekhov–Fock algebras in it are stable under the conjugation.
-/

open MulOpposite Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField FareySet
  FareySet.IdealTriangulation

namespace Published5

/-- The antihomomorphism of a quantum torus fixes the monomials of a Laurent polynomial and acts on
the coefficients. -/
theorem antiHom_toFractionField {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*}
    [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ} {σ : R →+* R} (hσi : Function.Injective σ)
    (hσ : σ (q : R) = ((q⁻¹ : Rˣ) : R)) (hω : ∀ x, ω x x = 0) (a : QuantumTorus R q ω) :
    antiHom σ hσi hσ hω (toFractionField q ω a) = op (toFractionField q ω
      ((basis q ω).repr.symm (((basis q ω).repr a).mapRange σ (map_zero σ)))) := by
  set c := (basis q ω).repr a with hc
  have ha : a = c.sum fun k r => r • e q ω k := by
    rw [← (basis q ω).repr.symm_apply_apply a, ← hc, Module.Basis.repr_symm_apply,
      Finsupp.linearCombination_apply]
    simp only [basis_apply]
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp), ha, Finsupp.sum, Finsupp.sum, map_sum, map_sum, map_sum,
    Finset.op_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul (toFractionField q ω), antiHom_smul, antiHom_toFractionField_e, basis_apply,
    map_smul, op_smul]

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [IsDomain R]
  {κ : Rˣ} {σ : R →+* R} (hσσ : Function.Involutive σ) (hσ : σ (κ : R) = ((κ⁻¹ : Rˣ) : R))

/-- The conjugation of the fraction algebra of a triangulation: the antiautomorphism over the
involution `σ` that fixes the generators. -/
noncomputable def innerConj (T : IdealTriangulation G p cusp ι) :
    T.InnerFractionAlgebra R κ →+* (T.InnerFractionAlgebra R κ)ᵐᵒᵖ :=
  antiHom σ hσσ.injective hσ T.edgeFormInner_self

/-- The conjugation is semilinear. -/
theorem innerConj_smul (T : IdealTriangulation G p cusp ι) (r : R)
    (x : T.InnerFractionAlgebra R κ) :
    innerConj hσσ hσ T (r • x) = σ r • innerConj hσσ hσ T x :=
  antiHom_smul σ hσσ.injective hσ T.edgeFormInner_self r x

/-- The conjugation of a Laurent polynomial. -/
theorem unop_innerConj_toFractionField (T : IdealTriangulation G p cusp ι)
    (a : T.InnerChekhovFock R κ) :
    unop (innerConj hσσ hσ T (toFractionField κ T.edgeFormInner a)) =
      toFractionField κ T.edgeFormInner ((basis κ T.edgeFormInner).repr.symm
        (((basis κ T.edgeFormInner).repr a).mapRange σ (map_zero σ))) :=
  congrArg unop (antiHom_toFractionField hσσ.injective hσ T.edgeFormInner_self a)

/-- The conjugation of the product of linear factors in a coordinate change. -/
theorem mul_innerConj_prod (T : IdealTriangulation G p cusp ι) {X Z : T.InnerFractionAlgebra R κ}
    (hX : innerConj hσσ hσ T X = op X) (n : ℕ)
    (h : Z * X = ((κ ^ (2 * n) : Rˣ) : R) • (X * Z)) :
    Z * unop (innerConj hσσ hσ T
        ((List.range n).map fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • X).prod) =
      ((List.range n).map fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • X).prod * Z := by
  have h1 : unop (innerConj hσσ hσ T
      ((List.range n).map fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • X).prod) =
      ((List.range n).map fun k : ℕ =>
        1 + ((κ⁻¹ ^ (2 * (n - 1 - k) + 1) : Rˣ) : R) • X).prod := by
    have hrev : (List.range n).reverse = (List.range n).map fun k => n - 1 - k := by
      rw [List.range_eq_range', List.reverse_range', ← List.range_eq_range']
      simp
    rw [map_list_prod, unop_list_prod, List.map_map, List.map_map, ← List.map_reverse, hrev,
      List.map_map]
    refine congrArg List.prod (List.map_congr_left fun k hk => ?_)
    simp [innerConj_smul, hX, hσ]
  rw [h1, mul_prod_one_add_smul h fun k => ((κ⁻¹ ^ (2 * (n - 1 - k) + 1) : Rˣ) : R)]
  refine congrArg (fun l => List.prod l * Z) (List.map_congr_left fun k hk => ?_)
  rw [List.mem_range] at hk
  rw [← Units.val_mul, inv_pow, mul_comm, ← pow_sub κ (by omega),
    show 2 * n - (2 * (n - 1 - k) + 1) = 2 * k + 1 by omega, Units.val_pow_eq_pow_val]

variable [DecidableEq ι]

/-- The conjugation fixes the generators. -/
theorem innerConj_innerFractionGen (T : IdealTriangulation G p cusp ι) (i : ι)
    (hi : T.IsInnerEdge i) :
    innerConj hσσ hσ T (T.innerFractionGen κ i hi) = op (T.innerFractionGen κ i hi) :=
  antiHom_toFractionField_e σ hσσ.injective hσ T.edgeFormInner_self _

/-- The conjugation is an involution. -/
theorem innerConj_innerConj (T : IdealTriangulation G p cusp ι) (x : T.InnerFractionAlgebra R κ) :
    unop (innerConj hσσ hσ T (unop (innerConj hσσ hσ T x))) = x := by
  let t : T.InnerFractionAlgebra R κ →ₐ[R] T.InnerFractionAlgebra R κ :=
    { toFun := fun x => unop (innerConj hσσ hσ T (unop (innerConj hσσ hσ T x)))
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_zero' := by simp
      map_add' := fun x y => by simp
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, innerConj_smul, unop_smul, innerConj_smul, hσσ]
        simp }
  have ht : t = AlgHom.id R _ := algHom_ext_innerFractionGen fun i hi => by
    change unop (innerConj hσσ hσ T (unop (innerConj hσσ hσ T _))) = _
    rw [innerConj_innerFractionGen, unop_op, innerConj_innerFractionGen, unop_op]
    rfl
  exact DFunLike.congr_fun ht x

/-- An isomorphism of fraction algebras between two conjugations. -/
noncomputable def innerConjEquiv {T T' : IdealTriangulation G p cusp ι}
    (f : T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ) :
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ :=
  AlgEquiv.ofRingEquiv (f :=
    { toFun := fun x => unop (innerConj hσσ hσ T (f (unop (innerConj hσσ hσ T' x))))
      invFun := fun x => unop (innerConj hσσ hσ T' (f.symm (unop (innerConj hσσ hσ T x))))
      left_inv := fun x => by simp [innerConj_innerConj]
      right_inv := fun x => by simp [innerConj_innerConj]
      map_mul' := fun x y => by simp
      map_add' := fun x y => by simp }) fun r => by
    simp only [Algebra.algebraMap_eq_smul_one, RingEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [innerConj_smul, unop_smul, map_smul, innerConj_smul, hσσ]
    simp

/-- Coordinate changes commute with the conjugation. -/
theorem apply_innerConj {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ} (hΘ : IsCoordinateChange κ Θ)
    (T T' : IdealTriangulation G p cusp ι) (x : T'.InnerFractionAlgebra R κ) :
    Θ T T' (unop (innerConj hσσ hσ T' x)) = unop (innerConj hσσ hσ T (Θ T T' x)) := by
  have key : IsCoordinateChange κ fun T T' => innerConjEquiv hσσ hσ (Θ T T') := by
    have happ : ∀ (T T' : IdealTriangulation G p cusp ι) (x : T'.InnerFractionAlgebra R κ),
        innerConjEquiv hσσ hσ (Θ T T') x =
          unop (innerConj hσσ hσ T (Θ T T' (unop (innerConj hσσ hσ T' x)))) := fun _ _ _ => rfl
    have hgen : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (hi : T'.IsInnerEdge i),
        innerConjEquiv hσσ hσ (Θ T T') (T'.innerFractionGen κ i hi) =
          unop (innerConj hσσ hσ T (Θ T T' (T'.innerFractionGen κ i hi))) := fun T T' i hi => by
      rw [happ, innerConj_innerFractionGen, unop_op]
    refine ⟨fun T x => ?_, fun T T' T'' x => ?_, fun T α i hi hi' => ?_,
      fun T T' i hi hi' hf => ⟨?_, fun h hh hh' hhi => ⟨fun hs => ?_, fun hs => ?_, fun hs hc => ?_,
        fun hs hc => ?_⟩⟩⟩
    · rw [happ, hΘ.1, innerConj_innerConj]
    · rw [happ, happ, happ, innerConj_innerConj, ← hΘ.2.1]
    · rw [hgen, hΘ.2.2.1 T α i hi hi', innerConj_innerFractionGen, unop_op]
    · rw [hgen, (hΘ.2.2.2 T T' i hi hi' hf).1, map_inv₀, innerConj_innerFractionGen, unop_inv,
        unop_op]
    · have hn : (2 * T.adjacency h i : ℤ) = ((2 * (T.adjacency h i).toNat : ℕ) : ℤ) := by omega
      rw [hgen, ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hhi).1 hs, map_mul, unop_mul,
        innerConj_innerFractionGen, unop_op]
      refine mul_innerConj_prod hσσ hσ T (innerConj_innerFractionGen hσσ hσ T i hi) _ ?_
      rw [innerFractionGen_mul_comm, hn, zpow_natCast]
    · have h0 := innerFractionGen_ne_zero (R := R) κ T i hi
      have hn : (2 * T.adjacency h i : ℤ) = -((2 * (-T.adjacency h i).toNat : ℕ) : ℤ) := by omega
      rw [hgen, ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hhi).2.1 hs, map_mul, unop_mul,
        innerConj_innerFractionGen, unop_op, map_inv₀, unop_inv]
      have hX : innerConj hσσ hσ T (T.innerFractionGen κ i hi)⁻¹ =
          op (T.innerFractionGen κ i hi)⁻¹ := by
        rw [map_inv₀, innerConj_innerFractionGen, op_inv]
      have h1 := mul_innerConj_prod hσσ hσ T (Z := T.innerFractionGen κ h hh) hX
        (-T.adjacency h i).toNat ?_
      · set Q := ((List.range (-T.adjacency h i).toNat).map
          fun k : ℕ => 1 + (κ : R) ^ (2 * k + 1) • (T.innerFractionGen κ i hi)⁻¹).prod
        by_cases hQ : Q = 0
        · rw [hQ, map_zero, unop_zero, inv_zero, mul_zero, zero_mul]
        · have hQ' : unop (innerConj hσσ hσ T Q) ≠ 0 := by simpa using hQ
          rw [mul_inv_eq_iff_eq_mul₀ hQ', mul_assoc, h1, inv_mul_cancel_left₀ hQ]
      · rw [mul_inv_eq_iff_eq_mul₀ h0, smul_mul_assoc, mul_assoc, innerFractionGen_mul_comm, hn,
          mul_smul_comm, inv_mul_cancel_left₀ h0, smul_smul, ← Units.val_mul, zpow_neg,
          zpow_natCast, mul_inv_cancel, Units.val_one, one_smul]
    · rw [hgen, ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hhi).2.2.1 hs hc,
        innerConj_innerFractionGen, unop_op]
    · rw [hgen, ((hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hhi).2.2.2 hs hc, map_mul, unop_mul,
        innerConj_innerFractionGen, innerConj_innerFractionGen, unop_op, unop_op,
        innerFractionGen_mul_comm, hs]
      simp
  refine (DFunLike.congr_fun (congrFun (congrFun (key.unique hΘ) T) T')
    (unop (innerConj hσσ hσ T' x))).symm.trans ?_
  change unop (innerConj hσσ hσ T
    (Θ T T' (unop (innerConj hσσ hσ T' (unop (innerConj hσσ hσ T' x)))))) = _
  rw [innerConj_innerConj]

/-- The quantum Teichmüller space is stable under the conjugation. -/
theorem innerConj_mem (x : quantumTeichmullerSpace G p cusp ι κ) :
    (fun T => unop (innerConj hσσ hσ T (x.1 T))) ∈ quantumTeichmullerSpace G p cusp ι κ := by
  obtain ⟨Θ, hΘ⟩ := IdealTriangulation.exists_isCoordinateChange G p cusp ι R κ
  refine (quantumTeichmullerSpace.mem_iff hΘ _).2 fun T T' => ?_
  rw [apply_innerConj hσσ hσ hΘ, ← quantumTeichmullerSpace.apply_eq hΘ]

/-- The conjugate of a Laurent polynomial is one. -/
theorem innerConj_mem_polynomialCore {T : IdealTriangulation G p cusp ι}
    {x : quantumTeichmullerSpace G p cusp ι κ} (hx : x ∈ polynomialCore G p cusp ι κ T) :
    (⟨_, innerConj_mem hσσ hσ x⟩ : quantumTeichmullerSpace G p cusp ι κ) ∈
      polynomialCore G p cusp ι κ T := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨_, (unop_innerConj_toFractionField hσσ hσ T a).symm.trans
    (congrArg (fun y => unop (innerConj hσσ hσ T y)) ha)⟩

end Published5
