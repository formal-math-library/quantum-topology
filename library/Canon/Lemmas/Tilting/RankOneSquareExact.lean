/-
The Weyl filtration of the tensor square of the natural module in rank one.
-/
import Canon.Lemmas.Tilting.RankOneSquare
import Canon.Lemmas.Tilting.RankOneUniversal
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.QuantumGroup.RestrictedWeightShift

/-!
# The Weyl filtration of the tensor square of the natural module in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field
of characteristic zero, `q = ζ ^ d`, and `W(n)` the Weyl module of highest weight `n`.  The
tensor square of the natural module `W(1)` has the basis `x_a ⊗ x_b`, `a, b ≤ 1`.

* `Tilting.squareForm`: the linear form with the values `1` on `x_0 ⊗ x_1` and `-q⁻¹` on
  `x_1 ⊗ x_0`, a homomorphism to the trivial representation (`Tilting.isRepHom_squareForm`).
* `Tilting.squareLift`: the homomorphism from `W(2)` that sends the generator to `x_0 ⊗ x_0`;
  it is injective (`Tilting.squareLift_injective`).
* `Tilting.exists_exact_weylModule_tensorSquare`: the exact sequence
  `0 → W(2) → W(1) ⊗ W(1) → W(0) → 0` of representations, at every `ζ`.
* `Tilting.not_exists_linearEquiv_tensorSquare_prod`: when `q ^ 2 = -1` the sequence does not
  split, the tensor square is not the direct sum of `W(2)` and `W(0)`.
* `Tilting.squareInvariant`: the vector `x_0 ⊗ x_1 - q⁻¹ x_1 ⊗ x_0`, of weight `0` and killed by
  the divided powers `E^(r)` and `F^(r)`, `r ≠ 0`.
* `Tilting.exists_linearEquiv_tensorSquare_prod`: when `q ^ 2 ≠ -1` the tensor square is
  isomorphic to the direct sum of `W(2)` and `W(0)`.
-/

namespace Tilting

open QuantumGroup Module Finset
open scoped TensorProduct

section Exact

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
  (x : I → ℤ) (hx : x default = ((1 : ℕ) : ℤ))

omit [Algebra ℚ k] in
include hx in
/-- The four vectors `x_a ⊗ x_b`, `a, b ≤ 1`, of the tensor square of the natural module in rank
one are linearly independent. -/
theorem linearIndependent_weylTmul_natural :
    LinearIndependent k (fun p : Fin 2 × Fin 2 => weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (span_weylTmul_natural C ζ x hx).ge
    (by rw [finrank_tensorModule_weylModule C ζ x x 1 1 hx hx]; rfl)

/-- The linear form on the tensor square of the natural module in rank one with the values `1`
on `x_0 ⊗ x_1`, `-q⁻¹` on `x_1 ⊗ x_0` and `0` on `x_0 ⊗ x_0` and on `x_1 ⊗ x_1`. -/
noncomputable def squareForm :
    TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ x) →ₗ[k] k :=
  (Basis.mk (linearIndependent_weylTmul_natural C ζ x hx)
    (span_weylTmul_natural C ζ x hx).ge).constr k fun p =>
      if p = (0, 1) then 1 else if p = (1, 0) then -(((ζ ^ C.d default)⁻¹ : kˣ) : k) else 0

omit [Algebra ℚ k] in
/-- The values of the linear form `squareForm` on the vectors `x_a ⊗ x_b`. -/
theorem squareForm_weylTmul (p : Fin 2 × Fin 2) :
    squareForm C ζ x hx (weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) =
      if p = (0, 1) then 1 else if p = (1, 0) then -(((ζ ^ C.d default)⁻¹ : kˣ) : k) else 0 := by
  have h := (Basis.mk (linearIndependent_weylTmul_natural C ζ x hx)
    (span_weylTmul_natural C ζ x hx).ge).constr_basis k (fun p : Fin 2 × Fin 2 =>
      if p = (0, 1) then (1 : k) else
        if p = (1, 0) then -(((ζ ^ C.d default)⁻¹ : kˣ) : k) else 0) p
  rw [Basis.mk_apply] at h
  exact h

/-- The linear form `squareForm` kills `F (x_0 ⊗ x_0) = q⁻¹ x_0 ⊗ x_1 + x_1 ⊗ x_0`. -/
theorem squareForm_F_smul_weylTmul_zero_zero :
    squareForm C ζ x hx (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 •
      weylTmul C ζ x x 0 0) = 0 := by
  have h01 : squareForm C ζ x hx (weylTmul C ζ x x 0 1) = 1 := by
    have h := squareForm_weylTmul C ζ x hx (0, 1)
    rwa [if_pos rfl] at h
  have h10 : squareForm C ζ x hx (weylTmul C ζ x x 1 0) =
      -(((ζ ^ C.d default)⁻¹ : kˣ) : k) := by
    have h := squareForm_weylTmul C ζ x hx (1, 0)
    rwa [if_neg (by decide), if_pos rfl] at h
  rw [F_smul_weylTmul_natural_zero_zero C ζ x hx, map_add, map_smul]
  rw [h01, h10, smul_eq_mul, mul_one, add_neg_cancel]

include hx in
/-- The linear form `squareForm` kills the vectors of nonzero weight. -/
theorem squareForm_eq_zero_of_mem_weightSpace {z : I → ℤ} (hz : z default ≠ 0)
    {v : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ x)}
    (hv : v ∈ RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) z) :
    squareForm C ζ x hx v = 0 := by
  have h := RestrictedUq.weightSpace_le_span_image _ _ _ (weylTmul_natural_mem_weightSpace C ζ x hx)
    (span_weylTmul_natural C ζ x hx) _ hv
  have hle : Submodule.span k ((fun p : Fin 2 × Fin 2 => weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) ''
      {p | (fun _ : I => 2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ)) = z}) ≤
      LinearMap.ker (squareForm C ζ x hx) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b⟩, hp, rfl⟩
    have h0 := congrFun hp default
    rw [SetLike.mem_coe, LinearMap.mem_ker, squareForm_weylTmul]
    fin_cases a <;> fin_cases b <;> simp at h0 ⊢
    · exact absurd h0.symm hz
    · exact absurd h0.symm hz
  exact LinearMap.mem_ker.1 (hle h)

include hx in
/-- In the tensor square of the natural module, `E (x_1 ⊗ x_1) = F (x_0 ⊗ x_0)`. -/
theorem E_smul_weylTmul_natural_one_one :
    RestrictedUq.E (RootDatum.rootLattice C) k ζ default 1 • weylTmul C ζ x x 1 1 =
      RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • weylTmul C ζ x x 0 0 := by
  have hE : ∀ r : ℕ, r ≠ 0 →
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
      (RestrictedUq.E (RootDatum.rootLattice C) k ζ default r) (weylTmul C ζ x x 0 0) = 0 := by
    intro r hr
    have h := E_smul_weylTmul_zero_left C ζ x x 1 hx r 0
    rw [if_neg (by omega)] at h
    exact h
  have h := RestrictedUq.E_apply_F_apply_of_highestWeight
    (weylTmul_natural_mem_weightSpace C ζ x hx (0, 0)) default hE 1 2
  rw [if_pos (by norm_num)] at h
  rw [← F_two_smul_weylTmul_natural_zero_zero C ζ x hx]
  refine h.trans ?_
  have e : qBinomialInt (ζ ^ C.d default)
      ((2 : ℤ) - 2 * ((((0, 0) : Fin 2 × Fin 2).1 : ℕ) : ℤ) -
        2 * ((((0, 0) : Fin 2 × Fin 2).2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) 1 =
      (1 : k) := by
    have e1 : ((2 : ℤ) - 2 * ((((0, 0) : Fin 2 × Fin 2).1 : ℕ) : ℤ) -
        2 * ((((0, 0) : Fin 2 × Fin 2).2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) =
        ((1 : ℕ) : ℤ) := by
      norm_num
    rw [e1, qBinomialInt_natCast, qBinomial_self]
  rw [e, one_smul]
  rfl

include hx in
/-- The linear form `squareForm` is a homomorphism of representations from the tensor square of
the natural module to the trivial representation. -/
theorem isRepHom_squareForm :
    Hopf.IsRepHom
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
      (Hopf.trivialRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
      (squareForm C ζ x hx) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators_of_unique C k ζ) ?_
  rintro a ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | h)
  · obtain rfl := Unique.eq_default i
    refine (Basis.mk (linearIndependent_weylTmul_natural C ζ x hx)
      (span_weylTmul_natural C ζ x hx).ge).ext fun p => ?_
    rw [Basis.mk_apply]
    change squareForm C ζ x hx (RestrictedUq.E (RootDatum.rootLattice C) k ζ default r •
        weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) =
      Coalgebra.counit (R := k) (RestrictedUq.E (RootDatum.rootLattice C) k ζ default r) *
        squareForm C ζ x hx (weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ))
    rw [RestrictedUq.counit_E]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [RestrictedUq.E_zero, one_smul, if_pos rfl, one_mul]
    · rw [if_neg hr.ne', zero_mul]
      have hwt := RestrictedUq.E_apply_mem_weightSpace
        (weylTmul_natural_mem_weightSpace C ζ x hx p) r
      by_cases hz : (2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ) + 2 * (r : ℤ)) = 0
      · obtain ⟨a, b⟩ := p
        have hab : a = 1 ∧ b = 1 ∧ r = 1 := by
          fin_cases a <;> fin_cases b <;> simp at hz ⊢ <;> omega
        obtain ⟨rfl, rfl, rfl⟩ := hab
        exact (congrArg (squareForm C ζ x hx) (E_smul_weylTmul_natural_one_one C ζ x hx)).trans
          (squareForm_F_smul_weylTmul_zero_zero C ζ x hx)
      · exact squareForm_eq_zero_of_mem_weightSpace C ζ x hx hz hwt
  · obtain rfl := Unique.eq_default i
    refine (Basis.mk (linearIndependent_weylTmul_natural C ζ x hx)
      (span_weylTmul_natural C ζ x hx).ge).ext fun p => ?_
    rw [Basis.mk_apply]
    change squareForm C ζ x hx (RestrictedUq.F (RootDatum.rootLattice C) k ζ default r •
        weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) =
      Coalgebra.counit (R := k) (RestrictedUq.F (RootDatum.rootLattice C) k ζ default r) *
        squareForm C ζ x hx (weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ))
    rw [RestrictedUq.counit_F]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [RestrictedUq.F_zero, one_smul, if_pos rfl, one_mul]
    · rw [if_neg hr.ne', zero_mul]
      have hwt := RestrictedUq.F_apply_mem_weightSpace
        (weylTmul_natural_mem_weightSpace C ζ x hx p) r
      by_cases hz : (2 - 2 * ((p.1 : ℕ) : ℤ) - 2 * ((p.2 : ℕ) : ℤ) - 2 * (r : ℤ)) = 0
      · obtain ⟨a, b⟩ := p
        have hab : a = 0 ∧ b = 0 ∧ r = 1 := by
          fin_cases a <;> fin_cases b <;> simp at hz ⊢ <;> omega
        obtain ⟨rfl, rfl, rfl⟩ := hab
        exact squareForm_F_smul_weylTmul_zero_zero C ζ x hx
      · exact squareForm_eq_zero_of_mem_weightSpace C ζ x hx hz hwt
  · refine (Basis.mk (linearIndependent_weylTmul_natural C ζ x hx)
      (span_weylTmul_natural C ζ x hx).ge).ext fun p => ?_
    rw [Basis.mk_apply]
    have hp := weylTmul_natural_mem_weightSpace C ζ x hx p
    rcases h with rfl | rfl
    · change squareForm C ζ x hx (RestrictedUq.K (RootDatum.rootLattice C) k ζ
          ((RootDatum.rootLattice C).root default) • weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) =
        Coalgebra.counit (R := k) (RestrictedUq.K (RootDatum.rootLattice C) k ζ
          ((RootDatum.rootLattice C).root default)) *
          squareForm C ζ x hx (weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ))
      rw [RestrictedUq.counit_K, one_mul]
      refine (congrArg (squareForm C ζ x hx) (hp default).1).trans ?_
      rw [map_smul, squareForm_weylTmul]
      obtain ⟨a, b⟩ := p
      fin_cases a <;> fin_cases b <;> simp
    · change squareForm C ζ x hx (RestrictedUq.K (RootDatum.rootLattice C) k ζ
          (-(RootDatum.rootLattice C).root default) • weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ)) =
        Coalgebra.counit (R := k) (RestrictedUq.K (RootDatum.rootLattice C) k ζ
          (-(RootDatum.rootLattice C).root default)) *
          squareForm C ζ x hx (weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ))
      rw [RestrictedUq.counit_K, one_mul]
      refine (congrArg (squareForm C ζ x hx)
        (RestrictedUq.K_neg_root_apply_of_mem_weightSpace hp default)).trans ?_
      rw [map_smul, squareForm_weylTmul]
      obtain ⟨a, b⟩ := p
      fin_cases a <;> fin_cases b <;> simp

/-- The linear map from the Weyl module of highest weight `2` to the tensor square of the
natural module in rank one that sends the coordinate vectors to `x_0 ⊗ x_0`, `F (x_0 ⊗ x_0)` and
`F^(2) (x_0 ⊗ x_0)`. -/
noncomputable def squareLift (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ)) :
    WeylModule C k ζ y →ₗ[k]
      TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ x) :=
  weylLift C k ζ y 2 hy
    (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ x)) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) (weylTmul C ζ x x 0 0)

include hx in
/-- The map `squareLift` is a homomorphism of representations. -/
theorem isRepHom_squareLift (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ)) :
    Hopf.IsRepHom (WeylModule.action C k ζ y)
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
      (squareLift C ζ x y hy) := by
  refine isRepHom_weylLift C k ζ y 2 hy _ _ ?_ (fun r hr => ?_) fun r hr => ?_
  · have h := weylTmul_natural_mem_weightSpace C ζ x hx (0, 0)
    have e : (fun _ : I => (2 : ℤ) - 2 * ((((0, 0) : Fin 2 × Fin 2).1 : ℕ) : ℤ) -
        2 * ((((0, 0) : Fin 2 × Fin 2).2 : ℕ) : ℤ)) = y := by
      funext i
      rw [Unique.eq_default i, hy]
      norm_num
    rw [e] at h
    exact h
  · have h := E_smul_weylTmul_zero_left C ζ x x 1 hx r 0
    rw [if_neg (by omega)] at h
    exact h
  · exact F_smul_tensorModule_eq_zero C ζ x x 1 1 hx hx (by omega) _

include hx in
/-- The map `squareLift` in coordinates. -/
theorem squareLift_apply (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ))
    (w : WeylModule C k ζ y) :
    squareLift C ζ x y hy w =
      WeylModule.rankOneCoord C k ζ y 2 hy w 0 • weylTmul C ζ x x 0 0 +
        WeylModule.rankOneCoord C k ζ y 2 hy w 1 •
          (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • weylTmul C ζ x x 0 0) +
        WeylModule.rankOneCoord C k ζ y 2 hy w 2 • weylTmul C ζ x x 1 1 := by
  rw [squareLift, weylLift_apply, Fin.sum_univ_three,
    ← F_two_smul_weylTmul_natural_zero_zero C ζ x hx]
  congr 2
  change _ • (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 0 • weylTmul C ζ x x 0 0) = _
  rw [RestrictedUq.F_zero, one_smul]

include hx in
/-- The linear form `squareForm` kills the image of `squareLift`. -/
theorem squareForm_squareLift (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ))
    (w : WeylModule C k ζ y) : squareForm C ζ x hx (squareLift C ζ x y hy w) = 0 := by
  have h00 : squareForm C ζ x hx (weylTmul C ζ x x 0 0) = 0 := by
    have h := squareForm_weylTmul C ζ x hx (0, 0)
    rwa [if_neg (by decide), if_neg (by decide)] at h
  have h11 : squareForm C ζ x hx (weylTmul C ζ x x 1 1) = 0 := by
    have h := squareForm_weylTmul C ζ x hx (1, 1)
    rwa [if_neg (by decide), if_neg (by decide)] at h
  rw [squareLift_apply C ζ x hx, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul,
    LinearMap.map_smul, h00, h11, squareForm_F_smul_weylTmul_zero_zero, smul_zero, smul_zero,
    smul_zero, add_zero, add_zero]

include hx in
/-- The map `squareLift` is injective. -/
theorem squareLift_injective (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ)) :
    Function.Injective (squareLift C ζ x y hy) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [squareLift_apply C ζ x hx, F_smul_weylTmul_natural_zero_zero C ζ x hx] at hw
  have hsum : ∑ p : Fin 2 × Fin 2,
      (if p = (0, 0) then WeylModule.rankOneCoord C k ζ y 2 hy w 0
        else if p = (0, 1) then WeylModule.rankOneCoord C k ζ y 2 hy w 1 *
            (((ζ ^ C.d default)⁻¹ : kˣ) : k)
        else if p = (1, 0) then WeylModule.rankOneCoord C k ζ y 2 hy w 1
        else WeylModule.rankOneCoord C k ζ y 2 hy w 2) •
        weylTmul C ζ x x (p.1 : ℕ) (p.2 : ℕ) = 0 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [← hw]
    simp only [Prod.mk.injEq, Fin.isValue, and_self, if_true, and_false, if_false,
      Fin.val_zero, Fin.val_one, zero_ne_one, one_ne_zero, and_true]
    rw [smul_add, smul_smul]
    abel
  have hli := Fintype.linearIndependent_iff.1 (linearIndependent_weylTmul_natural C ζ x hx) _ hsum
  have h0 := hli (0, 0)
  have h1 := hli (1, 0)
  have h2 := hli (1, 1)
  rw [if_pos rfl] at h0
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl] at h1
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)] at h2
  apply (WeylModule.rankOneCoord C k ζ y 2 hy).injective
  rw [map_zero]
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

omit [Algebra ℚ k] in
/-- The composite of the linear form `squareForm` with the inverse of the coordinate of the Weyl
module of highest weight `0` is surjective. -/
theorem surjective_weylZeroEquiv_symm_comp_squareForm :
    Function.Surjective ((weylZeroEquiv C k ζ).symm.toLinearMap ∘ₗ squareForm C ζ x hx) := by
  refine (weylZeroEquiv C k ζ).symm.surjective.comp fun c => ⟨c • weylTmul C ζ x x 0 1, ?_⟩
  have h := squareForm_weylTmul C ζ x hx (0, 1)
  rw [if_pos rfl] at h
  rw [LinearMap.map_smul]
  exact (congrArg (fun d => c • d) h).trans (mul_one c)

include hx in
/-- The image of `squareLift` is the kernel of the linear form `squareForm`: both have dimension
three. -/
theorem range_squareLift (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ)) :
    LinearMap.range (squareLift C ζ x y hy) =
      LinearMap.ker ((weylZeroEquiv C k ζ).symm.toLinearMap ∘ₗ squareForm C ζ x hx) := by
  have hle : LinearMap.range (squareLift C ζ x y hy) ≤
      LinearMap.ker ((weylZeroEquiv C k ζ).symm.toLinearMap ∘ₗ squareForm C ζ x hx) := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, squareForm_squareLift C ζ x hx, map_zero]
  have hfin : Module.Finite k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ x)) :=
    Module.Finite.of_basis (Basis.mk (linearIndependent_weylTmul_natural C ζ x hx)
      (span_weylTmul_natural C ζ x hx).ge)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearMap.finrank_range_of_inj (squareLift_injective C ζ x hx y hy)
  have h2 := LinearMap.finrank_range_add_finrank_ker
    ((weylZeroEquiv C k ζ).symm.toLinearMap ∘ₗ squareForm C ζ x hx)
  rw [LinearMap.range_eq_top.2 (surjective_weylZeroEquiv_symm_comp_squareForm C ζ x hx),
    finrank_top, (weylZeroEquiv C k ζ).finrank_eq, Module.finrank_self,
    finrank_tensorModule_weylModule C ζ x x 1 1 hx hx] at h2
  rw [h1, finrank_weylModule_of_unique C ζ y 2 hy]
  omega

include hx in
/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tensor square of the
natural module has a Weyl filtration with the Weyl modules of highest weights `2` and `0`:
there is an exact sequence of representations `0 → W(2) → W(1) ⊗ W(1) → W(0) → 0`, where
`W(n)` is the Weyl module of highest weight `n`. -/
theorem exists_exact_weylModule_tensorSquare (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ)) :
    ∃ (f : WeylModule C k ζ y →ₗ[k] WeylModule C k ζ x ⊗[k] WeylModule C k ζ x)
      (g : WeylModule C k ζ x ⊗[k] WeylModule C k ζ x →ₗ[k] WeylModule C k ζ 0),
      Hopf.IsRepHom (WeylModule.action C k ζ y)
        (Hopf.tensorRep (WeylModule.action C k ζ x) (WeylModule.action C k ζ x)) f ∧
      Hopf.IsRepHom (Hopf.tensorRep (WeylModule.action C k ζ x) (WeylModule.action C k ζ x))
        (WeylModule.action C k ζ 0) g ∧
      Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g := by
  have hg := (isRepHom_weylZeroEquiv C k ζ).symm.comp (isRepHom_squareForm C ζ x hx)
  exact ⟨squareLift C ζ x y hy, (weylZeroEquiv C k ζ).symm.toLinearMap ∘ₗ squareForm C ζ x hx,
    fun a => LinearMap.ext fun w => (isRepHom_squareLift C ζ x hx y hy).apply a w,
    fun a => LinearMap.ext fun t => hg.apply a t,
    squareLift_injective C ζ x hx y hy, surjective_weylZeroEquiv_symm_comp_squareForm C ζ x hx,
    range_squareLift C ζ x hx y hy⟩

include hx in
/-- When `q ^ 2 = -1` the tensor square of the natural module in rank one is not isomorphic to
the direct sum of the Weyl modules of highest weights `2` and `0`: it is indecomposable. -/
theorem not_exists_linearEquiv_tensorSquare_prod (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1)
    (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ)) :
    ¬ ∃ e : WeylModule C k ζ x ⊗[k] WeylModule C k ζ x ≃ₗ[k]
        WeylModule C k ζ y × WeylModule C k ζ 0,
      ∀ (a : RestrictedUq (RootDatum.rootLattice C) k ζ)
        (t : WeylModule C k ζ x ⊗[k] WeylModule C k ζ x),
        e (Hopf.tensorRep (WeylModule.action C k ζ x) (WeylModule.action C k ζ x) a t) =
          (WeylModule.action C k ζ y a (e t).1, WeylModule.action C k ζ 0 a (e t).2) := by
  rintro ⟨e, he⟩
  have hp : ∀ (a : RestrictedUq (RootDatum.rootLattice C) k ζ)
      (t : WeylModule C k ζ x ⊗[k] WeylModule C k ζ x),
      e.symm ((e (Hopf.tensorRep (WeylModule.action C k ζ x) (WeylModule.action C k ζ x) a t)).1,
        (0 : WeylModule C k ζ 0)) =
      Hopf.tensorRep (WeylModule.action C k ζ x) (WeylModule.action C k ζ x) a
        (e.symm ((e t).1, 0)) := by
    intro a t
    apply e.injective
    rw [he a (e.symm ((e t).1, 0)), he a t, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, map_zero]
  let p : WeylModule C k ζ x ⊗[k] WeylModule C k ζ x →ₗ[k]
      WeylModule C k ζ x ⊗[k] WeylModule C k ζ x :=
    e.symm.toLinearMap ∘ₗ (LinearMap.inl k _ _ ∘ₗ LinearMap.fst k _ _) ∘ₗ e.toLinearMap
  have hp_apply : ∀ t, p t = e.symm ((e t).1, 0) := fun t => rfl
  have hpp : ∀ t : WeylModule C k ζ x ⊗[k] WeylModule C k ζ x, p (p t) = p t := fun t => by
    rw [hp_apply, hp_apply, LinearEquiv.apply_symm_apply]
  have key : p = 0 ∨ p = LinearMap.id :=
    eq_zero_or_eq_id_of_idempotent_tensorSquare C ζ x hx hq p (fun a t => hp a t) hpp
  rcases key with h | h
  · have hnt : Nontrivial (WeylModule C k ζ y) := Module.nontrivial_of_finrank_pos (R := k) (by
      rw [finrank_weylModule_of_unique C ζ y 2 hy]
      norm_num)
    obtain ⟨w, hw⟩ := exists_ne (0 : WeylModule C k ζ y)
    have h1 := LinearMap.congr_fun h (e.symm (w, 0))
    rw [hp_apply, LinearEquiv.apply_symm_apply, LinearMap.zero_apply] at h1
    have h2 := congrArg e h1
    rw [LinearEquiv.apply_symm_apply, map_zero] at h2
    exact hw (congrArg Prod.fst h2)
  · have h1 := LinearMap.congr_fun h (e.symm (0, (weylZeroEquiv C k ζ).symm 1))
    rw [hp_apply, LinearEquiv.apply_symm_apply, LinearMap.id_apply] at h1
    have h2 := congrArg Prod.snd (e.symm.injective h1)
    have h3 := congrArg (weylZeroEquiv C k ζ) h2
    rw [map_zero, LinearEquiv.apply_symm_apply] at h3
    exact zero_ne_one h3

end Exact

section Split

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)
  (x : I → ℤ) (hx : x default = ((1 : ℕ) : ℤ))

/-- The vector `x_0 ⊗ x_1 - q⁻¹ x_1 ⊗ x_0` of the tensor square of the natural module in rank
one. -/
noncomputable def squareInvariant :
    TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ x) :=
  weylTmul C ζ x x 0 1 - (((ζ ^ C.d default)⁻¹ : kˣ) : k) • weylTmul C ζ x x 1 0

include hx in
/-- The vector `x_0 ⊗ x_1 - q⁻¹ x_1 ⊗ x_0` has weight `0`. -/
theorem squareInvariant_mem_weightSpace :
    squareInvariant C ζ x ∈ RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) 0 := by
  have h01 := weylTmul_natural_mem_weightSpace C ζ x hx (0, 1)
  have h10 := weylTmul_natural_mem_weightSpace C ζ x hx (1, 0)
  have e01 : (fun _ : I => (2 : ℤ) - 2 * ((((0, 1) : Fin 2 × Fin 2).1 : ℕ) : ℤ) -
      2 * ((((0, 1) : Fin 2 × Fin 2).2 : ℕ) : ℤ)) = 0 := by
    funext i
    norm_num
  have e10 : (fun _ : I => (2 : ℤ) - 2 * ((((1, 0) : Fin 2 × Fin 2).1 : ℕ) : ℤ) -
      2 * ((((1, 0) : Fin 2 × Fin 2).2 : ℕ) : ℤ)) = 0 := by
    funext i
    norm_num
  rw [e01] at h01
  rw [e10] at h10
  exact Submodule.sub_mem _ h01 (Submodule.smul_mem _ _ h10)

include hx in
/-- A vector of the tensor square of the natural module of weight greater than `2` or less than
`-2` is zero. -/
theorem eq_zero_of_mem_weightSpace_tensorSquare {z : I → ℤ}
    (hz : z default < -2 ∨ 2 < z default)
    {v : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
      (WeylModule C k ζ x)}
    (hv : v ∈ RestrictedUq.weightSpace
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) z) : v = 0 := by
  by_contra hne
  obtain ⟨⟨a, b⟩, hp⟩ := exists_eq_of_weightSpace_tensorSquare_ne_bot C ζ x hx
    (fun hbot => hne (by rw [hbot] at hv; exact hv))
  have h0 := congrFun hp default
  fin_cases a <;> fin_cases b <;> simp at h0 <;> omega

include hx in
/-- The divided powers `E^(r)`, `r ≠ 0`, kill the vector `x_0 ⊗ x_1 - q⁻¹ x_1 ⊗ x_0`. -/
theorem E_smul_squareInvariant {r : ℕ} (hr : r ≠ 0) :
    RestrictedUq.E (RootDatum.rootLattice C) k ζ default r • squareInvariant C ζ x = 0 := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    rw [squareInvariant, smul_sub, smul_comm, E_smul_weylTmul_natural_zero_one C ζ x hx,
      E_smul_weylTmul_natural_one_zero C ζ x hx, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul, sub_self]
  · refine eq_zero_of_mem_weightSpace_tensorSquare C ζ x hx (Or.inr ?_)
      (RestrictedUq.E_apply_mem_weightSpace (squareInvariant_mem_weightSpace C ζ x hx) r)
    rw [Pi.zero_apply]
    omega

include hx in
/-- The divided powers `F^(r)`, `r ≠ 0`, kill the vector `x_0 ⊗ x_1 - q⁻¹ x_1 ⊗ x_0`. -/
theorem F_smul_squareInvariant {r : ℕ} (hr : r ≠ 0) :
    RestrictedUq.F (RootDatum.rootLattice C) k ζ default r • squareInvariant C ζ x = 0 := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    have h01 : RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • weylTmul C ζ x x 0 1 =
        weylTmul C ζ x x 1 1 := by
      have h := F_smul_weylTmul C ζ x x 1 hx 1 0 1
      rw [sum_range_succ, sum_range_one,
        weylTmul_natural_eq_zero_right C ζ x hx _ (by norm_num : 1 < 1 - 0 + 1)] at h
      simpa using h
    have h10 : RestrictedUq.F (RootDatum.rootLattice C) k ζ default 1 • weylTmul C ζ x x 1 0 =
        ((ζ ^ C.d default : kˣ) : k) • weylTmul C ζ x x 1 1 := by
      have h := F_smul_weylTmul C ζ x x 1 hx 1 1 0
      rw [sum_range_succ, sum_range_one,
        weylTmul_natural_eq_zero_left C ζ x hx (by norm_num : 1 < 1 + 1)] at h
      simpa using h
    rw [squareInvariant, smul_sub, smul_comm, h01, h10, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul, sub_self]
  · refine eq_zero_of_mem_weightSpace_tensorSquare C ζ x hx (Or.inl ?_)
      (RestrictedUq.F_apply_mem_weightSpace (squareInvariant_mem_weightSpace C ζ x hx) r)
    rw [Pi.zero_apply]
    omega

omit [Algebra ℚ k] in
/-- The value of the linear form `squareForm` on `x_0 ⊗ x_1 - q⁻¹ x_1 ⊗ x_0` is `1 + q⁻²`. -/
theorem squareForm_squareInvariant :
    squareForm C ζ x hx (squareInvariant C ζ x) =
      1 + (((ζ ^ C.d default)⁻¹ : kˣ) : k) ^ 2 := by
  have h01 : squareForm C ζ x hx (weylTmul C ζ x x 0 1) = 1 := by
    have h := squareForm_weylTmul C ζ x hx (0, 1)
    rwa [if_pos rfl] at h
  have h10 : squareForm C ζ x hx (weylTmul C ζ x x 1 0) =
      -(((ζ ^ C.d default)⁻¹ : kˣ) : k) := by
    have h := squareForm_weylTmul C ζ x hx (1, 0)
    rwa [if_neg (by decide), if_pos rfl] at h
  rw [squareInvariant, map_sub, LinearMap.map_smul, h01, h10, smul_eq_mul]
  ring

include hx in
/-- When `q ^ 2 ≠ -1` the tensor square of the natural module in rank one is isomorphic to the
direct sum of the Weyl modules of highest weights `2` and `0`. -/
theorem exists_linearEquiv_tensorSquare_prod (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 ≠ -1)
    (y : I → ℤ) (hy : y default = ((2 : ℕ) : ℤ)) :
    ∃ e : WeylModule C k ζ x ⊗[k] WeylModule C k ζ x ≃ₗ[k]
        WeylModule C k ζ y × WeylModule C k ζ 0,
      ∀ (a : RestrictedUq (RootDatum.rootLattice C) k ζ)
        (t : WeylModule C k ζ x ⊗[k] WeylModule C k ζ x),
        e (Hopf.tensorRep (WeylModule.action C k ζ x) (WeylModule.action C k ζ x) a t) =
          (WeylModule.action C k ζ y a (e t).1, WeylModule.action C k ζ 0 a (e t).2) := by
  have h0 : (0 : I → ℤ) default = ((0 : ℕ) : ℤ) := rfl
  have hs := isRepHom_weylLift C k ζ 0 0 h0
    (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ x)) :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _) (squareInvariant C ζ x)
    (squareInvariant_mem_weightSpace C ζ x hx) (fun r hr => E_smul_squareInvariant C ζ x hx hr)
    (fun r hr => F_smul_squareInvariant C ζ x hx (by omega))
  have hs_apply : ∀ w : WeylModule C k ζ 0,
      weylLift C k ζ 0 0 h0
        (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
          (WeylModule C k ζ x) (WeylModule C k ζ x)) :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
        (squareInvariant C ζ x) w =
      WeylModule.rankOneCoord C k ζ 0 0 h0 w 0 • squareInvariant C ζ x := by
    intro w
    rw [weylLift_apply, Fin.sum_univ_one]
    change _ • (RestrictedUq.F (RootDatum.rootLattice C) k ζ default 0 •
      squareInvariant C ζ x) = _
    rw [RestrictedUq.F_zero, one_smul]
  have hne : (1 : k) + (((ζ ^ C.d default)⁻¹ : kˣ) : k) ^ 2 ≠ 0 := by
    intro h
    apply hq
    have e : ((ζ ^ C.d default : kˣ) : k) ^ 2 * (1 + (((ζ ^ C.d default)⁻¹ : kˣ) : k) ^ 2) =
        ((ζ ^ C.d default : kˣ) : k) ^ 2 + 1 := by
      rw [mul_add, mul_one, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
    rw [h, mul_zero] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have hinj : Function.Injective ((squareLift C ζ x y hy).coprod (weylLift C k ζ 0 0 h0
      (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ x) (WeylModule C k ζ x)) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
      (squareInvariant C ζ x))) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    rw [LinearMap.coprod_apply] at hw
    have h1 := congrArg (squareForm C ζ x hx) hw
    rw [map_add, squareForm_squareLift C ζ x hx, zero_add, hs_apply, LinearMap.map_smul,
      squareForm_squareInvariant, map_zero, smul_eq_mul] at h1
    have h2 : WeylModule.rankOneCoord C k ζ 0 0 h0 w.2 0 = 0 :=
      (mul_eq_zero.1 h1).resolve_right hne
    have h3 : w.2 = 0 := by
      apply (WeylModule.rankOneCoord C k ζ 0 0 h0).injective
      rw [map_zero]
      funext j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      rw [hj]
      exact h2
    rw [h3, map_zero, add_zero] at hw
    exact Prod.ext (squareLift_injective C ζ x hx y hy (hw.trans (map_zero _).symm)) h3
  have hfy : Module.Finite k (WeylModule C k ζ y) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ y 2 hy).symm
  have hf0 : Module.Finite k (WeylModule C k ζ (0 : I → ℤ)) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ 0 0 h0).symm
  have hfin : Module.Finite k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (WeylModule C k ζ x) (WeylModule C k ζ x)) :=
    Module.Finite.of_basis (Basis.mk (linearIndependent_weylTmul_natural C ζ x hx)
      (span_weylTmul_natural C ζ x hx).ge)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_prod, finrank_weylModule_of_unique C ζ y 2 hy,
      finrank_weylModule_of_unique C ζ 0 0 h0,
      finrank_tensorModule_weylModule C ζ x x 1 1 hx hx])).1 hinj
  obtain ⟨e, heΦ⟩ : ∃ e : (WeylModule C k ζ y × WeylModule C k ζ 0) ≃ₗ[k]
      TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ x),
      ∀ w, e w = squareLift C ζ x y hy w.1 + weylLift C k ζ 0 0 h0
        (Algebra.lsmul k k (TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ)
          (WeylModule C k ζ x) (WeylModule C k ζ x)) :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k _)
        (squareInvariant C ζ x) w.2 :=
    ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun w => rfl⟩
  have he : ∀ (a : RestrictedUq (RootDatum.rootLattice C) k ζ)
      (t : TensorModule k (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x)
        (WeylModule C k ζ x)),
      e.symm (a • t) = (WeylModule.action C k ζ y a (e.symm t).1,
        WeylModule.action C k ζ 0 a (e.symm t).2) := by
    intro a t
    rw [LinearEquiv.symm_apply_eq, heΦ]
    have h3 := heΦ (e.symm t)
    rw [LinearEquiv.apply_symm_apply] at h3
    refine (congrArg (fun u => a • u) h3).trans ?_
    rw [smul_add]
    exact congrArg₂ (· + ·) ((isRepHom_squareLift C ζ x hx y hy).apply a _).symm
      (hs.apply a _).symm
  exact ⟨e.symm, he⟩

end Split

end Tilting
