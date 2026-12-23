import Canon.DerivedGeometry.DG.PolynomialForms
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# Squaring polynomial forms in characteristic two

Over the field with two elements squaring the functions and killing the forms of positive exterior
degree is a map of simplicial dg algebras that does not fix the coordinate of the line.  So a
natural map of algebras with forms as coefficients need not fix the forms.

* `SatakeTheory.SquareForms.squareForms`: the map on one simplex.
* `SatakeTheory.SquareForms.squareNat`: the map of simplicial algebras, with
  `SatakeTheory.SquareForms.squareForms_coordinate_ne`.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry

namespace SatakeTheory.SquareForms

variable (k : Type u) [CommRing k]

/-- The part of exterior degree zero of a differential vanishes. -/
theorem algebraMapInv_d {k : Type u} [CommRing k] {m : ℕ} (x : PolynomialForm k m) :
    ExteriorAlgebra.algebraMapInv (PolynomialForm.d x) = 0 := by
  induction x using PolynomialForm.induction' with
  | hmap p =>
    rw [PolynomialForm.d_algebraMap]
    simp [ExteriorAlgebra.algebraMapInv]
  | hdt i => rw [PolynomialForm.d_dt, map_zero]
  | hmul a b ha hb => rw [PolynomialForm.d_mul, map_add, map_mul, map_mul, ha, hb]; simp
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- The part of exterior degree zero of a form of positive exterior degree vanishes. -/
theorem algebraMapInv_form {k : Type u} [CommRing k] {m i : ℕ} {x : PolynomialForm k m}
    (hx : x ∈ PolynomialForm.form k m i) (hi : i ≠ 0) : ExteriorAlgebra.algebraMapInv x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [PolynomialForm.form, Submodule.restrictScalars_mem] at hx
  change x ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ (j + 1) at hx
  rw [pow_succ'] at hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    obtain ⟨v, rfl⟩ := ha
    simp [ExteriorAlgebra.algebraMapInv]
  | add a _ b _ ha hb => rw [map_add, ha, hb, add_zero]

variable [Fact (∀ c : k, c ^ 2 = c)] [CharP k 2]

/-- Squaring the functions and killing the forms of positive exterior degree. -/
noncomputable def squareForms (m : ℕ) : PolynomialForm k m →ₐ[k] PolynomialForm k m where
  toFun x := algebraMap (MvPolynomial (Fin m) k) _ (ExteriorAlgebra.algebraMapInv x ^ 2)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    have : CharP (MvPolynomial (Fin m) k) 2 := inferInstance
    rw [map_add, add_pow_char (R := MvPolynomial (Fin m) k), map_add]
  map_mul' x y := by rw [map_mul, mul_pow, map_mul]
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin m) k),
      ExteriorAlgebra.algebraMap_leftInverse, ← map_pow]
    rw [(Fact.out : ∀ c : k, c ^ 2 = c) c]

/-- The coordinate of the line is not fixed. -/
theorem squareForms_coordinate_ne [Nontrivial k] :
    squareForms k 1 (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0)) ≠
      algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1) (MvPolynomial.X 0) := by
  intro h
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) ^ 2 = MvPolynomial.X 0 := by
    have h' : algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1)
        (ExteriorAlgebra.algebraMapInv (algebraMap (MvPolynomial (Fin 1) k) (PolynomialForm k 1)
          (MvPolynomial.X 0)) ^ 2) = _ := h
    rw [ExteriorAlgebra.algebraMap_leftInverse] at h'
    exact (ExteriorAlgebra.algebraMap_inj _ _ _).1 h'
  classical
  have h2 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 1) 1)) hX
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_X,
    if_neg (fun h => by simpa using congrArg (fun f => f 0) h)] at h2
  rw [if_pos rfl] at h2
  exact zero_ne_one h2

/-- Squaring, as a map of simplicial dg algebras of forms. -/
noncomputable def squareNat : polynomialForms k ⟶ polynomialForms k where
  app a := ObjectProperty.homMk
    { toAlgHom := squareForms k a.unop.len
      map_mem := fun {n x} hx => by
        obtain rfl | ⟨i, rfl, hi⟩ := PolynomialForm.mem_deg_iff.1 hx
        · exact (map_zero (squareForms k a.unop.len)).symm ▸ zero_mem _
        rcases eq_or_ne i 0 with rfl | hi0
        · refine PolynomialForm.mem_deg_iff.2 (Or.inr ⟨0, rfl, ?_⟩)
          show _ ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ 0
          rw [pow_zero]
          exact Submodule.algebraMap_mem _
        · show algebraMap _ (PolynomialForm k a.unop.len)
            ((ExteriorAlgebra.algebraMapInv :
              PolynomialForm k a.unop.len →ₐ[MvPolynomial (Fin a.unop.len) k] _) x ^ 2) ∈
            PolynomialForm.deg k a.unop.len _
          rw [algebraMapInv_form hi hi0, zero_pow two_ne_zero, map_zero]
          exact zero_mem _
      map_d := fun (x : PolynomialForm k a.unop.len) => by
        show algebraMap _ (PolynomialForm k a.unop.len)
            (ExteriorAlgebra.algebraMapInv (PolynomialForm.d (k := k) (m := a.unop.len) x) ^ 2) =
          PolynomialForm.d (k := k) (m := a.unop.len) (algebraMap _ (PolynomialForm k a.unop.len)
            ((ExteriorAlgebra.algebraMapInv :
              PolynomialForm k a.unop.len →ₐ[MvPolynomial (Fin a.unop.len) k] _) x ^ 2))
        rw [algebraMapInv_d, zero_pow two_ne_zero, map_zero, PolynomialForm.d_algebraMap,
          pow_two, PolynomialForm.gradient_mul, ← two_smul ℕ,
          show (2 : ℕ) • _ = (0 : Fin _ → MvPolynomial _ k) from ?_, map_zero]
        funext i
        rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
        rfl }
  naturality a b f := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext
      fun (x : PolynomialForm k a.unop.len) => by
    show algebraMap _ (PolynomialForm k b.unop.len) (ExteriorAlgebra.algebraMapInv
        (PolynomialForm.pullback (k := k) f.unop.toOrderHom x) ^ 2) =
      PolynomialForm.pullback (k := k) f.unop.toOrderHom
        (algebraMap _ (PolynomialForm k a.unop.len) (ExteriorAlgebra.algebraMapInv x ^ 2))
    rw [PolynomialForm.pullback_algebraMap, map_pow _ (ExteriorAlgebra.algebraMapInv x)]
    congr 2
    induction x using ExteriorAlgebra.induction with
    | algebraMap p =>
      rw [PolynomialForm.pullback_algebraMap, ExteriorAlgebra.algebraMap_leftInverse,
        ExteriorAlgebra.algebraMap_leftInverse]
    | ι v => rw [PolynomialForm.pullback_ι]; simp [ExteriorAlgebra.algebraMapInv]
    | mul c e hc he => rw [map_mul, map_mul, map_mul, map_mul, hc, he]
    | add c e hc he => rw [map_add, map_add, map_add, map_add, hc, he]))

end SatakeTheory.SquareForms
