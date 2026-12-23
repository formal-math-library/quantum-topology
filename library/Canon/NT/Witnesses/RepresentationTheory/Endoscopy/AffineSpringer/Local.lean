import Canon.RepresentationTheory.Endoscopy.AffineSpringer.Local
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Real.Irrational

noncomputable section

open Polynomial AlgebraicGeometry

namespace NT.Witnesses.RepresentationTheory.Endoscopy.AffineSpringer.Local

attribute [local instance 2000] AlgebraicClosure.instAlgebra

/-- The polynomial `X² - 2`. -/
abbrev sqTwo : ℚ[X] := X ^ 2 - C 2

/-- The fibre ring `L = ℚ[X]/(X² - 2)` of `π : t → c` over `a = 2`. -/
abbrev fibreRing : Type := AdjoinRoot sqTwo

theorem eval₂_sqTwo {T : Type*} [CommRing T] [Algebra ℚ T] (y : T) :
    sqTwo.eval₂ (algebraMap ℚ T) y = y ^ 2 - 2 := by
  simp [sqTwo, eval₂_sub, eval₂_X_pow, map_ofNat]

theorem root_sq : AdjoinRoot.root sqTwo ^ 2 = (2 : fibreRing) := by
  have h := AdjoinRoot.aeval_eq (f := sqTwo) sqTwo
  rw [AdjoinRoot.mk_self, aeval_def, eval₂_sqTwo] at h
  exact sub_eq_zero.mp h

/-- The involution `√2 ↦ -√2` of `L` as an algebra endomorphism. -/
def negRootHom : fibreRing →ₐ[ℚ] fibreRing :=
  AdjoinRoot.liftAlgHom sqTwo (Algebra.ofId ℚ fibreRing) (-AdjoinRoot.root sqTwo)
    (by rw [Algebra.ofId, AlgHom.coe_ringHom_mk, eval₂_sqTwo, neg_sq, root_sq, sub_self])

theorem negRootHom_root : negRootHom (AdjoinRoot.root sqTwo) = -AdjoinRoot.root sqTwo :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem negRootHom_negRootHom : negRootHom.comp negRootHom = AlgHom.id ℚ fibreRing :=
  AdjoinRoot.algHom_ext (by simp [negRootHom_root])

/-- The involution `√2 ↦ -√2` of `L`. -/
def negRoot : fibreRing ≃ₐ[ℚ] fibreRing :=
  AlgEquiv.ofAlgHom negRootHom negRootHom negRootHom_negRootHom negRootHom_negRootHom

/-- `W = ℤˣ` acting on `L` by `√2 ↦ u√2`. -/
def weylAction : ℤˣ →* (fibreRing ≃ₐ[ℚ] fibreRing) where
  toFun u := if u = 1 then 1 else negRoot
  map_one' := if_pos rfl
  map_mul' u v := by
    have hsq : negRoot * negRoot = 1 := AlgEquiv.ext fun y =>
      congrArg (fun f : fibreRing →ₐ[ℚ] fibreRing => f y) negRootHom_negRootHom
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [hsq]

theorem weylAction_root (u : ℤˣ) :
    weylAction u (AdjoinRoot.root sqTwo) = ((u : ℤ) : fibreRing) * AdjoinRoot.root sqTwo := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [weylAction]
  · simp [weylAction, negRoot, negRootHom_root]

/-- A square root `α` of `2` in `ℚ̄`. -/
def sqrtTwo : AlgebraicClosure ℚ :=
  (IsAlgClosed.exists_root (sqTwo.map (algebraMap ℚ (AlgebraicClosure ℚ)))
    (by rw [degree_map, degree_X_pow_sub_C (by norm_num)]; norm_num)).choose

theorem sqrtTwo_sq : sqrtTwo ^ 2 = 2 := by
  have h := (IsAlgClosed.exists_root (sqTwo.map (algebraMap ℚ (AlgebraicClosure ℚ)))
    (by rw [degree_map, degree_X_pow_sub_C (by norm_num)]; norm_num)).choose_spec
  rw [IsRoot, eval_map, eval₂_sqTwo] at h
  exact sub_eq_zero.mp h

theorem sqrtTwo_ne_zero : sqrtTwo ≠ 0 := by
  intro h
  have := sqrtTwo_sq
  rw [h] at this
  norm_num at this

/-- The geometric point `x : L → ℚ̄`, `√2 ↦ α`. -/
def geomPoint : fibreRing →ₐ[ℚ] AlgebraicClosure ℚ :=
  AdjoinRoot.liftAlgHom sqTwo (Algebra.ofId ℚ _) sqrtTwo
    (by rw [Algebra.ofId, AlgHom.coe_ringHom_mk, eval₂_sqTwo, sqrtTwo_sq, sub_self])

theorem geomPoint_root : geomPoint (AdjoinRoot.root sqTwo) = sqrtTwo :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- An element of `Gal(ℚ̄/ℚ)` as an automorphism of `ℚ̄`. -/
abbrev gal (σ : Field.absoluteGaloisGroup ℚ) : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ

/-- `σ(α) = ±α` for every `σ ∈ Gal(ℚ̄/ℚ)`. -/
theorem galois_sqrtTwo (σ : Field.absoluteGaloisGroup ℚ) :
    gal σ sqrtTwo = sqrtTwo ∨ gal σ sqrtTwo = -sqrtTwo := by
  have h : (gal σ sqrtTwo) ^ 2 = sqrtTwo ^ 2 := by
    rw [← map_pow, sqrtTwo_sq, map_ofNat]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem gal_one : gal 1 = 1 := rfl

theorem gal_mul (σ τ : Field.absoluteGaloisGroup ℚ) : gal (σ * τ) = gal σ * gal τ := rfl

open Classical in
/-- The sign `σ(α)/α ∈ {±1}`. -/
def quadSign (σ : Field.absoluteGaloisGroup ℚ) : ℤˣ :=
  if gal σ sqrtTwo = sqrtTwo then 1 else -1

theorem gal_sqrtTwo (σ : Field.absoluteGaloisGroup ℚ) :
    gal σ sqrtTwo = ((quadSign σ : ℤ) : AlgebraicClosure ℚ) * sqrtTwo := by
  unfold quadSign
  split_ifs with h
  · simp [h]
  · simpa using (galois_sqrtTwo σ).resolve_left h

theorem units_eq_of_mul_sqrtTwo {u v : ℤˣ}
    (h : ((u : ℤ) : AlgebraicClosure ℚ) * sqrtTwo = ((v : ℤ) : AlgebraicClosure ℚ) * sqrtTwo) :
    u = v :=
  Units.ext (Int.cast_injective (mul_right_cancel₀ sqrtTwo_ne_zero h))

/-- The monodromy `Gal(ℚ̄/ℚ) → ℤˣ`: the quadratic character of `ℚ(√2)`. -/
def quadChar : Field.absoluteGaloisGroup ℚ →* ℤˣ where
  toFun := quadSign
  map_one' := units_eq_of_mul_sqrtTwo (by rw [← gal_sqrtTwo, gal_one]; simp)
  map_mul' σ τ := units_eq_of_mul_sqrtTwo (by
    rw [← gal_sqrtTwo, gal_mul, AlgEquiv.mul_apply, gal_sqrtTwo τ, map_mul,
      map_intCast, gal_sqrtTwo σ]
    push_cast
    ring)

/-- The monodromy homomorphism of the `W = S₂`-torsor `Spec ℚ[X]/(X² - 2) → Spec ℚ` (the
`SL₂` cameral cover `s ↦ s²` over `a = 2`) at the geometric point `√2 ↦ α`: the quadratic
character `σ ↦ σ(α)/α`, with `σ ∘ x = x ∘ ρ(π σ)`.
See more: ngo-lemme-fondamental, §3.7, p. 47, (3.7.3). -/
def cameralMonodromy_sqrtTwo : CameralMonodromy weylAction geomPoint where
  hom := quadChar
  galois_comp σ := AdjoinRoot.algHom_ext (by
    change gal σ (geomPoint (AdjoinRoot.root sqTwo)) =
      geomPoint (weylAction (quadSign σ) (AdjoinRoot.root sqTwo))
    rw [geomPoint_root, weylAction_root, map_mul, map_intCast, geomPoint_root, gal_sqrtTwo])

/-- `2` is not a square in `ℚ`. -/
theorem rat_sq_ne_two (b : ℚ) : b ^ 2 ≠ 2 := by
  intro hb
  refine irrational_sqrt_two ⟨|b|, ?_⟩
  have h : ((b : ℝ)) ^ 2 = 2 := by exact_mod_cast hb
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h]

theorem minpoly_sqrtTwo : minpoly ℚ sqrtTwo = sqTwo :=
  (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two rat_sq_ne_two)
    (by rw [aeval_def, eval₂_sqTwo, sqrtTwo_sq, sub_self]) (monic_X_pow_sub_C _ two_ne_zero)).symm

/-- The monodromy is nontrivial: some `σ` sends `α` to `-α` (`ℚ(√2)/ℚ` is a genuine quadratic
extension, so the torsor is not split). -/
theorem quadChar_surjective : Function.Surjective quadChar := by
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (L := AlgebraicClosure ℚ)
    (Algebra.IsAlgebraic.isAlgebraic sqrtTwo) (x := -sqrtTwo) (y := sqrtTwo)
    (by rw [minpoly_sqrtTwo, aeval_def, eval₂_sqTwo, neg_sq, sqrtTwo_sq, sub_self])
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨σ, units_eq_of_mul_sqrtTwo ?_⟩
    change ((quadSign σ : ℤ) : AlgebraicClosure ℚ) * sqrtTwo = _
    rw [← gal_sqrtTwo σ]
    simpa using hσ

end NT.Witnesses.RepresentationTheory.Endoscopy.AffineSpringer.Local
