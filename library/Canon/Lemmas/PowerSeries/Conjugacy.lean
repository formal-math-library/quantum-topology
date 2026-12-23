import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Tactic.NoncommRing
import Canon.Lemmas.PowerSeries.EqBelow
import Canon.Lemmas.Lie.TensorPower

/-!
# Deformations of a Lie algebra map are conjugate when derivations are inner

Let `d : g → A` be a homomorphism of Lie algebras into an associative algebra, and suppose
that every derivation of `g` into `A`, for the action `x · a = d x * a - a * d x`, is inner.
Then every homomorphism of Lie algebras `φ : g → A[[ℏ]]` whose constant term is `d` is
conjugate to `d` by an invertible series with constant term `1`.
-/

namespace PowerSeries

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {A : Type*} [Ring A] [Algebra k A]

section Defect

variable (d : g →ₗ⁅k⁆ A) (φ : g →ₗ[k] PowerSeries A)

/-- The defect `φ x * G - G * d x` of a series `G` as an intertwiner from `d` to `φ`. -/
private noncomputable def defect (G : PowerSeries A) (x : g) : PowerSeries A :=
  φ x * G - G * C (d x)

private theorem defect_lie (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (G : PowerSeries A)
    (x y : g) :
    defect d φ G ⁅x, y⁆ =
      φ x * defect d φ G y + defect d φ G x * C (d y) -
        (φ y * defect d φ G x + defect d φ G y * C (d x)) := by
  have hd : C (d ⁅x, y⁆) = C (d x) * C (d y) - C (d y) * C (d x) := by
    rw [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, map_mul]
  simp only [defect, hφ, hd]
  noncomm_ring

/-- The coefficient of degree `n` of the defect, as a linear map in `x`. -/
private noncomputable def defectCoeff (G : PowerSeries A) (n : ℕ) : g →ₗ[k] A where
  toFun x := coeff n (defect d φ G x)
  map_add' x y := by
    simp only [defect, map_add, add_mul, mul_add, map_sub]
    abel
  map_smul' c x := by
    simp only [defect, map_smul, RingHom.id_apply, map_sub, coeff_mul_C, smul_mul_assoc,
      mul_smul_comm, smul_sub]
    rw [PowerSeries.coeff_smul]

private theorem defectCoeff_apply (G : PowerSeries A) (n : ℕ) (x : g) :
    defectCoeff d φ G n x = coeff n (defect d φ G x) := rfl

/-- The leading coefficient of the defect is a derivation of `g` into `A`. -/
private theorem defectCoeff_lie (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x)
    (hφ0 : ∀ x, coeff 0 (φ x) = d x) {G : PowerSeries A} {n : ℕ}
    (hG : ∀ x, EqBelow n (defect d φ G x) 0) (x y : g) :
    defectCoeff d φ G n ⁅x, y⁆ =
      (d x * defectCoeff d φ G n y - defectCoeff d φ G n y * d x) -
        (d y * defectCoeff d φ G n x - defectCoeff d φ G n x * d y) := by
  simp only [defectCoeff_apply]
  rw [defect_lie d φ hφ G x y, map_sub, map_add, map_add,
    coeff_mul_of_eqBelow_zero_right _ (hG y), coeff_mul_of_eqBelow_zero_right _ (hG x),
    coeff_mul_C, coeff_mul_C, hφ0, hφ0]
  abel

/-- One step of the induction: if the defect of `G` vanishes below degree `n + 1`, a correction
of `G` in degree `n + 1` makes it vanish below degree `n + 2`. -/
private theorem exists_step
    (hW : ∀ δ : g →ₗ[k] A,
      (∀ x y, δ ⁅x, y⁆ = (d x * δ y - δ y * d x) - (d y * δ x - δ x * d y)) →
        ∃ a : A, ∀ x, δ x = d x * a - a * d x)
    (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) (hφ0 : ∀ x, coeff 0 (φ x) = d x)
    {G : PowerSeries A} {n : ℕ} (hG : ∀ x, EqBelow (n + 1) (defect d φ G x) 0) :
    ∃ a : A, ∀ x, EqBelow (n + 2) (defect d φ (G - monomial (n + 1) a) x) 0 := by
  obtain ⟨a, ha⟩ := hW (defectCoeff d φ G (n + 1)) (defectCoeff_lie d φ hφ hφ0 hG)
  refine ⟨a, fun x => ?_⟩
  have hm : EqBelow (n + 1) (monomial (n + 1) a : PowerSeries A) 0 := fun e he => by
    rw [coeff_monomial, if_neg (ne_of_lt he), map_zero]
  have e : defect d φ (G - monomial (n + 1) a) x =
      defect d φ G x - (φ x * monomial (n + 1) a - monomial (n + 1) a * C (d x)) := by
    simp only [defect]
    noncomm_ring
  rw [e]
  refine eqBelow_succ_iff.mpr ⟨fun e' he' => ?_, ?_⟩
  · have h1 := ((EqBelow.refl (n + 1) (φ x)).mul hm) e' he'
    rw [mul_zero] at h1
    rw [map_sub, hG x e' he', map_sub, h1, coeff_mul_C, hm e' he', map_zero, zero_mul, sub_zero,
      sub_zero]
  · rw [map_sub, map_sub, coeff_mul_of_eqBelow_zero_right _ hm, coeff_mul_C, coeff_monomial_same,
      hφ0, map_zero, ← defectCoeff_apply, ha x, sub_self]

end Defect

/-- **Conjugacy of deformations.**  Let `d : g → A` be a homomorphism of Lie algebras into an
associative algebra such that every derivation `δ` of `g` into `A`, for the action
`x · a = d x * a - a * d x`, is inner.  Then every homomorphism of Lie algebras
`φ : g → A[[ℏ]]` with constant term `d` is conjugate to `d`: there is an invertible series `F`
with constant term `1` and `φ x * F = F * d x` for all `x`. -/
theorem exists_unit_mul_eq_mul_C_of_forall_derivation_inner (d : g →ₗ⁅k⁆ A)
    (hW : ∀ δ : g →ₗ[k] A,
      (∀ x y, δ ⁅x, y⁆ = (d x * δ y - δ y * d x) - (d y * δ x - δ x * d y)) →
        ∃ a : A, ∀ x, δ x = d x * a - a * d x)
    (φ : g →ₗ[k] PowerSeries A) (hφ : ∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x)
    (hφ0 : ∀ x, coeff 0 (φ x) = d x) :
    ∃ F : (PowerSeries A)ˣ, coeff 0 (F : PowerSeries A) = 1 ∧
      ∀ x, φ x * (F : PowerSeries A) = (F : PowerSeries A) * C (d x) := by
  -- a step function
  have hstep : ∀ (n : ℕ) (G : PowerSeries A), ∃ G' : PowerSeries A,
      EqBelow (n + 1) G' G ∧
        ((∀ x, EqBelow (n + 1) (defect d φ G x) 0) → ∀ x, EqBelow (n + 2) (defect d φ G' x) 0) := by
    intro n G
    by_cases hG : ∀ x, EqBelow (n + 1) (defect d φ G x) 0
    · obtain ⟨a, ha⟩ := exists_step d φ hW hφ hφ0 hG
      refine ⟨G - monomial (n + 1) a, fun e he => ?_, fun _ => ha⟩
      rw [map_sub, coeff_monomial, if_neg (ne_of_lt he), sub_zero]
    · exact ⟨G, EqBelow.refl _ _, fun h => absurd h hG⟩
  choose f hf1 hf2 using hstep
  let s : ℕ → PowerSeries A := fun n => Nat.rec 1 (fun m G => f m G) n
  have hs0 : s 0 = 1 := rfl
  have hs : ∀ n, s (n + 1) = f n (s n) := fun n => rfl
  have hcons : ∀ n, EqBelow (n + 1) (s (n + 1)) (s n) := fun n => by rw [hs]; exact hf1 n (s n)
  have hinv : ∀ n x, EqBelow (n + 1) (defect d φ (s n) x) 0 := by
    intro n
    induction n with
    | zero =>
      intro x e he
      obtain rfl : e = 0 := by omega
      rw [hs0, defect, mul_one, one_mul, map_sub, hφ0, coeff_C, if_pos rfl, sub_self, map_zero]
    | succ n ih => rw [hs]; exact hf2 n (s n) ih
  have hlim := eqBelow_mk_of_forall_eqBelow_succ s hcons
  set F₀ : PowerSeries A := mk fun e => coeff e (s e) with hF₀
  have hF0 : coeff 0 F₀ = 1 := by
    rw [hlim 0 0 Nat.zero_lt_one, hs0, coeff_one, if_pos rfl]
  have hdef : ∀ x, defect d φ F₀ x = 0 := by
    intro x
    refine eq_of_forall_eqBelow fun n => ?_
    have h1 : EqBelow (n + 1) (defect d φ F₀ x) (defect d φ (s n) x) :=
      ((EqBelow.refl _ (φ x)).mul (hlim n)).sub ((hlim n).mul (EqBelow.refl _ (C (d x))))
    exact (h1.trans (hinv n x)).mono (Nat.le_succ n)
  have hunit : IsUnit F₀ := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply, hF0]; exact isUnit_one)
  exact ⟨hunit.unit, hF0, fun x => sub_eq_zero.mp (hdef x)⟩

open UniversalEnvelopingAlgebra in
/-- **Conjugacy of deformations of an algebra map of `U(g)`.**  Let `d : g → A` be a
homomorphism of Lie algebras into an associative algebra such that every derivation of `g` into
`A`, for the action `x · a = d x * a - a * d x`, is inner.  Then every algebra homomorphism
`Δ : U(g) → A[[ℏ]]` whose constant term on `g` is `d` is conjugate to the extension of `d` to
`U(g)`: there is an invertible series `F` with constant term `1` and `Δ u * F = F * d u` for all
`u` in `U(g)`. -/
theorem exists_unit_algHom_mul_eq_mul_C_lift (d : g →ₗ⁅k⁆ A)
    (hW : ∀ δ : g →ₗ[k] A,
      (∀ x y, δ ⁅x, y⁆ = (d x * δ y - δ y * d x) - (d y * δ x - δ x * d y)) →
        ∃ a : A, ∀ x, δ x = d x * a - a * d x)
    (Δ : UniversalEnvelopingAlgebra k g →ₐ[k] PowerSeries A)
    (hΔ : ∀ x : g, coeff 0 (Δ (ι k x)) = d x) :
    ∃ F : (PowerSeries A)ˣ, coeff 0 (F : PowerSeries A) = 1 ∧
      ∀ u : UniversalEnvelopingAlgebra k g,
        Δ u * (F : PowerSeries A) = (F : PowerSeries A) * C (lift k d u) := by
  obtain ⟨F, hF0, hF⟩ := exists_unit_mul_eq_mul_C_of_forall_derivation_inner d hW
    (Δ.toLinearMap ∘ₗ (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap)
    (fun x y => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        LieHom.coe_toLinearMap, LieHom.map_lie, Ring.lie_def, map_sub, map_mul])
    (fun x => hΔ x)
  refine ⟨F, hF0, fun u => ?_⟩
  -- the pairs `(p, q)` with `p * F = F * q` form a subalgebra of the product
  let S : Subalgebra k (PowerSeries A × PowerSeries A) :=
    { carrier := {p | p.1 * (F : PowerSeries A) = (F : PowerSeries A) * p.2}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul] at hp hq ⊢
        rw [mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
      add_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp hq ⊢
        rw [add_mul, mul_add, hp, hq]
      algebraMap_mem' := fun c => by
        simp only [Set.mem_ofPred_eq, Prod.algebraMap_apply]
        exact (Algebra.commutes c (F : PowerSeries A)) }
  let Cₐ : A →ₐ[k] PowerSeries A :=
    { (C : A →+* PowerSeries A) with
      commutes' := fun c => (PowerSeries.algebraMap_apply (R := k) (A := A) (r := c)).symm }
  have key := UniversalEnvelopingAlgebra.algHom_mem_of_forall_ι
    (AlgHom.prod Δ (Cₐ.comp (lift k d))) S (fun x => by
      show Δ (ι k x) * (F : PowerSeries A) = (F : PowerSeries A) * C (lift k d (ι k x))
      rw [lift_ι_apply]
      exact hF x) u
  exact key

end PowerSeries
