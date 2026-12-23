import Canon.Lemmas.RingTheory.OreFractionField
import Canon.Skein.QuantumTorus.FractionField

/-!
# Working with the skew field of fractions of a quantum torus

The skew field of fractions `Skein.QuantumTorus.FractionField R q ω` of a quantum torus is an
Ore localization. This file restates the general facts about such localizations in terms of the
embedding `Skein.QuantumTorus.toFractionField` and of the generators `e a`:

* `toFractionField_injective`, `FractionField.exists_eq_inv_mul`,
  `FractionField.exists_eq_mul_inv`, `FractionField.inv_mul_eq_inv_mul_iff`,
  `FractionField.mul_inv_eq_mul_inv_iff`: the quantum torus embeds, every element of the skew
  field is a left fraction and a right fraction, and two fractions are equal when they agree
  after being brought to a common denominator;
* `FractionField.algHom_ext`, `FractionField.algHom_ext_e`: an algebra homomorphism out of the
  skew field is determined by its values on the generators;
* `FractionField.eq_top_of_inv_mem`: the skew field is generated, as a division algebra, by the
  generators;
* `FractionField.toFractionField_mem_of_closure`: a subalgebra containing the generators of a
  generating set of the lattice and their inverses contains the quantum torus;
* `FractionField.lift`: an injective algebra homomorphism from the quantum torus to a division
  ring extends to the skew field;
* `FractionField.map`, `FractionField.congr`: injective homomorphisms and isomorphisms of
  quantum tori induce homomorphisms and isomorphisms of the skew fields;
* `FractionField.inv_toFractionField_e`: the inverse of a generator.
-/

open scoped nonZeroDivisors

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ]
  [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The quantum torus embeds in its skew field of fractions. -/
theorem toFractionField_injective : Function.Injective (toFractionField q ω) :=
  OreLocalization.numeratorHom_injective

/-- An element of the quantum torus vanishes in the skew field of fractions only if it is zero. -/
@[simp]
theorem toFractionField_eq_zero_iff {t : QuantumTorus R q ω} :
    toFractionField q ω t = 0 ↔ t = 0 :=
  map_eq_zero_iff _ toFractionField_injective

/-- A non-zero element of the quantum torus is non-zero, hence invertible, in the skew field of
fractions. -/
theorem toFractionField_ne_zero {t : QuantumTorus R q ω} (ht : t ≠ 0) :
    toFractionField q ω t ≠ 0 :=
  fun h => ht (toFractionField_eq_zero_iff.1 h)

/-- Any two non-zero elements of a quantum torus have a non-zero common right multiple. -/
theorem exists_right_common_multiple {a b : QuantumTorus R q ω} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : QuantumTorus R q ω, u ≠ 0 ∧ v ≠ 0 ∧ a * u = b * v :=
  MonomialBasis.exists_right_common_multiple (basis q ω)
    (fun u v => ⟨((q ^ ω u v : Rˣ) : R), basis_mul_basis u v⟩) ha hb

/-- Any two non-zero elements of a quantum torus have a non-zero common left multiple. -/
theorem exists_left_common_multiple {a b : QuantumTorus R q ω} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ u v : QuantumTorus R q ω, u ≠ 0 ∧ v ≠ 0 ∧ u * a = v * b :=
  MonomialBasis.exists_left_common_multiple (basis q ω)
    (fun u v => ⟨((q ^ ω u v : Rˣ) : R), basis_mul_basis u v⟩) ha hb

omit [UniqueSums Λ] in
/-- In a quantum torus over a domain, `1 + c • e a` is non-zero when `a ≠ 0`. -/
theorem one_add_smul_e_ne_zero (c : R) {a : Λ} (ha : a ≠ 0) :
    (1 : QuantumTorus R q ω) + c • e q ω a ≠ 0 := by
  intro h
  have h0 := congrArg (fun x => coeff q ω x 0) h
  simp only [map_add, map_smul, map_zero] at h0
  rw [← e_zero, coeff_e, coeff_e] at h0
  simp [ha] at h0

namespace FractionField

/-- Every element of the skew field of fractions is a left fraction `Q⁻¹ P` of elements of the
quantum torus. -/
theorem exists_eq_inv_mul (x : FractionField R q ω) :
    ∃ P Q : QuantumTorus R q ω, Q ≠ 0 ∧
      x = (toFractionField q ω Q)⁻¹ * toFractionField q ω P :=
  OreLocalization.exists_eq_inv_mul x

/-- Every element of the skew field of fractions is a right fraction `P Q⁻¹` of elements of the
quantum torus. -/
theorem exists_eq_mul_inv (x : FractionField R q ω) :
    ∃ P Q : QuantumTorus R q ω, Q ≠ 0 ∧
      x = toFractionField q ω P * (toFractionField q ω Q)⁻¹ :=
  OreLocalization.exists_eq_mul_inv (fun _ _ ha hb => exists_right_common_multiple ha hb) x

/-- Two left fractions `Q₁⁻¹ P₁` and `Q₂⁻¹ P₂` are equal exactly when `U P₁ = V P₂` for some
non-zero `U`, `V` with `U Q₁ = V Q₂`. -/
theorem inv_mul_eq_inv_mul_iff {P₁ P₂ Q₁ Q₂ : QuantumTorus R q ω} (h₁ : Q₁ ≠ 0) (h₂ : Q₂ ≠ 0) :
    (toFractionField q ω Q₁)⁻¹ * toFractionField q ω P₁ =
        (toFractionField q ω Q₂)⁻¹ * toFractionField q ω P₂ ↔
      ∃ U V : QuantumTorus R q ω, U ≠ 0 ∧ V ≠ 0 ∧ U * Q₁ = V * Q₂ ∧ U * P₁ = V * P₂ :=
  OreLocalization.inv_mul_eq_inv_mul_iff h₁ h₂

/-- Two right fractions `P₁ Q₁⁻¹` and `P₂ Q₂⁻¹` are equal exactly when `P₁ S₁ = P₂ S₂` for some
non-zero `S₁`, `S₂` with `Q₁ S₁ = Q₂ S₂`. -/
theorem mul_inv_eq_mul_inv_iff {P₁ P₂ Q₁ Q₂ : QuantumTorus R q ω} (h₁ : Q₁ ≠ 0) (h₂ : Q₂ ≠ 0) :
    toFractionField q ω P₁ * (toFractionField q ω Q₁)⁻¹ =
        toFractionField q ω P₂ * (toFractionField q ω Q₂)⁻¹ ↔
      ∃ S₁ S₂ : QuantumTorus R q ω, S₁ ≠ 0 ∧ S₂ ≠ 0 ∧ P₁ * S₁ = P₂ * S₂ ∧ Q₁ * S₁ = Q₂ * S₂ :=
  OreLocalization.mul_inv_eq_mul_inv_iff
    (fun _ _ ha hb => exists_right_common_multiple ha hb) h₁ h₂

/-- The images of the generators multiply in the skew field of fractions as in the quantum
torus. -/
theorem toFractionField_e_mul (a b : Λ) :
    toFractionField q ω (e q ω a) * toFractionField q ω (e q ω b) =
      ((q ^ ω a b : Rˣ) : R) • toFractionField q ω (e q ω (a + b)) := by
  rw [← map_mul, e_mul_e, map_smul]

/-- The inverse of a generator in the skew field of fractions: `(e a)⁻¹ = q ^ ω a a • e (-a)`. -/
theorem inv_toFractionField_e (a : Λ) :
    (toFractionField q ω (e q ω a))⁻¹ =
      ((q ^ ω a a : Rˣ) : R) • toFractionField q ω (e q ω (-a)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_smul_comm, ← map_mul, e_mul_e_neg, map_smul, map_one, smul_smul, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]

section Hom

variable {A : Type*} [Ring A] [Algebra R A]

/-- An algebra homomorphism out of the skew field of fractions of a quantum torus is determined
by its values on the quantum torus. -/
theorem algHom_ext {φ ψ : FractionField R q ω →ₐ[R] A}
    (h : ∀ t : QuantumTorus R q ω, φ (toFractionField q ω t) = ψ (toFractionField q ω t)) :
    φ = ψ :=
  OreLocalization.algHom_ext h

/-- An algebra homomorphism out of the skew field of fractions of a quantum torus is determined
by its values on the generators `e a`. -/
theorem algHom_ext_e {φ ψ : FractionField R q ω →ₐ[R] A}
    (h : ∀ a : Λ, φ (toFractionField q ω (e q ω a)) = ψ (toFractionField q ω (e q ω a))) :
    φ = ψ :=
  algHom_ext fun t => by
    have key : φ.comp (toFractionField q ω) = ψ.comp (toFractionField q ω) :=
      QuantumTorus.algHom_ext h
    exact DFunLike.congr_fun key t

/-- The skew field of fractions is generated, as a division algebra, by the generators `e a` of
the quantum torus: a subalgebra containing them and stable under inversion is everything. -/
theorem eq_top_of_inv_mem (S : Subalgebra R (FractionField R q ω))
    (he : ∀ a : Λ, toFractionField q ω (e q ω a) ∈ S) (hinv : ∀ x ∈ S, x⁻¹ ∈ S) : S = ⊤ := by
  have hT : ∀ t : QuantumTorus R q ω, toFractionField q ω t ∈ S := by
    intro t
    have ht : t ∈ Submodule.span R (Set.range (e q ω : Λ → QuantumTorus R q ω)) := by
      rw [span_e]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun t _ => toFractionField q ω t ∈ S) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨a, rfl⟩
      exact he a
    · rw [map_zero]
      exact S.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact S.add_mem hx hy
    · intro r x _ hx
      rw [map_smul]
      exact S.smul_mem hx r
  refine top_unique fun x _ => ?_
  obtain ⟨P, Q, -, rfl⟩ := exists_eq_inv_mul x
  exact S.mul_mem (hinv _ (hT Q)) (hT P)

/-- The image of the quantum torus lies in every subalgebra of the skew field of fractions that
contains the generators `e a` and `e (-a)` for the elements `a` of a set generating the
lattice. -/
theorem toFractionField_mem_of_closure (S : Subalgebra R (FractionField R q ω)) (s : Set Λ)
    (hs : AddSubgroup.closure s = ⊤)
    (h : ∀ a ∈ s, toFractionField q ω (e q ω a) ∈ S ∧ toFractionField q ω (e q ω (-a)) ∈ S)
    (t : QuantumTorus R q ω) : toFractionField q ω t ∈ S := by
  have hadd : ∀ a b : Λ, toFractionField q ω (e q ω a) ∈ S → toFractionField q ω (e q ω b) ∈ S →
      toFractionField q ω (e q ω (a + b)) ∈ S := by
    intro a b ha hb
    have h1 := S.smul_mem (S.mul_mem ha hb) (((q ^ ω a b)⁻¹ : Rˣ) : R)
    rwa [toFractionField_e_mul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul] at h1
  let A : AddSubgroup Λ :=
    { carrier := {a | toFractionField q ω (e q ω a) ∈ S ∧ toFractionField q ω (e q ω (-a)) ∈ S}
      add_mem' := fun {a b} ha hb => ⟨hadd a b ha.1 hb.1, by
        rw [neg_add]
        exact hadd _ _ ha.2 hb.2⟩
      zero_mem' := by
        refine ⟨?_, ?_⟩
        · rw [e_zero, map_one]
          exact S.one_mem
        · rw [neg_zero, e_zero, map_one]
          exact S.one_mem
      neg_mem' := fun {a} ha => ⟨ha.2, by rw [neg_neg]; exact ha.1⟩ }
  have hA : A = ⊤ := top_unique (hs ▸ (AddSubgroup.closure_le A).2 h)
  have he : ∀ a : Λ, toFractionField q ω (e q ω a) ∈ S := fun a =>
    (show a ∈ A from hA ▸ AddSubgroup.mem_top a).1
  have ht : t ∈ Submodule.span R (Set.range (e q ω : Λ → QuantumTorus R q ω)) := by
    rw [span_e]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun t _ => toFractionField q ω t ∈ S) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨a, rfl⟩
    exact he a
  · rw [map_zero]
    exact S.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact S.add_mem hx hy
  · intro r x _ hx
    rw [map_smul]
    exact S.smul_mem hx r

end Hom

section Lift

variable {D : Type*} [DivisionRing D] [Algebra R D]

/-- The extension of an injective algebra homomorphism from a quantum torus to a division ring
to the skew field of fractions of the quantum torus. -/
noncomputable def lift (f : QuantumTorus R q ω →ₐ[R] D) (hf : Function.Injective f) :
    FractionField R q ω →ₐ[R] D :=
  OreLocalization.liftInjective f hf

/-- The extension to the skew field of fractions restricts to the given homomorphism. -/
@[simp]
theorem lift_toFractionField (f : QuantumTorus R q ω →ₐ[R] D) (hf : Function.Injective f)
    (t : QuantumTorus R q ω) : lift f hf (toFractionField q ω t) = f t :=
  OreLocalization.liftInjective_numeratorHom f hf t

/-- The extension to the skew field of fractions is injective. -/
theorem lift_injective (f : QuantumTorus R q ω →ₐ[R] D) (hf : Function.Injective f) :
    Function.Injective (lift f hf) :=
  OreLocalization.liftInjective_injective f hf

/-- The extension is the only algebra homomorphism on the skew field of fractions restricting to
the given one. -/
theorem eq_lift (f : QuantumTorus R q ω →ₐ[R] D) (hf : Function.Injective f)
    (φ : FractionField R q ω →ₐ[R] D) (h : ∀ t, φ (toFractionField q ω t) = f t) :
    φ = lift f hf :=
  OreLocalization.eq_liftInjective f hf φ h

/-- The extension is surjective as soon as every element of the target is a left fraction of
values of the given homomorphism. -/
theorem lift_surjective (f : QuantumTorus R q ω →ₐ[R] D) (hf : Function.Injective f)
    (h : ∀ d : D, ∃ P Q : QuantumTorus R q ω, Q ≠ 0 ∧ d = (f Q)⁻¹ * f P) :
    Function.Surjective (lift f hf) :=
  OreLocalization.liftInjective_surjective f hf h

end Lift

section Map

variable {q' : Rˣ} {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- The homomorphism between skew fields of fractions induced by an injective homomorphism of
quantum tori. -/
noncomputable def map (f : QuantumTorus R q ω →ₐ[R] QuantumTorus R q' ω')
    (hf : Function.Injective f) : FractionField R q ω →ₐ[R] FractionField R q' ω' :=
  OreLocalization.mapInjective f hf

/-- The induced homomorphism between skew fields of fractions extends the given one. -/
@[simp]
theorem map_toFractionField (f : QuantumTorus R q ω →ₐ[R] QuantumTorus R q' ω')
    (hf : Function.Injective f) (t : QuantumTorus R q ω) :
    map f hf (toFractionField q ω t) = toFractionField q' ω' (f t) :=
  OreLocalization.mapInjective_numeratorHom f hf t

/-- The homomorphism between skew fields of fractions induced by an injective homomorphism of
quantum tori is injective. -/
theorem map_injective (f : QuantumTorus R q ω →ₐ[R] QuantumTorus R q' ω')
    (hf : Function.Injective f) : Function.Injective (map f hf) :=
  OreLocalization.liftInjective_injective _ _

/-- The isomorphism between skew fields of fractions induced by an isomorphism of quantum
tori. -/
noncomputable def congr (f : QuantumTorus R q ω ≃ₐ[R] QuantumTorus R q' ω') :
    FractionField R q ω ≃ₐ[R] FractionField R q' ω' :=
  OreLocalization.congrAlgEquiv f

/-- The induced isomorphism between skew fields of fractions extends the given one. -/
@[simp]
theorem congr_toFractionField (f : QuantumTorus R q ω ≃ₐ[R] QuantumTorus R q' ω')
    (t : QuantumTorus R q ω) :
    congr f (toFractionField q ω t) = toFractionField q' ω' (f t) :=
  OreLocalization.congrAlgEquiv_numeratorHom f t

/-- The inverse of the induced isomorphism is induced by the inverse isomorphism. -/
theorem congr_symm (f : QuantumTorus R q ω ≃ₐ[R] QuantumTorus R q' ω') :
    (congr f).symm = congr f.symm :=
  rfl

end Map

end FractionField

end QuantumTorus

end Skein
