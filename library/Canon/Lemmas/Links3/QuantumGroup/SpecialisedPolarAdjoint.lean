/-
The antiinvolution of the polarization on the specialisations of Lusztig's integral form: values.
-/
import Canon.Lemmas.Links3.QuantumGroup.StarStructure
import Canon.Published3.QuantumGroup.SpecialisedPolarAdjoint

/-!
# The antiinvolution of the polarization at a value of the parameter

The antiinvolution of the specialisation at `ζ` reverses products, is an involution and has known
values on the divided powers and on the torus, which determine it.
-/

noncomputable section

namespace Published3.PolarAdjoint

open _root_.QuantumGroup QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}

theorem coe_lusztigPolarAdjoint (x : Uq.lusztigForm ℤ ℚ R) :
    (lusztigPolarAdjoint R x : Uq (RatFunc ℚ) (genericParameter ℚ) R) = polarAdjoint _ _ R x :=
  rfl

theorem lusztigPolarAdjoint_one : lusztigPolarAdjoint R 1 = 1 :=
  Subtype.ext polarAdjoint_one

theorem lusztigPolarAdjoint_mul (x y : Uq.lusztigForm ℤ ℚ R) :
    lusztigPolarAdjoint R (x * y) = lusztigPolarAdjoint R y * lusztigPolarAdjoint R x :=
  Subtype.ext (polarAdjoint_mul _ _)

theorem lusztigPolarAdjoint_lusztigPolarAdjoint (x : Uq.lusztigForm ℤ ℚ R) :
    lusztigPolarAdjoint R (lusztigPolarAdjoint R x) = x :=
  Subtype.ext (polarAdjoint_polarAdjoint _)

variable {B : Type*} [CommRing B] {ζ : Bˣ}

theorem specialisedPolarAdjoint_of (u : Uq.lusztigForm ℤ ℚ R) :
    specialisedPolarAdjoint R B ζ (RestrictedUq.ofLusztigForm R B ζ u) =
      RestrictedUq.ofLusztigForm R B ζ (lusztigPolarAdjoint R u) :=
  letI := specializationAlgebra B ζ
  LinearMap.baseChange_tmul (A := B) (lusztigPolarAdjoint R) (1 : B) u

theorem specialisedPolarAdjoint_one : specialisedPolarAdjoint R B ζ 1 = 1 := by
  have h := specialisedPolarAdjoint_of (B := B) (ζ := ζ) (1 : Uq.lusztigForm ℤ ℚ R)
  rwa [lusztigPolarAdjoint_one, map_one] at h

theorem specialisedPolarAdjoint_mul (x y : RestrictedUq R B ζ) :
    specialisedPolarAdjoint R B ζ (x * y) =
      specialisedPolarAdjoint R B ζ y * specialisedPolarAdjoint R B ζ x := by
  induction x using StarStructure.induction_smul with
  | hs b u =>
    induction y using StarStructure.induction_smul with
    | hs c v =>
      rw [smul_mul_smul_comm, ← map_mul (RestrictedUq.ofLusztigForm R B ζ), map_smul, map_smul,
        map_smul, specialisedPolarAdjoint_of, specialisedPolarAdjoint_of,
        specialisedPolarAdjoint_of, smul_mul_smul_comm,
        ← map_mul (RestrictedUq.ofLusztigForm R B ζ), lusztigPolarAdjoint_mul, mul_comm b]
    | ha y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, add_mul]
  | ha x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, mul_add]

theorem specialisedPolarAdjoint_specialisedPolarAdjoint (x : RestrictedUq R B ζ) :
    specialisedPolarAdjoint R B ζ (specialisedPolarAdjoint R B ζ x) = x := by
  induction x using StarStructure.induction_smul with
  | hs b u =>
    rw [map_smul, map_smul, specialisedPolarAdjoint_of, specialisedPolarAdjoint_of,
      lusztigPolarAdjoint_lusztigPolarAdjoint]
  | ha x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

theorem specialisedPolarAdjoint_K (μ : Λ) :
    specialisedPolarAdjoint R B ζ (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ μ :=
  (specialisedPolarAdjoint_of _).trans
    (congrArg (RestrictedUq.ofLusztigForm R B ζ) (Subtype.ext (polarAdjoint_K μ)))

theorem lusztigPolarAdjoint_E (i : I) (n : ℕ) :
    lusztigPolarAdjoint R ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩ =
      ((RestrictedUq.parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (n ^ 2) •
        ((⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩ : Uq.lusztigForm ℤ ℚ R) *
          ⟨_, Uq.K_mem_lusztigForm (-R.root i)⟩ ^ n) :=
  Subtype.ext (polarAdjoint_dividedPower_E i n)

theorem lusztigPolarAdjoint_F (i : I) (n : ℕ) :
    lusztigPolarAdjoint R ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩ =
      ((RestrictedUq.parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ (n ^ 2) •
        ((⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩ : Uq.lusztigForm ℤ ℚ R) *
          ⟨_, Uq.K_mem_lusztigForm (R.root i)⟩ ^ n) :=
  Subtype.ext (polarAdjoint_dividedPower_F i n)

theorem specialisedPolarAdjoint_E (i : I) (n : ℕ) :
    specialisedPolarAdjoint R B ζ (RestrictedUq.E R B ζ i n) =
      ((ζ ^ C.d i : Bˣ) : B) ^ (n ^ 2) •
        (RestrictedUq.F R B ζ i n * RestrictedUq.K R B ζ (-R.root i) ^ n) := by
  refine (specialisedPolarAdjoint_of _).trans ?_
  rw [lusztigPolarAdjoint_E, RestrictedUq.ofLusztigForm_smul,
    RestrictedUq.specializationHom_parameterUnit_pow, map_mul, map_pow]
  rfl

theorem specialisedPolarAdjoint_F (i : I) (n : ℕ) :
    specialisedPolarAdjoint R B ζ (RestrictedUq.F R B ζ i n) =
      ((ζ ^ C.d i : Bˣ) : B) ^ (n ^ 2) •
        (RestrictedUq.E R B ζ i n * RestrictedUq.K R B ζ (R.root i) ^ n) := by
  refine (specialisedPolarAdjoint_of _).trans ?_
  rw [lusztigPolarAdjoint_F, RestrictedUq.ofLusztigForm_smul,
    RestrictedUq.specializationHom_parameterUnit_pow, map_mul, map_pow]
  rfl

end Published3.PolarAdjoint

end
