/-
First properties of the projective modular representation.
-/
import Canon.TensorCat.ModularRepresentation
import Canon.Lemmas.ModularGroup.Level
import Canon.Lemmas.TensorCat.ModularRep

/-!
# The projective modular representation: values on the generators and uniqueness

`TensorCat.modularRep k θ` is, for a modular category with twist `θ` over an algebraically
closed field, the homomorphism from `SL(2, ℤ)` to the projective general linear group that
sends `S` to the class of `TensorCat.dualSMatrix k θ` and `T` to the class of
`TensorCat.twistMatrix k θ`, and the trivial homomorphism otherwise.

* `TensorCat.IsModular.exists_modularRep`: the values on `S` and `T`.
* `TensorCat.modularRep_eq`: a homomorphism with these values is `modularRep k θ`.
* `TensorCat.modularRep_eq_one_of_not_isModular`, `TensorCat.modularRep_eq_one_of_not_isUnit`:
  the default value.
* `TensorCat.IsModular.eq_modularRep_comp_conjDiag`: the pair of EGNO gives the same
  representation up to conjugation of `SL(2, ℤ)` by `!![1, 0; 0, -1]`.
* `TensorCat.IsModular.modularRep_S_ne_mk_sMatrix`: the image of `S` is not the class of the
  S-matrix without the dual, unless every class is its own dual.
* `TensorCat.IsModular.orderOf_modularRep_T`: the image of `T` has the order of the T-matrix.
* `TensorCat.IsModular.Gamma_le_ker_modularRep_iff`: if the kernel is a congruence subgroup,
  its level is the order of the T-matrix.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- **The projective modular representation of a modular category** over an algebraically
closed field takes the prescribed values: the matrix `(s_{a^*, b})` and the diagonal matrix of
the twists are invertible, and their classes are the images of `S` and `T`. -/
theorem IsModular.exists_modularRep {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    ∃ A B : GL (SimpleClass C) k,
      (A : Matrix (SimpleClass C) (SimpleClass C) k) = dualSMatrix k θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ ∧
      modularRep k θ ModularGroup.S = ProjGenLinGroup.mk A ∧
      modularRep k θ ModularGroup.T = ProjGenLinGroup.mk B := by
  rw [modularRep, dif_pos h]
  exact (Exists.choose_spec (h.existsUnique_projRep_dualSMatrix_twistMatrix k)).1

/-- In a modular category, a homomorphism sending `S` to the class of the matrix `(s_{a^*, b})`
and `T` to the class of the diagonal matrix of the twists is the projective modular
representation. -/
theorem modularRep_eq (θ : 𝟭 C ≅ 𝟭 C) (hm : IsModular k θ) {A B : GL (SimpleClass C) k}
    (hA : (A : Matrix (SimpleClass C) (SimpleClass C) k) = dualSMatrix k θ)
    (hB : (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ)
    {ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k}
    (hS : ρ ModularGroup.S = ProjGenLinGroup.mk A)
    (hT : ρ ModularGroup.T = ProjGenLinGroup.mk B) : modularRep k θ = ρ := by
  rw [modularRep, dif_pos hm]
  exact ((Exists.choose_spec (hm.existsUnique_projRep_dualSMatrix_twistMatrix k)).2 ρ
    ⟨A, B, hA, hB, hS, hT⟩).symm

/-- When `θ` is not a ribbon structure making the category modular, the projective modular
representation is the trivial homomorphism. -/
theorem modularRep_eq_one_of_not_isModular (θ : 𝟭 C ≅ 𝟭 C) (h : ¬ IsModular k θ) :
    modularRep k θ = 1 := by
  rw [modularRep, dif_neg h]

/-- When the matrix `(s_{a^*, b})` is not invertible, the projective modular representation
is the trivial homomorphism. -/
theorem modularRep_eq_one_of_not_isUnit (θ : 𝟭 C ≅ 𝟭 C) (h : ¬ IsUnit (dualSMatrix k θ)) :
    modularRep k θ = 1 :=
  modularRep_eq_one_of_not_isModular k θ fun hm => h (hm.isUnit_dualSMatrix k)

/-- In a modular category over an algebraically closed field, a homomorphism sending `S` to
the class of the S-matrix `(s_{a, b})` and `T` to the class of the T-matrix of the inverse
twists, the pair of EGNO Section 8.16, is the projective modular representation composed with
conjugation by `!![1, 0; 0, -1]`. -/
theorem IsModular.eq_modularRep_comp_conjDiag {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    {A' B' : GL (SimpleClass C) k}
    (hA' : (A' : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ)
    (hB' : (B' : Matrix (SimpleClass C) (SimpleClass C) k) = tMatrix k θ)
    {ρ' : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k}
    (hS' : ρ' ModularGroup.S = ProjGenLinGroup.mk A')
    (hT' : ρ' ModularGroup.T = ProjGenLinGroup.mk B') :
    ρ' = (modularRep k θ).comp ModularGroup.conjDiag := by
  have := h.1.1
  obtain ⟨A, B, hA, hB, hS, hT⟩ := h.exists_modularRep k
  exact eq_comp_conjDiag_of_map_S_of_map_T k θ hA hB hS hT hA' hB'
    (h.sMatrix_mul_dualSMatrix k) (twistScalar_out_ne_zero k θ) hS' hT'

/-- In a modular category over an algebraically closed field with a class of simple objects
that is not its own dual, the projective modular representation does not send `S` to the class
of the S-matrix `(s_{a, b})`, without the dual. -/
theorem IsModular.modularRep_S_ne_mk_sMatrix [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) {a : SimpleClass C} (ha : SimpleClass.dual k a ≠ a)
    {A : GL (SimpleClass C) k}
    (hA : (A : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ) :
    modularRep k θ ModularGroup.S ≠ ProjGenLinGroup.mk A := by
  intro hS
  obtain ⟨-, B, -, hB, -, hT⟩ := h.exists_modularRep k
  exact ha (h.dual_eq_self_of_map_S_of_map_T k hA hB hS hT a)

/-- In a modular category over an algebraically closed field, the image of `T` under the
projective modular representation has the same order as the diagonal matrix of the twists. -/
theorem IsModular.orderOf_modularRep_T {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) :
    orderOf (modularRep k θ ModularGroup.T) = orderOf (twistMatrix k θ) := by
  obtain ⟨A, B, -, hB, -, hT⟩ := h.exists_modularRep k
  rw [hT, h.1.orderOf_mk_eq_orderOf_twistMatrix k hB]

/-- In a modular category over an algebraically closed field, the order of the diagonal matrix
of the twists divides every `n` such that the kernel of the projective modular representation
contains `Γ(n)`. -/
theorem IsModular.orderOf_dvd_of_Gamma_le_ker {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (n : ℕ)
    (hn : CongruenceSubgroup.Gamma n ≤ (modularRep k θ).ker) :
    orderOf (twistMatrix k θ) ∣ n := by
  rw [← h.orderOf_modularRep_T k]
  exact ModularGroup.orderOf_map_T_dvd_of_Gamma_le_ker _ hn

/-- In a modular category over an algebraically closed field, if the kernel of the projective
modular representation is a congruence subgroup, then its level is the order of the diagonal
matrix of the twists: the kernel contains `Γ(m)` exactly when that order divides `m`. -/
theorem IsModular.Gamma_le_ker_modularRep_iff {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (hc : CongruenceSubgroup.IsCongruenceSubgroup (modularRep k θ).ker) (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ (modularRep k θ).ker ↔ orderOf (twistMatrix k θ) ∣ m := by
  obtain ⟨M, hM, hMle⟩ := hc
  rw [← h.orderOf_modularRep_T k]
  exact ModularGroup.Gamma_le_ker_iff_orderOf_map_T_dvd _ hM hMle m

end TensorCat
