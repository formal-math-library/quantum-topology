/-
Linear lifts of the projective modular representation of a modular category: the scalars on the
principal congruence subgroup and the finiteness of the image.
-/
import Canon.Lemmas.ModularGroup.FiniteImage
import Canon.Lemmas.TensorCat.CongruenceKernel

/-!
# Linear lifts of the projective modular representation: finiteness of the image

Let `ρ` be a homomorphism from `SL(2, ℤ)` to the invertible matrices that lifts the projective
modular representation of a modular category over an algebraically closed field of
characteristic zero, and let `N` be the order of the T-matrix.  The kernel of the projective
representation contains the principal congruence subgroup `Γ(N)`
(`TensorCat.IsModular.Gamma_le_ker_modularRep`), so `ρ` sends `Γ(N)` to scalar matrices.

* `TensorCat.IsModular.exists_lift_eq_smul_one`: the matrices `ρ γ`, `γ ∈ Γ(N)`, are scalar.
* `TensorCat.IsModular.commute_lift_of_mem_Gamma`: they commute with every invertible matrix.
* `TensorCat.IsModular.finite_range_lift`: the image of `ρ` is finite.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups CongruenceSubgroup

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- A homomorphism from `SL(2, ℤ)` to the invertible matrices that lifts the projective modular
representation of a modular category sends the principal congruence subgroup `Γ(N)`, with `N`
the order of the T-matrix, to scalar matrices. -/
theorem IsModular.exists_lift_eq_smul_one {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) k)
    (hρ : ProjGenLinGroup.mk.comp ρ = modularRep k θ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma (orderOf (twistMatrix k θ))) :
    ∃ c : k, (ρ γ : Matrix (SimpleClass C) (SimpleClass C) k) = c • 1 := by
  apply ModularData.exists_coe_eq_smul_one_of_mk_eq_one
  have h1 := h.Gamma_le_ker_modularRep k hγ
  rw [MonoidHom.mem_ker, ← hρ] at h1
  exact h1

/-- A linear lift of the projective modular representation of a modular category sends `Γ(N)`,
with `N` the order of the T-matrix, into the centre of the group of invertible matrices. -/
theorem IsModular.commute_lift_of_mem_Gamma {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) k)
    (hρ : ProjGenLinGroup.mk.comp ρ = modularRep k θ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma (orderOf (twistMatrix k θ)))
    (M : GL (SimpleClass C) k) : Commute (ρ γ) M := by
  obtain ⟨c, hc⟩ := h.exists_lift_eq_smul_one k ρ hρ hγ
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

/-- **A linear lift of the projective modular representation has finite image.**  Let `ρ` be a
homomorphism from `SL(2, ℤ)` to the invertible matrices that lifts the projective modular
representation of a modular category over an algebraically closed field of characteristic
zero.  Then the image of `ρ` is finite. -/
theorem IsModular.finite_range_lift {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    (ρ : SL(2, ℤ) →* GL (SimpleClass C) k)
    (hρ : ProjGenLinGroup.mk.comp ρ = modularRep k θ) : Finite ρ.range :=
  ModularGroup.finite_range_of_forall_mem_Gamma_eq_smul_one ρ
    (h.isOfFinOrder_diagonal_twistScalar k).orderOf_pos.ne'
    fun _ hγ => h.exists_lift_eq_smul_one k ρ hρ hγ

end TensorCat
