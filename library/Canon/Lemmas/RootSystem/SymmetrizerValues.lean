import Canon.Lemmas.RootSystem.Symmetrizer
import Canon.Lemmas.RootSystem.SlTwoStructuralHom
import Canon.Lemmas.RootSystem.SpFourDatum

/-!
# The integers `d_β` of `SL₂` and of `Sp₄`

* For `SL₂` the least symmetrising family is the constant `1`.
* For `Sp₄` it is `RootDatumSp4.sp4D`: `2` at the long roots `±2eᵢ` and `1` at the short roots
  `±e₁ ± e₂`.

`RootDatumSp4.torusHom k a` is the algebra homomorphism from the group algebra of the root lattice
of `Sp₄` to a field `F` over `k` that sends the basis element at `x = (x₁, x₂)` to `a ^ x₁`.
-/

noncomputable section

namespace RootDatumSl2

open RootPairing

/-- For `SL₂` the least symmetrising family is the constant `1`. -/
theorem sl2_isLeast_symmetrizers : IsLeast sl2.symmetrizers fun _ => 1 :=
  isLeast_symmetrizers_one fun u v => by rw [sl2_pairing, sl2_pairing]; ring

end RootDatumSl2

namespace RootDatumSp4

open RootPairing

/-- The integers `d_β` of `Sp₄`: `2` at the long roots `±2eᵢ`, `1` at the short roots. -/
def sp4D : Fin 8 → ℕ := ![2, 2, 1, 1, 2, 2, 1, 1]

/-- The family `sp4D` symmetrises the pairing of `sp4`. -/
theorem sp4D_mem_symmetrizers : sp4D ∈ sp4.symmetrizers := by
  refine ⟨by decide, fun α β => ?_⟩
  rw [sp4_pairing, sp4_pairing, dot_apply, dot_apply]
  revert α β
  decide

/-- For `Sp₄` the least symmetrising family is `sp4D`. -/
theorem sp4_isLeast_symmetrizers : IsLeast sp4.symmetrizers sp4D := by
  refine ⟨sp4D_mem_symmetrizers, fun d hd α => ?_⟩
  change sp4D α ≤ d α
  have h2 := hd.1 2
  have key : ∀ α : Fin 8, sp4D α = 2 → 2 * d 2 = d α := by
    intro α hα
    have h := hd.2 α 2
    rw [sp4_pairing, sp4_pairing, dot_apply, dot_apply] at h
    revert hα h
    fin_cases α <;> simp [sp4D, sp4Root, sp4Coroot] <;> omega
  have hα := hd.1 α
  by_cases h : sp4D α = 2
  · have := key α h
    omega
  · have h1 : sp4D α = 1 := by
      revert h
      fin_cases α <;> simp [sp4D]
    omega

variable (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]

/-- The character `x ↦ a ^ x₁` of the root lattice of `sp4`. -/
def torusCharacter (a : Fˣ) : Multiplicative (sp4.rootSpan ℤ) →* F :=
  (Units.coeHom F).comp ((zpowersHom Fˣ a).comp
    (AddMonoidHom.toMultiplicative
      ((AddMonoidHom.fst ℤ ℤ).comp (sp4.rootSpan ℤ).subtype.toAddMonoidHom)))

/-- The algebra homomorphism from the group algebra of the root lattice of `sp4` to `F` that
sends the basis element at `x` to `a ^ x₁`. -/
def torusHom (a : Fˣ) : AddMonoidAlgebra k (sp4.rootSpan ℤ) →ₐ[k] F :=
  AddMonoidAlgebra.lift k F (sp4.rootSpan ℤ) (torusCharacter a)

/-- `torusHom k a` sends the basis element at the root of index `i` to `a ^ x₁`, where `x₁` is
the first coordinate of the root. -/
theorem torusHom_single_root (a : Fˣ) (i : Fin 8) :
    torusHom k a (AddMonoidAlgebra.single (sp4.rootSpanMem ℤ i) 1) = (a : F) ^ (sp4Root i).1 := by
  rw [torusHom, AddMonoidAlgebra.lift_single, one_smul]
  simp only [torusCharacter, MonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, AddMonoidHom.coe_comp,
    LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply, AddMonoidHom.coe_fst,
    zpowersHom_apply, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
  rfl

end RootDatumSp4
