import Canon.NumberTheory.ModularForms.CongruenceSubgroups

open Matrix
open scoped MatrixGroups

namespace ModularForms.CongruenceSubgroupsSanity

/-- Test of `nt-def-principal-congruence-subgroup-2` (owner of `ht-def-n`): the principal
congruence subgroup of level one is the whole modular group, `Γ(1) = SL(2, ℤ)`. -/
theorem Gamma_one_eq_top : CongruenceSubgroup.Gamma 1 = ⊤ :=
  eq_top_iff.mpr fun _ _ =>
    CongruenceSubgroup.Gamma_mem.mpr
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Test of `nt-def-0-n` (owner of `ht-def-0-n`): `Γ₀(1) = Γ(1) = SL(2, ℤ)`. -/
theorem Gamma0_one_eq_top : CongruenceSubgroup.Gamma0 1 = ⊤ :=
  eq_top_iff.mpr fun _ _ => CongruenceSubgroup.Gamma0_mem.mpr (Subsingleton.elim _ _)

end ModularForms.CongruenceSubgroupsSanity
