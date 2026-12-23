import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.NormTrace

open scoped MatrixGroups ModularForm Pointwise

open UpperHalfPlane CongruenceSubgroup ConjAct

noncomputable section

namespace CongruenceSubgroup

/-- `Γ_H(N)`, for a subgroup `H ≤ (ℤ/Nℤ)ˣ`: the matrices `(a b; c d) ∈ Γ₀(N)` whose image in
`Γ₀(N)/Γ₁(N) ≅ (ℤ/Nℤ)ˣ`, `(a b; c d) ↦ d mod N` (Mathlib's `Gamma0Map`, valued in units as
`ad ≡ 1 mod N`), lies in `H`. `Γ_H(N) = Γ₀(N)` for `H = ⊤` and `Γ₁(N)` for `H = ⊥`. Defined for
every `N` (`N = 0`: `ℤ/0 = ℤ`, units `±1`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 23, prose.
Catalogue: nt-def-h-n. -/
def GammaH (N : ℕ) (H : Subgroup (ZMod N)ˣ) : Subgroup SL(2, ℤ) :=
  (H.comap (Gamma0Map N).toHomUnits).map (Gamma0 N).subtype

end CongruenceSubgroup

namespace CuspForm

/-- The classical Hecke operator `T(γ) : S_k(Γ₀(c)) → S_k(Γ₀(c))`, `f ↦ Σᵢ f |_k γᵢ` over the
right cosets `Γ₀(c)γᵢ` of `Γ₀(c)γΓ₀(c)`, with Getz–Hahn's slash `|_k` (`(det γ)^{k/2}`). It is
Mathlib's trace to `Γ₀(c)` of the translate `f ∣[k] γ` (`γᵢ = γ rᵢ⁻¹`, `rᵢ` over
`Γ₀(c) / (γ⁻¹Γ₀(c)γ ∩ Γ₀(c))`), rescaled by `(√det γ)^{2-k}` to pass from Mathlib's
`(det γ)^{k-1}` to `(det γ)^{k/2}`. Any `γ ∈ GL(2, ℚ)` with `det γ > 0` (Getz–Hahn: integral,
lower-left entry `≡ 0 mod c`); the scalars act trivially.
See more: Getz–Hahn, An Introduction to Automorphic Representations, equation (15.3.2), p. 80.
Catalogue: nt-con-hecke-operator-classical-double-coset. -/
def heckeGammaZero (c : ℕ) [NeZero c] (k : ℤ) (γ : GL (Fin 2) ℚ)
    (hγ : 0 < (γ.map (Rat.castHom ℝ)).det.val) : Module.End ℂ (CuspForm (Gamma0 c) k) :=
  let g : GL (Fin 2) ℝ := γ.map (Rat.castHom ℝ)
  have hg : 0 < g.det.val := hγ
  haveI : (toConjAct g⁻¹ • (Gamma0 c : Subgroup (GL (Fin 2) ℝ))).IsFiniteRelIndex
      (Gamma0 c : Subgroup (GL (Fin 2) ℝ)) := by
    have h := Subgroup.IsArithmetic.conj (Gamma0 c : Subgroup (GL (Fin 2) ℝ)) γ⁻¹
    rw [map_inv] at h
    exact ⟨(h.is_commensurable.trans (Subgroup.IsArithmetic.is_commensurable
      (𝒢 := (Gamma0 c : Subgroup (GL (Fin 2) ℝ)))).symm).1⟩
  ((Real.sqrt g.det.val : ℂ) ^ (2 - k)) •
  { toFun f := CuspForm.trace _ (CuspForm.translate f g)
    map_add' f f' := by
      ext z
      simp only [CuspForm.coe_trace, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h r =>
        change ((⇑(f + f') ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z =
          ((⇑f ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z + ((⇑f' ∣[k] g) ∣[k] (_ : GL (Fin 2) ℝ)) z
        simp only [FunLike.coe_add, SlashAction.add_slash, Pi.add_apply]
    map_smul' a f := by
      ext z
      simp only [CuspForm.coe_trace, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      induction q using Quotient.inductionOn with
      | h r =>
        change ((⇑(a • f) ∣[k] g) ∣[k] ((r : GL (Fin 2) ℝ)⁻¹)) z =
          a • ((⇑f ∣[k] g) ∣[k] ((r : GL (Fin 2) ℝ)⁻¹)) z
        simp only [FunLike.coe_smul, ModularForm.smul_slash, σ, hg, map_inv,
          Subgroup.HasDetOne.det_eq r.2, inv_one, Units.val_one, zero_lt_one, ↓reduceIte,
          ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul] }

end CuspForm

namespace ZMod

/-- `H`, the `ℓ`-Sylow subgroup of `(ℤ/Mℤ)ˣ`: as the group is abelian, its `ℓ`-primary
component `{u : u^{ℓ^n} = 1 for some n}` (Mathlib's `CommGroup.primaryComponent`), which is the
unique Sylow `ℓ`-subgroup for `M ≥ 1` and `ℓ` prime.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 123, prose.
Catalogue: nt-con-h-the-sylow-subgroup-of-z-mz-and-the-o-h-algebra-structure-o. -/
def sylowUnits (M ℓ : ℕ) : Subgroup (ZMod M)ˣ :=
  CommGroup.primaryComponent (ZMod M)ˣ ℓ

/-- The `O[H]`-algebra structure on an `O`-algebra `T` (DDT: the Hecke algebra `T_O`, or its
localisation `T_𝔪`) carrying diamond operators `d ↦ ⟨d⟩ : (ℤ/Mℤ)ˣ →* T`: the `O`-algebra map
`O[H] → T`, `[h] ↦ ⟨h⟩`, for `H = sylowUnits M ℓ`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, p. 123, prose.
Catalogue: nt-con-h-the-sylow-subgroup-of-z-mz-and-the-o-h-algebra-structure-o. -/
def sylowUnitsAlgHom (O T : Type*) [CommRing O] [Ring T] [Algebra O T] (M ℓ : ℕ)
    (diamond : (ZMod M)ˣ →* T) : MonoidAlgebra O (sylowUnits M ℓ) →ₐ[O] T :=
  MonoidAlgebra.lift O T (sylowUnits M ℓ) (diamond.comp (sylowUnits M ℓ).subtype)

end ZMod
