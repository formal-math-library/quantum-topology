import Canon.NumberTheory.ModularForms.HeckeAlgebra.SelfDual
import Canon.NumberTheory.ModularForms.HeckeAlgebra.SelfDual.Sanity

namespace NT.Witnesses.NumberTheory.ModularForms.HeckeAlgebra.SelfDual

/-- The regular-model differential modules exist at `N = ℓ = 2` over `ℤ` (`X = X₁(2)`,
`X' = X₀(2)`): as `2` is not a unit in `ℤ`, they are the base changes of the lattices of regular
forms. -/
theorem regularDifferentialModules_levelTwo_nonempty :
    Nonempty (ModularCurve.RegularDifferentialModules 2 2 ⊥ ⊤ ℤ) := by
  have key : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
  have : Subsingleton (ZMod 2)ˣ :=
    ⟨fun a b => Units.ext ((key _ _ a.mul_inv).trans (key _ _ b.mul_inv).symm)⟩
  have h2 : ¬IsUnit ((2 : ℕ) : ℤ) := fun h => by
    have := Int.isUnit_iff.1 h
    omega
  have flat : ∀ (R : Type) [CommRing R], Module.Flat R R := fun R _ => inferInstance
  have inj : ∀ (A G : Type) [CommRing A] [AddCommGroup G] (S : AddSubgroup G),
      Module.Flat ℤ A → Function.Injective (S.subtype.toIntLinearMap.baseChange A) := by
    intro A G _ _ S hA
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := A) S.subtype.toIntLinearMap
      (fun _ _ h => Subtype.ext h)
  constructor
  constructor
  case baseChange => exact fun _ => CategoryTheory.Iso.refl _
  case baseChange' => exact fun _ => CategoryTheory.Iso.refl _
  case baseChangeLog => exact fun _ => CategoryTheory.Iso.refl _
  case baseChangeLog' => exact fun _ => CategoryTheory.Iso.refl _
  case toLog_baseChange =>
    intro _
    exact (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm
  case toLog_baseChange' =>
    intro _
    exact (CategoryTheory.Category.comp_id _).trans (CategoryTheory.Category.id_comp _).symm
  case injective_toLog =>
    exact inj ℤ (ComplementaryLemmas.regularForms 2 2 ⊥) (ComplementaryLemmas.regularCuspForms 2 2 ⊥) (flat ℤ)
  case injective_toLog' =>
    exact inj ℤ (ComplementaryLemmas.regularForms 2 2 ⊤) (ComplementaryLemmas.regularCuspForms 2 2 ⊤) (flat ℤ)
  case differentialModules => exact fun h => absurd h h2
  case differentialModules_Ω => exact fun h => absurd h h2
  case differentialModules_Ω' => exact fun h => absurd h h2
  case differentialModules_Ωlog => exact fun h => absurd h h2
  case differentialModules_Ωlog' => exact fun h => absurd h h2
  case differentialModules_toLog => exact fun h => absurd h h2
  case differentialModules_toLog' => exact fun h => absurd h h2
  all_goals first
    | exact Nat.prime_two
    | exact dvd_refl _
    | exact bot_le
    | exact le_top
    | (intro u _; rw [Subsingleton.elim u 1]; exact one_mem _)
    | exact Subsingleton.elim _ _
    | exact (Subsingleton.elim _ _).le
    | decide
    | (norm_num; done)
    | (simp [eq_iff_true_of_subsingleton]; done)

/-- The regular differentials at `N = ℓ = 11` over `ℤ` exist (`X = X' = X₀(11)`):
`SelfDualSanity.regularDifferentialsEleven`. -/
theorem regularDifferentialModules_eleven_nonempty :
    Nonempty (ModularCurve.RegularDifferentialModules 11 11 ⊤ ⊤ ℤ) :=
  ⟨SelfDualSanity.regularDifferentialsEleven⟩

end NT.Witnesses.NumberTheory.ModularForms.HeckeAlgebra.SelfDual
