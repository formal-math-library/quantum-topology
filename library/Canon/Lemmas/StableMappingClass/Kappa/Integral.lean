/-
The integrals of powers of a two-class for a transfer normalised by it.
-/
import Canon.Lemmas.StableMappingClass.FibreIntegral.Existence
import Canon.StableMappingClass.Kappa

/-!
# Integrals of powers of a normalising class

For a homomorphism `p : B →* G` and a two-class `ev`, the lemmas on Miller–Morita–Mumford classes
work with the values of `ev ^ (i + 1)` on transfers that start at a chain on which `ev` is
`2 - 2g`.  For the universal bundle of capped surfaces and its vertical Euler class these are the
classes `StableMappingClass.IsKappaClassOfBundle`.

## Main results

* `StableMappingClass.existsUnique_isKappaIntegral`: for a fibre that is a surface group they
  exist and are unique.
-/

open CategoryTheory groupCohomology

namespace StableMappingClass

/-- The class `κ` is the value of `ev ^ (i + 1)` on a transfer of `p` starting at a chain on which
`ev` takes the value `2 - 2g`. -/
def IsKappaIntegral {G B : Type} [Group G] [Group B] (p : B →* G)
    (ev : groupCohomology (Rep.trivial ℚ B ℚ) 2) (g i : ℕ)
    (κ : groupCohomology (Rep.trivial ℚ G ℚ) (2 * i)) : Prop :=
  ∃ T : ∀ n : ℕ, (Fin n → G) → FibreChain ℚ G B (n + 2),
    IsFibreValue p ev (T 0 ![]) (2 - 2 * (g : ℚ)) ∧ IsTransferIntegral p T (cupPow ev i) κ

/-- **The kappa classes of a bundle of surfaces exist and are unique**: for a homomorphism onto
the group of the base with kernel a surface group of genus at least one and a class with a nonzero
value on some cycle of the fibre. -/
theorem existsUnique_isKappaIntegral {G B : Type} [Group G] [Group B] {p : B →* G}
    (hp : Function.Surjective p) {g : ℕ} (hg : 1 ≤ g) (e : Surface.surfaceGroup g ≃* p.ker)
    {ev : groupCohomology (Rep.trivial ℚ B ℚ) 2}
    (hev : ∃ z r, r ≠ 0 ∧ IsFibreValue p ev z r) (i : ℕ) :
    ∃! κ, IsKappaIntegral p ev g i κ := by
  obtain ⟨z, r, hr, hz⟩ := hev
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ hg e
  exact existsUnique_isTransferIntegral hp e₂
    (fun j hj => isZero_groupHomology_surfaceGroup ℚ hg e _ hj) hr hz (2 - 2 * (g : ℚ))
    (cupPow ev i)

end StableMappingClass
