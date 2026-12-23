/-
Maps between hat groups with one generator.
-/
import Canon.Lemmas.StatementNotions.SignedPerturbation.MatchedGenerators

/-!
# Maps between hat groups with one generator

Where nothing is counted the hat group of a complex with one generator is infinite cyclic, and a
map of chains with the coefficient `1` or `-1` at level difference zero gives an isomorphism.

## Main results

* `StatementNotions.exists_bijective_of_unique`: the isomorphism.
-/

open scoped Polynomial
open FloerAnalysis HeegaardFloer

noncomputable section

namespace StatementNotions

variable {G G' : Type} [Unique G] [Unique G']

/-- With one generator on both sides a map of hat complexes is the multiplication by its
coefficient. -/
theorem levelMap_single_of_unique (F : G → G' → ℤ → ℤ) (r : ℤ) :
    levelMap F Flavour.hat.levels (Finsupp.single (default, ⟨0, rfl⟩) r) =
      Finsupp.single (default, ⟨0, rfl⟩) (r * F default default 0) := by
  rw [levelMap, Finsupp.linearCombination_single, finsum_eq_single _ (default, ⟨0, rfl⟩)]
  · simp
  · rintro ⟨y, j, hj⟩ hne
    obtain rfl : j = 0 := hj
    exact absurd (congrArg (·, _) (Subsingleton.elim y default)) hne

/-- Two such maps with inverse coefficients are inverse to each other. -/
theorem levelMap_comp_of_unique {F : G → G' → ℤ → ℤ} {F' : G' → G → ℤ → ℤ}
    (h : F default default 0 * F' default default 0 = 1) :
    levelMap F' Flavour.hat.levels ∘ₗ levelMap F Flavour.hat.levels = LinearMap.id := by
  refine Finsupp.lhom_ext fun p r => ?_
  obtain ⟨x, i, hi⟩ := p
  obtain rfl : i = 0 := hi
  obtain rfl := Subsingleton.elim default x
  rw [LinearMap.comp_apply, levelMap_single_of_unique, levelMap_single_of_unique, mul_assoc, h,
    mul_one]
  rfl

omit [Unique G] in
/-- Where nothing is counted the class of a generator is not zero, so the identity is not zero. -/
theorem not_inducesOnHomology_id_zero {c : G → G → ℤ → ℤ} {x : G}
    (hd : levelDifferential c Flavour.hat.levels = 0) :
    ¬ InducesOnHomology (cG := c) (cG' := c) (L := Flavour.hat.levels) LinearMap.id 0 := by
  rintro ⟨-, -, h⟩
  obtain ⟨_, e⟩ := h (Finsupp.single (x, ⟨0, rfl⟩) 1) fun P => by
    rw [hd]
    rfl
  have h0 := (Submodule.Quotient.mk_eq_zero _).1 e.symm
  have hbot : Submodule.span ℤ[X] (Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels) ''
      (LinearMap.range (levelDifferential c Flavour.hat.levels) :
        Set (G × Flavour.hat.levels →₀ ℤ))) = ⊥ := by
    rw [hd, LinearMap.range_zero, Submodule.bot_coe, Set.image_singleton, map_zero]
    exact Submodule.span_zero_singleton _
  have h1 : Module.AEval'.of (lowerLevel ℤ G Flavour.hat.levels)
      (Finsupp.single (x, ⟨0, rfl⟩) 1) = 0 :=
    (Submodule.mem_bot _).1 (by rw [← hbot]; exact Submodule.mem_comap.1 h0)
  exact one_ne_zero (Finsupp.single_eq_zero.1 ((LinearEquiv.map_eq_zero_iff _).1 h1))

/-- **The isomorphism** of the groups, which are not zero. -/
theorem exists_bijective_of_unique {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
    (h : ∀ x y, c x y 0 = 0) (h' : ∀ x y, c' x y 0 = 0) {F : G → G' → ℤ → ℤ} {ε : ℤˣ}
    (hF : F default default 0 = ε) :
    ∃ e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels,
      InducesOnHomology (levelMap F Flavour.hat.levels) e ∧ Function.Bijective e ∧ e ≠ 0 := by
  let F' : G' → G → ℤ → ℤ := fun _ _ _ => ε
  have hu : (ε : ℤ) * ε = 1 := Int.units_coe_mul_self ε
  obtain ⟨e, he⟩ := exists_inducesOnHomology_of_zero h h' (levelMap F _)
  obtain ⟨e', he'⟩ := exists_inducesOnHomology_of_zero h' h (levelMap F' _)
  have h1 : e' ∘ₗ e = LinearMap.id := (he'.comp he).unique
    ((levelMap_comp_of_unique (F := F) (F' := F') (hF ▸ hu)).symm ▸ InducesOnHomology.id)
  have h2 : e ∘ₗ e' = LinearMap.id := (he.comp he').unique
    ((levelMap_comp_of_unique (F := F') (F' := F) (hF.symm ▸ hu)).symm ▸ InducesOnHomology.id)
  refine ⟨e, he, Function.bijective_iff_has_inverse.2 ⟨e', LinearMap.congr_fun h1,
    LinearMap.congr_fun h2⟩, fun h0 => ?_⟩
  refine not_inducesOnHomology_id_zero (c := c) (x := default) (levelDifferential_hat_eq_zero h) ?_
  have h3 := InducesOnHomology.id (cG := c) (L := Flavour.hat.levels)
  rwa [← h1, h0, LinearMap.comp_zero] at h3

end StatementNotions

end
