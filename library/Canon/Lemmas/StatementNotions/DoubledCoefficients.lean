import Canon.FloerAnalysis.Naturality.LevelMap

/-!
# Maps of hat groups with even coefficients

A map of Floer groups over the integers whose coefficients are doubled is not onto a hat group with
one generator, unless it is zero.

## Main results

* `StatementNotions.not_surjective_of_two_mul`
-/

open scoped Polynomial
open FloerAnalysis HeegaardFloer

namespace StatementNotions

variable {G G' : Type} [Subsingleton G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {F : G → G' → ℤ → ℤ}

/-- **Doubled coefficients** do not give a map onto a hat group with one generator, unless the map
is zero. -/
theorem not_surjective_of_two_mul
    {e : levelHomology c Flavour.hat.levels →ₗ[ℤ[X]] levelHomology c' Flavour.hat.levels}
    (he : InducesOnHomology (levelMap (fun x y n => 2 * F x y n) Flavour.hat.levels) e)
    (h0 : e ≠ 0) : ¬ Function.Surjective e := by
  intro hs
  let f := levelMap (fun x y n => 2 * F x y n) Flavour.hat.levels
  have hclass : ∀ h : levelHomology c Flavour.hat.levels, ∃ v hv,
      e h = Submodule.Quotient.mk ⟨Module.AEval'.of _ (f v), hv⟩ := fun h => by
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
    exact ⟨v, he.2.2 v hv⟩
  obtain ⟨h, hh⟩ : ∃ h, e h ≠ 0 := by
    by_contra! H
    exact h0 (LinearMap.ext H)
  obtain ⟨v, hv, e₁⟩ := hclass h
  have hw : f v ≠ 0 := fun h' => hh (e₁.trans ((Submodule.Quotient.mk_eq_zero _).2 (by
    simp only [h', map_zero]
    exact zero_mem _)))
  obtain ⟨q, hq⟩ := Finsupp.ne_iff.1 hw
  have hsub : ∀ p, p = q := fun p =>
    Prod.ext (Subsingleton.elim _ _) (Subtype.ext (Eq.trans p.2.2 (Eq.symm q.2.2)))
  let : Unique (G' × Flavour.hat.levels) := ⟨⟨q⟩, hsub⟩
  have hd : levelDifferential c' Flavour.hat.levels = 0 := by
    have h1 := hv 1
    rw [one_smul, LinearEquiv.symm_apply_apply, levelDifferential, Finsupp.linearCombination_unique,
      finsum_unique, Finsupp.smul_single, Finsupp.single_eq_zero] at h1
    have h2 : c' q.1 q.1 (q.2 - q.2) = 0 := (mul_eq_zero.1 h1).resolve_left hq
    refine Finsupp.lhom_ext fun p r => ?_
    rw [hsub p, levelDifferential, Finsupp.linearCombination_single, finsum_unique]
    exact (congrArg (fun z => r • Finsupp.single q z) h2).trans (by simp)
  have hbot : Submodule.span ℤ[X] (Module.AEval'.of (lowerLevel ℤ G' Flavour.hat.levels) ''
      (LinearMap.range (levelDifferential c' Flavour.hat.levels) :
        Set (G' × Flavour.hat.levels →₀ ℤ))) = ⊥ := by
    rw [hd, LinearMap.range_zero, Submodule.bot_coe, Set.image_singleton, map_zero]
    exact Submodule.span_zero_singleton _
  obtain ⟨g, hg⟩ := hs (Submodule.Quotient.mk ⟨Module.AEval'.of _ (Finsupp.single q 1), fun P => by
    rw [hd]
    rfl⟩)
  obtain ⟨u, hu, e₂⟩ := hclass g
  have h3 := (Submodule.Quotient.eq _).1 (e₂.symm.trans hg)
  have h4 := (Submodule.mem_bot _).1 (by rw [← hbot]; exact Submodule.mem_comap.1 h3)
  have h5 : f u = Finsupp.single q 1 := (Module.AEval'.of _).injective (sub_eq_zero.1 h4)
  have h6 : ∀ u, 2 ∣ f u q := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => exact (map_zero f).symm ▸ dvd_zero 2
    | add a b ha hb => exact (map_add f a b).symm ▸ dvd_add ha hb
    | single p r =>
      have h : f (Finsupp.single p r) = r • Finsupp.single q (2 * F p.1 q.1 (p.2 - q.2)) :=
        (Finsupp.linearCombination_single ..).trans (congrArg (r • ·) (finsum_unique _))
      rw [h, Finsupp.smul_apply, Finsupp.single_eq_same]
      exact Dvd.dvd.mul_left (Dvd.intro _ rfl) r
  have h7 := h6 u
  rw [h5, Finsupp.single_eq_same] at h7
  omega

end StatementNotions
