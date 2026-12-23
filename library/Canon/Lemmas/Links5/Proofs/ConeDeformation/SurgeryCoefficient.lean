import Canon.Lemmas.DehnSurgeryCompleteness.CompleteNear
import Canon.Lemmas.Links5.Proofs.ConeDeformation.ComplexLength

/-!
# The generalized Dehn surgery coefficient is well defined

An end of a hyperbolic structure which is a cusp or a tube has a generalized Dehn surgery
coefficient, and up to sign only one.  It is infinite exactly at a cusp.

## Main results

* `Links5.ConeDeformation.exists_hasDehnSurgeryCoefficient`
-/

open Complex Hyperbolic Module

namespace Links5.ConeDeformation

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ}

/-- **The generalized Dehn surgery coefficient is well defined.**  An end which is a cusp or a tube
for the hyperbolic structure `P` has a coefficient
`Hyperbolic.DevelopingPair.HasDehnSurgeryCoefficient`, up to sign only one, and it is `∞` exactly at
a cusp. -/
theorem exists_hasDehnSurgeryCoefficient (hS : S.IsCuspGenerators m l)
    (h : P.IsCuspEnd m l ∨ ∃ u v, P.IsTubeEnd m l u v) :
    ∃ d, P.HasDehnSurgeryCoefficient m l d ∧ (d = OnePoint.infty ↔ P.IsCuspEnd m l) ∧
      ∀ d', P.HasDehnSurgeryCoefficient m l d' → d' = d ∨ d' = d.map Neg.neg := by
  obtain ⟨g₀, a, b, hc⟩ := exists_isCuspFrame hS
  rcases h with h | ⟨u, v, h⟩
  · refine ⟨OnePoint.infty, ⟨hS, .inl ⟨rfl, h.isCompleteNear hS⟩⟩, by simp [h], ?_⟩
    rintro _ ⟨-, ⟨rfl, -⟩ | ⟨x, y, u, v, -, -, ht, -⟩⟩
    · exact .inl rfl
    · exact absurd (h.isCompleteNear hS) (ht.not_isCompleteNear hS)
  have huv := linearIndependent_of_isTubeEnd hc h
  have hinj : ∀ x y x' y' : ℝ, (x * u + y * v : ℂ) = x' * u + y' * v → x = x' ∧ y = y' :=
    fun x y x' y' h => by
      have := LinearIndependent.pair_iff.1 huv (x - x') (y - y') (by
        simp only [real_smul, ofReal_sub]
        linear_combination h)
      exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
  obtain ⟨L, hL⟩ := exists_linearMap_apply_eq u v
  obtain ⟨⟨x, y⟩, hxy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by rw [finrank_prod, finrank_self, finrank_real_complex])).1 (fun p q h => by
      rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), hL, hL] at h
      exact Prod.ext (hinj _ _ _ _ h).1 (hinj _ _ _ _ h).2) (2 * Real.pi * I)
  rw [hL] at hxy
  refine ⟨((x, y) : ℝ × ℝ), ⟨hS, .inr ⟨x, y, u, v, rfl, hol_ne_one_of_isTubeEnd hc h, h, hxy⟩⟩,
    iff_of_false (OnePoint.coe_ne_infty _)
      fun h' => h.not_isCompleteNear hS (h'.isCompleteNear hS), ?_⟩
  rintro _ ⟨-, ⟨rfl, hn⟩ | ⟨x', y', u', v', rfl, -, ht, he⟩⟩
  · exact absurd hn (h.not_isCompleteNear hS)
  obtain ⟨g, L₁, hL₁, rfl, rfl⟩ := exists_isComplexLength_of_isTubeEnd hc h
  obtain ⟨g', L₂, hL₂, rfl, rfl⟩ := exists_isComplexLength_of_isTubeEnd hc ht
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := eq_or_eq_neg_of_isComplexLength hc hL₁ hL₂
  · obtain ⟨rfl, rfl⟩ := hinj x y x' y' (by rw [hxy, ← he, h₁, h₂])
    exact .inl rfl
  · obtain ⟨rfl, rfl⟩ := hinj x' y' (-x) (-y) (by
      push_cast
      linear_combination x' * h₁ + y' * h₂ - he + hxy)
    exact .inr rfl

end Links5.ConeDeformation
