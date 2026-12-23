/-
Bounded lifts of generators to the collars of the curves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Collar

/-!
# Finitely many lifts

A point of a curve has finitely many coordinates of a given size.  So a generator has finitely many
lifts of this size to the collars of the curves.

## Main result

* `SeibergWitten.HeegaardPlug.finite_lifts`
-/

open Set SymmetricProductSpace

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}

/-- Points of a curve have finitely many coordinates in an interval. -/
theorem IsCollar.finite_coordinates {C : Set S} {w δ : ℝ} {P : ℂ → S} (h : IsCollar C w δ P)
    (hw : 0 < w) (hδ : 0 < δ) (p : S) (r : ℝ) : {t : ℝ | P t = p ∧ |t| ≤ r}.Finite := by
  obtain h1 | ⟨t₀, h₀, h₀'⟩ := {t : ℝ | P t = p ∧ |t| ≤ r}.eq_empty_or_nonempty
  · exact h1 ▸ finite_empty
  refine ((finite_Icc (-⌈2 * r / w⌉) ⌈2 * r / w⌉).image fun n : ℤ => t₀ + n * w).subset ?_
  rintro t ⟨ht, ht'⟩
  obtain ⟨n, hn⟩ := (h.eq_iff t₀ t (by simpa) (by simpa)).1 (h₀.trans ht.symm)
  have h2 : t = t₀ + n * w := by exact_mod_cast hn
  refine ⟨n, abs_le.1 ?_, h2.symm⟩
  have h3 : |(n : ℝ)| ≤ 2 * r / w := by
    have h4 : |(n : ℝ)| * w = |t - t₀| := by
      rw [h2, add_sub_cancel_left, abs_mul, abs_of_pos hw]
    rw [le_div_iff₀ hw, h4, two_mul]
    exact (norm_sub_le t t₀).trans (add_le_add ht' h₀')
  exact_mod_cast h3.trans (Int.le_ceil _)

/-- **A generator has finitely many lifts** of a given size to the collars of the curves. -/
theorem finite_lifts {C : Fin g ⊕ Fin g → Set S} {w δ : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
    (h : ∀ j, IsCollar (C j) w δ (P j)) (hw : 0 < w) (hδ : 0 < δ) (x : SymmetricProductSpace S g)
    (r : ℝ) : {u : Fin g ⊕ Fin g → ℝ | ∀ j, P j (u j) ∈ points x ∧ |u j| ≤ r}.Finite := by
  classical
  refine Set.Finite.pi' (t := fun j => {t : ℝ | P j t ∈ points x ∧ |t| ≤ r}) fun j => ?_
  refine ((points x).toFinset.finite_toSet.biUnion fun p _ =>
    (h j).finite_coordinates hw hδ p r).subset ?_
  rintro t ⟨h1, h2⟩
  exact mem_iUnion₂.2 ⟨_, Multiset.mem_toFinset.2 h1, rfl, h2⟩

end SeibergWitten.HeegaardPlug
