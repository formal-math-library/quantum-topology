/-
Crossings and velocities of the two tangles of a local change away from the windows.
-/
import Canon.Lemmas.Tangle.CrossingMatch

/-!
# A local change away from its windows

Two tangles that differ by a local change (`TangleB.IsLocalChange`) are the same parametrised
curves outside the open windows.  This file draws the consequences for their diagrams: outside
the open windows the two tangles have the same crossings; such a crossing stays away from the
closed windows; and there the two tangles have the same velocities.  A point of a closed window
over a crossing is a crossing of the window with itself or with another window.

## Main results

* `TangleB.IsLocalChange.proj_mem_crossings_of_not_inWindow`: outside the open windows a
  crossing of the first tangle is a crossing of the second.
* `TangleB.IsLocalChange.not_sameParam_of_proj_mem_crossings`: a crossing outside the open
  windows is not an end of a window.
* `TangleB.IsLocalChange.deriv_curve_eq`: away from the closed windows the two tangles have the
  same velocities.
* `TangleB.IsLocalChange.exists_of_proj_mem_crossings`: over a crossing, a point of a closed
  window lies under or over a point of a window.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {k l : ℕ} {T T' : TangleB k l}

/-- Over a crossing of a tangle, besides a given point of the tangle, lies the point of a
component at another parameter. -/
theorem exists_curve_ne_of_proj_mem_crossings (T : TangleB k l) {u : ℝ × ℝ × ℝ}
    (hc : proj u ∈ T.crossings) :
    ∃ y, ∃ τ ∈ familyDomain y, T.curve y τ ≠ u ∧ proj (T.curve y τ) = proj u := by
  obtain ⟨q, hq, hne, hproj⟩ := T.exists_ne_of_proj_mem_crossings hc
  obtain ⟨y, τ, hτ, hqe⟩ := T.mem_carrier_iff_comp.1 hq
  have hqe' : q = T.curve y τ := hqe.symm
  subst hqe'
  refine ⟨y, τ, ?_, hne.symm, hproj.symm⟩
  rcases y with i | j
  · exact hτ
  · exact mem_univ _

/-- Near a parameter that is not a point of a closed window, no parameter is a point of the open
window. -/
theorem eventually_not_inWindow {y : Fin k ⊕ Fin l} {lo hi τ : ℝ}
    (hoff : ∀ σ ∈ Icc lo hi, ¬ SameParam y σ τ) : ∀ᶠ τ' in 𝓝 τ, ¬ InWindow y lo hi τ' := by
  rcases y with i | c
  · have hτ : τ ∉ Icc lo hi := fun hmem => hoff τ hmem rfl
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hτ] with τ' hτ' hin
    obtain ⟨σ, hσ, hsp⟩ := hin
    have hστ : σ = τ' := hsp
    exact hτ' (hστ ▸ Ioo_subset_Icc_self hσ)
  · have h1 : lo + ⌊τ - lo⌋ ≤ τ := by
      have := Int.floor_le (τ - lo)
      linarith
    have h2 : τ < lo + ⌊τ - lo⌋ + 1 := by
      have := Int.lt_floor_add_one (τ - lo)
      linarith
    have h3 : hi + ⌊τ - lo⌋ < τ := by
      by_contra hle
      exact hoff (τ - ⌊τ - lo⌋) ⟨by linarith, by linarith [not_lt.1 hle]⟩
        ⟨-⌊τ - lo⌋, by push_cast; ring⟩
    filter_upwards [Ioo_mem_nhds h3 h2] with τ' hτ' hin
    obtain ⟨σ, hσ, z, hz⟩ := hin
    have h4 : (-z : ℝ) < ⌊τ - lo⌋ + 1 := by linarith [hσ.1, hτ'.2]
    have h5 : (⌊τ - lo⌋ : ℝ) < -z := by linarith [hσ.2, hτ'.1]
    have h4' : -z < ⌊τ - lo⌋ + 1 := by exact_mod_cast h4
    have h5' : ⌊τ - lo⌋ < -z := by exact_mod_cast h5
    omega

namespace IsLocalChange

variable {r : ℕ} {x : Fin r → Fin k ⊕ Fin l} {lo hi : Fin r → ℝ}

/-- The parameters of a window are parameters of its component. -/
theorem Icc_subset_familyDomain (h : IsLocalChange T T' x lo hi) (j : Fin r) :
    Icc (lo j) (hi j) ⊆ familyDomain (x j) := by
  have hm := h.mem j
  generalize x j = y at hm
  rcases y with i' | j'
  · have hm' : 0 < lo j ∧ hi j < 1 := hm
    intro t ht
    exact ⟨by linarith [hm'.1, ht.1], by linarith [hm'.2, ht.2]⟩
  · intro t _
    exact mem_univ _

/-- A parameter of a component is outside all open windows or is a point of an open window. -/
theorem forall_not_inWindow_or_exists (x : Fin r → Fin k ⊕ Fin l) (lo hi : Fin r → ℝ)
    (y : Fin k ⊕ Fin l) (τ : ℝ) :
    (∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ) ∨
      ∃ j, ∃ σ ∈ Ioo (lo j) (hi j), x j = y ∧ SameParam y σ τ := by
  by_cases hoff : ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ
  · exact Or.inl hoff
  · obtain ⟨j, hout⟩ := not_forall.1 hoff
    obtain ⟨hj, hin⟩ := Classical.not_imp.1 hout
    obtain ⟨σ, hσ, hsp⟩ := not_not.1 hin
    exact Or.inr ⟨j, σ, hσ, hj, hsp⟩

/-- Outside the open windows, a point of the first tangle of a local change that lies over a
crossing is a point of the second tangle over a crossing of the second tangle. -/
theorem proj_mem_crossings_of_not_inWindow (h : IsLocalChange T T' x lo hi)
    {y : Fin k ⊕ Fin l} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hoff : ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ)
    (hc : proj (T.curve y τ) ∈ T.crossings) : proj (T'.curve y τ) ∈ T'.crossings := by
  obtain ⟨y₂, τ₂, hτ₂, hne, hproj⟩ := T.exists_curve_ne_of_proj_mem_crossings hc
  rcases forall_not_inWindow_or_exists x lo hi y₂ τ₂ with hoff₂ | ⟨j, σ, hσ, hj, hsp⟩
  · have e1 := h.curve_eq y τ hτ hoff
    have e2 := h.curve_eq y₂ τ₂ hτ₂ hoff₂
    refine ⟨T'.curve y₂ τ₂, T'.curve_mem_carrier_of_mem_familyDomain hτ₂, T'.curve y τ,
      T'.curve_mem_carrier_of_mem_familyDomain hτ, ?_, ?_, rfl⟩
    · rw [e1, e2]
      exact hne
    · rw [e1, e2]
      exact hproj
  · exfalso
    subst hj
    have hcur : T.curve (x j) τ₂ = T.curve (x j) σ := (T.curve_eq_of_sameParam hsp).symm
    rw [hcur] at hne hproj
    exact h.separated j σ (Ioo_subset_Icc_self hσ) y τ hτ hoff hne hproj

/-- **A crossing outside the open windows stays away from the closed windows.**  A parameter
outside the open windows whose point lies over a crossing is not a point of a closed window: it
is not an end of a window. -/
theorem not_sameParam_of_proj_mem_crossings (h : IsLocalChange T T' x lo hi)
    {y : Fin k ⊕ Fin l} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hoff : ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ)
    (hc : proj (T.curve y τ) ∈ T.crossings) {j : Fin r} (hj : x j = y) {σ : ℝ}
    (hσ : σ ∈ Icc (lo j) (hi j)) : ¬ SameParam y σ τ := by
  intro hsp
  obtain ⟨y₂, τ₂, hτ₂, hne, hproj⟩ := T.exists_curve_ne_of_proj_mem_crossings hc
  rcases forall_not_inWindow_or_exists x lo hi y₂ τ₂ with hoff₂ | ⟨j₂, σ₂, hσ₂, hj₂, hsp₂⟩
  · subst hj
    have hcur : T.curve (x j) σ = T.curve (x j) τ := T.curve_eq_of_sameParam hsp
    exact h.separated j σ hσ y₂ τ₂ hτ₂ hoff₂ (by rw [hcur]; exact hne.symm)
      (by rw [hcur]; exact hproj.symm)
  · subst hj₂
    have hcur : T.curve (x j₂) τ₂ = T.curve (x j₂) σ₂ := (T.curve_eq_of_sameParam hsp₂).symm
    rw [hcur] at hne hproj
    exact h.separated j₂ σ₂ (Ioo_subset_Icc_self hσ₂) y τ hτ hoff hne hproj

/-- **Away from the closed windows the two tangles of a local change have the same
velocities**, at the parameters that are not end points of arcs. -/
theorem deriv_curve_eq (h : IsLocalChange T T' x lo hi) {y : Fin k ⊕ Fin l} {τ : ℝ}
    (hint : ∀ i, y = Sum.inl i → τ ∈ Ioo (0 : ℝ) 1)
    (hoff : ∀ j, x j = y → ∀ σ ∈ Icc (lo j) (hi j), ¬ SameParam y σ τ) :
    deriv (T'.curve y) τ = deriv (T.curve y) τ := by
  have h1 : ∀ᶠ τ' in 𝓝 τ, τ' ∈ familyDomain y := by
    rcases y with i | c
    · exact mem_of_superset (Ioo_mem_nhds (hint i rfl).1 (hint i rfl).2) Ioo_subset_Icc_self
    · exact Eventually.of_forall fun _ => mem_univ _
  have h2 : ∀ᶠ τ' in 𝓝 τ, ∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ' := by
    rw [eventually_all]
    intro j
    by_cases hj : x j = y
    · exact (eventually_not_inWindow (hoff j hj)).mono fun τ' hτ' _ => hτ'
    · exact Eventually.of_forall fun _ h' => absurd h' hj
  have h3 : T'.curve y =ᶠ[𝓝 τ] T.curve y := by
    filter_upwards [h1, h2] with τ' h1' h2'
    exact h.curve_eq y τ' h1' h2'
  exact h3.deriv_eq

/-- **Over a crossing, a point of a closed window lies under or over a point of a window.**  If
a point of a closed window of the first tangle lies over a crossing, another parameter of an
open window gives a different point over the same point of the plane. -/
theorem exists_of_proj_mem_crossings (h : IsLocalChange T T' x lo hi) {i : Fin r} {t : ℝ}
    (ht : t ∈ Icc (lo i) (hi i)) (hc : proj (T.curve (x i) t) ∈ T.crossings) :
    ∃ j, ∃ σ ∈ Ioo (lo j) (hi j), T.curve (x j) σ ≠ T.curve (x i) t ∧
      proj (T.curve (x j) σ) = proj (T.curve (x i) t) := by
  obtain ⟨y, τ, hτ, hne, hproj⟩ := T.exists_curve_ne_of_proj_mem_crossings hc
  rcases forall_not_inWindow_or_exists x lo hi y τ with hoff | ⟨j, σ, hσ, hj, hsp⟩
  · exact absurd hproj.symm (h.separated i t ht y τ hτ hoff hne.symm)
  · subst hj
    have hcur : T.curve (x j) τ = T.curve (x j) σ := (T.curve_eq_of_sameParam hsp).symm
    rw [hcur] at hne hproj
    exact ⟨j, σ, hσ, hne, hproj⟩

end IsLocalChange

end TangleB
