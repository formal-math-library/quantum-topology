/-
Local changes of parametrised tangles from windows over a region of the plane.
-/
import Canon.Lemmas.Tangle.LocalChange

/-!
# Local changes from windows over a region of the plane

Two tangles that are the same parametrised curves wherever the first does not lie over a region
`U` of the plane, and that lie over a larger region `D` only in finitely many windows of
parameters, the interiors of the windows lying over `U` and their ends over `D \ U`, differ by a
local change in these windows (`TangleB.isLocalChange_of_windows`).  This is the form in which
the passage of an event of a family of tangles produces a local change: `U` and `D` are the open
and the closed square round the event.

The file also has the basic facts on the parametrisation `TangleB.curve` of the components and
on `TangleB.SameParam`, and the symmetry of `TangleB.IsLocalChange`.
-/

open Set

namespace TangleB

variable {k l : ℕ}

/-- Parameters that give the same point of a component give the same point of the curve. -/
theorem curve_eq_of_sameParam (T : TangleB k l) {x : Fin k ⊕ Fin l} {σ τ : ℝ}
    (h : SameParam x σ τ) : T.curve x σ = T.curve x τ := by
  cases x with
  | inl i =>
    have h' : σ = τ := h
    rw [h']
  | inr j =>
    obtain ⟨z, hz⟩ : ∃ z : ℤ, σ - τ = z := h
    have h1 := (T.circle_periodic j).sub_int_mul_eq (x := σ) z
    rw [mul_one, ← hz, sub_sub_cancel] at h1
    exact h1.symm

/-- The relation of giving the same point of a component is symmetric. -/
theorem SameParam.symm {x : Fin k ⊕ Fin l} {σ τ : ℝ} (h : SameParam x σ τ) : SameParam x τ σ := by
  cases x with
  | inl i =>
    have h' : σ = τ := h
    exact h'.symm
  | inr j =>
    obtain ⟨z, hz⟩ : ∃ z : ℤ, σ - τ = z := h
    exact ⟨-z, by push_cast; linarith⟩

/-- The relation of differing by a local change in given windows is symmetric. -/
theorem IsLocalChange.symm {T T' : TangleB k l} {r : ℕ} {x : Fin r → Fin k ⊕ Fin l}
    {lo hi : Fin r → ℝ} (h : IsLocalChange T T' x lo hi) : IsLocalChange T' T x lo hi where
  width_eq := h.width_eq.symm
  height_eq := h.height_eq.symm
  generic := h.generic'
  generic' := h.generic
  lt := h.lt
  mem := h.mem
  disjoint := h.disjoint
  curve_eq y τ hτ hw := (h.curve_eq y τ hτ hw).symm
  separated := h.separated'
  separated' := h.separated

/-- **A local change from windows over a region.**  Let `U ⊆ D` be regions of the plane and let
`T`, `T'` be tangles in generic position in boxes of the same size, with windows `[lo j, hi j]`
of components `x j` as in `TangleB.IsLocalChange`.  Assume that each of the two tangles lies
over `D` only at the parameters of the windows, that the interior parameters of the windows give
points over `U` and their ends points over `D \ U`, that `T'` is the same parametrised curve as
`T` wherever `T` does not lie over `U`, and that no two different ends of windows of `T` lie
over one point.  Then `T` and `T'` differ by a local change in the windows. -/
theorem isLocalChange_of_windows {T T' : TangleB k l} {r : ℕ} {x : Fin r → Fin k ⊕ Fin l}
    {lo hi : Fin r → ℝ} {D U : Set (ℝ × ℝ)} (hUD : U ⊆ D)
    (hw : T'.width = T.width) (hh : T'.height = T.height)
    (hg : T.HasGenericProjection) (hg' : T'.HasGenericProjection) (hlt : ∀ j, lo j < hi j)
    (hmem : ∀ j, Sum.elim (fun _ => 0 < lo j ∧ hi j < 1) (fun _ => hi j - lo j < 1) (x j))
    (hdisj : ∀ j j', j ≠ j' → x j = x j' → ∀ σ ∈ Icc (lo j) (hi j), ∀ τ ∈ Icc (lo j') (hi j'),
      ¬ SameParam (x j) σ τ)
    (hcar : ∀ y, ∀ τ ∈ familyDomain y, proj (T.curve y τ) ∈ D →
      ∃ j, x j = y ∧ ∃ σ ∈ Icc (lo j) (hi j), SameParam y σ τ)
    (hcar' : ∀ y, ∀ τ ∈ familyDomain y, proj (T'.curve y τ) ∈ D →
      ∃ j, x j = y ∧ ∃ σ ∈ Icc (lo j) (hi j), SameParam y σ τ)
    (hin : ∀ j, ∀ σ ∈ Ioo (lo j) (hi j), proj (T.curve (x j) σ) ∈ U)
    (hin' : ∀ j, ∀ σ ∈ Ioo (lo j) (hi j), proj (T'.curve (x j) σ) ∈ U)
    (hlo : ∀ j, proj (T.curve (x j) (lo j)) ∈ D \ U)
    (hhi : ∀ j, proj (T.curve (x j) (hi j)) ∈ D \ U)
    (heq : ∀ y, ∀ τ ∈ familyDomain y, proj (T.curve y τ) ∉ U → T'.curve y τ = T.curve y τ)
    (hends : ∀ j j' σ σ', (σ = lo j ∨ σ = hi j) → (σ' = lo j' ∨ σ' = hi j') →
      T.curve (x j) σ ≠ T.curve (x j') σ' →
      proj (T.curve (x j) σ) ≠ proj (T.curve (x j') σ')) :
    IsLocalChange T T' x lo hi := by
  -- the windows lie in the parameter sets of their components
  have hdom : ∀ j, Icc (lo j) (hi j) ⊆ familyDomain (x j) := by
    intro j σ hσ
    have h := hmem j
    generalize x j = y at h ⊢
    cases y with
    | inl i =>
      have h' : 0 < lo j ∧ hi j < 1 := h
      exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    | inr i => exact mem_univ σ
  have hloI : ∀ j, lo j ∈ Icc (lo j) (hi j) := fun j => left_mem_Icc.2 (hlt j).le
  have hhiI : ∀ j, hi j ∈ Icc (lo j) (hi j) := fun j => right_mem_Icc.2 (hlt j).le
  -- the ends of the windows are the same points of both tangles
  have helo : ∀ j, T'.curve (x j) (lo j) = T.curve (x j) (lo j) := fun j =>
    heq _ _ (hdom j (hloI j)) (hlo j).2
  have hehi : ∀ j, T'.curve (x j) (hi j) = T.curve (x j) (hi j) := fun j =>
    heq _ _ (hdom j (hhiI j)) (hhi j).2
  have hend : ∀ j σ, (σ = lo j ∨ σ = hi j) → T'.curve (x j) σ = T.curve (x j) σ := by
    rintro j σ (rfl | rfl)
    · exact helo j
    · exact hehi j
  -- a parameter of a window whose point does not lie over `U` is an end of the window
  have hend_of : ∀ (S : TangleB k l), (∀ j, ∀ σ ∈ Ioo (lo j) (hi j), proj (S.curve (x j) σ) ∈ U) →
      ∀ j, ∀ σ ∈ Icc (lo j) (hi j), proj (S.curve (x j) σ) ∉ U → σ = lo j ∨ σ = hi j := by
    intro S hS j σ hσ hn
    rcases eq_or_lt_of_le hσ.1 with h1 | h1
    · exact Or.inl h1.symm
    · rcases eq_or_lt_of_le hσ.2 with h2 | h2
      · exact Or.inr h2
      · exact absurd (hS j σ ⟨h1, h2⟩) hn
  -- a parameter outside the open windows whose point lies over `D` gives an end of a window
  have hout : ∀ (S : TangleB k l),
      (∀ y, ∀ τ ∈ familyDomain y, proj (S.curve y τ) ∈ D →
        ∃ j, x j = y ∧ ∃ σ ∈ Icc (lo j) (hi j), SameParam y σ τ) →
      ∀ y, ∀ τ ∈ familyDomain y, (∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ) →
      proj (S.curve y τ) ∈ D →
      ∃ j σ, (σ = lo j ∨ σ = hi j) ∧ S.curve (x j) σ = S.curve y τ := by
    intro S hS y τ hτ hwin hD
    obtain ⟨j, hj, σ, hσ, hσ'⟩ := hS y τ hτ hD
    have hnot : σ ∉ Ioo (lo j) (hi j) := fun h => hwin j hj ⟨σ, h, hσ'⟩
    have hσe : σ = lo j ∨ σ = hi j := by
      rcases eq_or_lt_of_le hσ.1 with h1 | h1
      · exact Or.inl h1.symm
      · rcases eq_or_lt_of_le hσ.2 with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨h1, h2⟩ hnot
    refine ⟨j, σ, hσe, ?_⟩
    rw [hj]
    exact S.curve_eq_of_sameParam hσ'
  -- the ends of the windows of the second tangle
  have hlo' : ∀ j, proj (T'.curve (x j) (lo j)) ∈ D \ U := fun j => by
    rw [helo j]
    exact hlo j
  have hhi' : ∀ j, proj (T'.curve (x j) (hi j)) ∈ D \ U := fun j => by
    rw [hehi j]
    exact hhi j
  have hends' : ∀ j j' σ σ', (σ = lo j ∨ σ = hi j) → (σ' = lo j' ∨ σ' = hi j') →
      T'.curve (x j) σ ≠ T'.curve (x j') σ' →
      proj (T'.curve (x j) σ) ≠ proj (T'.curve (x j') σ') := by
    intro j j' σ σ' hσ hσ' hne
    rw [hend j σ hσ, hend j' σ' hσ'] at hne ⊢
    exact hends j j' σ σ' hσ hσ' hne
  -- the separation, for either tangle
  have hsep : ∀ (S : TangleB k l),
      (∀ y, ∀ τ ∈ familyDomain y, proj (S.curve y τ) ∈ D →
        ∃ j, x j = y ∧ ∃ σ ∈ Icc (lo j) (hi j), SameParam y σ τ) →
      (∀ j, ∀ σ ∈ Ioo (lo j) (hi j), proj (S.curve (x j) σ) ∈ U) →
      (∀ j, proj (S.curve (x j) (lo j)) ∈ D \ U) → (∀ j, proj (S.curve (x j) (hi j)) ∈ D \ U) →
      (∀ j j' σ σ', (σ = lo j ∨ σ = hi j) → (σ' = lo j' ∨ σ' = hi j') →
        S.curve (x j) σ ≠ S.curve (x j') σ' →
        proj (S.curve (x j) σ) ≠ proj (S.curve (x j') σ')) →
      ∀ j, ∀ σ ∈ Icc (lo j) (hi j), ∀ y, ∀ τ ∈ familyDomain y,
        (∀ j', x j' = y → ¬ InWindow y (lo j') (hi j') τ) →
        S.curve (x j) σ ≠ S.curve y τ → proj (S.curve (x j) σ) ≠ proj (S.curve y τ) := by
    intro S hS hSin hSlo hShi hSends j σ hσ y τ hτ hwin hne hpr
    -- the point of the window lies over `D`
    have hσD : proj (S.curve (x j) σ) ∈ D := by
      rcases eq_or_lt_of_le hσ.1 with h1 | h1
      · rw [← h1]
        exact (hSlo j).1
      · rcases eq_or_lt_of_le hσ.2 with h2 | h2
        · rw [h2]
          exact (hShi j).1
        · exact hUD (hSin j σ ⟨h1, h2⟩)
    obtain ⟨j', σ', hσ', hcurve⟩ := hout S hS y τ hτ hwin (by rw [← hpr]; exact hσD)
    -- the other point lies over `D \ U`, hence so does the point of the window
    have hσ'U : proj (S.curve (x j') σ') ∉ U := by
      rcases hσ' with rfl | rfl
      · exact (hSlo j').2
      · exact (hShi j').2
    have hσe : σ = lo j ∨ σ = hi j :=
      hend_of S hSin j σ hσ (by rw [hpr, ← hcurve]; exact hσ'U)
    refine hSends j j' σ σ' hσe hσ' ?_ ?_
    · rw [hcurve]
      exact hne
    · rw [hcurve]
      exact hpr
  refine ⟨hw, hh, hg, hg', hlt, hmem, hdisj, ?_, hsep T hcar hin hlo hhi hends,
    hsep T' hcar' hin' hlo' hhi' hends'⟩
  -- the two tangles are the same curves outside the open windows
  intro y τ hτ hwin
  refine heq y τ hτ fun hU => ?_
  obtain ⟨j, σ, hσ, hcurve⟩ := hout T hcar y τ hτ hwin (hUD hU)
  have hσU : proj (T.curve (x j) σ) ∉ U := by
    rcases hσ with rfl | rfl
    · exact (hlo j).2
    · exact (hhi j).2
  exact hσU (by rw [hcurve]; exact hU)

end TangleB
