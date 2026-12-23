/-
Tangles with the same plane projection and the same order of depths over its double points have
isotopic plane diagrams.
-/
import Canon.Lemmas.Tangle.DepthIsotopy
import Canon.Lemmas.Tangle.Components

/-!
# One diagram, one isotopy class of diagrams

A plane diagram is the projection of a tangle in generic position together with the information
which branch is in front at every double point.  Two tangles in one box with the same diagram in
this sense, component by component and parameter by parameter, have isotopic plane diagrams: the
depths of the first are moved to those of the second along straight lines, and all tangles on the
way have the projection of the first, hence are in generic position.

## Main results

* `TangleB.HasGenericProjection.of_proj_eq`: a tangle with the same projection, parameter by
  parameter, as a tangle in generic position is in generic position.
* `TangleB.diagramIsotopic_of_proj_eq`: two tangles in one box with the same projection, parameter
  by parameter, and the same order of depths over the double points have isotopic plane diagrams.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-- A tangle whose components have, parameter by parameter, the same projections to the
`(x, z)`-plane as the components of a tangle in generic position is in generic position. -/
theorem HasGenericProjection.of_proj_eq {T S : TangleB a c} (hT : T.HasGenericProjection)
    (hpa : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, proj (S.arc i t) = proj (T.arc i t))
    (hpc : ∀ j t, proj (S.circle j t) = proj (T.circle j t)) : S.HasGenericProjection := by
  have hp : ∀ (κ : Fin a ⊕ Fin c) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      proj (S.comp κ t) = proj (T.comp κ t) := by
    rintro (i | j) t ht
    · exact hpa i t ht
    · exact hpc j t
  have hd : ∀ (κ : Fin a ⊕ Fin c) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      proj (deriv (S.comp κ) t) = proj (deriv (T.comp κ) t) := by
    rintro (i | j) t ht
    · exact proj_deriv_arc_eq_of_proj_eq (hpa i) ht
    · exact proj_deriv_circle_eq_of_proj_eq (hpc j) t
  -- the components of `S` meet at the parameters at which the components of `T` meet
  have heq : ∀ {κ κ' : Fin a ⊕ Fin c} {t t' : ℝ}, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      T.comp κ t = T.comp κ' t' → S.comp κ t = S.comp κ' t' := by
    intro κ κ' t t' ht ht' h
    rcases κ with i | j <;> rcases κ' with i' | j'
    · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' h
      rfl
    · exact absurd h (T.arc_ne_circle i j' t ht t')
    · exact absurd h.symm (T.arc_ne_circle i' j t' ht' t)
    · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp h
      have h1 := (S.circle_periodic j).sub_int_mul_eq (x := t) n
      rw [mul_one, ← hn, sub_sub_cancel] at h1
      exact h1.symm
  have hjet : ∀ (κ : Fin a ⊕ Fin c) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (T.comp κ t, deriv (T.comp κ) t) ∈ T.jets := fun κ t ht =>
    T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩
  have hcar : ∀ (κ : Fin a ⊕ Fin c) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → T.comp κ t ∈ T.carrier :=
    fun κ t ht => T.mem_carrier_iff_comp.2 ⟨κ, t, ht, rfl⟩
  refine ⟨fun j hj => ?_, fun j hj j' hj' hne hproj => ?_, fun p hp' q hq r hr hpq hqr => ?_⟩
  · obtain ⟨κ, t, ht, rfl⟩ := S.mem_jets_iff_comp.1 hj
    rw [hd κ t ht]
    exact hT.1 _ (hjet κ t ht)
  · obtain ⟨κ, t, ht, rfl⟩ := S.mem_jets_iff_comp.1 hj
    obtain ⟨κ', t', ht', rfl⟩ := S.mem_jets_iff_comp.1 hj'
    rw [hd κ t ht, hd κ' t' ht']
    refine hT.2.1 _ (hjet κ t ht) _ (hjet κ' t' ht') (fun h => hne (heq ht ht' h)) ?_
    rw [← hp κ t ht, ← hp κ' t' ht']
    exact hproj
  · obtain ⟨κ₁, t₁, ht₁, rfl⟩ := S.mem_carrier_iff_comp.1 hp'
    obtain ⟨κ₂, t₂, ht₂, rfl⟩ := S.mem_carrier_iff_comp.1 hq
    obtain ⟨κ₃, t₃, ht₃, rfl⟩ := S.mem_carrier_iff_comp.1 hr
    rw [hp κ₁ t₁ ht₁, hp κ₂ t₂ ht₂] at hpq
    rw [hp κ₂ t₂ ht₂, hp κ₃ t₃ ht₃] at hqr
    rcases hT.2.2 _ (hcar κ₁ t₁ ht₁) _ (hcar κ₂ t₂ ht₂) _ (hcar κ₃ t₃ ht₃) hpq hqr with h | h | h
    · exact Or.inl (heq ht₁ ht₂ h)
    · exact Or.inr (Or.inl (heq ht₂ ht₃ h))
    · exact Or.inr (Or.inr (heq ht₁ ht₃ h))

/-- **One diagram, one isotopy class of diagrams.**  Let `T` be a tangle in generic position and
`T'` a tangle in the same box with the same projection to the `(x, z)`-plane, parameter by
parameter, and the same order of depths over every double point of the projection.  Then `T` and
`T'` have isotopic plane diagrams: the depths of `T` are moved to those of `T'` along straight
lines. -/
theorem diagramIsotopic_of_proj_eq {T T' : TangleB a c} (hT : T.HasGenericProjection)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hpa : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, proj (T'.arc i t) = proj (T.arc i t))
    (hpc : ∀ j t, proj (T'.circle j t) = proj (T.circle j t))
    (haa : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (T.arc i t) = proj (T.arc i' t') →
        ((T.arc i t).2.1 < (T.arc i' t').2.1 ↔ (T'.arc i t).2.1 < (T'.arc i' t').2.1))
    (hcc : ∀ j j' t t', proj (T.circle j t) = proj (T.circle j' t') →
      ((T.circle j t).2.1 < (T.circle j' t').2.1 ↔
        (T'.circle j t).2.1 < (T'.circle j' t').2.1))
    (hac : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', proj (T.arc i t) = proj (T.circle j t') →
      ((T.arc i t).2.1 < (T.circle j t').2.1 ↔ (T'.arc i t).2.1 < (T'.circle j t').2.1)) :
    T.DiagramIsotopic T' := by
  obtain ⟨F, hF, hfix, hu, a0, c0, a1, c1⟩ := exists_family_of_proj_eq hw hh hpa hpc
    (fun i t ht => hT.1 _ (Or.inl ⟨i, t, ht, rfl⟩)) (fun j t => hT.1 _ (Or.inr ⟨j, t, rfl⟩))
    haa hcc hac
  have hcar : ∀ {S S' : TangleB a c}, (∀ i t, S.arc i t = S'.arc i t) →
      (∀ j t, S.circle j t = S'.circle j t) → S.carrier = S'.carrier := by
    intro S S' ha hc
    have e1 : S.arc = S'.arc := funext fun i => funext (ha i)
    have e2 : S.circle = S'.circle := funext fun j => funext (hc j)
    unfold carrier
    rw [e1, e2]
  exact ⟨hw, hh, F, hF, hfix, fun u => hT.of_proj_eq (hu u).2.2.1 (hu u).2.2.2, (hu 0).1,
    (hu 0).2.1, hcar a0 c0, hcar a1 c1⟩

end TangleB
