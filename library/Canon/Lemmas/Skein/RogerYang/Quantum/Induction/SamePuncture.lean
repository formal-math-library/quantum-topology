/-
Two highest pairs at one puncture give congruent resolutions.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Isotopy
import Canon.Lemmas.Skein.RogerYang.Quantum.Induction.Turns
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist

/-!
# The highest pair at one puncture

Two standard highest pairs at one puncture of isotopic links are, up to isotopy, one pair in an
axis ball and in this ball after some full turns.  One full turn changes the combination of the
resolutions by relations of links with fewer arcs, so all top resolutions at the puncture are
congruent modulo these.

## Main statement

* `Skein.RogerYang.Quantum.resolution_sub_resolution_mem_of_isTopResolution`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [SigmaCompactSpace Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- **Top resolutions at one puncture** are congruent modulo the relations with fewer arcs. -/
theorem resolution_sub_resolution_mem_of_isTopResolution (hV : V.Finite) (v : V)
    {L Ll Lr Ll' Lr' : Link V} (h : IsTopResolution o v.1 L Ll Lr)
    (h' : IsTopResolution o v.1 L Ll' Lr') {N : ℕ} (hN : HasArcsBelow (N + 2) L) :
    resolution s Ll Lr - resolution s Ll' Lr' ∈
      Submodule.span R (relatorsBelow o R s u (N + 1)) := by
  obtain ⟨φ, L₁, hL₁, hT, htop⟩ := h
  obtain ⟨φ', L₂, hL₂, hT', htop'⟩ := h'
  obtain ⟨ψ, k, L₀, X, Y, X', Y', hX, hX', -, -, hL₀, eX, eY, eX', eY'⟩ :=
    exists_twist_of_mk_eq hV v hT htop hT' htop' (hL₁.trans hL₂.symm)
  obtain ⟨ψ', A, B, hAB, eA, eB, eA', eB'⟩ := exists_turnTriples hX hX'
  have hcount := arcCount_eq_of_mk_eq (hL₀.trans hL₁)
  rw [hasArcsBelow_iff] at hN
  have hbelow : ∀ j, HasArcsBelow (N + 1) (A j) := fun j => by
    obtain ⟨⟨hl, -⟩, -⟩ := resolution_counts_of_isAxisTriple (hAB j)
    rw [hasArcsBelow_iff]
    omega
  set D : ℤ → (LinkClass V →₀ R) := fun j => resolution s (A j) (B j)
  have hstep : ∀ j, D j - D (j + 1) ∈ Submodule.span R (relatorsBelow o R s u (N + 1)) := by
    intro j
    have h₁ : IsAxisTriple o v.1 ((ψ' ∘ twist j) ∘ twist 1) L₀ (A (j + 1)) (B (j + 1)) := by
      have e : (ψ' ∘ twist j) ∘ twist 1 = ψ' ∘ twist (j + 1) :=
        funext fun p => congrArg ψ' (twist_add j 1 p).symm
      exact e.symm ▸ hAB (j + 1)
    exact resolution_twist R s u hV (hAB j) h₁ (hbelow j)
  have hall : ∀ j, D 0 - D j ∈ Submodule.span R (relatorsBelow o R s u (N + 1)) := fun j => by
    induction j using Int.induction_on with
    | zero => rw [sub_self]; exact zero_mem _
    | succ i ih =>
      rw [← sub_add_sub_cancel _ (D i)]
      exact add_mem ih (hstep i)
    | pred i ih =>
      rw [← sub_add_sub_cancel _ (D (-i))]
      refine add_mem ih ?_
      rw [← neg_sub]
      simpa using neg_mem (hstep (-i - 1))
  simpa only [D, resolution, eA, eB, eA', eB', eX, eY, eX', eY'] using hall k

end Skein.RogerYang.Quantum
