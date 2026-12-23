import Canon.Lemmas.Published5.SchwartzAction.TorusValue

/-!
# Operators that carry Laurent polynomials to each other for small scales

Let `Z s` be operators for positive scales `s`.  They may intertwine Laurent polynomials in the
exponentials of the generators `s x i` in the following sense.  If `s` is small, then `Z s` maps
vectors whose orbit extends to a large tube to such vectors, and it carries the value of one Laurent
polynomial at them to the value of another.

## Main definitions

* `Published5.SchwartzAction.Carries`: this property.

## Main results

* `Published5.SchwartzAction.Carries.comp`, `Published5.SchwartzAction.Carries.sum`: composites of
  operators and sums of Laurent polynomials.
-/

open Complex Skein Skein.QuantumTorus
open scoped Real

noncomputable section

namespace Published5.SchwartzAction

variable {R : Type*} [CommRing R] {t : Rˣ} {ι κ ν : Type*}
  {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {ω' : (κ → ℤ) →+ (κ → ℤ) →+ ℤ} {ω'' : (ν → ℤ) →+ (ν → ℤ) →+ ℤ}
  {H H' H'' : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup H']
  [NormedSpace ℂ H'] [NormedAddCommGroup H''] [NormedSpace ℂ H'']

/-- Two Laurent polynomials have bounded exponents. -/
theorem exists_forall_mem_support [Fintype ι] (b : ι → ℤ) (A B : Skein.QuantumTorus R t ω) :
    ∃ N : ℕ, ∀ m ∈ ((basis t ω).repr A).support ∪ ((basis t ω).repr B).support,
      (fun i => -(I * m i)) ∈ tube ι (N + 1) ∧ |ω m b| ≤ N := by
  classical
  refine ⟨∑ m ∈ ((basis t ω).repr A).support ∪ ((basis t ω).repr B).support,
    ((ω m b).natAbs + ∑ i, (m i).natAbs), fun m hm => ?_⟩
  have h1 := Finset.single_le_sum (f := fun m : ι → ℤ => (ω m b).natAbs + ∑ i, (m i).natAbs)
    (fun _ _ => Nat.zero_le _) hm
  refine ⟨fun i => ?_, by rw [Int.abs_eq_natAbs]; omega⟩
  have h2 := Finset.single_le_sum (f := fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  have h3 : |(m i : ℝ)| = (m i).natAbs := by rw [← Int.cast_abs, Nat.cast_natAbs]
  have h4 : (-(I * m i : ℂ)).im = -m i := by simp
  rw [h4, abs_neg, h3]
  exact_mod_cast Nat.lt_succ_of_le (h2.trans (le_trans (Nat.le_add_left _ _) h1))

/-- For a small scale `s` the operator `Z s` carries the vectors whose orbit extends to a large tube
to such vectors, and the Laurent polynomial `A'` in the exponentials of `s` times the generators of
`W'` to the Laurent polynomial `A` in those of `W`. -/
def Carries (ħ : ℝ) (W : (ι → ℝ) → H →L[ℂ] H) (W' : (κ → ℝ) → H' →L[ℂ] H') (Z : ℝ → H' →L[ℂ] H)
    (A : Skein.QuantumTorus R t ω) (A' : Skein.QuantumTorus R t ω') : Prop :=
  ∀ r, ∃ r' s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ →
    ∀ x F, IsTubeOrbit (fun v => W' (s • v)) r' x F →
      ∃ G, IsTubeOrbit (fun v => W (s • v)) r (Z s x) G ∧
        ∀ χ : R →+* ℂ, χ t = cexp (π * (s ^ 2 * ħ : ℝ) * I) →
          torusValue χ G A = Z s (torusValue χ F A')

namespace Carries

variable {ħ : ℝ} {W : (ι → ℝ) → H →L[ℂ] H} {W' : (κ → ℝ) → H' →L[ℂ] H'}
  {W'' : (ν → ℝ) → H'' →L[ℂ] H''} {Z : ℝ → H' →L[ℂ] H} {Z' : ℝ → H'' →L[ℂ] H'}
  {A B : Skein.QuantumTorus R t ω} {A' B' : Skein.QuantumTorus R t ω'}
  {A'' : Skein.QuantumTorus R t ω''}

/-- Two operators in turn. -/
theorem comp (h : Carries ħ W W' Z A A') (h' : Carries ħ W' W'' Z' A' A'') :
    Carries ħ W W'' (fun s => Z s ∘L Z' s) A A'' := fun r => by
  obtain ⟨r₁, s₁, hs₁, h₁⟩ := h r
  obtain ⟨r₂, s₂, hs₂, h₂⟩ := h' r₁
  refine ⟨r₂, min s₁ s₂, lt_min hs₁ hs₂, fun s hs hss x F hF => ?_⟩
  obtain ⟨F', hF', hF'A⟩ := h₂ s hs (hss.trans_le (min_le_right _ _)) x F hF
  obtain ⟨F'', hF'', hF''A⟩ := h₁ s hs (hss.trans_le (min_le_left _ _)) _ F' hF'
  exact ⟨F'', hF'', fun χ hχ => by rw [hF''A χ hχ, hF'A χ hχ]; rfl⟩

/-- Only the operators for positive scales matter. -/
theorem congr (h : Carries ħ W W' Z A A') {Y : ℝ → H' →L[ℂ] H} (hY : ∀ s, 0 < s → Y s = Z s) :
    Carries ħ W W' Y A A' := fun r => by
  obtain ⟨r₁, s₁, hs₁, h₁⟩ := h r
  refine ⟨r₁, s₁, hs₁, fun s hs hss x F hF => ?_⟩
  rw [hY s hs]
  exact h₁ s hs hss x F hF

variable [Fintype ι] [CompleteSpace H]

/-- The sum of two Laurent polynomials. -/
theorem add (h : Carries ħ W W' Z A A') (h' : Carries ħ W W' Z B B') :
    Carries ħ W W' Z (A + B) (A' + B') := fun r => by
  obtain ⟨N, hN⟩ := exists_forall_mem_support 0 B B
  obtain ⟨r₁, s₁, hs₁, h₁⟩ := h (max r (N + 1))
  obtain ⟨r₂, s₂, hs₂, h₂⟩ := h' (max r (N + 1))
  refine ⟨max r₁ r₂, min s₁ s₂, lt_min hs₁ hs₂, fun s hs hss x F hF => ?_⟩
  obtain ⟨G, hG, hGA⟩ := h₁ s hs (hss.trans_le (min_le_left _ _)) x F (hF.mono (le_max_left _ _))
  obtain ⟨G', hG', hGB⟩ := h₂ s hs (hss.trans_le (min_le_right _ _)) x F
    (hF.mono (le_max_right _ _))
  refine ⟨G, hG.mono (le_max_left _ _), fun χ hχ => ?_⟩
  have h3 := hG.eqOn (lt_max_of_lt_right (by positivity)) hG'
  rw [map_add, map_add, map_add, hGA χ hχ, ← hGB χ hχ, torusValue_congr fun m hm =>
    h3 (tube_mono (le_max_right _ _) (hN m (Finset.mem_union_left _ hm)).1)]

/-- A finite sum of Laurent polynomials. -/
theorem sum {μ : Type*} {S : Finset μ} (hS : S.Nonempty) {A : μ → Skein.QuantumTorus R t ω}
    {A' : μ → Skein.QuantumTorus R t ω'} (h : ∀ j ∈ S, Carries ħ W W' Z (A j) (A' j)) :
    Carries ħ W W' Z (∑ j ∈ S, A j) (∑ j ∈ S, A' j) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton j => simpa using h j (Finset.mem_singleton_self j)
  | cons j S hj _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h j (Finset.mem_cons_self _ _)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

end Carries

end Published5.SchwartzAction
