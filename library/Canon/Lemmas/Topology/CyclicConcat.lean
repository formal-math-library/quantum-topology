/-
Homotopies that follow each other in a cycle.
-/
import Canon.Lemmas.Links3.Topology.CirclePath

/-!
# Cyclic concatenation

Finitely many homotopies of paths, each of which begins where the one before ends and the first
where the last ends, are the parts of one homotopy of maps of the circle.

## Main results

* `ComparisonTheorems.exists_cyclicConcat`.
-/

noncomputable section

open Set
open scoped unitInterval

namespace ComparisonTheorems

/-- **Cyclic concatenation.** Homotopies each of which begins where the one before ends, the first
where the last ends, are the parts of one homotopy of maps of the circle. -/
theorem exists_cyclicConcat {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Y] {n : ℕ} (f : Fin (n + 1) → C(X × I, Y))
    (hf : ∀ i x, f i (x, 1) = f (i + 1) (x, 0)) :
    ∃ H : C(X × Circle, Y), ∀ (i : Fin (n + 1)) (x : X) (s : I),
      H (x, Circle.exp (2 * Real.pi * (((i : ℕ) + (s : ℝ)) / (n + 1)))) = f i (x, s) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hfin : ∀ t : I, min ⌊(t : ℝ) * (n + 1)⌋₊ n < n + 1 := fun t => by omega
  let loc : Fin (n + 1) → X × I → Y := fun i p =>
    f i (p.1, projIcc 0 1 zero_le_one ((p.2 : ℝ) * (n + 1) - (i : ℕ)))
  let g : X × I → Y := fun p => loc ⟨_, hfin p.2⟩ p
  have hg : ∀ (i : Fin (n + 1)) (p : X × I), (i : ℕ) ≤ (p.2 : ℝ) * (n + 1) →
      (p.2 : ℝ) * (n + 1) ≤ (i : ℕ) + 1 → g p = loc i p := by
    rintro i ⟨x, t⟩ h1 h2
    dsimp only at h1 h2
    obtain h2 | h2 := h2.lt_or_eq
    · have : min ⌊(t : ℝ) * (n + 1)⌋₊ n = (i : ℕ) := by
        rw [(Nat.floor_eq_iff (mul_nonneg t.2.1 hn.le)).2 ⟨h1, h2⟩]
        omega
      simp only [g, show (⟨_, hfin t⟩ : Fin (n + 1)) = i from Fin.ext this]
    · have hfl : ⌊(t : ℝ) * (n + 1)⌋₊ = (i : ℕ) + 1 := by
        rw [h2]; exact_mod_cast Nat.floor_natCast _
      by_cases hi : (i : ℕ) = n
      · have : min ⌊(t : ℝ) * (n + 1)⌋₊ n = (i : ℕ) := by omega
        simp only [g, show (⟨_, hfin t⟩ : Fin (n + 1)) = i from Fin.ext this]
      · have hv : ((i + 1 : Fin (n + 1)) : ℕ) = (i : ℕ) + 1 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (a := 1) (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have : (⟨_, hfin t⟩ : Fin (n + 1)) = i + 1 := Fin.ext (by rw [hv]; simp only; omega)
        rw [show g (x, t) = loc (i + 1) (x, t) from congrArg (fun j => loc j (x, t)) this]
        simp only [loc, h2, hv]
        push_cast
        rw [sub_self, add_sub_cancel_left, projIcc_left, projIcc_right]
        exact (hf i x).symm
  have hc : Continuous g := by
    refine (locallyFinite_of_finite fun i : Fin (n + 1) =>
      {p : X × I | ((i : ℕ) : ℝ) ≤ (p.2 : ℝ) * (n + 1) ∧
        (p.2 : ℝ) * (n + 1) ≤ (i : ℕ) + 1}).continuous ?_ (fun i => ?_) fun i => ?_
    · refine iUnion_eq_univ_iff.2 fun p => ⟨⟨_, hfin p.2⟩, ?_, ?_⟩
      · exact le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le (mul_nonneg p.2.2.1 hn.le))
      · simp only [Nat.cast_min]
        rcases le_total (⌊(p.2 : ℝ) * (n + 1)⌋₊ : ℝ) n with h | h
        · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
        · rw [min_eq_right h]; nlinarith [p.2.2.2]
    · have hl : Continuous fun p : X × I => (p.2 : ℝ) * (n + 1) := by fun_prop
      exact (isClosed_le continuous_const hl).inter (isClosed_le hl continuous_const)
    · refine (Continuous.continuousOn ?_).congr fun p hp => hg i p hp.1 hp.2
      exact (f i).continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop)))
  have hG : ∀ (i : Fin (n + 1)) (x : X) (s t : I),
      (t : ℝ) = ((i : ℕ) + (s : ℝ)) / (n + 1) → g (x, t) = f i (x, s) := fun i x s t h => by
    have h' : (t : ℝ) * (n + 1) = (i : ℕ) + s := by rw [h, div_mul_cancel₀ _ hn.ne']
    rw [hg i _ (by simp only [h']; linarith [s.2.1]) (by simp only [h']; linarith [s.2.2])]
    simp only [loc, h', add_sub_cancel_left, projIcc_val]
  obtain ⟨F, hF⟩ := Published3.exists_circlePath_eq
    (γ := ((⟨g, hc⟩ : C(X × I, Y)).comp ⟨Prod.swap, continuous_swap⟩).curry) (by
      ext x
      have h1 : g (x, 1) = f (Fin.last n) (x, 1) := hG _ x 1 1 (by simp [hn.ne'])
      have : Fin.last n + 1 = 0 := Fin.ext (by simp)
      exact (hG 0 x 0 0 (by simp)).trans ((this ▸ (hf (Fin.last n) x).symm).trans h1.symm))
  refine ⟨F.uncurry.comp ⟨Prod.swap, continuous_swap⟩, fun i x s => ?_⟩
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n + 1 := by exact_mod_cast i.is_lt
  let t : I := ⟨((i : ℕ) + (s : ℝ)) / (n + 1), by have := s.2.1; positivity, by
    rw [div_le_one hn]; linarith [s.2.2]⟩
  exact (congrArg (fun h : C(I, C(X, Y)) => h t x) hF).trans (hG i x s t rfl)

end ComparisonTheorems

end
