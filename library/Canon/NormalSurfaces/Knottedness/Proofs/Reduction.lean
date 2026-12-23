import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Trivial
import Canon.NormalSurfaces.Knottedness.Proofs.ChainExists

/-!
# Knottedness from one step of a hierarchy

A start, a step and a test on tables of patterned complexes decide knottedness in nondeterministic
polynomial time once the step, on the stages that a start and steps can make, passes usefulness
for the fundamental group back to the complex it was made from, and every good stage either
passes the test or has a short vector leading to a good stage of smaller measure.

## Main results

* `Knottedness.inNP_knotDiagram_of_step`.
-/

namespace NormalSurfaces.Knottedness

open Complexity Diagram
open Canon.Complexity (Word)

attribute [local instance] Complexity.instPCodeMachineLetter

variable {step : DartTable → List ℕ → Option DartTable} {final : DartTable → Bool}

/-- A step that fails, or leads to no small complex, ends the chain. -/
theorem runChain_cons_none {cap : ℕ} {t : DartTable} {v : List ℕ} (vs : List (List ℕ))
    (h : (step t v).filter (isSmallComplex cap) = none) :
    runChain step cap t (v :: vs) = none := by
  simp only [runChain, List.foldl_cons, Option.bind_some, h]
  induction vs with
  | nil => rfl
  | cons a l ih => simpa using ih

/-- An accepted chain from a complex shows that it is useful for the fundamental group. -/
theorem isPiUseful_of_acceptsChain {Sound : PatternedComplex → Prop}
    (hfinal : ∀ C : PatternedComplex, final C.table = true → C.IsPiUseful)
    (hstep : ∀ (C C' : PatternedComplex) v, Sound C → step C.table v = some C'.table →
      Sound C' ∧ (C'.IsPiUseful → C.IsPiUseful))
    {cap : ℕ} {C : PatternedComplex} (hC : Sound C) {vs : List (List ℕ)}
    (h : acceptsChain step final cap C.table vs = true) : C.IsPiUseful := by
  induction vs generalizing C with
  | nil => exact hfinal C (by simpa [acceptsChain, runChain] using h)
  | cons v vs ih =>
    rw [acceptsChain] at h
    rcases hs : (step C.table v).filter (isSmallComplex cap) with _ | t'
    · simp [runChain_cons_none vs hs] at h
    · obtain ⟨hs, hc⟩ := Option.filter_eq_some_iff.1 hs
      obtain ⟨C', rfl⟩ := DartTable.isComplex_iff.1 (Bool.and_eq_true_iff.1 hc).2
      rw [runChain_cons hs hc] at h
      exact (hstep C C' v hC hs).2 (ih (hstep C C' v hC hs).1 h)

/-- **Knottedness is in NP given one step of a hierarchy.** The step may use a certificate vector
of length and bit size polynomial in the darts of its stage, the darts of a good stage are
polynomially many in a bound for the potential of the start, which is polynomial in the code of the
diagram, and the measure that the steps lower is polynomial in that bound at the start. -/
theorem inNP_knotDiagram_of_step {start : List Bool → List ℕ → Option DartTable}
    (hstartTime : PolyTime fun p : List Bool × List ℕ => start p.1 p.2)
    (hstepTime : PolyTime fun p : DartTable × List ℕ => step p.1 p.2)
    (hfinalTime : PolyTime final) (Good : ℕ → PatternedComplex → Prop)
    (μ : ℕ → PatternedComplex → ℕ) (p q r m : Polynomial ℕ)
    (hsize : ∀ b C, Good b C → C.size ≤ r.eval b)
    (hfinal : ∀ C : PatternedComplex, final C.table = true → C.IsPiUseful)
    (Sound : PatternedComplex → Prop)
    (hstep : ∀ (C C' : PatternedComplex) v, Sound C → step C.table v = some C'.table →
      Sound C' ∧ (C'.IsPiUseful → C.IsPiUseful))
    (hstartSound : ∀ (D : PD) v t, D.IsKnotDiagram → start D.toUnoriented.code v = some t →
      ∃ C : PatternedComplex, C.table = t ∧ Sound C ∧
        (C.IsPiUseful → ¬ D.IsUnknotted))
    (hstartGood : ∀ D : PD, D.IsKnotDiagram → ¬ D.IsUnknotted → ∃ v C,
      v.length ≤ p.eval D.toUnoriented.code.length ∧
      (∀ x ∈ v, x < 2 ^ p.eval D.toUnoriented.code.length) ∧
      start D.toUnoriented.code v = some C.table ∧ Good (p.eval D.toUnoriented.code.length) C ∧
      μ (p.eval D.toUnoriented.code.length) C ≤ m.eval (p.eval D.toUnoriented.code.length))
    (hstepGood : ∀ b C, Good b C → final C.table = true ∨ ∃ v C',
      v.length ≤ q.eval C.size ∧ (∀ x ∈ v, x < 2 ^ q.eval C.size) ∧
      step C.table v = some C'.table ∧ Good b C' ∧ μ b C' < μ b C) :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | ¬ D.1.IsUnknotted} := by
  refine inNP_knotDiagram_of_chain hstartTime hstepTime hfinalTime (r.comp p)
    (p + m.comp p + q.comp (r.comp p) + 1) (fun D vs hD h => ?_) fun D hD hknot => ?_
  · rcases hs : start D.toUnoriented.code (vs.head?.getD []) with _ | t
    · simp [acceptsFrom, hs] at h
    · obtain ⟨C, rfl, hC₀, hC⟩ := hstartSound D _ t hD hs
      simp only [acceptsFrom, hs, Option.elim_some] at h
      exact hC (isPiUseful_of_acceptsChain hfinal hstep hC₀ h)
  · obtain ⟨v₀, C, hv₀, hb₀, hs, hgood, hpot⟩ := hstartGood D hD hknot
    set n := D.toUnoriented.code.length
    have hsize' : ∀ B : PatternedComplex, Good (p.eval n) B →
        B.size ≤ (r.comp p).eval n := fun B hB => by
      rw [Polynomial.eval_comp]
      exact hsize _ B hB
    let pot : DartTable → ℕ := fun t =>
      sInf {k | ∃ B : PatternedComplex, B.table = t ∧ Good (p.eval n) B ∧ μ (p.eval n) B = k}
    have hchain : ∀ t, (∃ B : PatternedComplex, B.table = t ∧ Good (p.eval n) B ∧
          μ (p.eval n) B ≤ m.eval (p.eval n)) →
        final t = true ∨ ∃ v t', v.length ≤ (q.comp (r.comp p)).eval n ∧
          (∀ x ∈ v, x < 2 ^ (q.comp (r.comp p)).eval n) ∧ step t v = some t' ∧
          isSmallComplex ((r.comp p).eval n) t' = true ∧
          (∃ B : PatternedComplex, B.table = t' ∧ Good (p.eval n) B ∧
            μ (p.eval n) B ≤ m.eval (p.eval n)) ∧
          pot t' < pot t := by
      rintro t ⟨B, hBt, hB, hle⟩
      obtain ⟨B₀, hB₀t, hB₀, hB₀pot⟩ :=
        Nat.sInf_mem (s := {k | ∃ B : PatternedComplex, B.table = t ∧ Good (p.eval n) B ∧
          μ (p.eval n) B = k})
          ⟨_, B, hBt, hB, rfl⟩
      have hmin : pot t ≤ μ (p.eval n) B := Nat.sInf_le ⟨B, hBt, hB, rfl⟩
      have hle₀ : μ (p.eval n) B₀ ≤ m.eval (p.eval n) := hB₀pot.le.trans (hmin.trans hle)
      rcases hstepGood _ B₀ hB₀ with h | ⟨v, C', hv, hb, hs', hgood', hlt⟩
      · exact Or.inl (hB₀t ▸ h)
      · have hq : q.eval B₀.size ≤ (q.comp (r.comp p)).eval n := by
          rw [Polynomial.eval_comp (p := q)]
          exact Polynomial.eval_mono_nat q (hsize' _ hB₀)
        refine Or.inr ⟨v, C'.table, hv.trans hq,
          fun x hx => (hb x hx).trans_le (Nat.pow_le_pow_right two_pos hq), hB₀t ▸ hs', ?_,
          ⟨C', rfl, hgood', hlt.le.trans hle₀⟩, ?_⟩
        · simp only [isSmallComplex, Bool.and_eq_true, decide_eq_true_eq,
            PatternedComplex.length_table]
          refine ⟨?_, C'.isComplex_table⟩
          exact hsize' _ hgood'
        · have h₅ : pot C'.table ≤ μ (p.eval n) C' := Nat.sInf_le ⟨C', rfl, hgood', rfl⟩
          have h₆ : pot t = μ (p.eval n) B₀ := hB₀pot.symm
          omega
    obtain ⟨vs, h₁, h₂, h₃, h₄⟩ := exists_chain_of_potential (step := step) (final := final)
      _ pot hchain ⟨C, rfl, hgood, hpot⟩
    refine ⟨v₀ :: vs, ?_, ?_, ?_, ?_⟩
    · have : pot C.table ≤ μ (p.eval n) C := Nat.sInf_le ⟨C, rfl, hgood, rfl⟩
      simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
      omega
    · refine List.forall_mem_cons.2 ⟨?_, fun v hv => (h₂ v hv).trans ?_⟩ <;>
        simp only [Polynomial.eval_add, Polynomial.eval_one] <;> omega
    · refine List.forall_mem_cons.2 ⟨fun x hx => (hb₀ x hx).trans_le ?_,
        fun v hv x hx => (h₃ v hv x hx).trans_le ?_⟩ <;>
        refine Nat.pow_le_pow_right two_pos ?_ <;>
        simp only [Polynomial.eval_add, Polynomial.eval_one] <;> omega
    · simpa [acceptsFrom, hs] using h₄

end NormalSurfaces.Knottedness
