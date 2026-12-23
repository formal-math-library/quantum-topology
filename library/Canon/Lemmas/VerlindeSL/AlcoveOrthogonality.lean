/-
Idempotents of paths to different alcove diagrams are orthogonal in the Verlinde category.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveSeparation
import Canon.Lemmas.KazhdanWenzl.PieriAssembly
import Canon.Lemmas.VerlindeSL.AlcoveIdem
import Canon.Lemmas.VerlindeSL.Negligible
import Canon.Lemmas.VerlindeSL.Orthogonality

/-!
# Orthogonality of the idempotents of paths of alcove diagrams

Let `q` be a root of unity with `q ^ 2` of order `l > n ≥ 2`, and let `x s` be elements of the
Hecke algebras, one for every path `s` of alcove diagrams, as in
`VerlindeSL.wordEnd_comp_comp_eq_zero`: they act on the comodules of words by orthogonal
idempotents of rank one for the quantum trace, the idempotent of a path under that of its
truncation, with classes of sum `𝟙` in the Verlinde category, and the multiplicative
Jucys–Murphy element of the last strand acts on the idempotent of a path with `m + 1` steps by
`t ^ (m + c)`, `t = q ^ 2`, where `c` is the content of the last cell of the path. Then the
endomorphisms `p s ≫ f ≫ p s'` are negligible for paths `s`, `s'` to different diagrams
(`VerlindeSL.wordEnd_comp_comp_eq_zero_of_alcove`, `VerlindeSL.isNegligible_comp_comp_of_alcove`):
the scalars `t ^ (m + c)` determine the contents modulo `l`, and a relation between alcove
diagrams that is carried along the edges with the contents modulo `l` is equality
(`KazhdanWenzl.Alc.eq_of_bisim`).
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl TraceRankOne YoungDiagram

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- Powers of `q ^ 2` with integer exponents agree exactly when the exponents are congruent
modulo the order of `q ^ 2`. -/
theorem zpow_sq_eq_zpow_sq_iff {l : ℕ} (hl : orderOf (q ^ 2) = l) (a b : ℤ) :
    ((q : ℂ) ^ 2) ^ a = ((q : ℂ) ^ 2) ^ b ↔ a ≡ b [ZMOD l] := by
  rw [← hl, ← zpow_eq_zpow_iff_modEq, ← Units.val_pow_eq_pow_val, ← Units.val_zpow_eq_zpow_val,
    ← Units.val_zpow_eq_zpow_val, Units.val_inj]

/-- **Orthogonality of the idempotents of paths of alcove diagrams.** Let `q ^ 2` have order
`l > n ≥ 2` and let the elements `x s` of the Hecke algebras, one for every path `s` of alcove
diagrams, act on the comodules of words by orthogonal idempotents of rank one for the quantum
trace, the idempotent of a path under that of its truncation, with classes in the Verlinde
category of sum `𝟙`, such that the multiplicative Jucys–Murphy element of the last strand acts
on the idempotent of a path with `m + 1` steps by `t ^ (m + c)`, `t = q ^ 2`, `c` the content
of the last cell. Then the classes of `p s ≫ f ≫ p s'` vanish in the Verlinde category for
paths `s`, `s'` to different diagrams. -/
theorem wordEnd_comp_comp_eq_zero_of_alcove {l : ℕ} (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l)
    (x : ∀ (m : ℕ) (μ : Alc n l m), PieriPath (Alc.edge n l) m μ →
      HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)
    (h_idem : ∀ m μ s, OqSL.heckeEnd q n m (x m μ s) ≫ OqSL.heckeEnd q n m (x m μ s) =
      OqSL.heckeEnd q n m (x m μ s))
    (h_orth : ∀ m (a b : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ), a ≠ b →
      OqSL.heckeEnd q n m (x m a.1 a.2) ≫ OqSL.heckeEnd q n m (x m b.1 b.2) = 0)
    (h_sum : ∀ m, ∑ a : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ,
      Ver.wordEnd q n m (OqSL.heckeEnd q n m (x m a.1 a.2)) = 𝟙 (lpow (vectorClass q n) m))
    (h_rank : ∀ m μ s, IsRankOne (quantumTraceB (OqSL.wordComodule q n m))
      (OqSL.heckeEnd q n m (x m μ s)))
    (h_succ : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ),
      OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩) ≫ OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (x m μ s)) =
        OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩) ∧
      OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (x m μ s)) ≫
          OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩) =
        OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩))
    (h_jm : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ) (y : ℕ × ℕ), y ∈ ν.1.1 → y ∉ μ.1.1 →
      OqSL.heckeEnd q n (m + 1) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
          OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩) =
        ((q : ℂ) ^ 2) ^ ((m : ℤ) + ((y.2 : ℤ) - y.1)) •
          OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩))
    (m : ℕ) (μ μ' : Alc n l m) (hμ : μ ≠ μ') (s : PieriPath (Alc.edge n l) m μ)
    (s' : PieriPath (Alc.edge n l) m μ') (f : End (OqSL.wordComodule q n m)) :
    Ver.wordEnd q n m
      (OqSL.heckeEnd q n m (x m μ s) ≫ f ≫ OqSL.heckeEnd q n m (x m μ' s')) = 0 := by
  refine wordEnd_comp_comp_eq_zero (by omega) x h_idem h_orth h_sum h_rank h_succ
    (fun m μ ν h => ((q : ℂ) ^ 2) ^ ((m : ℤ) +
      (((newCell (Alc.covBy_of_edge h)).2 : ℤ) - (newCell (Alc.covBy_of_edge h)).1)))
    (fun m μ ν h s => h_jm m μ ν h s _ (newCell_mem _) (newCell_notMem _))
    (fun R _ hR m μ μ' h => Alc.eq_of_bisim (by omega) hnl.le R (fun m μ μ' h ν he => ?_) h)
    m μ μ' hμ s s' f
  obtain ⟨ν', he', hξ, hR'⟩ := hR m μ μ' h ν he
  exact ⟨ν', he', hR', _, newCell_mem (Alc.covBy_of_edge he), newCell_notMem _, _,
    newCell_mem (Alc.covBy_of_edge he'), newCell_notMem _,
    Int.ModEq.add_left_cancel' (m : ℤ) ((zpow_sq_eq_zpow_sq_iff hl _ _).1 hξ)⟩

/-- **Orthogonality of the idempotents of paths of alcove diagrams**, on words: in the
situation of `VerlindeSL.wordEnd_comp_comp_eq_zero_of_alcove` the endomorphisms
`p s ≫ f ≫ p s'` of the comodule of words are negligible for paths `s`, `s'` to different
diagrams. -/
theorem isNegligible_comp_comp_of_alcove {l : ℕ} (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l)
    (x : ∀ (m : ℕ) (μ : Alc n l m), PieriPath (Alc.edge n l) m μ →
      HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m)
    (h_idem : ∀ m μ s, OqSL.heckeEnd q n m (x m μ s) ≫ OqSL.heckeEnd q n m (x m μ s) =
      OqSL.heckeEnd q n m (x m μ s))
    (h_orth : ∀ m (a b : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ), a ≠ b →
      OqSL.heckeEnd q n m (x m a.1 a.2) ≫ OqSL.heckeEnd q n m (x m b.1 b.2) = 0)
    (h_sum : ∀ m, ∑ a : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ,
      Ver.wordEnd q n m (OqSL.heckeEnd q n m (x m a.1 a.2)) = 𝟙 (lpow (vectorClass q n) m))
    (h_rank : ∀ m μ s, IsRankOne (quantumTraceB (OqSL.wordComodule q n m))
      (OqSL.heckeEnd q n m (x m μ s)))
    (h_succ : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ),
      OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩) ≫ OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (x m μ s)) =
        OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩) ∧
      OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (Nat.le_succ m) (x m μ s)) ≫
          OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩) =
        OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩))
    (h_jm : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ) (y : ℕ × ℕ), y ∈ ν.1.1 → y ∉ μ.1.1 →
      OqSL.heckeEnd q n (m + 1) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
          OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩) =
        ((q : ℂ) ^ 2) ^ ((m : ℤ) + ((y.2 : ℤ) - y.1)) •
          OqSL.heckeEnd q n (m + 1) (x (m + 1) ν ⟨⟨μ, h⟩, s⟩))
    (m : ℕ) (μ μ' : Alc n l m) (hμ : μ ≠ μ') (s : PieriPath (Alc.edge n l) m μ)
    (s' : PieriPath (Alc.edge n l) m μ') (f : End (OqSL.wordComodule q n m)) :
    IsNegligible (OqSL.heckeEnd q n m (x m μ s) ≫ f ≫ OqSL.heckeEnd q n m (x m μ' s')) :=
  (Ver.wordEnd_eq_zero_iff q n m _).1 (wordEnd_comp_comp_eq_zero_of_alcove hn hl hnl x h_idem
    h_orth h_sum h_rank h_succ h_jm m μ μ' hμ s s' f)

/-! ### The idempotents of the path elements -/

open Classical in
/-- If the wall remainders of the paths of alcove diagrams are negligible, the classes in the
Verlinde category of the idempotents of the paths with `m` steps have sum `𝟙`. -/
theorem sum_wordEnd_alcoveIdem {l : ℕ} (hnl : n < l)
    (h_wall : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      IsNegligible (wallIdem q n l m μ s)) (m : ℕ) :
    ∑ a : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ,
      Ver.wordEnd q n m (alcoveIdem q n l m a.1 a.2) = 𝟙 (lpow (vectorClass q n) m) := by
  refine sum_sigma_pieriPath_eq_id (X := vectorClass q n)
    (fun m μ s => Ver.wordEnd q n m (alcoveIdem q n l m μ s)) ?_ (fun m μ s => ?_) m
  · have h0 : ∀ μ : Alc n l 0, μ = Alc.colLabel n l hnl (Nat.zero_le n) := fun μ =>
      Alc.ext ((eq_bot_of_card_eq_zero μ.1.2.1).trans
        (eq_bot_of_card_eq_zero (Alc.colLabel n l hnl (Nat.zero_le n)).1.2.1).symm)
    rw [Fintype.sum_sigma, Fintype.sum_eq_single (Alc.colLabel n l hnl (Nat.zero_le n))
      fun μ hμ => absurd (h0 μ) hμ, Fintype.sum_unique, alcoveIdem_zero]
    exact map_one (Ver.wordEnd q n 0)
  · have h1 := (Ver.wordEnd_eq_zero_iff q n (m + 1) _).2 (h_wall m μ s)
    rw [wallIdem_eq, map_sub, map_sum, sub_eq_zero] at h1
    rw [alcoveIdem, ← Ver.wordEnd_heckeEnd_incl, h1]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : Alc.edge n l m μ ν
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, map_zero]

/-- **Orthogonality of the idempotents of the paths of alcove diagrams.** Let `q ^ 2` have
order `l > n ≥ 2`, and let the idempotents of the path elements be orthogonal idempotents of
rank one for the quantum trace, the idempotent of a path under that of its truncation, with
negligible wall remainders, on which the multiplicative Jucys–Murphy element of the last strand
acts by `t ^ (m + c)`, `t = q ^ 2`, `c` the content of the last cell. Then the endomorphisms
`p s ≫ f ≫ p s'` of the comodule of words are negligible for paths `s`, `s'` to different
diagrams. -/
theorem isNegligible_alcoveIdem_comp_comp_of_forall {l : ℕ} (hn : 2 ≤ n)
    (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (h_idem : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      alcoveIdem q n l m μ s ≫ alcoveIdem q n l m μ s = alcoveIdem q n l m μ s)
    (h_orth : ∀ m (a b : Σ μ : Alc n l m, PieriPath (Alc.edge n l) m μ), a ≠ b →
      alcoveIdem q n l m a.1 a.2 ≫ alcoveIdem q n l m b.1 b.2 = 0)
    (h_succ : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ),
      alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ ≫ OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl _ _ (Nat.le_succ m) (alcoveElt q n l m μ s)) =
        alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ ∧
      OqSL.heckeEnd q n (m + 1)
          (HeckeAlgebraB.incl _ _ (Nat.le_succ m) (alcoveElt q n l m μ s)) ≫
          alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ =
        alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩)
    (h_jm : ∀ m (μ : Alc n l m) (ν : Alc n l (m + 1)) (h : Alc.edge n l m μ ν)
      (s : PieriPath (Alc.edge n l) m μ),
      OqSL.heckeEnd q n (m + 1) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) ≫
          alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩ =
        ((q : ℂ) ^ 2) ^ ((m : ℤ) + addedContent n μ ν) •
          alcoveIdem q n l (m + 1) ν ⟨⟨μ, h⟩, s⟩)
    (h_rank : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      IsRankOne (quantumTraceB (OqSL.wordComodule q n m)) (alcoveIdem q n l m μ s))
    (h_wall : ∀ m (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ),
      IsNegligible (wallIdem q n l m μ s))
    (m : ℕ) (μ μ' : Alc n l m) (hμ : μ ≠ μ') (s : PieriPath (Alc.edge n l) m μ)
    (s' : PieriPath (Alc.edge n l) m μ') (f : End (OqSL.wordComodule q n m)) :
    IsNegligible (alcoveIdem q n l m μ s ≫ f ≫ alcoveIdem q n l m μ' s') :=
  isNegligible_comp_comp_of_alcove hn hl hnl (alcoveElt q n l) h_idem h_orth
    (sum_wordEnd_alcoveIdem hnl h_wall) h_rank h_succ
    (fun m μ ν h s y hy hyμ => by
      rw [eq_newCell (Alc.covBy_of_edge h) hy hyμ, ← addedContent_eq h]
      exact h_jm m μ ν h s)
    m μ μ' hμ s s' f

end VerlindeSL
