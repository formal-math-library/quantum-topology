import Canon.Lemmas.Soergel.RelativeMarkovNegative
import Canon.Lemmas.Soergel.Symmetrizer.MarkovStep
import Canon.Lemmas.FoamCategories.KRSS.CableStabilisation

/-!
# Closing a cable that crosses the one before it once

Let the last `l + 1` of the `p + l + 1` old strands form a cable, let `t` new strands cross it
once, and let `B` be any complex on the old strands with a model free on the right. In triply
graded homology the new strands can be closed one at a time by the relative Markov moves: for the
positive crossing the tridegree moves by `(1, 0, -1)` a strand and a run `σ_p ⋯ σ_{p+l-1}` is left
on the cable; for the negative one it moves by `(3, -1, 0)` and leaves the inverse run.

## Main results

* `Soergel.HHH.nonempty_linearEquiv_cableClosing_pos`.
* `Soergel.HHH.nonempty_linearEquiv_cableClosing_neg`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer Garside Braid Braid.BraidGroup FoamCat

variable {k : Type} [CommRing k]

/-- A complex with a model free on the right keeps one when it is extended to more variables. -/
theorem BimoduleComplex.RightFreeUpToHtpy.extendTo {n : ℕ} {M : BimoduleComplex k n}
    (h : M.RightFreeUpToHtpy) {N : ℕ} (hN : n ≤ N) : (M.extendTo N).RightFreeUpToHtpy := by
  induction N, hN using Nat.le_induction with
  | base => rwa [extendTo_self]
  | succ N hN ih =>
    rw [extendTo_succ M hN]
    exact BimoduleComplex.RightFreeUpToHtpy.extend ih

/-- Words of the same braid give the same triply graded homology after tensoring. -/
theorem HHH.nonempty_linearEquiv_word_tensor_of_evalWord_eq {N : ℕ} {u u' : List (ℕ × Bool)}
    (h : evalWord (σNat N) u = evalWord (σNat N) u') (X : BimoduleComplex k N) (a j b : ℤ) :
    Nonempty (HHH ((rouquierEH k N (word N u)).tensor X) a j b ≃ₗ[k]
      HHH ((rouquierEH k N (word N u')).tensor X) a j b) :=
  ((rouquierEH_htpyEquiv_of_mk_eq k N _ _ (mk_word_eq_of_evalWord_eq h)).tensor
    (HtpyEquiv.refl X)).homotopyEquivalent.nonempty_linearEquiv_HHH a j b

/-- The letters of a rising run lie below its end. -/
theorem lt_of_mem_risingNat {a l : ℕ} {e : Bool} {x : ℕ × Bool} (hx : x ∈ risingNat a l e) :
    x.1 < a + l := by
  simp only [risingNat, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  omega

/-- The letters of an inverse word have the indices of those of the word. -/
theorem exists_mem_of_mem_invWord {u : List (ℕ × Bool)} {x : ℕ × Bool} (hx : x ∈ invWord u) :
    ∃ y ∈ u, y.1 = x.1 := by
  simp only [invWord, List.mem_map, List.mem_reverse] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, rfl⟩

variable {p l : ℕ}

/-- The crossing with one new strand more: the run of the new strand, then the crossing before. -/
theorem evalWord_blockCrossingWord_succ_run (t : ℕ) :
    evalWord (σNat (p + l + t + 2)) (blockCrossingWord p (l + 1) (t + 1)) =
      evalWord (σNat (p + l + t + 2))
        (risingNat (p + t) l true ++ (p + l + t, true) :: blockCrossingWord p (l + 1) t) := by
  rw [evalWord_append, evalWord_cons, evalWord_risingNat_true, evalLetter_true,
    (artinFamily_σNat (p + l + t + 2)).evalWord_blockCrossingWord_succ_right
      (show p + (l + 1) + t ≤ p + l + t + 2 - 1 by omega),
    ascRun_succ, show p + t + l = p + l + t by omega, mul_assoc]

/-- **Closing a cable, positive crossing.** -/
theorem HHH.nonempty_linearEquiv_cableClosing_pos {B : BimoduleComplex k (p + l + 1)}
    (hB : B.RightFreeUpToHtpy) {U : List (ℕ × Bool)} (hU : ∀ x ∈ U, x.1 < p + l) (t : ℕ) :
    ∀ (G : List (ℕ × Bool)), (∀ x ∈ G, x.1 < p + l) → ∀ a j b : ℤ,
      Nonempty (HHH ((rouquierEH k (p + l + t + 1)
          (word (p + l + t + 1) (U ++ (blockCrossingWord p (l + 1) t ++ G)))).tensor
            (B.extendTo (p + l + t + 1))) a j b ≃ₗ[k]
        HHH ((rouquierEH k (p + l + 1) (word (p + l + 1) (U ++ (runPower p l t ++ G)))).tensor B)
          (a + t) j (b - t)) := by
  induction t with
  | zero =>
    intro G _ a j b
    rw [show a + ((0 : ℕ) : ℤ) = a by simp, show b - ((0 : ℕ) : ℤ) = b by simp]
    simp only [Nat.add_zero]
    rw [extendTo_self, blockCrossingWord_zero_right, show runPower p l 0 = [] from rfl]
    exact ⟨LinearEquiv.refl _ _⟩
  | succ t ih =>
    intro G hG a j b
    obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_word_tensor_of_evalWord_eq (k := k)
      (N := p + l + t + 2) (u := U ++ (blockCrossingWord p (l + 1) (t + 1) ++ G))
      (u' := (U ++ risingNat (p + t) l true) ++
        (p + l + t, true) :: (blockCrossingWord p (l + 1) t ++ G))
      (by simp only [evalWord_append, evalWord_cons, evalWord_blockCrossingWord_succ_run,
        mul_assoc])
      (B.extendTo (p + l + t + 1)).extend a j b
    obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_word_markov_pos (k := k) (m := p + l + t)
      (U ++ risingNat (p + t) l true) (blockCrossingWord p (l + 1) t ++ G)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · have := hU x hx; omega
        · have := lt_of_mem_risingNat hx; omega)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · have := (mem_blockCrossingWord hx).2.1; omega
        · have := hG x hx; omega)
      (B.extendTo (p + l + t + 1)) (hB.extendTo (by omega)) a j b
    obtain ⟨e₃⟩ := HHH.nonempty_linearEquiv_word_tensor_of_evalWord_eq (k := k)
      (N := p + l + t + 1)
      (u := (U ++ risingNat (p + t) l true) ++ (blockCrossingWord p (l + 1) t ++ G))
      (u' := U ++ (blockCrossingWord p (l + 1) t ++ (risingNat p l true ++ G)))
      (by
        have h := evalWord_risingNat_blockCrossingWord p l t
        simp only [evalWord_append] at h
        simp only [evalWord_append, mul_assoc]
        rw [← mul_assoc (evalWord _ (risingNat (p + t) l true)), h, mul_assoc])
      (B.extendTo (p + l + t + 1)) (a + 1) j (b - 1)
    obtain ⟨e₄⟩ := ih (risingNat p l true ++ G)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact lt_of_mem_risingNat hx
        · exact hG x hx)
      (a + 1) j (b - 1)
    rw [show p + l + (t + 1) + 1 = p + l + t + 2 by omega,
      extendTo_succ B (show p + l + 1 ≤ p + l + t + 1 by omega),
      show runPower p l (t + 1) ++ G = runPower p l t ++ (risingNat p l true ++ G) by
        simp [runPower, List.replicate_succ', List.append_assoc],
      show a + ((t + 1 : ℕ) : ℤ) = a + 1 + t by push_cast; ring,
      show b - ((t + 1 : ℕ) : ℤ) = b - 1 - t by push_cast; ring]
    exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

/-- **Closing a cable, negative crossing.** -/
theorem HHH.nonempty_linearEquiv_cableClosing_neg {B : BimoduleComplex k (p + l + 1)}
    (hB : B.RightFreeUpToHtpy) {G : List (ℕ × Bool)} (hG : ∀ x ∈ G, x.1 < p + l) (t : ℕ) :
    ∀ (U : List (ℕ × Bool)), (∀ x ∈ U, x.1 < p + l) → ∀ a j b : ℤ,
      Nonempty (HHH ((rouquierEH k (p + l + t + 1)
          (word (p + l + t + 1) (U ++ (invWord (blockCrossingWord p (l + 1) t) ++ G)))).tensor
            (B.extendTo (p + l + t + 1))) a j b ≃ₗ[k]
        HHH ((rouquierEH k (p + l + 1)
          (word (p + l + 1) (U ++ (invWord (runPower p l t) ++ G)))).tensor B)
          (a + 3 * t) (j - t) b) := by
  induction t with
  | zero =>
    intro U _ a j b
    rw [show a + 3 * ((0 : ℕ) : ℤ) = a by simp, show j - ((0 : ℕ) : ℤ) = j by simp]
    simp only [Nat.add_zero]
    rw [extendTo_self, blockCrossingWord_zero_right, show runPower p l 0 = [] from rfl]
    exact ⟨LinearEquiv.refl _ _⟩
  | succ t ih =>
    intro U hU a j b
    obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_word_tensor_of_evalWord_eq (k := k)
      (N := p + l + t + 2) (u := U ++ (invWord (blockCrossingWord p (l + 1) (t + 1)) ++ G))
      (u' := (U ++ invWord (blockCrossingWord p (l + 1) t)) ++
        (p + l + t, false) :: (invWord (risingNat (p + t) l true) ++ G))
      (by simp only [evalWord_append, evalWord_cons, evalWord_invWord,
        evalWord_blockCrossingWord_succ_run, evalLetter_true, evalLetter_false, mul_inv_rev,
        mul_assoc])
      (B.extendTo (p + l + t + 1)).extend a j b
    obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_word_markov_neg (k := k) (m := p + l + t)
      (U ++ invWord (blockCrossingWord p (l + 1) t)) (invWord (risingNat (p + t) l true) ++ G)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · have := hU x hx; omega
        · obtain ⟨y, hy, e⟩ := exists_mem_of_mem_invWord hx
          have := (mem_blockCrossingWord hy).2.1
          omega)
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨y, hy, e⟩ := exists_mem_of_mem_invWord hx
          have := lt_of_mem_risingNat hy
          omega
        · have := hG x hx; omega)
      (B.extendTo (p + l + t + 1)) (hB.extendTo (by omega)) a j b
    obtain ⟨e₃⟩ := HHH.nonempty_linearEquiv_word_tensor_of_evalWord_eq (k := k)
      (N := p + l + t + 1)
      (u := (U ++ invWord (blockCrossingWord p (l + 1) t)) ++
        (invWord (risingNat (p + t) l true) ++ G))
      (u' := (U ++ invWord (risingNat p l true)) ++
        (invWord (blockCrossingWord p (l + 1) t) ++ G))
      (by
        have h := congrArg (·⁻¹) (evalWord_risingNat_blockCrossingWord p l t)
        simp only [evalWord_append, mul_inv_rev] at h
        simp only [evalWord_append, evalWord_invWord, mul_assoc]
        rw [← mul_assoc (evalWord _ (blockCrossingWord p (l + 1) t))⁻¹, h, mul_assoc])
      (B.extendTo (p + l + t + 1)) (a + 3) (j - 1) b
    obtain ⟨e₄⟩ := ih (U ++ invWord (risingNat p l true))
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hU x hx
        · obtain ⟨y, hy, e⟩ := exists_mem_of_mem_invWord hx
          have := lt_of_mem_risingNat hy
          omega)
      (a + 3) (j - 1) b
    rw [show p + l + (t + 1) + 1 = p + l + t + 2 by omega,
      extendTo_succ B (show p + l + 1 ≤ p + l + t + 1 by omega),
      show U ++ (invWord (runPower p l (t + 1)) ++ G) =
          (U ++ invWord (risingNat p l true)) ++ (invWord (runPower p l t) ++ G) by
        simp [runPower, List.replicate_succ', invWord, List.append_assoc],
      show a + 3 * ((t + 1 : ℕ) : ℤ) = a + 3 + 3 * t by push_cast; ring,
      show j - ((t + 1 : ℕ) : ℤ) = j - 1 - t by push_cast; ring]
    exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

end Soergel
