/-
Small tools for programs on codes of darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleRun
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateProgram
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.Complexity.PolyTime.NatSub

/-!
# Programs on codes of darts

Tests and selections on lists, comparisons of integers and of codes, digits and bounds of numbers,
each in polynomial time.

## Main results

* `polyTime_listAny`, `polyTime_decideNodup`, `polyTime_takeNat`, `polyTime_testBit`.
* `exists_size_le`: numbers below a computed one are small.
-/

namespace NormalSurfaces.Knottedness

open OrbitCount Complexity Complexity.PCode

attribute [local instance] intCode

variable {γ α : Type} [PCode γ] [PCode α]

/-- Whether some member of a list passes a test is decided in polynomial time. -/
theorem polyTime_listAny {p : γ → α → Bool} {l : γ → List α}
    (hp : PolyTime fun x : γ × α => p x.1 x.2) (hl : PolyTime l) :
    PolyTime fun c => (l c).any (p c) :=
  ((PolyTime.all (p := fun c a => !p c a) hp.bnot hl).bnot).congr fun c => by
    simp [List.all_eq_not_any_not]

/-- Whether a list repeats nothing is decided in polynomial time. -/
theorem polyTime_decideNodup [DecidableEq α] (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
    {l : γ → List α} (hl : PolyTime l) : PolyTime fun c => decide (l c).Nodup :=
  ((polyTime_dedup_of_eq heq hl).natLength.natEq hl.natLength).congr fun c => by
    by_cases h : (l c).Nodup
    · simp [h, h.dedup]
    · refine (decide_eq_false fun e => h ?_).trans (decide_eq_false h).symm
      rw [← (List.dedup_sublist (l c)).eq_of_length e]
      exact List.nodup_dedup _

/-- A member is looked up in polynomial time. -/
theorem polyTime_getElem? {l : γ → List α} {i : γ → ℕ} (hl : PolyTime l) (hi : PolyTime i) :
    PolyTime fun c => (l c)[i c]? :=
  (PolyTime.listGetD_nat (PolyTime.map (g := fun (_ : γ) (a : α) => some a)
    ((PolyTime.snd'.cons (polyTime_const [])).head?) hl) hi (polyTime_const none)).congr
    fun c => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (l c)[i c]? <;> rfl

/-- The members up to a numbered place are taken in polynomial time. -/
theorem polyTime_takeNat {l : γ → List α} {i : γ → ℕ} (hl : PolyTime l) (hi : PolyTime i) :
    PolyTime fun c => (l c).take (i c) :=
  (PolyTime.take (n := fun c => min (i c) (l c).length) (hi.unaryMin hl.length) hl).congr
    fun c => (List.take_eq_take_iff.2 (by omega))

/-- A binary digit below a place given in unary is read in polynomial time. -/
theorem polyTime_testBit {n j b : γ → ℕ} (hn : PolyTime n) (hj : PolyTime j)
    (hb : PolyTime fun c => List.replicate (b c) ()) :
    PolyTime fun c => decide (j c < b c) && (n c).testBit (j c) := by
  have hp : PolyTime fun c => 2 ^ min (j c) (b c) :=
    PolyTime.natPow (polyTime_const 2) (hj.unaryMin hb)
  refine ((hj.natLT (PolyTime.of_unary hb)).band
    (PolyTime.natEq ((hn.natDiv hp).natMod (polyTime_const 2)) (polyTime_const 1))).congr
    fun c => ?_
  by_cases h : j c < b c
  · rw [min_eq_left h.le, Nat.testBit_eq_decide_div_mod_eq]
  · simp [h]

/-- Two integers are compared in polynomial time. -/
theorem polyTime_intEq {f g : γ → ℤ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun c => decide (f c = g c) :=
  (PolyTime.natEq (polyTime_intNatAbs (polyTime_intAdd hf (polyTime_intNeg hg)))
    (polyTime_const 0)).congr fun c => by
      rw [decide_eq_decide, Int.natAbs_eq_zero]
      omega

/-- The order of two integers is decided in polynomial time. -/
theorem polyTime_intLE {f g : γ → ℤ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun c => decide (f c ≤ g c) :=
  (polyTime_intIsNeg (polyTime_intAdd hg (polyTime_intNeg hf))).bnot.congr fun c => by
    rw [← decide_not, decide_eq_decide]
    omega

/-- Two plate codes are compared in polynomial time, when codes are. -/
theorem polyTime_plateCodeEq [DecidableEq α]
    (heq : PolyTime fun p : α × α => decide (p.1 = p.2)) :
    PolyTime fun p : PlateCode α × PlateCode α => decide (p.1 = p.2) :=
  (((PlateMaps.polyTime_optionEq heq).comp (PolyTime.fst'.fst.prodMk PolyTime.snd'.fst)).band
    ((PolyTime.natEq PolyTime.fst'.snd.fst PolyTime.snd'.snd.fst).band
      ((PolyTime.of_finite fun x : Fin 6 × Fin 6 => decide (x.1 = x.2)).comp
        (PolyTime.fst'.snd.snd.prodMk PolyTime.snd'.snd.snd)))).congr fun p => by
      obtain ⟨⟨o, i, k⟩, o', i', k'⟩ := p
      simp [Bool.decide_and]

/-- Numbers below a computed one are small. -/
theorem exists_size_le {B : γ → ℕ} (hB : PolyTime B) :
    ∃ q : Polynomial ℕ, ∀ c a, a ≤ B c → size a ≤ q.eval (size c) := by
  obtain ⟨q, hq⟩ := hB.size_le
  exact ⟨q, fun c a ha =>
    ((size_nat a).le.trans ((Nat.size_le_size ha).trans (size_nat _).ge)).trans (hq c)⟩

omit [PCode α] in
/-- What is reached by steps that stay or go on along successors is reached along successors. -/
theorem IsReached.of_steps {succs succs' : α → List α} {S : List α} {b : α}
    (hsub : ∀ a, ∀ x ∈ succs' a, x = a ∨ x ∈ succs a) (h : IsReached succs' S b) :
    IsReached succs S b := by
  obtain ⟨s, hs, hr⟩ := h
  refine ⟨s, hs, ?_⟩
  induction hr with
  | refl => exact .refl
  | tail _ hx ih =>
    rcases hsub _ _ hx with rfl | hx
    · exact ih
    · exact ih.tail hx

end NormalSurfaces.Knottedness
