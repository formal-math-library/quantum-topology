import Canon.Other.Proofs.Lemmas.Complexity.Program.OfMachine
import Canon.Other.Proofs.Lemmas.Complexity.Program.Pair
import Mathlib.Computability.Encoding

/-!
# Programs on coded data

A function between coded types is program computable when some program computable function on bit
strings carries codes to codes. These are exactly the functions that are computable in polynomial
time on codes; pairs are coded by `pairCode`.

## Main results

* `Canon.Complexity.programComputableOn_iff`: the link with `PolyTimeComputableOn`.
* `Canon.Complexity.ProgramComputableOn.comp`, `prod`, `fst`, `snd`, `ite`, `iterate`.
-/

namespace Canon.Complexity

open Computability

/-- A function that agrees with a computed one is computed. -/
theorem ProgramComputable.congr {f g : List Bool → List Bool} (hf : ProgramComputable f)
    (h : ∀ x, f x = g x) : ProgramComputable g :=
  (funext h : f = g) ▸ hf

/-- The two components of a pair are no longer than the pair. -/
theorem length_pairFst_add_pairSnd_le : ∀ z : List Bool,
    2 * (pairFst z).length + (pairSnd z).length ≤ z.length
  | [] | [true] => by simp [pairFst, pairSnd]
  | false :: y => by simp [pairFst, pairSnd]
  | true :: b :: r => by
    have := length_pairFst_add_pairSnd_le r
    simp [pairFst, pairSnd]
    omega

variable {α β γ δ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}

/-- The code of a pair, from codes of its components. -/
def prodCode (ea : α → List Bool) (eb : β → List Bool) (x : α × β) : List Bool :=
  pairCode (ea x.1) (eb x.2)

/-- Some program carries the code of each `a` to the code of `f a` at polynomial cost. -/
def ProgramComputableOn (ea : α → List Bool) (eb : β → List Bool) (f : α → β) : Prop :=
  ∃ g, ProgramComputable g ∧ ∀ a, g (ea a) = eb (f a)

/-- On codes, programs at polynomial cost compute what machines compute in polynomial time. -/
theorem programComputableOn_iff {f : α → β} :
    ProgramComputableOn ea eb f ↔ PolyTimeComputableOn ea eb f := by
  constructor
  · rintro ⟨g, hg, hga⟩
    obtain ⟨⟨M, time, hout⟩⟩ := hg.polyTimeComputable
    exact ⟨⟨M, time, fun a => by simpa [hga a] using hout (ea a)⟩⟩
  · rintro ⟨⟨M, time, hout⟩⟩
    obtain ⟨F, hF, hFf⟩ := ProgramComputable.exists_of_machine M time
    exact ⟨F, hF, fun a => hFf _ _ ⟨hout a⟩⟩

/-- A function computed on codes by a program is computable in polynomial time. -/
theorem ProgramComputableOn.polyTimeComputableOn {f : α → β}
    (hf : ProgramComputableOn ea eb f) : PolyTimeComputableOn ea eb f :=
  programComputableOn_iff.1 hf

/-- A function on bit strings is computed by programs as a function on plain codes. -/
theorem ProgramComputable.on {f : List Bool → List Bool} (hf : ProgramComputable f) :
    ProgramComputableOn _root_.id _root_.id f :=
  ⟨f, hf, fun _ => rfl⟩

namespace ProgramComputableOn

/-- A function that agrees with a computed one is computed. -/
theorem congr {f g : α → β} (hf : ProgramComputableOn ea eb f) (h : ∀ a, f a = g a) :
    ProgramComputableOn ea eb g :=
  (funext h : f = g) ▸ hf

/-- The identity on coded data. -/
protected theorem id : ProgramComputableOn ea ea fun a => a :=
  ⟨_, .id, fun _ => rfl⟩

/-- A constant. -/
theorem const (b : β) : ProgramComputableOn ea eb fun _ => b :=
  ⟨_, .const (eb b), fun _ => rfl⟩

/-- Composition. -/
theorem comp {f : α → β} {g : β → γ} (hg : ProgramComputableOn eb ec g)
    (hf : ProgramComputableOn ea eb f) : ProgramComputableOn ea ec fun a => g (f a) :=
  let ⟨F, hF, hF'⟩ := hf
  let ⟨G, hG, hG'⟩ := hg
  ⟨_, hG.comp hF, fun a => by rw [hF', hG']⟩

/-- The pair of two values. -/
theorem prod {f : α → β} {g : α → γ} (hf : ProgramComputableOn ea eb f)
    (hg : ProgramComputableOn ea ec g) :
    ProgramComputableOn ea (prodCode eb ec) fun a => (f a, g a) :=
  let ⟨F, hF, hF'⟩ := hf
  let ⟨G, hG, hG'⟩ := hg
  ⟨_, hF.pair hG, fun a => by rw [hF', hG', prodCode]⟩

/-- The first component of a pair. -/
theorem fst : ProgramComputableOn (prodCode ea eb) ea Prod.fst :=
  ⟨_, programComputable_pairFst, fun _ => pairFst_pairCode _ _⟩

/-- The second component of a pair. -/
theorem snd : ProgramComputableOn (prodCode ea eb) eb Prod.snd :=
  ⟨_, programComputable_pairSnd, fun _ => pairSnd_pairCode _ _⟩

/-- A definition by cases on a computed Boolean. -/
theorem ite {c : α → Bool} {f g : α → β} (hc : ProgramComputableOn ea encodeBool c)
    (hf : ProgramComputableOn ea eb f) (hg : ProgramComputableOn ea eb g) :
    ProgramComputableOn ea eb fun a => if c a then f a else g a :=
  let ⟨C, hC, hC'⟩ := hc
  let ⟨F, hF, hF'⟩ := hf
  let ⟨G, hG, hG'⟩ := hg
  ⟨_, hC.ite hF hG, fun a => by
    rw [hC', hF', hG']
    cases hc : c a <;> simp [encodeBool, hc]⟩

/-- Iteration from a computed start, as often as a computed word is long, the codes of the
iterates from that start staying polynomially long. -/
theorem iterateFrom {f : α → α} {start : γ → α} {n : γ → List Bool}
    (hf : ProgramComputableOn ea ea f) (hstart : ProgramComputableOn ec ea start)
    (hn : ProgramComputableOn ec id n) (B : Polynomial ℕ)
    (hB : ∀ a i, i ≤ (n a).length → (ea (f^[i] (start a))).length ≤ B.eval (ec a).length) :
    ProgramComputableOn ec ea fun a => f^[(n a).length] (start a) := by
  obtain ⟨F, hF, hF'⟩ := hf
  obtain ⟨I, hI, hI'⟩ := hstart
  obtain ⟨N, hN, hN'⟩ := hn
  -- a guard outside the codes: stop growing once longer than the bound
  obtain ⟨g, hg, hgB⟩ := ProgramComputable.exists_length_ge B
  let step : List Bool → List Bool := fun z =>
    pairCode (pairFst z)
      (if (pairCode ((F (pairSnd z)).drop (pairFst z).length) []).headD false then []
        else F (pairSnd z))
  have hdrop : ProgramComputable fun z : List Bool => (pairSnd z).drop (pairFst z).length := by
    have h : ∀ (i : ℕ) (a b : List Bool),
        (fun z => pairCode (pairFst z) (pairSnd z).tail)^[i] (pairCode a b) =
          pairCode a (b.drop i) := fun i a b => by
      induction i generalizing b with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply, pairFst_pairCode, pairSnd_pairCode, ih, List.drop_tail]
    have := ((programComputable_pairFst.pair (ProgramComputable.tail.comp
      programComputable_pairSnd)).iterate programComputable_pairFst
        (Polynomial.X + Polynomial.C 1) fun z i hi => by
          rcases i with _ | i
          · simp
          · rw [Function.iterate_succ_apply, h, length_pairCode, List.length_drop,
              List.length_tail]
            have := length_pairFst_add_pairSnd_le z
            simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
            omega).snd
    refine Eq.subst (motive := ProgramComputable) (funext fun z => ?_) this
    have hz : ∀ i, i ≠ 0 → (fun z => pairCode (pairFst z) (pairSnd z).tail)^[i] z =
        pairCode (pairFst z) ((pairSnd z).drop i) := fun i hi => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      rw [Function.iterate_succ_apply, h, List.drop_tail]
    rcases Nat.eq_zero_or_pos (pairFst z).length with h0 | h0
    · simp [h0]
    · rw [hz _ h0.ne', pairSnd_pairCode]
  have hstep : ProgramComputable step :=
    programComputable_pairFst.pair ((((hdrop.comp (programComputable_pairFst.pair
      (hF.comp programComputable_pairSnd))).pair (.const [])).ite (.const [])
      (hF.comp programComputable_pairSnd)).congr fun z => by simp)
  have hstep' : ∀ a b : List Bool, step (pairCode a b) = pairCode a
      (if a.length < (F b).length then [] else F b) := fun a b => by
    simp only [step, pairFst_pairCode, pairSnd_pairCode]
    congr 1
    rcases Nat.lt_or_ge a.length (F b).length with h | h
    · rw [if_pos h]
      obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil
        (show (F b).drop a.length ≠ [] by simp; omega)
      simp [hl, pairCode]
    · rw [List.drop_eq_nil_of_le h, if_neg (show ¬a.length < (F b).length by omega)]
      simp [pairCode]
  refine ⟨fun x => pairSnd (step^[(N x).length] (pairCode (g x) (I x))), ?_, fun a => ?_⟩
  · obtain ⟨m, hm⟩ := hg.exists_length_le
    obtain ⟨m', hm'⟩ := hN.exists_length_le
    have hpre : ProgramComputable fun x => pairCode (N x) (pairCode (g x) (I x)) :=
      hN.pair (hg.pair hI)
    have hloop := ((programComputable_pairFst.pair (hstep.comp programComputable_pairSnd)).iterate
      programComputable_pairFst (5 * (Polynomial.X + 1)) fun z i _ => by
        have h : ∀ j, pairFst ((fun z => pairCode (pairFst z) (step (pairSnd z)))^[j] z) =
              pairFst z ∧
            (pairSnd ((fun z => pairCode (pairFst z) (step (pairSnd z)))^[j] z)).length ≤
              3 * z.length + 1 ∧
            (pairFst (pairSnd ((fun z => pairCode (pairFst z) (step (pairSnd z)))^[j] z))).length ≤
              z.length := by
          intro j
          induction j with
          | zero =>
            have := length_pairFst_add_pairSnd_le z
            have := length_pairFst_add_pairSnd_le (pairSnd z)
            exact ⟨rfl, by simp only [Function.iterate_zero_apply]; omega,
              by simp only [Function.iterate_zero_apply]; omega⟩
          | succ j ih =>
            obtain ⟨h₁, h₂, h₃⟩ := ih
            rw [Function.iterate_succ_apply', pairFst_pairCode, pairSnd_pairCode]
            refine ⟨h₁, ?_, by simp only [step, pairFst_pairCode]; exact h₃⟩
            simp only [step, length_pairCode]
            generalize pairSnd ((fun z => pairCode (pairFst z) (step (pairSnd z)))^[j] z) = w
              at h₂ h₃ ⊢
            rcases eq_or_ne ((F (pairSnd w)).drop (pairFst w).length) [] with hd | hd
            · have := List.drop_eq_nil_iff.1 hd
              simp [hd, pairCode]
              omega
            · obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil hd
              simp [hl, pairCode]
              omega
        obtain ⟨h₁, h₂, -⟩ := h i
        rcases i with _ | i
        · simp
          omega
        · rw [Function.iterate_succ_apply', pairFst_pairCode] at h₁
          rw [Function.iterate_succ_apply', pairSnd_pairCode] at h₂
          rw [Function.iterate_succ_apply', length_pairCode, h₁]
          have := length_pairFst_add_pairSnd_le z
          simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_one]
          omega).snd.comp hpre
    refine Eq.subst (motive := ProgramComputable) (funext fun x => ?_) hloop.snd
    rw [pairFst_pairCode]
    have h : ∀ j, (fun z => pairCode (pairFst z) (step (pairSnd z)))^[j]
        (pairCode (N x) (pairCode (g x) (I x))) = pairCode (N x)
            (step^[j] (pairCode (g x) (I x))) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pairFst_pairCode,
          pairSnd_pairCode]
    rw [h, pairSnd_pairCode]
  · have h : ∀ i, i ≤ (n a).length →
        step^[i] (pairCode (g (ec a)) (I (ec a))) =
          pairCode (g (ec a)) (ea (f^[i] (start a))) := by
      intro i hi
      induction i with
      | zero => simp [hI']
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih (by omega), hstep', hF',
          Function.iterate_succ_apply' f, if_neg]
        have := hB a (i + 1) hi
        rw [Function.iterate_succ_apply'] at this
        have := hgB (ec a)
        omega
    simp only [hN', id_eq]
    rw [h _ le_rfl, pairSnd_pairCode]

/-- Iteration as often as a computed word is long, the codes of the iterates staying polynomially
long. -/
theorem iterate {f : α → α} {n : α → List Bool} (hf : ProgramComputableOn ea ea f)
    (hn : ProgramComputableOn ea id n) (B : Polynomial ℕ)
    (hB : ∀ a i, i ≤ (n a).length → (ea (f^[i] a)).length ≤ B.eval (ea a).length) :
    ProgramComputableOn ea ea fun a => f^[(n a).length] a :=
  iterateFrom hf .id hn B hB

end ProgramComputableOn

end Canon.Complexity
