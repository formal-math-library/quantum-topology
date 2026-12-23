import Mathlib.Computability.TuringMachine.Computable

namespace FlipTestMachine

open Turing

/-- The two stacks as a function: `a` on stack `0`, `b` on stack `1`. -/
def stk (a b : List (Fin 2)) : (k : Fin 2) → List (Fin 2)
  | 0 => a
  | 1 => b

/-- The configurations of `flipTM`, spelled out. -/
abbrev Cfg : Type := TM2.Cfg (fun _ : Fin 2 => Fin 2) (Fin 3) (Option (Fin 2))

/-- The program: label `0` copies the input to stack `1`, label `1` jumps to label `2`,
label `2` pops stack `1` and pushes the complement of each letter onto stack `0`, then halts. -/
def prog : Fin 3 → TM2.Stmt (fun _ : Fin 2 => Fin 2) (Fin 3) (Option (Fin 2))
  | 0 => .pop 0 (fun _ o => o)
      (.branch Option.isSome (.push 1 (fun v => v.getD 0) (.goto fun _ => 0)) (.goto fun _ => 1))
  | 1 => .goto fun _ => 2
  | 2 => .pop 1 (fun _ o => o)
      (.branch Option.isSome (.push 0 (fun v => (v.getD 0).rev) (.goto fun _ => 2)) .halt)

/-- The machine: stacks `Fin 2` with binary letters, input and output on stack `0`, labels
`Fin 3` starting at `0`, and one optional letter as local state, initially empty. -/
def flipTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Fin 2
  Λ := Fin 3
  main := 0
  σ := Option (Fin 2)
  initialState := none
  m := prog

/-- The query labels of `flipTM`: label `1` only. -/
def isQ (l : Fin 3) : Bool := decide (l = 1)

/-- One step of `flipTM` with oracle `O`: at label `1` the word on stack `1` is first replaced
by its image under `O`; then the label's statement runs. -/
def flipStep (O : List (Fin 2) → List (Fin 2)) : Cfg → Option Cfg
  | ⟨none, _, _⟩ => none
  | ⟨some l, v, S⟩ => some (TM2.stepAux (prog l) v
      (bif isQ l then Function.update S (1 : Fin 2)
        ((O ((S 1).map (Equiv.refl (Fin 2)))).map (Equiv.refl (Fin 2)).symm) else S))

/-- The start configuration of `flipTM` on `w` holds `w` on stack `0` and nothing on stack `1`. -/
theorem initList_flipTM (w : List (Fin 2)) :
    @Eq Cfg (initList flipTM w) ⟨some 0, none, stk w []⟩ := by
  simp only [initList]
  congr 1
  funext (k : Fin 2)
  fin_cases k <;> rfl

/-- The halting configuration of `flipTM` with output `s` holds `s` on stack `0` only. -/
theorem haltList_flipTM (s : List (Fin 2)) :
    @Eq Cfg (haltList flipTM s) ⟨none, none, stk s []⟩ := by
  simp only [haltList]
  congr 1
  funext (k : Fin 2)
  fin_cases k <;> rfl

/-- Label `0` run for `|u| + 1` steps moves `u` onto stack `1` (reversed) and goes to label `1`. -/
theorem run_copy (O : List (Fin 2) → List (Fin 2)) (u t : List (Fin 2)) (v : Option (Fin 2)) :
    (flip bind (flipStep O))^[u.length + 1] (some ⟨some 0, v, stk u t⟩) =
      some ⟨some 1, none, stk [] (u.reverse ++ t)⟩ := by
  induction u generalizing t v with
  | nil =>
    show some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
    congr 2
    funext (k : Fin 2)
    fin_cases k <;> rfl
  | cons a u ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : flip bind (flipStep O) (some ⟨some 0, v, stk (a :: u) t⟩) =
        some ⟨some 0, some a, stk u (a :: t)⟩ := by
      show some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
      congr 2
      funext (k : Fin 2)
      fin_cases k <;> rfl
    rw [h, ih]
    simp only [Fin.isValue, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]

/-- Label `2` run for `|r| + 1` steps moves `r` from stack `1` onto stack `0`, complemented and
reversed, and halts. -/
theorem run_flip (O : List (Fin 2) → List (Fin 2)) (t r : List (Fin 2)) (v : Option (Fin 2)) :
    (flip bind (flipStep O))^[r.length + 1] (some ⟨some 2, v, stk t r⟩) =
      some ⟨none, none, stk ((r.map Fin.rev).reverse ++ t) []⟩ := by
  induction r generalizing t v with
  | nil =>
    show some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
    congr 2
    funext (k : Fin 2)
    fin_cases k <;> rfl
  | cons a r ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : flip bind (flipStep O) (some ⟨some 2, v, stk t (a :: r)⟩) =
        some ⟨some 2, some a, stk (a.rev :: t) r⟩ := by
      show some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
      congr 2
      funext (k : Fin 2)
      fin_cases k <;> rfl
    rw [h, ih]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]

/-- Label `1` replaces the query word `q` by `O q` in one step and goes to label `2`. -/
theorem step_query (O : List (Fin 2) → List (Fin 2)) (q : List (Fin 2)) :
    flipStep O ⟨some 1, none, stk [] q⟩ = some ⟨some 2, none, stk [] (O q)⟩ := by
  show some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
  have hq : (O (q.map (Equiv.refl (Fin 2)))).map (Equiv.refl (Fin 2)).symm = O q := by
    simp only [Equiv.refl_symm, Equiv.coe_refl, List.map_id_fun, id_eq]
  congr 2
  funext (k : Fin 2)
  fin_cases k
  · rfl
  · exact hq

/-- Under an oracle that answers every query word by itself, `flipStep` is the plain step of
`prog`, without queries. -/
theorem flipStep_of_id (O : List (Fin 2) → List (Fin 2)) (hO : ∀ q, O q = q) :
    flipStep O = TM2.step prog := by
  funext c
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · have hS : (O ((S 1).map (Equiv.refl (Fin 2)))).map (Equiv.refl (Fin 2)).symm = S 1 := by
      rw [hO]
      simp only [Equiv.refl_symm, Equiv.coe_refl, Fin.isValue, List.map_id_fun, id_eq]
    show some (TM2.stepAux (prog l) v
        (bif isQ l then Function.update S (1 : Fin 2) _ else S)) = some (TM2.stepAux (prog l) v S)
    rw [hS, Function.update_eq_self]
    cases isQ l <;> rfl

/-- With oracle `O`, `flipTM` on `w` halts after `|w| + |O (reverse w)| + 3` steps with
`reverse (complement (O (reverse w)))` on stack `0`. -/
theorem run (O : List (Fin 2) → List (Fin 2)) (w : List (Fin 2)) :
    @Eq (Option Cfg) ((flip bind (flipStep O))^[(O w.reverse).length + 1 + 1 + (w.length + 1)]
        (some (initList flipTM w)))
      (some (haltList flipTM (((O w.reverse).map Fin.rev).reverse))) := by
  rw [initList_flipTM, haltList_flipTM, Function.iterate_add_apply, Function.iterate_add_apply,
    run_copy, List.append_nil, Function.iterate_one]
  have h : flip bind (flipStep O) (some (⟨some 1, none, stk [] w.reverse⟩ : Cfg)) =
      some ⟨some 2, none, stk [] (O w.reverse)⟩ := step_query O _
  rw [h, run_flip, List.append_nil]

end FlipTestMachine
