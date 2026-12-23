import Canon.Other.Proofs.Lemmas.Complexity.Program
import Mathlib.Logic.Function.Basic

/-!
# Programs as subroutines

Running a program with bounded cost, renaming its registers, the loops that move a register, and
the functions that programs compute at polynomial cost.

## Main results

* `Canon.Complexity.Program.Runs.rename`: a program with its registers renamed leaves all other
  registers as they are.
* `Canon.Complexity.Program.runs_loop`: the cost of a loop from an invariant.
* `Canon.Complexity.ProgramComputable.polyTimeComputable`.
-/

namespace Canon.Complexity

open Function

namespace Program

variable {R R' : Type} [DecidableEq R] [DecidableEq R']

/-- `Runs p S S' n`: the program turns the registers `S` into `S'` at cost at most `n`. -/
def Runs (p : Program R) (S S' : R → List Bool) (n : ℕ) : Prop :=
  ∃ t ≤ n, Exec p S S' t

theorem Runs.mono {p : Program R} {S S' : R → List Bool} {m n : ℕ} (h : Runs p S S' m)
    (hmn : m ≤ n) : Runs p S S' n :=
  let ⟨t, ht, e⟩ := h
  ⟨t, ht.trans hmn, e⟩

theorem runs_skip (S : R → List Bool) : Runs .skip S S 1 :=
  ⟨1, le_rfl, .skip S⟩

theorem runs_push (r : R) (b : Bool) (S : R → List Bool) :
    Runs (.push r b) S (update S r (b :: S r)) 1 :=
  ⟨1, le_rfl, .push r b S⟩

theorem Runs.seq {p q : Program R} {S T U : R → List Bool} {m n : ℕ} (h : Runs p S T m)
    (h' : Runs q T U n) : Runs (.seq p q) S U (m + n) :=
  let ⟨a, ha, e⟩ := h
  let ⟨b, hb, e'⟩ := h'
  ⟨a + b, Nat.add_le_add ha hb, .seq e e'⟩

theorem runs_branch_nil {r : R} {p q₀ q₁ : Program R} {S T : R → List Bool} {n : ℕ}
    (hr : S r = []) (h : Runs p S T n) : Runs (.branch r p q₀ q₁) S T (n + 1) :=
  let ⟨a, ha, e⟩ := h
  ⟨a + 1, Nat.succ_le_succ ha, .branchNil hr e⟩

theorem runs_branch_cons {r : R} {p q₀ q₁ : Program R} {S T : R → List Bool} {n : ℕ} {b : Bool}
    {l : List Bool} (hr : S r = b :: l) (h : Runs (select q₀ q₁ b) (update S r l) T n) :
    Runs (.branch r p q₀ q₁) S T (n + 1) :=
  let ⟨a, ha, e⟩ := h
  ⟨a + 1, Nat.succ_le_succ ha, .branchCons hr e⟩

/-- A loop, from a description `I l` of the registers when `l` is still to be read. -/
theorem runs_loop {r : R} {q₀ q₁ : Program R} (C : ℕ) (I : List Bool → R → List Bool)
    (hI : ∀ l, I l r = l) :
    ∀ l : List Bool, (∀ b l', b :: l' <:+ l →
        Runs (select q₀ q₁ b) (update (I (b :: l')) r l') (I l') C) →
      Runs (.loop r q₀ q₁) (I l) (I []) (l.length * (C + 1) + 1)
  | [], _ => ⟨1, by simp, .loopNil (hI [])⟩
  | b :: l, h => by
    obtain ⟨a, ha, e⟩ := h b l (List.suffix_refl _)
    obtain ⟨c, hc, e'⟩ := runs_loop C I hI l fun b' l' hs =>
      h b' l' (hs.trans (List.suffix_cons b l))
    refine ⟨a + c + 1, ?_, .loopCons (hI _) e e'⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Move a register on top of another one, reversed. -/
def move (r s : R) : Program R :=
  .loop r (.push s false) (.push s true)

omit [DecidableEq R] in
theorem select_push (s : R) (b : Bool) :
    select (Program.push s false) (Program.push s true) b = .push s b := by
  cases b <;> rfl

theorem runs_move {r s : R} (h : r ≠ s) (S : R → List Bool) :
    Runs (move r s) S (update (update S r []) s ((S r).reverse ++ S s))
      ((S r).length * 2 + 1) := by
  let I : List Bool → R → List Bool := fun l => update (update S r l) s
    (((S r).take ((S r).length - l.length)).reverse ++ S s)
  have hI : ∀ l, I l r = l := fun l => by simp [I, h]
  have := runs_loop (q₀ := Program.push s false) (q₁ := Program.push s true) 1 I hI (S r) ?_
  · simpa [move, I] using this
  · intro b l' hs
    obtain ⟨u, hu⟩ := hs
    have e : update (update (I (b :: l')) r l') s
        (b :: update (I (b :: l')) r l' s) = I l' := by
      funext k
      rcases eq_or_ne k s with rfl | hk
      · have h₁ : (S r).length - (b :: l').length = u.length := by simp [← hu]
        have h₂ : (S r).length - l'.length = (u ++ [b]).length := by
          simp [← hu]
          omega
        have h₃ : S r = (u ++ [b]) ++ l' := by simp [← hu]
        simp only [I, update_self, update_of_ne (Ne.symm h)]
        rw [h₁, h₂]
        nth_rewrite 1 [← hu]
        rw [h₃, List.take_left, List.take_left]
        simp
      · rcases eq_or_ne k r with rfl | hk'
        · simp [I, hk]
        · simp [I, hk, hk']
    rw [select_push, ← e]
    exact runs_push s b _

/-- Empty a register. -/
def clear (r : R) : Program R :=
  .loop r .skip .skip

theorem runs_clear (r : R) (S : R → List Bool) :
    Runs (clear r) S (update S r []) ((S r).length * 2 + 1) := by
  have := runs_loop (r := r) (q₀ := Program.skip) (q₁ := Program.skip) 1
    (fun l => update S r l) (fun l => update_self _ _ _) (S r) fun b l' _ => by
      cases b <;> simpa [select] using runs_skip (update S r l')
  simpa [clear] using this

/-- Move a register, reversed, on top of two others. -/
def moveTwo (r s s' : R) : Program R :=
  .loop r (.seq (.push s false) (.push s' false)) (.seq (.push s true) (.push s' true))

theorem runs_moveTwo {r s s' : R} (h : r ≠ s) (h' : r ≠ s') (h'' : s ≠ s') (S : R → List Bool) :
    Runs (moveTwo r s s') S
      (update (update (update S r []) s ((S r).reverse ++ S s)) s' ((S r).reverse ++ S s'))
      ((S r).length * 3 + 1) := by
  let J : List Bool → List Bool := fun l => ((S r).take ((S r).length - l.length)).reverse
  let I : List Bool → R → List Bool := fun l =>
    update (update (update S r l) s (J l ++ S s)) s' (J l ++ S s')
  have hI : ∀ l, I l r = l := fun l => by simp [I, h, h']
  have := runs_loop (q₀ := Program.seq (.push s false) (.push s' false))
    (q₁ := Program.seq (.push s true) (.push s' true)) 2 I hI (S r) ?_
  · simpa [moveTwo, I, J] using this
  · intro b l' hs
    obtain ⟨u, hu⟩ := hs
    have hJ : J l' = b :: J (b :: l') := by
      have h₁ : (S r).length - (b :: l').length = u.length := by simp [← hu]
      have h₂ : (S r).length - l'.length = (u ++ [b]).length := by
        simp [← hu]
        omega
      have h₃ : S r = (u ++ [b]) ++ l' := by simp [← hu]
      simp only [J]
      rw [h₁, h₂]
      nth_rewrite 2 [← hu]
      rw [h₃, List.take_left, List.take_left]
      simp
    let S₁ := update (I (b :: l')) r l'
    let S₂ := update S₁ s (b :: S₁ s)
    have e : update S₂ s' (b :: S₂ s') = I l' := by
      funext k
      rcases eq_or_ne k s' with rfl | hk
      · simp [S₂, S₁, I, hJ, Ne.symm h', h''.symm]
      · rcases eq_or_ne k s with rfl | hk'
        · simp [S₂, S₁, I, hJ, hk, Ne.symm h]
        · rcases eq_or_ne k r with rfl | hk''
          · simp [S₂, S₁, I, hk, hk']
          · simp [S₂, S₁, I, hk, hk', hk'']
    rw [← e]
    cases b <;> exact (runs_push s _ _).seq (runs_push s' _ _)

/-- Rename the registers of a program. -/
def rename (ρ : R → R') : Program R → Program R'
  | .skip => .skip
  | .push r b => .push (ρ r) b
  | .seq p q => .seq (p.rename ρ) (q.rename ρ)
  | .branch r p q₀ q₁ => .branch (ρ r) (p.rename ρ) (q₀.rename ρ) (q₁.rename ρ)
  | .loop r q₀ q₁ => .loop (ρ r) (q₀.rename ρ) (q₁.rename ρ)

omit [DecidableEq R] [DecidableEq R'] in
theorem select_rename (ρ : R → R') (q₀ q₁ : Program R) (b : Bool) :
    (select q₀ q₁ b).rename ρ = select (q₀.rename ρ) (q₁.rename ρ) b := by
  cases b <;> rfl

theorem update_extend {ρ : R → R'} (hρ : Injective ρ) (S : R → List Bool) (T : R' → List Bool)
    (r : R) (l : List Bool) :
    update (extend ρ S T) (ρ r) l = extend ρ (update S r l) T := by
  funext k
  by_cases hk : ∃ a, ρ a = k
  · obtain ⟨a, rfl⟩ := hk
    rcases eq_or_ne a r with rfl | h
    · simp [hρ.extend_apply]
    · simp [hρ.extend_apply, hρ.ne h, h]
  · have : k ≠ ρ r := fun h => hk ⟨r, h.symm⟩
    simp [this, extend_apply' _ _ _ hk]

theorem Exec.rename {ρ : R → R'} (hρ : Injective ρ) {p : Program R} {S S' : R → List Bool}
    {t : ℕ} (h : Exec p S S' t) (T : R' → List Bool) :
    Exec (p.rename ρ) (extend ρ S T) (extend ρ S' T) t := by
  induction h with
  | skip S => exact .skip _
  | push r b S =>
    rw [← update_extend hρ, ← hρ.extend_apply S T r]
    exact .push _ _ _
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branchNil hr _ ih => exact .branchNil (by rw [hρ.extend_apply, hr]) ih
  | branchCons hr _ ih =>
    refine .branchCons (by rw [hρ.extend_apply, hr]) ?_
    rw [update_extend hρ, ← select_rename]
    exact ih
  | loopNil hr => exact .loopNil (by rw [hρ.extend_apply, hr])
  | loopCons hr _ _ ih₁ ih₂ =>
    refine .loopCons (by rw [hρ.extend_apply, hr]) ?_ ih₂
    rw [update_extend hρ, ← select_rename]
    exact ih₁

/-- A program with its registers renamed acts as before on them and leaves the others alone. -/
theorem Runs.rename {ρ : R → R'} (hρ : Injective ρ) {p : Program R} {S S' : R → List Bool} {n : ℕ}
    (h : Runs p S S' n) {T : R' → List Bool} (hT : ∀ r, T (ρ r) = S r) :
    Runs (p.rename ρ) T (extend ρ S' T) n := by
  obtain ⟨t, ht, e⟩ := h
  have := e.rename hρ T
  rw [show extend ρ S T = T from ?_] at this
  · exact ⟨t, ht, this⟩
  · funext k
    by_cases hk : ∃ a, ρ a = k
    · obtain ⟨a, rfl⟩ := hk
      rw [hρ.extend_apply, hT]
    · rw [extend_apply' _ _ _ hk]

/-- A subroutine that maps the content of the register `r` through `f` and uses the registers in
the image of `ρ`, all empty but `ρ r`, changes that register alone. -/
theorem Runs.call {ρ : R → R'} (hρ : Injective ρ) {p : Program R} {r : R} {x y : List Bool}
    {n : ℕ} (h : Runs p (single r x) (single r y) n) {T : R' → List Bool} (hr : T (ρ r) = x)
    (hT : ∀ a, a ≠ r → T (ρ a) = []) :
    Runs (p.rename ρ) T (update T (ρ r) y) n := by
  have := h.rename hρ (T := T) fun a => by
    rcases eq_or_ne a r with rfl | ha
    · simp [single, hr]
    · simp [single, ha, hT a ha]
  rwa [show extend ρ (single r y) T = update T (ρ r) y from ?_] at this
  funext k
  by_cases hk : ∃ a, ρ a = k
  · obtain ⟨a, rfl⟩ := hk
    rcases eq_or_ne a r with rfl | ha
    · simp [single, hρ.extend_apply]
    · simp [single, hρ.extend_apply, hρ.ne ha, ha, hT a ha]
  · have : k ≠ ρ r := fun h => hk ⟨r, h.symm⟩
    simp [this, extend_apply' _ _ _ hk]

end Program

/-- A function on bit strings is computed by a program at polynomial cost. -/
def ProgramComputable (f : List Bool → List Bool) : Prop :=
  ∃ (R : Type) (_ : DecidableEq R) (_ : Finite R) (p : Program R) (r : R) (c : Polynomial ℕ),
    ∀ x, Program.Runs p (Program.single r x) (Program.single r (f x)) (c.eval x.length)

/-- What a program computes at polynomial cost is computable in polynomial time. -/
theorem ProgramComputable.polyTimeComputable {f : List Bool → List Bool}
    (h : ProgramComputable f) : PolyTimeComputable f :=
  let ⟨_, _, _, p, r, c, hp⟩ := h
  Program.polyTimeComputable p r f c hp

end Canon.Complexity
