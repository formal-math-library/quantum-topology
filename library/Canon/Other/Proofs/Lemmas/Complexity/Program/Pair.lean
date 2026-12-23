import Canon.Other.Proofs.Lemmas.Complexity.Program.Closure

/-!
# Programs for the projections of pairs

The two components of a `pairCode` are read off at linear cost.

## Main results

* `Canon.Complexity.ProgramComputable.fst`, `snd`: the projections of a computed pair.
-/

namespace Canon.Complexity

open Function Program

/-- The first component of a pair; on other strings, what could be read of one. -/
def pairFst : List Bool → List Bool
  | true :: b :: r => b :: pairFst r
  | _ => []

/-- The second component of a pair; on other strings, the empty string. -/
def pairSnd : List Bool → List Bool
  | false :: y => y
  | true :: _ :: r => pairSnd r
  | _ => []

/-- The first projection of a pair. -/
@[simp]
theorem pairFst_pairCode (x y : List Bool) : pairFst (pairCode x y) = x := by
  induction x with
  | nil => simp [pairCode, pairFst]
  | cons b x ih =>
    rw [show pairCode (b :: x) y = true :: b :: pairCode x y by simp [pairCode], pairFst, ih]

/-- The second projection of a pair. -/
@[simp]
theorem pairSnd_pairCode (x y : List Bool) : pairSnd (pairCode x y) = y := by
  induction x with
  | nil => simp [pairCode, pairSnd]
  | cons b x ih =>
    rw [show pairCode (b :: x) y = true :: b :: pairCode x y by simp [pairCode], pairSnd, ih]

namespace Program

/-- The loop that moves the first component to the register `true`, reversed. -/
private def fstLoop : Program Bool :=
  .loop false (clear false) (.branch false .skip (.push true false) (.push true true))

/-- The loop that moves the second component to the register `true`, reversed. -/
private def sndLoop : Program Bool :=
  .loop false (move false true) (.branch false .skip .skip .skip)

/-- The register `false` holds `x` and `true` holds `acc`. -/
private def two (x acc : List Bool) : Bool → List Bool := fun r => cond r acc x

private theorem update_two_false (x acc l : List Bool) :
    update (two x acc) false l = two l acc := by
  funext r
  cases r <;> simp [two]

private theorem update_two_true (x acc l : List Bool) :
    update (two x acc) true l = two x l := by
  funext r
  cases r <;> simp [two]

private theorem runs_fstLoop : ∀ x acc : List Bool,
    Runs fstLoop (two x acc) (two [] ((pairFst x).reverse ++ acc)) (4 * x.length + 1)
  | [], acc => ⟨1, by simp, by simpa [pairFst, fstLoop] using Exec.loopNil (r := false) rfl⟩
  | [true], acc => by
    have h₁ : Exec (.branch false Program.skip (Program.push true false) (Program.push true true))
        (update (two [true] acc) false []) (two [] acc) (1 + 1) := by
      rw [update_two_false]
      exact .branchNil rfl (.skip _)
    exact ⟨1 + 1 + 1 + 1, by simp, .loopCons (c := true) rfl h₁
      (by simpa [pairFst] using Exec.loopNil (r := false) (S := two [] acc) rfl)⟩
  | false :: y, acc => by
    obtain ⟨a, ha, e⟩ := runs_clear false (update (two (false :: y) acc) false y)
    refine ⟨a + 1 + 1, ?_, .loopCons (c := false) (l := y) rfl e ?_⟩
    · simp at ha ⊢
      omega
    · simpa [pairFst, update_two_false] using Exec.loopNil (r := false) (S := two [] acc) rfl
  | true :: b :: r, acc => by
    obtain ⟨t, ht, e⟩ := runs_fstLoop r (b :: acc)
    have h₁ : Exec (.branch false .skip (.push true false) (.push true true))
        (update (two (true :: b :: r) acc) false (b :: r)) (two r (b :: acc)) (1 + 1) := by
      rw [update_two_false]
      refine .branchCons (c := b) (l := r) rfl ?_
      rw [update_two_false]
      have := Exec.push (R := Bool) true b (two r acc)
      rw [update_two_true] at this
      cases b <;> exact this
    refine ⟨1 + 1 + t + 1, ?_, .loopCons (c := true) rfl h₁
      (by simpa [pairFst, fstLoop] using e)⟩
    simp only [List.length_cons] at ht ⊢
    omega

private theorem runs_sndLoop : ∀ x : List Bool,
    Runs sndLoop (two x []) (two [] (pairSnd x).reverse) (4 * x.length + 1)
  | [] => ⟨1, by simp, by simpa [pairSnd, sndLoop] using Exec.loopNil (r := false) rfl⟩
  | [true] => by
    have h₁ : Exec (.branch false Program.skip Program.skip Program.skip)
        (update (two [true] []) false []) (two [] []) (1 + 1) := by
      rw [update_two_false]
      exact .branchNil rfl (.skip _)
    exact ⟨1 + 1 + 1 + 1, by simp, .loopCons (c := true) rfl h₁
      (by simpa [pairSnd] using Exec.loopNil (r := false) (S := two [] []) rfl)⟩
  | false :: y => by
    obtain ⟨a, ha, e⟩ := runs_move (r := false) (s := true) Bool.false_ne_true
      (update (two (false :: y) []) false y)
    refine ⟨a + 1 + 1, ?_, .loopCons (c := false) (l := y) rfl e ?_⟩
    · simp at ha ⊢
      omega
    · have e' : update (update (update (two (false :: y) []) false y) false []) true
          ((update (two (false :: y) []) false y false).reverse ++
            update (two (false :: y) []) false y true) = two [] y.reverse := by
        funext r
        cases r <;> simp [two]
      rw [e']
      simpa [pairSnd] using Exec.loopNil (r := false) (S := two [] y.reverse) rfl
  | true :: b :: r => by
    obtain ⟨t, ht, e⟩ := runs_sndLoop r
    have h₁ : Exec (.branch false .skip .skip .skip)
        (update (two (true :: b :: r) []) false (b :: r)) (two r []) (1 + 1) := by
      rw [update_two_false]
      refine .branchCons (c := b) (l := r) rfl ?_
      rw [update_two_false]
      cases b <;> exact .skip _
    refine ⟨1 + 1 + t + 1, ?_, .loopCons (c := true) rfl h₁
      (by simpa [pairSnd, sndLoop] using e)⟩
    simp only [List.length_cons] at ht ⊢
    omega

private theorem length_pairFst_le : ∀ x : List Bool, (pairFst x).length ≤ x.length
  | [] | [true] | false :: _ => by simp [pairFst]
  | true :: b :: r => by
    have := length_pairFst_le r
    simp [pairFst]
    omega

private theorem length_pairSnd_le : ∀ x : List Bool, (pairSnd x).length ≤ x.length
  | [] | [true] => by simp [pairSnd]
  | false :: _ => by simp [pairSnd]
  | true :: b :: r => by
    have := length_pairSnd_le r
    simp [pairSnd]
    omega

private theorem single_false (x : List Bool) : single false x = two x [] := by
  funext r
  cases r <;> simp [single, two]

private theorem runs_back (y : List Bool) :
    Runs (move true false) (two [] y.reverse) (single false y) (2 * y.length + 1) := by
  refine (runs_congr (runs_move (by decide) (two [] y.reverse)) fun r => ?_).mono ?_
  · cases r <;> simp [two, single]
  · simp [two]
    omega

end Program

/-- The first projection is computed by a program. -/
theorem programComputable_pairFst : ProgramComputable pairFst :=
  ⟨Bool, inferInstance, inferInstance, .seq fstLoop (move true false), false,
    Polynomial.C 8 * Polynomial.X + 2, fun x => by
      have h := (runs_fstLoop x []).seq (by simpa using runs_back (pairFst x))
      rw [single_false]
      refine h.mono ?_
      have := length_pairFst_le x
      simp
      omega⟩

/-- The second projection is computed by a program. -/
theorem programComputable_pairSnd : ProgramComputable pairSnd :=
  ⟨Bool, inferInstance, inferInstance, .seq sndLoop (move true false), false,
    Polynomial.C 8 * Polynomial.X + 2, fun x => by
      have h := (runs_sndLoop x).seq (runs_back (pairSnd x))
      rw [single_false]
      refine h.mono ?_
      have := length_pairSnd_le x
      simp
      omega⟩

/-- The first component of a computed pair. -/
theorem ProgramComputable.fst {f : List Bool → List Bool} (hf : ProgramComputable f) :
    ProgramComputable fun x => pairFst (f x) :=
  programComputable_pairFst.comp hf

/-- The second component of a computed pair. -/
theorem ProgramComputable.snd {f : List Bool → List Bool} (hf : ProgramComputable f) :
    ProgramComputable fun x => pairSnd (f x) :=
  programComputable_pairSnd.comp hf

end Canon.Complexity
