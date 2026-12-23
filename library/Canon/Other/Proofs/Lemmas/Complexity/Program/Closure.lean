import Canon.Other.Proofs.Complexity.Encoding
import Canon.Other.Proofs.Lemmas.Complexity.Program.Subroutine

/-!
# Closure properties of the functions that programs compute

The functions on bit strings computed by programs at polynomial cost contain the identity, the
constants, the prefixing of a bit, the tail and the two projections of `pairCode`, and are closed
under composition, pairing, concatenation, definition by cases on a first bit and iteration with
polynomially bounded values.

## Main results

* `Canon.Complexity.ProgramComputable.comp`, `pair`, `append`, `ite`, `iterate`.
-/

namespace Canon.Complexity

open Function Program

/-- Equal stacks: check register by register. -/
theorem runs_congr {R : Type} [DecidableEq R] {p : Program R} {S S' T : R → List Bool} {n : ℕ}
    (h : Runs p S S' n) (e : ∀ k, S' k = T k) : Runs p S T n :=
  funext e ▸ h

/-- The letters that a program pushes are at most as many as its cost. -/
theorem Program.Exec.length_le {R : Type} [DecidableEq R] {p : Program R}
    {S S' : R → List Bool} {t : ℕ} (h : Exec p S S' t) (k : R) :
    (S' k).length ≤ (S k).length + t := by
  induction h with
  | skip S => omega
  | push r b S =>
    rcases eq_or_ne k r with rfl | hk
    · simp
    · simp [hk]
  | seq _ _ ih₁ ih₂ => omega
  | branchNil hr _ ih => omega
  | @branchCons r p q₀ q₁ S T a c l hr _ ih =>
    rcases eq_or_ne k r with rfl | hk
    · simp [hr] at ih ⊢
      omega
    · simp [hk] at ih
      omega
  | loopNil hr => omega
  | @loopCons r q₀ q₁ S T U a b c l hr _ _ ih₁ ih₂ =>
    rcases eq_or_ne k r with rfl | hk
    · simp [hr] at ih₁ ⊢
      omega
    · simp [hk] at ih₁
      omega

namespace Program

variable {R : Type} [DecidableEq R]

/-- Three registers `a`, `o`, `t` filled with `u`, `v`, `w`, all others empty. -/
def fill (a o t : R) (u v w : List Bool) : R → List Bool :=
  update (update (update (fun _ => []) a u) o v) t w

/-- Three registers that differ from one another. -/
structure Distinct (a o t : R) : Prop where
  /-- The first differs from the second. -/
  first_second : a ≠ o
  /-- The first differs from the third. -/
  first_third : a ≠ t
  /-- The second differs from the third. -/
  second_third : o ≠ t

variable {a o t : R} (h : Distinct a o t) (u v w u' : List Bool)

include h

theorem fill_first : fill a o t u v w a = u := by
  simp [fill, h.first_second, h.first_third]

theorem fill_second : fill a o t u v w o = v := by
  simp [fill, h.second_third]

omit h in
theorem fill_third : fill a o t u v w t = w := by
  simp [fill]

omit h in
theorem fill_other {k : R} (ha : k ≠ a) (ho : k ≠ o) (ht : k ≠ t) : fill a o t u v w k = [] := by
  simp [fill, ha, ho, ht]

theorem update_fill_first : update (fill a o t u v w) a u' = fill a o t u' v w := by
  funext k
  rcases eq_or_ne k a with rfl | hk
  · simp [fill_first h]
  · simp [fill, update_apply, hk]

theorem update_fill_second : update (fill a o t u v w) o u' = fill a o t u u' w := by
  funext k
  rcases eq_or_ne k o with rfl | hk
  · simp [fill_second h]
  · simp [fill, update_apply, hk]

omit h in
theorem update_fill_third : update (fill a o t u v w) t u' = fill a o t u v u' := by
  unfold fill
  rw [update_idem]

theorem single_eq_fill : single o v = fill a o t [] v [] := by
  funext k
  rcases eq_or_ne k o with rfl | ho
  · simp [single, fill_second h]
  · rcases eq_or_ne k a with rfl | ha
    · simp [single, ho, fill_first h]
    · rcases eq_or_ne k t with rfl | ht
      · simp [single, ho, fill_third]
      · simp [single, ho, fill_other _ _ _ ha ho ht]

/-- Copying the register `o` to `a`, through `t`. -/
theorem runs_copy (x : List Bool) :
    Runs (.seq (move o t) (moveTwo t a o)) (single o x) (fill a o t x x [])
      (5 * x.length + 2) := by
  have h₁ := runs_move h.second_third (single o x)
  rw [single_eq_fill h x, update_fill_second h, update_fill_third, fill_second h, fill_third] at h₁
  have h₂ := runs_moveTwo h.first_third.symm h.second_third.symm h.first_second
    (fill a o t [] [] x.reverse)
  rw [update_fill_third, update_fill_first h, update_fill_second h, fill_first h, fill_second h,
    fill_third] at h₂
  rw [single_eq_fill h x]
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h₁ h₂
  exact (h₁.seq h₂).mono (by omega)

end Program

namespace ProgramComputable

/-- The length of a value is polynomially bounded. -/
theorem exists_length_le {f : List Bool → List Bool} (hf : ProgramComputable f) :
    ∃ c : Polynomial ℕ, ∀ x, (f x).length ≤ c.eval x.length := by
  obtain ⟨R, _, _, p, r, c, hp⟩ := hf
  refine ⟨Polynomial.X + c, fun x => ?_⟩
  obtain ⟨t, ht, e⟩ := hp x
  have := e.length_le r
  simp [single] at this ⊢
  omega

theorem id : ProgramComputable fun x => x :=
  ⟨Unit, inferInstance, inferInstance, .skip, (), 1, fun x => by simpa using runs_skip _⟩

/-- Composition. -/
theorem comp {f g : List Bool → List Bool} (hg : ProgramComputable g) (hf : ProgramComputable f) :
    ProgramComputable fun x => g (f x) := by
  obtain ⟨m, hm⟩ := hf.exists_length_le
  obtain ⟨Rf, _, _, p, r, c, hp⟩ := hf
  obtain ⟨Rg, _, _, q, s, d, hq⟩ := hg
  let σ : Rg → Rf ⊕ Rg := fun a => if a = s then .inl r else .inr a
  have hσ : Injective σ := fun a b h => by
    by_cases ha : a = s <;> by_cases hb : b = s <;> simp_all [σ]
  refine ⟨Rf ⊕ Rg, inferInstance, inferInstance,
    .seq (p.rename (Sum.inl : Rf → Rf ⊕ Rg)) (q.rename σ), .inl r,
    c + d.comp m, fun x => ?_⟩
  have h₁ := (hp x).call Sum.inl_injective (T := single (Sum.inl r : Rf ⊕ Rg) x) (by simp [single])
    fun a ha => by simp [single, ha]
  have h₂ := (hq (f x)).call hσ (T := update (single (.inl r) x) (.inl r) (f x))
    (by simp [σ]) fun a ha => by simp [σ, ha, single]
  refine (runs_congr (h₁.seq h₂) fun k => ?_).mono ?_
  · rcases eq_or_ne k (Sum.inl r) with rfl | hk
    · simp [σ, single]
    · simp [σ, single, hk]
  · simp only [Polynomial.eval_add, Polynomial.eval_comp]
    exact Nat.add_le_add_left (monotone_eval_nat d (hm x)) _

/-- The pairing `pairCode`, or concatenation when `marked` is false. -/
theorem join {f g : List Bool → List Bool} (hf : ProgramComputable f) (hg : ProgramComputable g)
    (marked : Bool) :
    ProgramComputable fun x =>
      if marked then pairCode (f x) (g x) else f x ++ g x := by
  obtain ⟨m, hm⟩ := hf.exists_length_le
  obtain ⟨Rf, _, _, p, r, c, hp⟩ := hf
  obtain ⟨Rg, _, _, q, s, d, hq⟩ := hg
  let a : Rf ⊕ Rg ⊕ Unit := .inl r
  let o : Rf ⊕ Rg ⊕ Unit := .inr (.inl s)
  let t : Rf ⊕ Rg ⊕ Unit := .inr (.inr ())
  have h : Distinct a o t := ⟨by simp [a, o], by simp [a, t], by simp [o, t]⟩
  let q₀ : Program (Rf ⊕ Rg ⊕ Unit) :=
    if marked then .seq (.push o false) (.push o true) else .push o false
  let q₁ : Program (Rf ⊕ Rg ⊕ Unit) :=
    if marked then .seq (.push o true) (.push o true) else .push o true
  let sep : Program (Rf ⊕ Rg ⊕ Unit) := if marked then .push o false else .skip
  refine ⟨_, inferInstance, inferInstance, .seq (.seq (move o t) (moveTwo t a o))
    (.seq (p.rename .inl) (.seq (q.rename (.inr ∘ .inl))
      (.seq sep (.seq (move a t) (.loop t q₀ q₁))))), o,
    5 * Polynomial.X + c + d + 5 * m + 5, fun x => ?_⟩
  have h₁ := runs_copy h x
  have h₃ := (hp x).call Sum.inl_injective (T := fill a o t x x [])
    (fill_first h _ _ _) fun i hi =>
      fill_other _ _ _ (by simp [a, hi]) (by simp [o]) (by simp [t])
  rw [update_fill_first h] at h₃
  have h₄ := (hq x).call (Sum.inr_injective.comp Sum.inl_injective)
    (T := fill a o t (f x) x []) (fill_second h _ _ _) fun i hi =>
      fill_other _ _ _ (by simp [a]) (by simp [o, hi]) (by simp [t])
  erw [update_fill_second h] at h₄
  let v : List Bool := if marked then false :: g x else g x
  have h₅ : Runs sep (fill a o t (f x) (g x) []) (fill a o t (f x) v []) 1 := by
    cases marked
    · exact runs_skip _
    · have := runs_push o false (fill a o t (f x) (g x) [])
      rwa [fill_second h, update_fill_second h] at this
  have h₆ := runs_move h.first_third (fill a o t (f x) v [])
  rw [update_fill_first h, update_fill_third, fill_first h, fill_third, List.append_nil] at h₆
  let mk : List Bool → List Bool := fun l =>
    if marked then l.flatMap (fun b => [true, b]) else l
  have h₇ : Runs (.loop t q₀ q₁) (fill a o t [] v (f x).reverse)
      (fill a o t [] (mk (f x) ++ v) []) ((f x).length * 3 + 1) := by
    have := runs_loop (r := t) (q₀ := q₀) (q₁ := q₁) 2
      (fun l => fill a o t [] (mk ((f x).drop l.length) ++ v) l) (fun l => fill_third _ _ _)
      (f x).reverse ?_
    · simpa [mk] using this
    · intro b l' hs
      obtain ⟨u, hu⟩ := hs
      have hf' : f x = l'.reverse ++ b :: u.reverse := by
        have := congrArg List.reverse hu
        simpa using this.symm
      have e₁ : (f x).drop l'.length = b :: u.reverse := by
        rw [hf', List.drop_left' (by simp)]
      have e₂ : (f x).drop (b :: l').length = u.reverse := by
        rw [hf', List.length_cons, ← List.drop_drop, List.drop_left' (by simp)]
        simp
      simp only [e₁, e₂, update_fill_third]
      have hq : select q₀ q₁ b =
          if marked then .seq (.push o b) (.push o true) else .push o b := by
        cases b <;> cases marked <;> simp [select, q₀, q₁]
      rw [hq]
      cases marked
      · have := runs_push o b (fill a o t [] (mk u.reverse ++ v) l')
        rw [fill_second h, update_fill_second h] at this
        exact (by simpa [mk] using this : Runs _ _ _ 1).mono (by omega)
      · have h' := runs_push o b (fill a o t [] (mk u.reverse ++ v) l')
        rw [fill_second h, update_fill_second h] at h'
        have h'' := runs_push o true (fill a o t [] (b :: (mk u.reverse ++ v)) l')
        rw [fill_second h, update_fill_second h] at h''
        simpa [mk] using h'.seq h''
  have := h₁.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq h₇))))
  rw [← single_eq_fill h] at this
  beta_reduce
  rw [show (if marked then pairCode (f x) (g x) else f x ++ g x) = mk (f x) ++ v by
    cases marked <;> simp [mk, v, pairCode]]
  refine this.mono ?_
  have := hm x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

/-- The pair of two values. -/
theorem pair {f g : List Bool → List Bool} (hf : ProgramComputable f) (hg : ProgramComputable g) :
    ProgramComputable fun x => pairCode (f x) (g x) :=
  join hf hg true

/-- The concatenation of two values. -/
theorem append {f g : List Bool → List Bool} (hf : ProgramComputable f)
    (hg : ProgramComputable g) : ProgramComputable fun x => f x ++ g x :=
  join hf hg false

/-- A constant. -/
theorem const (y : List Bool) : ProgramComputable fun _ => y := by
  suffices h : ∃ p : Program Unit, ∀ x, Runs p (single () x) (single () y)
      (x.length * 2 + 1 + y.length) by
    obtain ⟨p, hp⟩ := h
    exact ⟨Unit, inferInstance, inferInstance, p, (),
      2 * Polynomial.X + Polynomial.C (1 + y.length), fun x =>
        (hp x).mono (by simp; omega)⟩
  induction y with
  | nil => exact ⟨clear (), fun x => (runs_congr (runs_clear () _) fun k => by simp [single]).mono
      (by simp [single])⟩
  | cons b y ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.seq p (.push () b), fun x =>
      (runs_congr ((hp x).seq (runs_push () b _)) fun k => by simp [single]).mono
        (by simp [Nat.add_assoc])⟩

/-- Prefix a bit. -/
theorem cons (b : Bool) : ProgramComputable (List.cons b) :=
  ⟨Unit, inferInstance, inferInstance, .push () b, (), 1, fun x =>
    (runs_congr (runs_push () b _) fun k => by simp [single]).mono (by simp)⟩

/-- Drop the first bit. -/
theorem tail : ProgramComputable List.tail :=
  ⟨Unit, inferInstance, inferInstance, .branch () .skip .skip .skip, (), 2, fun x => by
    rcases x with _ | ⟨b, l⟩
    · exact (runs_branch_nil (by simp [single]) (runs_skip _)).mono (by simp)
    · refine (runs_branch_cons (n := 1) (b := b) (l := l) (by simp [single]) ?_).mono (by simp)
      cases b <;> exact runs_congr (runs_skip _) fun k => by simp [single]⟩

/-- A definition by cases on the first bit of a value. -/
theorem ite {c f g : List Bool → List Bool} (hc : ProgramComputable c) (hf : ProgramComputable f)
    (hg : ProgramComputable g) :
    ProgramComputable fun x => if (c x).headD false then f x else g x := by
  obtain ⟨m, hm⟩ := hc.exists_length_le
  obtain ⟨Rc, _, _, pc, rc, dc, hpc⟩ := hc
  obtain ⟨Rf, _, _, pf, rf, df, hpf⟩ := hf
  obtain ⟨Rg, _, _, pg, rg, dg, hpg⟩ := hg
  let a : Rc ⊕ Rf ⊕ Rg ⊕ Unit := .inl rc
  let o : Rc ⊕ Rf ⊕ Rg ⊕ Unit := .inr (.inr (.inr ()))
  let t : Rc ⊕ Rf ⊕ Rg ⊕ Unit := .inr (.inl rf)
  have h : Distinct a o t := ⟨by simp [a, o], by simp [a, t], by simp [o, t]⟩
  let σ : Rf → Rc ⊕ Rf ⊕ Rg ⊕ Unit := fun i => if i = rf then o else .inr (.inl i)
  let τ : Rg → Rc ⊕ Rf ⊕ Rg ⊕ Unit := fun i => if i = rg then o else .inr (.inr (.inl i))
  have hσ : Injective σ := fun i j e => by
    by_cases hi : i = rf <;> by_cases hj : j = rf
    · rw [hi, hj]
    · simp [σ, o, hi, hj] at e
    · simp [σ, o, hi, hj] at e
    · simpa [σ, hi, hj] using e
  have hτ : Injective τ := fun i j e => by
    by_cases hi : i = rg <;> by_cases hj : j = rg
    · rw [hi, hj]
    · simp [τ, o, hi, hj] at e
    · simp [τ, o, hi, hj] at e
    · simpa [τ, hi, hj] using e
  refine ⟨_, inferInstance, inferInstance, .seq (.seq (move o t) (moveTwo t a o))
    (.seq (pc.rename .inl) (.branch a (.seq (clear a) (pg.rename τ))
      (.seq (clear a) (pg.rename τ)) (.seq (clear a) (pf.rename σ)))), o,
    5 * Polynomial.X + dc + df + dg + 2 * m + 5, fun x => ?_⟩
  have h₁ := runs_copy h x
  have h₃ := (hpc x).call Sum.inl_injective (T := fill a o t x x [])
    (fill_first h _ _ _) fun i hi =>
      fill_other _ _ _ (by simp [a, hi]) (by simp [o]) (by simp [t])
  rw [update_fill_first h] at h₃
  have hclear : ∀ u, Runs (clear a) (fill a o t u x []) (fill a o t [] x [])
      (u.length * 2 + 1) := fun u => by
    have := runs_clear a (fill a o t u x [])
    rwa [update_fill_first h, fill_first h] at this
  have hσo : σ rf = o := if_pos rfl
  have hτo : τ rg = o := if_pos rfl
  have hf' := (hpf x).call hσ (T := fill a o t [] x []) (by rw [hσo, fill_second h])
    fun i hi => fill_other _ _ _ (by simp [σ, a, hi]) (by simp [σ, o, hi]) (by simp [σ, t, hi])
  have hg' := (hpg x).call hτ (T := fill a o t [] x []) (by rw [hτo, fill_second h])
    fun i hi => fill_other _ _ _ (by simp [τ, a, hi]) (by simp [τ, o, hi]) (by simp [τ, t, hi])
  rw [hσo, update_fill_second h, ← single_eq_fill h (f x)] at hf'
  rw [hτo, update_fill_second h, ← single_eq_fill h (g x)] at hg'
  have h₄ : Runs (.branch a (.seq (clear a) (pg.rename τ)) (.seq (clear a) (pg.rename τ))
      (.seq (clear a) (pf.rename σ))) (fill a o t (c x) x [])
      (single o (if (c x).headD false then f x else g x))
      ((c x).length * 2 + 1 + df.eval x.length + dg.eval x.length + 1) := by
    rcases hcx : c x with _ | ⟨b, l⟩
    · refine runs_branch_nil (fill_first h _ _ _) ?_
      simpa using ((hclear []).seq hg').mono (by simp)
    · refine runs_branch_cons (fill_first h _ _ _) ?_
      rw [update_fill_first h]
      cases b
      · simpa [select] using ((hclear l).seq hg').mono (by omega)
      · simpa [select] using ((hclear l).seq hf').mono (by omega)
  refine (h₁.seq (h₃.seq h₄)).mono ?_
  have := hm x
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
  omega

/-- Iteration, as often as a value is long, when the iterates stay polynomially long. -/
theorem iterate {f n : List Bool → List Bool} (hf : ProgramComputable f)
    (hn : ProgramComputable n) (B : Polynomial ℕ)
    (hB : ∀ x i, i ≤ (n x).length → (f^[i] x).length ≤ B.eval x.length) :
    ProgramComputable fun x => f^[(n x).length] x := by
  obtain ⟨m, hm⟩ := hn.exists_length_le
  obtain ⟨Rn, _, _, pn, rn, dn, hpn⟩ := hn
  obtain ⟨Rf, _, _, pf, rf, df, hpf⟩ := hf
  let a : Rn ⊕ Rf ⊕ Unit := .inl rn
  let o : Rn ⊕ Rf ⊕ Unit := .inr (.inl rf)
  let t : Rn ⊕ Rf ⊕ Unit := .inr (.inr ())
  have h : Distinct a o t := ⟨by simp [a, o], by simp [a, t], by simp [o, t]⟩
  let body : Program (Rn ⊕ Rf ⊕ Unit) := pf.rename (.inr ∘ .inl)
  refine ⟨_, inferInstance, inferInstance, .seq (.seq (move o t) (moveTwo t a o))
    (.seq (pn.rename .inl) (.loop a body body)), o,
    5 * Polynomial.X + dn + m * (df.comp B + 1) + 3, fun x => ?_⟩
  have h₁ := runs_copy h x
  have h₃ := (hpn x).call Sum.inl_injective (T := fill a o t x x [])
    (fill_first h _ _ _) fun i hi =>
      fill_other _ _ _ (by simp [a, hi]) (by simp [o]) (by simp [t])
  rw [update_fill_first h] at h₃
  have h₄ : Runs (.loop a body body) (fill a o t (n x) x [])
      (single o (f^[(n x).length] x))
      ((n x).length * ((df.comp B).eval x.length + 1) + 1) := by
    have := runs_loop (r := a) (q₀ := body) (q₁ := body) ((df.comp B).eval x.length)
      (fun l => fill a o t l (f^[(n x).length - l.length] x) []) (fun l => fill_first h _ _ _)
      (n x) ?_
    · rw [single_eq_fill h]
      simpa using this
    · intro b l' hs
      have hl : l'.length + 1 ≤ (n x).length := hs.length_le
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hl
      have e₁ : (n x).length - (b :: l').length = i := by simp; omega
      have e₂ : (n x).length - l'.length = i + 1 := by omega
      have hsel : select body body b = body := by cases b <;> rfl
      rw [hsel, update_fill_first h, e₁, e₂, iterate_succ_apply']
      have := (hpf (f^[i] x)).call (Sum.inr_injective.comp Sum.inl_injective)
        (T := fill a o t l' (f^[i] x) []) (fill_second h _ _ _) fun j hj =>
          fill_other _ _ _ (by simp [a]) (by simp [o, hj]) (by simp [t])
      erw [update_fill_second h] at this
      refine this.mono ?_
      rw [Polynomial.eval_comp]
      exact monotone_eval_nat df (hB x i (by omega))
  refine (h₁.seq (h₃.seq h₄)).mono ?_
  have := Nat.mul_le_mul_right ((df.comp B).eval x.length + 1) (hm x)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at this ⊢
  omega

end ProgramComputable

end Canon.Complexity
