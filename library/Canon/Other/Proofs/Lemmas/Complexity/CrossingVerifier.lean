import Canon.Other.Proofs.Complexity.Verifier
import Canon.Other.Proofs.Lemmas.Complexity.DiagramEncoding
import Canon.Other.Proofs.Lemmas.Complexity.Oracle
import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList
import Canon.Other.Proofs.Lemmas.Complexity.Program.Range
import Mathlib.Data.Fin.VecNotation

/-!
# Verifiers whose time is bounded by the crossings

A problem on diagrams whose positive instances are knot diagrams and whose language is in NP has a
verifier that stops within a polynomial in the number of crossings, however many free circles and
however long a certificate it is given: three bits of a code show whether there are two free
circles or more, and only a bounded part of the certificate is read.

## Main results

* `Canon.Complexity.exists_verifier_numCrossings_of_mem_NP`.
* `Canon.Complexity.exists_length_code_le_numCrossings`.
-/

namespace Canon.Complexity

open Function Program Turing StateTransition Computability

/-- The registers of a verifier bounded by crossings: the input, a flag, the bits read, a bound,
the code and the answer. -/
inductive VerifierRegister : Type
  | input | flag | bits | bound | saved | answer
  deriving DecidableEq

open VerifierRegister

instance : Finite VerifierRegister :=
  Finite.of_surjective (![input, flag, bits, bound, saved, answer] : Fin 6 → VerifierRegister)
    fun r => by
      cases r <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩;
        exact ⟨5, rfl⟩]

section programs

variable {R : Type}

/-- The registers of the verifier filled as given, those of its subroutines empty. -/
def verifierFill (i g a c s o : List Bool) : VerifierRegister ⊕ R → List Bool
  | .inl input => i
  | .inl flag => g
  | .inl bits => a
  | .inl bound => c
  | .inl saved => s
  | .inl answer => o
  | .inr _ => []

variable [DecidableEq R] (i g a c s o l : List Bool)

/-- Setting the input register. -/
theorem update_verifierFill_input :
    update (verifierFill (R := R) i g a c s o) (.inl input) l = verifierFill l g a c s o := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | _ <;> simp [verifierFill]

/-- Setting the flag. -/
theorem update_verifierFill_guard :
    update (verifierFill (R := R) i g a c s o) (.inl flag) l = verifierFill i l a c s o := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | _ <;> simp [verifierFill]

/-- Setting the bits read. -/
theorem update_verifierFill_bits :
    update (verifierFill (R := R) i g a c s o) (.inl bits) l = verifierFill i g l c s o := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | _ <;> simp [verifierFill]

/-- Setting the bound. -/
theorem update_verifierFill_bound :
    update (verifierFill (R := R) i g a c s o) (.inl bound) l = verifierFill i g a l s o := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | _ <;> simp [verifierFill]

/-- Setting the saved code. -/
theorem update_verifierFill_saved :
    update (verifierFill (R := R) i g a c s o) (.inl saved) l = verifierFill i g a c l o := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | _ <;> simp [verifierFill]

/-- Setting the answer. -/
theorem update_verifierFill_answer :
    update (verifierFill (R := R) i g a c s o) (.inl answer) l = verifierFill i g a c s l := by
  funext k; rcases k with (_ | _ | _ | _ | _ | _) | _ <;> simp [verifierFill]

/-- Read one bit of the instance, keep it and continue according to it. -/
def readBit (next : Bool → Program (VerifierRegister ⊕ R)) : Program (VerifierRegister ⊕ R) :=
  .branch (.inl input) .skip .skip (.branch (.inl input) .skip
    (.seq (.push (.inl bits) false) (next false)) (.seq (.push (.inl bits) true) (next true)))

/-- The rest of the instance is moved, reversed, on top of the bits read. -/
def readRest : Program (VerifierRegister ⊕ R) :=
  let body := Program.branch (.inl input) .skip .skip (.branch (.inl input) .skip
    (.seq (.push (.inl bits) false) (.push (.inl flag) true))
    (.seq (.push (.inl bits) true) (.push (.inl flag) true)))
  .seq (.push (.inl flag) true) (.loop (.inl flag) body body)

/-- As many bits of the certificate as the bound allows are moved to the register of bits. -/
def readCertificate : Program (VerifierRegister ⊕ R) :=
  let body := Program.branch (.inl input) .skip (.push (.inl bits) false) (.push (.inl bits) true)
  .loop (.inl bound) body body

/-- The saved code is put in front of the certificate as the first component of a pair. -/
def prependCode : Program (VerifierRegister ⊕ R) :=
  .seq (move (.inl bits) (.inl flag)) (.seq (.push (.inl flag) false)
    (.seq (move (.inl saved) (.inl bits)) (.loop (.inl bits)
      (.seq (.push (.inl flag) false) (.push (.inl flag) true))
      (.seq (.push (.inl flag) true) (.push (.inl flag) true)))))

theorem runs_readBit {next : Bool → Program (VerifierRegister ⊕ R)}
    {T : VerifierRegister ⊕ R → List Bool} {n : ℕ} (b : Bool) (u y : List Bool)
    (h : Runs (next b) (verifierFill (pairCode u y) g (b :: a) c s o) T n) :
    Runs (readBit next) (verifierFill (pairCode (b :: u) y) g a c s o) T (n + 3) := by
  refine runs_branch_cons (n := n + 2) (b := true) (l := b :: pairCode u y)
    (by simp [verifierFill, pairCode]) ?_
  simp only [select, cond_true, update_verifierFill_input]
  refine runs_branch_cons (b := b) (l := pairCode u y) (by simp [verifierFill]) ?_
  rw [update_verifierFill_input]
  have h₁ := runs_push (.inl bits : VerifierRegister ⊕ R) b
    (verifierFill (pairCode u y) g a c s o)
  rw [update_verifierFill_bits] at h₁
  cases b <;> exact (h₁.seq h).mono (by omega)

theorem runs_readRest (u y : List Bool) :
    Runs readRest (verifierFill (R := R) (pairCode u y) [] a c s o)
      (verifierFill y [] (u.reverse ++ a) c s o) (u.length * 5 + 5) := by
  let body : Program (VerifierRegister ⊕ R) :=
    Program.branch (.inl input) .skip .skip (.branch (.inl input) .skip
      (.seq (.push (.inl bits) false) (.push (.inl flag) true))
      (.seq (.push (.inl bits) true) (.push (.inl flag) true)))
  have hsel : ∀ b, select body body b = body := fun b => by cases b <;> rfl
  have key : ∀ (u a : List Bool),
      Runs (.loop (.inl flag) body body) (verifierFill (R := R) (pairCode u y) [true] a c s o)
        (verifierFill y [] (u.reverse ++ a) c s o) (u.length * 5 + 4) := by
    intro u
    induction u with
    | nil =>
      intro a
      have h₁ : Runs body (verifierFill (R := R) (pairCode [] y) [] a c s o)
          (verifierFill y [] a c s o) 2 := by
        refine runs_branch_cons (n := 1) (b := false) (l := y)
          (by simp [verifierFill, pairCode]) ?_
        rw [update_verifierFill_input]
        exact runs_skip _
      obtain ⟨m, hm, e⟩ := h₁
      exact ⟨m + 1 + 1, by simp; omega, .loopCons (c := true) (l := []) (by simp [verifierFill])
        (by rw [hsel, update_verifierFill_guard]; exact e) (.loopNil (by simp [verifierFill]))⟩
    | cons b u ih =>
      intro a
      have h₁ : Runs body (verifierFill (R := R) (pairCode (b :: u) y) [] a c s o)
          (verifierFill (pairCode u y) [true] (b :: a) c s o) 4 := by
        refine runs_branch_cons (n := 3) (b := true) (l := b :: pairCode u y)
          (by simp [verifierFill, pairCode]) ?_
        simp only [select, cond_true, update_verifierFill_input]
        refine runs_branch_cons (n := 2) (b := b) (l := pairCode u y)
          (by simp [verifierFill]) ?_
        rw [update_verifierFill_input]
        have h₂ := runs_push (.inl bits : VerifierRegister ⊕ R) b
          (verifierFill (pairCode u y) [] a c s o)
        rw [update_verifierFill_bits] at h₂
        have h₃ := runs_push (.inl flag : VerifierRegister ⊕ R) true
          (verifierFill (pairCode u y) [] (b :: a) c s o)
        rw [update_verifierFill_guard] at h₃
        cases b <;> exact h₂.seq h₃
      obtain ⟨m, hm, e⟩ := h₁
      obtain ⟨m', hm', e'⟩ := ih (b :: a)
      refine ⟨m + m' + 1, by simp; omega, .loopCons (c := true) (l := []) (by simp [verifierFill])
        (by rw [hsel, update_verifierFill_guard]; exact e) ?_⟩
      simpa using e'
  have h₀ := runs_push (.inl flag : VerifierRegister ⊕ R) true
    (verifierFill (pairCode u y) [] a c s o)
  rw [update_verifierFill_guard] at h₀
  exact (h₀.seq (key u a)).mono (by omega)

theorem runs_readCertificate : ∀ c i a : List Bool,
    Runs readCertificate (verifierFill (R := R) i g a c s o)
      (verifierFill (i.drop c.length) g ((i.take c.length).reverse ++ a) [] s o)
      (c.length * 3 + 1)
  | [], i, a => ⟨1, le_rfl, by
      simpa [readCertificate] using Exec.loopNil (r := (.inl bound : VerifierRegister ⊕ R))
        (S := verifierFill i g a [] s o) rfl⟩
  | d :: c, i, a => by
    let body : Program (VerifierRegister ⊕ R) :=
      Program.branch (.inl input) .skip (.push (.inl bits) false) (.push (.inl bits) true)
    have hsel : select body body d = body := by cases d <;> rfl
    have h₁ : Runs body (verifierFill (R := R) i g a c s o)
        (verifierFill (i.drop 1) g ((i.take 1).reverse ++ a) c s o) 2 := by
      rcases i with _ | ⟨b, i⟩
      · exact (runs_branch_nil (n := 1) rfl (by simpa using runs_skip _))
      · refine runs_branch_cons (n := 1) (b := b) (l := i) rfl ?_
        rw [update_verifierFill_input]
        have := runs_push (.inl bits : VerifierRegister ⊕ R) b (verifierFill i g a c s o)
        simp only [verifierFill] at this
        rw [update_verifierFill_bits] at this
        cases b <;> simpa [select, verifierFill] using this
    obtain ⟨m, hm, e⟩ := h₁
    obtain ⟨m', hm', e'⟩ := runs_readCertificate c (i.drop 1) ((i.take 1).reverse ++ a)
    refine ⟨m + m' + 1, by simp only [List.length_cons]; omega,
      .loopCons (c := d) (l := c) rfl (by rw [hsel, update_verifierFill_bound]; exact e) ?_⟩
    have hr : i.take (c.length + 1) = i.take 1 ++ (i.drop 1).take c.length := by
      rw [Nat.add_comm, List.take_add]
    simpa [readCertificate, hr, Nat.add_comm] using e'

theorem runs_prependCode (x y : List Bool) :
    Runs prependCode (verifierFill (R := R) i [] y.reverse [] x o)
      (verifierFill i (pairCode x y) [] [] [] o) (x.length * 5 + y.length * 2 + 4) := by
  have h₁ := runs_move (r := (.inl bits : VerifierRegister ⊕ R)) (s := .inl flag) (by simp)
    (verifierFill i [] y.reverse [] x o)
  rw [update_verifierFill_bits, update_verifierFill_guard] at h₁
  have h₂ := runs_push (.inl flag : VerifierRegister ⊕ R) false (verifierFill i y [] [] x o)
  rw [update_verifierFill_guard] at h₂
  have h₃ := runs_move (r := (.inl saved : VerifierRegister ⊕ R)) (s := .inl bits) (by simp)
    (verifierFill i (false :: y) [] [] x o)
  rw [update_verifierFill_saved, update_verifierFill_bits] at h₃
  have h₄ : ∀ (l g : List Bool), Runs (.loop (.inl bits)
      (.seq (.push (.inl flag) false) (.push (.inl flag) true))
      (.seq (.push (.inl flag) true) (.push (.inl flag) true)))
      (verifierFill (R := R) i g l [] [] o)
      (verifierFill i (l.reverse.flatMap (fun b => [true, b]) ++ g) [] [] [] o)
      (l.length * 3 + 1) := by
    intro l
    induction l with
    | nil => exact fun g => ⟨1, le_rfl, .loopNil rfl⟩
    | cons b l ih =>
      intro g
      have h := runs_push (.inl flag : VerifierRegister ⊕ R) b (verifierFill i g l [] [] o)
      rw [update_verifierFill_guard] at h
      have h' := runs_push (.inl flag : VerifierRegister ⊕ R) true
        (verifierFill i (b :: g) l [] [] o)
      rw [update_verifierFill_guard] at h'
      obtain ⟨m, hm, e⟩ := h.seq h'
      obtain ⟨m', hm', e'⟩ := ih (true :: b :: g)
      refine ⟨m + m' + 1, by simp only [List.length_cons]; omega,
        .loopCons (c := b) (l := l) rfl ?_ (by simpa using e')⟩
      rw [update_verifierFill_bits]
      cases b <;> exact e
  simp only [verifierFill, List.reverse_reverse, List.append_nil, List.length_reverse]
    at h₁ h₂ h₃
  have h₅ := h₄ x.reverse (false :: y)
  rw [List.reverse_reverse, List.length_reverse] at h₅
  exact (h₁.seq (h₂.seq (h₃.seq h₅))).mono (by omega)

end programs

/-- For the code of a knot diagram the length is polynomially bounded in its crossings. -/
theorem exists_length_code_le_numCrossings :
    ∃ q : Polynomial ℕ, ∀ D : UnorientedDiagram, D.numFreeCircles ≤ 1 →
      D.code.length ≤ q.eval D.numCrossings := by
  refine ⟨16 * Polynomial.X * Polynomial.X + 36 * Polynomial.X + 3, fun D hD => ?_⟩
  have h₁ := D.length_code_le
  have h₂ : D.numCrossings.size ≤ D.numCrossings := Nat.size_le.2 Nat.lt_two_pow_self
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  nlinarith

/-- A knot diagram has at most one free circle. -/
theorem numFreeCircles_le_one {D : UnorientedDiagram} (h : D.IsKnotDiagram) :
    D.numFreeCircles ≤ 1 := by
  rw [UnorientedDiagram.IsKnotDiagram, UnorientedDiagram.numComponents] at h
  omega

/-- A problem in NP on diagrams, all whose positive instances are knot diagrams, has a verifier
that stops within a polynomial in the number of crossings on every diagram and certificate. -/
theorem exists_verifier_numCrossings_of_mem_NP {P' : UnorientedDiagram → Prop}
    (hknot : ∀ D, P' D → D.IsKnotDiagram)
    (hNP : problemLanguage UnorientedDiagram.code P' ∈ NP) :
    ∃ (M : TM2ComputableAux Bool Bool) (q : Polynomial ℕ), ∀ D : UnorientedDiagram,
      (∀ y, ∃ b, GivesVerdictWithin M D.code y b (q.eval D.numCrossings)) ∧
      (P' D ↔ ∃ y, GivesVerdictWithin M D.code y true (q.eval D.numCrossings)) := by
  obtain ⟨pc, V, ⟨f, hf, hfV⟩, hL⟩ := hNP
  obtain ⟨gV, hgV, hgf⟩ := programComputableOn_iff.2 hf
  obtain ⟨RV, _, _, pV, rV, cV, hV⟩ := hgV
  obtain ⟨gN, hgN, hgN'⟩ := IsPolyTimeFun.evalPoly pc (IsPolyTimeFun.length_code
      (IsPolyTimeFun.id (α := Word)))
  obtain ⟨RN, _, _, pN, rN, cN, hN⟩ := hgN
  have hbound : ∀ x, gN x = List.replicate (pc.eval x.length) true := fun x =>
    (hgN' ⟨x⟩).trans (code_nat _)
  let R := VerifierRegister ⊕ (RV ⊕ RN)
  let ρV : RV → R := fun k => if k = rV then .inl flag else .inr (.inl k)
  let ρN : RN → R := fun k => if k = rN then .inl bound else .inr (.inr k)
  have hρV : Injective ρV := fun u v e => by
    by_cases hu : u = rV <;> by_cases hv : v = rV
    · rw [hu, hv]
    · simp [ρV, hu, hv] at e
    · simp [ρV, hu, hv] at e
    · simp [ρV, hu, hv] at e
      exact Sum.inl.inj (Sum.inr.inj e)
  have hρN : Injective ρN := fun u v e => by
    by_cases hu : u = rN <;> by_cases hv : v = rN
    · rw [hu, hv]
    · simp [ρN, hu, hv] at e
    · simp [ρN, hu, hv] at e
    · simp [ρN, hu, hv] at e
      exact Sum.inr.inj (Sum.inr.inj e)
  let decide' : Program R :=
    .seq readRest (.seq (moveTwo (.inl bits) (.inl bound) (.inl saved))
      (.seq (pN.rename ρN) (.seq readCertificate (.seq prependCode
        (.seq (pV.rename ρV) (move (.inl flag) (.inl answer)))))))
  let prog : Program R := readBit fun b => if b then
    readBit fun _ => readBit fun b'' => if b'' then .push (.inl answer) false else decide'
    else decide'
  let M : TM2ComputableAux Bool Bool :=
    { tm :=
        { K := R
          kFin := Fintype.ofFinite R
          k₀ := .inl input
          k₁ := .inl answer
          Γ := fun _ => Bool
          Λ := prog.Label
          main := prog.entry
          ΛFin := Fintype.ofFinite _
          σ := Option Bool
          initialState := none
          m := prog.code id none }
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool }
  have hM : ∀ (x y : List Bool) (v : Bool) (T : R → List Bool) (t : ℕ),
      Runs prog (verifierFill (pairCode x y) [] [] [] [] []) T t → T (.inl answer) = [v] →
        GivesVerdictWithin M x y v t := by
    intro x y v T t hrun hv
    obtain ⟨m, hm, e⟩ := hrun
    have hr := eval_code e (prog.code id none) id none fun _ => rfl
    refine ⟨(⟨none, none, T⟩ : TM2.Cfg (fun _ : R => Bool) prog.Label (Option Bool)), rfl, ?_,
      ⟨⟨⟨m, ?_⟩, hm⟩⟩⟩
    · simp [M]; exact hv
    · have hi : initList M.tm ((pairCode x y).map M.inputAlphabet.symm) =
          (⟨some prog.entry, none, verifierFill (pairCode x y) [] [] [] [] []⟩ :
            TM2.Cfg (fun _ : R => Bool) prog.Label (Option Bool)) := by
        unfold initList
        congr 1
        refine funext fun (k : R) => ?_
        rcases k with (_ | _ | _ | _ | _ | _) | _ <;>
          first | rfl | simp [M, verifierFill]
      erw [hi]
      exact hr
  obtain ⟨qc, hqc⟩ := exists_length_code_le_numCrossings
  let B : Polynomial ℕ := 13 * Polynomial.X + 5 * pc + cN + cV.comp (2 * Polynomial.X + 1 + pc) + 28
  have hdecide : ∀ (D : UnorientedDiagram) (u y : List Bool) (a : List Bool),
      a.reverse ++ u = D.code →
      ∃ T, T (.inl answer) = [f (pairCode D.code (y.take (pc.eval D.code.length)))] ∧
        Runs decide' (verifierFill (R := RV ⊕ RN) (pairCode u y) [] a [] [] []) T
          (B.eval D.code.length) := by
    intro D u y a hau
    set x := D.code
    set y' := y.take (pc.eval x.length) with hy'
    have h₁ := runs_readRest (R := RV ⊕ RN) a [] [] [] u y
    have hx : u.reverse ++ a = x.reverse := by rw [← hau]; simp
    rw [hx] at h₁
    have h₂ := runs_moveTwo (r := (.inl bits : R)) (s := .inl bound) (s' := .inl saved)
      (by simp) (by simp) (by simp) (verifierFill y [] x.reverse [] [] [])
    rw [update_verifierFill_bits, update_verifierFill_bound, update_verifierFill_saved] at h₂
    simp only [verifierFill, List.reverse_reverse, List.append_nil, List.length_reverse] at h₂
    have h₃ := (hN x).call hρN (T := verifierFill y [] [] x x [])
      (by simp [ρN, verifierFill]) fun k hk => by simp [ρN, hk, verifierFill]
    rw [show ρN rN = .inl bound from if_pos rfl, update_verifierFill_bound, hbound] at h₃
    have h₄ := runs_readCertificate (R := RV ⊕ RN) [] x [] (List.replicate (pc.eval x.length) true)
      y []
    rw [List.length_replicate, List.append_nil, ← hy'] at h₄
    have h₅ := runs_prependCode (R := RV ⊕ RN) (y.drop (pc.eval x.length)) [] x y'
    have h₆ := (hV (pairCode x y')).call hρV
      (T := verifierFill (y.drop (pc.eval x.length)) (pairCode x y') [] [] [] [])
      (by simp [ρV, verifierFill]) fun k hk => by simp [ρV, hk, verifierFill]
    rw [show ρV rV = .inl flag from if_pos rfl, update_verifierFill_guard,
      show gV (pairCode x y') = encodeBool (f (pairCode x y')) from hgf (pairCode x y')] at h₆
    have h₇ := runs_move (r := (.inl flag : R)) (s := .inl answer) (by simp)
      (verifierFill (y.drop (pc.eval x.length)) (encodeBool (f (pairCode x y'))) [] [] [] [])
    refine ⟨_, ?_, (h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq h₇)))))).mono ?_⟩
    · simp [verifierFill, encodeBool, update_verifierFill_guard]
    · have hy₁ : y'.length ≤ pc.eval x.length := by simp [y']
      have hu : u.length ≤ x.length := by rw [← hau]; simp
      have hV' := monotone_eval_nat cV (show (pairCode x y').length ≤
        2 * x.length + 1 + pc.eval x.length by rw [length_pairCode]; omega)
      simp only [B, verifierFill, encodeBool, List.pure_def, List.length_singleton,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
        Polynomial.eval_comp, Polynomial.eval_one] at hV' ⊢
      omega
  refine ⟨M, (B.comp qc) + 40, fun D => ?_⟩
  set x := D.code with hx
  set Q := ((B.comp qc) + 40).eval D.numCrossings with hQdef
  have hQ : Q = B.eval (qc.eval D.numCrossings) + 40 := by
    rw [hQdef, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_ofNat]
  have hverdict : ∀ y, GivesVerdictWithin M x y
      (if 2 ≤ D.numFreeCircles then false else f (pairCode x (y.take (pc.eval x.length)))) Q := by
    intro y
    let next₃ : Bool → Program R := fun b'' =>
      if b'' then .push (.inl answer) false else decide'
    let next₂ : Bool → Program R := fun _ => readBit next₃
    let next₁ : Bool → Program R := fun b => if b then readBit next₂ else decide'
    have hprog : prog = readBit next₁ := rfl
    -- the three bits that show two free circles or more, and the shorter starts otherwise
    have three : ∀ (b : Bool) (u : List Bool) (T : R → List Bool) (n : ℕ),
        Runs (next₃ b) (verifierFill (pairCode u y) [] [b, true, true] [] [] []) T n →
        Runs prog (verifierFill (pairCode (true :: true :: b :: u) y) [] [] [] [] []) T (n + 9) :=
      fun b u T n h => by
        rw [hprog]
        have h₃ : Runs (next₂ true) (verifierFill (pairCode (b :: u) y) [] [true, true] [] [] [])
            T (n + 3) := runs_readBit [] [true, true] [] [] [] b u y h
        have h₂ : Runs (next₁ true) (verifierFill (pairCode (true :: b :: u) y) [] [true] [] [] [])
            T (n + 6) := runs_readBit [] [true] [] [] [] true (b :: u) y h₃
        exact runs_readBit [] [] [] [] [] true (true :: b :: u) y h₂
    by_cases hk : 2 ≤ D.numFreeCircles
    · rw [if_pos hk]
      obtain ⟨u, hu⟩ : ∃ u, x = true :: true :: true :: u := by
        obtain ⟨k, hk'⟩ := Nat.exists_eq_add_of_le hk
        refine ⟨true :: pairCode (unaryEncodeNat k) (listCode slotCode D.partnerList), ?_⟩
        rw [hx, UnorientedDiagram.code, hk', Nat.add_comm]
        simp [pairCode, unaryEncodeNat]
      have h₀ := runs_push (.inl answer : R) false
        (verifierFill (pairCode u y) [] [true, true, true] [] [] [])
      rw [update_verifierFill_answer] at h₀
      refine hM _ _ _ (verifierFill (pairCode u y) [] [true, true, true] [] [] [false]) _
        (Runs.mono (m := 1 + 9) ?_ (by omega)) rfl
      rw [hu]
      exact three true u _ 1 h₀
    · rw [if_neg hk]
      have hlen : B.eval x.length + 9 ≤ Q := by
        have : B.eval x.length ≤ B.eval (qc.eval D.numCrossings) :=
          monotone_eval_nat B (hqc D (by omega))
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ (not_le.1 hk)) with h0 | h1
      · have hc : x = false :: listCode slotCode D.partnerList := by
          rw [hx, UnorientedDiagram.code, h0]; rfl
        obtain ⟨T, hT, hrun⟩ := hdecide D (listCode slotCode D.partnerList) y [false] (by
          simpa using hc.symm)
        refine hM _ _ _ T _ (Runs.mono (m := B.eval x.length + 3) ?_ (by omega)) hT
        conv => arg 2; rw [hc]
        rw [hprog]
        exact runs_readBit [] [] [] [] [] false _ y (hrun : Runs (next₁ false) _ _ _)
      · have hc : x = true :: true :: false :: listCode slotCode D.partnerList := by
          rw [hx, UnorientedDiagram.code, h1]; rfl
        obtain ⟨T, hT, hrun⟩ := hdecide D (listCode slotCode D.partnerList) y
          [false, true, true] (by simpa using hc.symm)
        refine hM _ _ _ T _ (Runs.mono (m := B.eval x.length + 9) ?_ hlen) hT
        conv => arg 2; rw [hc]
        exact three false _ T _ hrun
  refine ⟨fun y => ⟨_, hverdict y⟩, ?_, ?_⟩
  · intro hP
    obtain ⟨y, hy, hmem⟩ := (hL x).1 ⟨D, hP, rfl⟩
    refine ⟨y, ?_⟩
    have h := hverdict y
    rwa [if_neg (by have := numFreeCircles_le_one (hknot D hP); omega),
      List.take_of_length_le hy, (hfV _).1 hmem] at h
  · rintro ⟨y, c', hc', hy', ⟨r'⟩⟩
    obtain ⟨c, hc, hy, ⟨r⟩⟩ := hverdict y
    have hnone : ∀ d : M.tm.Cfg, d.l = none → M.tm.step d = none := by
      rintro ⟨l, v, S⟩ (rfl : l = none)
      rfl
    rw [evalsToInTime_unique r r' (hnone _ hc) (hnone _ hc'), hy'] at hy
    by_cases hk : 2 ≤ D.numFreeCircles
    · simp [hk] at hy
    · rw [if_neg hk, List.cons.injEq] at hy
      obtain ⟨D', hD', e⟩ :=
        (hL x).2 ⟨y.take (pc.eval x.length), by simp, (hfV _).2 hy.1.symm⟩
      rwa [UnorientedDiagram.code_injective e] at hD'

end Canon.Complexity
