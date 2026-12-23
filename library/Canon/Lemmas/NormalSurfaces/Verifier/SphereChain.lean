/-
The verifier of chains of crushings and subdivisions.
-/
import Canon.Lemmas.NormalSurfaces.Certificate.Chain
import Canon.Lemmas.NormalSurfaces.Decide.CrushLoop
import Canon.Lemmas.NormalSurfaces.Verifier.Certificate
import Canon.Lemmas.NormalSurfaces.Verifier.ClosingCheck
import Canon.Lemmas.NormalSurfaces.Verifier.CocycleCertificate
import Canon.Lemmas.NormalSurfaces.Verifier.ConnectedCheck
import Canon.Lemmas.NormalSurfaces.Verifier.CrushPolyTime
import Canon.Lemmas.NormalSurfaces.Verifier.GluingWordPolyTime
import Canon.Lemmas.NormalSurfaces.Verifier.StepCheck
import Canon.Lemmas.NormalSurfaces.Verifier.SubdividePolyTime

/-!
# Chains of crushings and subdivisions

A certificate for a gluing is a chain of steps, each a crushing along an extreme crushing sphere
of a gluing with exact small cocycles or a subdivision of one tetrahedron, and at the end moves
that close the last gluing.

## Main definitions and results

* `NormalSurfaces.isSphereCertificate`, computed in polynomial time by
  `NormalSurfaces.polyTime_isSphereCertificate`.
* `NormalSurfaces.isSphereUnion_of_verifierRun`: soundness, from the soundness of a step and of
  closing.
* `NormalSurfaces.exists_sphereCertificate`: a chain gives a short certificate.

This file contains lemmas and auxiliary definitions only.
-/

open Complexity Complexity.PCode NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- A number among the arguments of a step. -/
def stepArg (s : List (List (List ℕ))) (i : ℕ) : ℕ := ((s.getD 0 []).getD 0 []).getD i 0

/-- The vector of a crushing step. -/
def stepVector (s : List (List (List ℕ))) : List ℕ := (s.getD 0 []).getD 1 []

/-- The signs of a crushing step. -/
def stepSigns (s : List (List (List ℕ))) : List ℕ := (s.getD 0 []).getD 2 []

/-- The conditions of a crushing step. -/
def isCrushStep (c : List ℕ) (s : List (List (List ℕ))) : Bool :=
  isManifoldList c && (isSignList c (stepSigns s) &&
    (isExactnessCertificate 2 c (s.getD 2 [], s.getD 3 [], s.getD 4 []) &&
      (isExactnessCertificate 3 c (s.getD 5 [], s.getD 6 [], s.getD 7 []) &&
        isStepList c (stepVector s) (stepArg s 3, stepArg s 4, s.getD 1 []))))

/-- One step: the first component says whether all steps so far were allowed. -/
def verifierStep (st : Bool × List ℕ) (s : List (List (List ℕ))) : Bool × List ℕ :=
  bif stepArg s 0 == 0 then
    bif st.1 && (isGluingList st.2 && isCrushStep st.2 s) then
      (true, crushList st.2 (stepVector s))
    else (false, st.2)
  else
    bif st.1 && (isGluingList st.2 && decide (stepArg s 1 < st.2.headI)) then
      (true, subdivideList st.2 (stepArg s 1) (stepArg s 2))
    else (false, st.2)

/-- All steps, in order. -/
def verifierRun (c : List ℕ) (steps : List (List (List (List ℕ)))) : Bool × List ℕ :=
  steps.foldl verifierStep (isGluingList c, c)

/-- The steps that a list of numbers writes. -/
def certificateSteps (l : List ℕ) : List (List (List (List ℕ))) :=
  (readGroups l).tail.map fun G => (readGroups G).map readGroups

/-- The closing moves that a list of numbers writes. -/
def certificateMoves (l : List ℕ) : List ℕ := (readGroups l).getD 0 []

/-- The gluing is connected, the steps are allowed and the last gluing closes. -/
def isSphereCertificate (c l : List ℕ) : Bool :=
  isGluingList c && (isReachedList c && ((verifierRun c (certificateSteps l)).1 &&
    (isGluingList (verifierRun c (certificateSteps l)).2 &&
      (isManifoldList (verifierRun c (certificateSteps l)).2 &&
        isClosesList (verifierRun c (certificateSteps l)).2 (certificateMoves l)))))

/-- The length of a list that passes the test of gluings is no less than its head. -/
theorem headI_le_length_of_isGluingList {c : List ℕ} (h : isGluingList c = true) :
    c.headI ≤ c.length := by
  simp only [isGluingList, Bool.and_eq_true, beq_iff_eq] at h
  omega

/-- The numbers in the list of a gluing. -/
theorem le_of_mem_numberList {n : ℕ} (g : TetrahedralGluing (Fin n)) {v : ℕ}
    (hv : v ∈ g.numberList) : v ≤ n + 4 := by
  rw [TetrahedralGluing.numberList] at hv
  rcases List.mem_cons.1 hv with rfl | hv
  · omega
  obtain ⟨t, -, hv⟩ := List.mem_flatMap.1 hv
  obtain ⟨a, -, hv⟩ := List.mem_flatMap.1 hv
  simp only [TetrahedralGluing.toPartialGluing, PartialGluing.faceEntry, List.mem_cons,
    List.mem_ofFn] at hv
  rcases hv with rfl | rfl | rfl | ⟨b, rfl⟩ <;> omega

/-- The size of the list of a gluing. -/
theorem size_numberList_le {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    size g.numberList ≤ (1 + 28 * n) * (n + 5) := by
  refine (IntDet.size_list_le g.numberList (n + 4) fun v hv => ?_).trans_eq
    (by rw [length_numberList])
  rw [size_nat]
  exact (Nat.size_le.2 Nat.lt_two_pow_self).trans (le_of_mem_numberList g hv)

section PolyTime

variable {α : Type} [PCode α] {c : α → List ℕ} {l : α → List ℕ}

/-- The list itself when it writes a gluing, else the empty list. -/
private def guarded (c : List ℕ) : List ℕ := bif isGluingList c then c else []

/-- Guarding keeps polynomial time. -/
private theorem polyTime_guarded (hc : PolyTime c) : PolyTime fun x => guarded (c x) :=
  PolyTime.bif (polyTime_isGluingList hc) hc (polyTime_const [])

/-- A guarded list is at least as long as its head says. -/
private theorem guarded_le (c : List ℕ) : (guarded c).headI ≤ (guarded c).length := by
  unfold guarded
  cases h : isGluingList c
  · exact le_rfl
  · exact headI_le_length_of_isGluingList h

/-- One step is computed in polynomial time. -/
theorem polyTime_verifierStep {st : α → Bool × List ℕ} {s : α → List (List (List ℕ))}
    (hst : PolyTime st) (hs : PolyTime s) : PolyTime fun x => verifierStep (st x) (s x) := by
  have hg := polyTime_guarded hst.snd
  have hle := fun x => guarded_le (st x).2
  have hrow := fun i => polyTime_getD_nat (d := ([] : List (List ℕ))) hs (polyTime_const i)
  have hhead := fun i => polyTime_getD_nat (d := ([] : List ℕ)) (hrow 0) (polyTime_const i)
  have harg := fun i => polyTime_getD_nat (d := 0) (hhead 0) (polyTime_const i)
  have hwit := fun a b d => (hrow a).prodMk ((hrow b).prodMk (hrow d))
  have hcrush : PolyTime fun x => isCrushStep (guarded (st x).2) (s x) :=
    (polyTime_isManifoldList hg hle).band ((polyTime_isSignList hg (hhead 2) hle).band
      ((polyTime_isExactnessCertificate 2 hg (hwit 2 3 4) hle).band
        ((polyTime_isExactnessCertificate 3 hg (hwit 5 6 7) hle).band
          (polyTime_isStepList hg (hhead 1) ((harg 3).prodMk ((harg 4).prodMk (hrow 1))) hle))))
  have hfail := (polyTime_const false).prodMk hst.snd
  refine (PolyTime.bif (polyTime_natBeq (harg 0) (polyTime_const 0))
    (PolyTime.bif (hst.fst.band ((polyTime_isGluingList hst.snd).band hcrush))
      ((polyTime_const true).prodMk (polyTime_crushList hg (hhead 1) hle)) hfail)
    (PolyTime.bif (hst.fst.band ((polyTime_isGluingList hst.snd).band
        ((harg 1).natLT (polyTime_headI hg))))
      ((polyTime_const true).prodMk (polyTime_subdivideList hg (harg 1) (harg 2) hle))
      hfail)).congr fun x => ?_
  simp only [verifierStep, stepArg, stepVector]
  cases h : isGluingList (st x).2
  · simp
  · simp [guarded, h]

/-- A step leaves the list as it is, or takes the list of a gluing to that of one with at most
seven tetrahedra more. -/
theorem verifierStep_cases (st : Bool × List ℕ) (s : List (List (List ℕ))) :
    (verifierStep st s).2 = st.2 ∨ isGluingList st.2 = true ∧
      ∃ (m : ℕ) (h : TetrahedralGluing (Fin m)),
        (verifierStep st s).2 = h.numberList ∧ m ≤ st.2.headI + 7 := by
  unfold verifierStep
  cases stepArg s 0 == 0
  · cases hb : st.1 && (isGluingList st.2 && decide (stepArg s 1 < st.2.headI))
    · exact Or.inl rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨n, g, hg⟩ := isGluingList_iff.1 hb.2.1
      rw [← hg, g.headI_numberList] at hb ⊢
      exact Or.inr ⟨hb.2.1, n + 7, octagonSubdivision g ⟨_, hb.2.2⟩ (cornerPerm (stepArg s 2)),
        subdivideList_eq g ⟨_, hb.2.2⟩ (stepArg s 2), le_rfl⟩
  · cases hb : st.1 && (isGluingList st.2 && isCrushStep st.2 s)
    · exact Or.inl rfl
    · simp only [Bool.and_eq_true, isCrushStep] at hb
      obtain ⟨n, g, hg⟩ := isGluingList_iff.1 hb.2.1
      rw [← hg] at hb ⊢
      obtain ⟨x, hx, hx'⟩ := isCrushingSphere_of_isStepList g hb.2.2.2.2.2.2
      refine Or.inr ⟨hb.2.1, _, crushed g x, ?_, ?_⟩
      · simp only [cond_true, ← hx, crushList_eq]
      · rw [g.headI_numberList]
        exact hx'.card_survivors_lt.le.trans (Nat.le_add_right _ _)

/-- The run of the steps is computed in polynomial time. -/
theorem polyTime_verifierRun {steps : α → List (List (List (List ℕ)))} (hc : PolyTime c)
    (hs : PolyTime steps) : PolyTime fun x => verifierRun (c x) (steps x) := by
  obtain ⟨q, hq⟩ := hc.size_le
  obtain ⟨r, hr⟩ := hs.size_le
  refine polyTime_foldl_of_invariant (f := fun _ : α => verifierStep)
    (polyTime_verifierStep (PolyTime.fst'.comp PolyTime.snd') (PolyTime.snd'.comp PolyTime.snd'))
    ((polyTime_isGluingList hc).prodMk hc) hs
    (fun x i st => st.2 = c x ∨ ∃ (m : ℕ) (h : TetrahedralGluing (Fin m)),
      st.2 = h.numberList ∧ m ≤ size (c x) + 7 * i)
    (1 + q + (1 + 28 * (q + 7 * r)) * (q + 7 * r + 5)) (fun x => Or.inl rfl) ?_ ?_
  · intro x i st _ hst
    rcases verifierStep_cases st (steps x)[i] with h | ⟨hvalid, m, h, hm, hle⟩
    · rw [h]
      rcases hst with hst | ⟨m, h', hh, hle⟩
      · exact Or.inl hst
      · exact Or.inr ⟨m, h', hh, hle.trans (by omega)⟩
    · refine Or.inr ⟨m, h, hm, hle.trans ?_⟩
      rcases hst with hst | ⟨m', h', hh, hle'⟩
      · rw [hst] at hvalid ⊢
        have := (headI_le_length_of_isGluingList hvalid).trans (length_le_size _)
        omega
      · rw [hh, h'.headI_numberList]
        omega
  · intro x i st hi hst
    have hb : size st.1 = 1 := rfl
    rw [size_prod, hb]
    rcases hst with hst | ⟨m, h, hh, hle⟩
    · rw [hst]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      have := hq x
      omega
    · rw [hh]
      have hm : m ≤ q.eval (size x) + 7 * r.eval (size x) := hle.trans <| Nat.add_le_add (hq x)
        (Nat.mul_le_mul_left _ (hi.trans ((length_le_size _).trans (hr x))))
      have := (size_numberList_le h).trans
        (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 28 hm) 1)
          (Nat.add_le_add_right hm 5))
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_one]
      omega

/-- **The verifier of chains is computed in polynomial time.** -/
theorem polyTime_isSphereCertificate (hc : PolyTime c) (hl : PolyTime l) :
    PolyTime fun x => isSphereCertificate (c x) (l x) := by
  have hgroups := polyTime_readGroups.comp hl
  have hsteps : PolyTime fun x => certificateSteps (l x) := by
    have htail : PolyTime fun x => (readGroups (l x)).tail :=
      ((PolyTime.drop (polyTime_const [()]) hgroups).congr fun x => List.drop_one)
    exact PolyTime.map (PolyTime.map (polyTime_readGroups.comp PolyTime.snd')
      (polyTime_readGroups.comp PolyTime.snd')) htail
  have hrun := polyTime_verifierRun hc hsteps
  have hg := polyTime_guarded hrun.snd
  have hle := fun x => guarded_le (verifierRun (c x) (certificateSteps (l x))).2
  refine ((polyTime_isGluingList hc).band
    ((polyTime_isReachedList (polyTime_guarded hc) fun x => guarded_le (c x)).band
      (hrun.fst.band ((polyTime_isGluingList hrun.snd).band
        ((polyTime_isManifoldList hg hle).band (polyTime_isClosesList hg
          (polyTime_getD_nat (d := []) hgroups (polyTime_const 0)) hle)))))).congr fun x => ?_
  simp only [isSphereCertificate, certificateMoves]
  cases h : isGluingList (c x)
  · simp
  cases h' : isGluingList (verifierRun (c x) (certificateSteps (l x))).2
  · simp
  simp [guarded, h, h']

end PolyTime

/-! ### Soundness -/

/-- A list of labels that passes the test gives signs. -/
theorem hasSigns_of_isSignList {n : ℕ} {g : TetrahedralGluing (Fin n)} {s : List ℕ}
    (h : isSignList g.numberList s = true) : HasSigns g := by
  simp only [isSignList, g.headI_numberList, allBelow_iff_forall_fin, beq_iff_eq,
    g.partnerAt_numberList, inversionParity_eq g] at h
  refine ⟨fun t => (s.getD t 0 : ZMod 2), fun f => ?_⟩
  have h' := (ZMod.natCast_eq_natCast_iff' (s.getD (g.partner f).1.val 0)
    (s.getD f.1.val 0 + (1 + if Equiv.Perm.sign (g.vertexMap f) = 1 then 0 else 1)) 2).2 (h f.1 f.2)
  dsimp only
  rw [h']
  split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, add_zero, CharTwo.add_self_eq_zero]

/-- A failed run stays failed. -/
theorem verifierStep_fst_of_false {st : Bool × List ℕ} (h : st.1 = false)
    (s : List (List (List ℕ))) : (verifierStep st s).1 = false := by
  unfold verifierStep
  rw [h]
  cases stepArg s 0 == 0 <;> rfl

/-- **Allowed steps that end in a closing gluing show that all components are spheres.** -/
theorem isSphereUnion_of_verifierRun (hstep : IsSoundStep)
    (hman : ∀ (k : ℕ) (h : TetrahedralGluing (Fin k)),
      isManifoldList h.numberList = true → TopManifold.IsClosedManifold 3 h.space)
    (hclose : ∀ (k : ℕ) (h : TetrahedralGluing (Fin k)),
      TopManifold.IsClosedManifold 3 h.space → Closes h → IsSphereUnion h.space)
    {moves : List ℕ} : ∀ (steps : List (List (List (List ℕ)))) {n : ℕ}
    (g : TetrahedralGluing (Fin n)),
      (verifierRun g.numberList steps).1 = true →
      isManifoldList (verifierRun g.numberList steps).2 = true →
      isClosesList (verifierRun g.numberList steps).2 moves = true →
      IsSphereUnion g.space
  | [], n, g, _, hM, hC => by
    simp only [verifierRun, List.foldl_nil] at hM hC
    exact hclose n g (hman n g hM) (closes_of_isClosesList hC)
  | s :: steps, n, g, hok, hM, hC => by
    simp only [verifierRun, List.foldl_cons, isGluingList_numberList] at hok hM hC
    have hnext : (verifierStep (true, g.numberList) s).1 = true := by
      by_contra hne
      have : ∀ (L : List (List (List (List ℕ)))) (st : Bool × List ℕ), st.1 = false →
          (L.foldl verifierStep st).1 = false := fun L => by
        induction L with
        | nil => exact fun _ h => h
        | cons a L ih => exact fun st h => ih _ (verifierStep_fst_of_false h a)
      rw [this _ _ (Bool.not_eq_true _ |>.mp hne)] at hok
      exact Bool.false_ne_true hok
    have hgo : ∀ {m : ℕ} (h : TetrahedralGluing (Fin m)),
        verifierStep (true, g.numberList) s = (true, h.numberList) → IsSphereUnion h.space := by
      intro m h e
      rw [e] at hok hM hC
      refine isSphereUnion_of_verifierRun hstep hman hclose (moves := moves) steps h ?_ ?_ ?_ <;>
        simp only [verifierRun, isGluingList_numberList] <;> assumption
    unfold verifierStep at hnext
    cases htag : stepArg s 0 == 0
    · cases hb : (true, g.numberList).1 && (isGluingList g.numberList &&
          decide (stepArg s 1 < g.numberList.headI))
      · simp [htag, hb] at hnext
      · have ht : stepArg s 1 < n := of_decide_eq_true (Bool.and_eq_true_iff.1
          ((Bool.true_and _).symm.trans hb)).2
        have e : verifierStep (true, g.numberList) s = (true,
            (octagonSubdivision g ⟨_, ht⟩ (cornerPerm (stepArg s 2))).numberList) := by
          simp only [verifierStep, htag, cond_false, hb, cond_true]
          rw [← subdivideList_eq]
        obtain ⟨φ⟩ := nonempty_octagonSubdivision_space_homeomorph g ⟨_, ht⟩
          (cornerPerm (stepArg s 2))
        exact (hgo _ e).of_homeomorph φ.symm
    · cases hb : (true, g.numberList).1 && (isGluingList g.numberList &&
          isCrushStep g.numberList s)
      · simp [htag, hb] at hnext
      · simp only [Bool.true_and, isGluingList_numberList, isCrushStep, Bool.and_eq_true] at hb
        obtain ⟨hM', hsgn, h2, h3, hst⟩ := hb
        obtain ⟨x, hx, hx'⟩ := isCrushingSphere_of_isStepList g hst
        have e : verifierStep (true, g.numberList) s = (true, (crushed g x).numberList) := by
          simp only [verifierStep, htag, cond_true, isCrushStep, isGluingList_numberList, hM', hsgn,
            h2, h3, hst, Bool.true_and]
          rw [← hx, crushList_eq]
        have hsigns : HasSigns g :=
          hasSigns_of_isSignList hsgn
        have : NeZero 2 := ⟨two_ne_zero⟩
        have : NeZero 3 := ⟨three_ne_zero⟩
        exact (hstep n g x (hman n g hM') hsigns
          ⟨fun _ hu => isExactCocycle_of_certificate g h2 hu,
            fun _ hu => isExactCocycle_of_certificate g h3 hu⟩ hx').2.2.2 (hgo _ e)

/-! ### Completeness -/

/-- A step is small for chains on at most `N` tetrahedra: its lists are short and their numbers
small. -/
def IsSmallStep (N : ℕ) (s : List (List (List ℕ))) : Prop :=
  s.length ≤ 8 ∧ ∀ M ∈ s, M.length ≤ 128 * N + 8 ∧
    ∀ r ∈ M, r.length ≤ 128 * N + 8 ∧ ∀ v ∈ r, v ≤ (10 * N).factorial + 64 * N + 25

/-- **A chain gives short steps that the verifier allows.** -/
theorem exists_verifierRun_of_chain
    (hman : ∀ (k : ℕ) (h : TetrahedralGluing (Fin k)),
      TopManifold.IsClosedManifold 3 h.space → isManifoldList h.numberList = true)
    {k n : ℕ} {g : TetrahedralGluing (Fin n)} (hg : HasSphereChain k g) :
    ∀ N, n + 7 * k ≤ N → ∃ (steps : List (List (List (List ℕ)))) (moves : List ℕ)
      (m : ℕ) (h : TetrahedralGluing (Fin m)),
        verifierRun g.numberList steps = (true, h.numberList) ∧
        isManifoldList h.numberList = true ∧ isClosesList h.numberList moves = true ∧
        moves.length ≤ 16 * N ∧ (∀ v ∈ moves, v ≤ 64 * N) ∧
        steps.length ≤ k ∧ ∀ s ∈ steps, IsSmallStep N s := by
  have hrun : ∀ {n m : ℕ} {g : TetrahedralGluing (Fin n)} {h : TetrahedralGluing (Fin m)} {s}
      (steps : List (List (List (List ℕ)))),
      verifierStep (true, g.numberList) s = (true, h.numberList) →
      verifierRun g.numberList (s :: steps) = verifierRun h.numberList steps := by
    intro n m g h s steps e
    simp only [verifierRun, List.foldl_cons, isGluingList_numberList, e]
  induction hg with
  | @closes n g hM hC =>
    intro N hN
    obtain ⟨moves, hlen, hle, hok⟩ := (exists_isClosesList_iff g).2 hC
    exact ⟨[], moves, n, g, by simp [verifierRun, isGluingList_numberList], hman n g hM, hok,
      hlen.trans (by omega), fun v hv => (hle v hv).trans (by omega), le_rfl, by simp⟩
  | @subdivide k n g t π _ ih =>
    intro N hN
    obtain ⟨steps, moves, m, h, e, hM, hC, hl, hv, hlen, hsmall⟩ := ih N (by omega)
    obtain ⟨p, hp, rfl⟩ := exists_cornerPerm_eq π
    refine ⟨[[[1, t.val, p, 0, 0]]] :: steps, moves, m, h, ?_, hM, hC, hl, hv,
      by simpa using hlen, ?_⟩
    · rw [hrun steps (h := octagonSubdivision g t (cornerPerm p)) ?_, e]
      simp [verifierStep, stepArg, isGluingList_numberList, g.headI_numberList, t.isLt,
        subdivideList_eq]
    · simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨by simp, ?_⟩, hsmall⟩
      simp only [forall_eq, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp]
      exact ⟨by simp, by simp, by omega, by omega, by omega, by omega, by omega⟩
  | @crush k n g x hM hs hcoc hext hx _ ih =>
    intro N hN
    have hlt := hx.card_survivors_lt
    obtain ⟨steps, moves, m, h, e, hM', hC, hl, hv, hlen, hsmall⟩ := ih N (by omega)
    obtain ⟨⟨j, q, M⟩, hstep, hxle, hj, hq, hMlen, hMrow⟩ := exists_isStepList g hext hx.compatible
      hx.octagon hx.euler hx.exists_square
    dsimp only at hj hq hMlen hMrow
    obtain ⟨sg, hsg, hsg', hsgn⟩ := (exists_isSignList_iff g).2 hs
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨⟨P, Q, R⟩, h2, hw2⟩ := exists_exactnessCertificate g hcoc.1
    obtain ⟨⟨P', Q', R'⟩, h3, hw3⟩ := exists_exactnessCertificate g hcoc.2
    refine ⟨[[[0, 0, 0, j, q], coordinateList x, sg], M, P, Q, R, P', Q', R'] :: steps, moves, m,
      h, ?_, hM', hC, hl, hv, by simpa using hlen, ?_⟩
    · rw [hrun steps (h := crushed g x) ?_, e]
      simp [verifierStep, stepArg, stepVector, stepSigns, isCrushStep, isGluingList_numberList,
        hman n g hM, hsgn, h2, h3, hstep, crushList_eq]
    · simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨by simp, fun L hL => ?_⟩, hsmall⟩
      have hfac : (10 * n).factorial ≤ (10 * N).factorial := Nat.factorial_le (by omega)
      have hwit : ∀ {p : ℕ} {L : List (List ℕ)}, p ≤ 3 → L.length ≤ 16 * n →
          (∀ l ∈ L, l.length ≤ 128 * n ∧ ∀ v ∈ l, v < p) →
          L.length ≤ 128 * N + 8 ∧ ∀ r ∈ L, r.length ≤ 128 * N + 8 ∧
            ∀ v ∈ r, v ≤ (10 * N).factorial + 64 * N + 25 := fun hp hL hrow =>
        ⟨by omega, fun r hr => ⟨(hrow r hr).1.trans (by omega),
          fun v hv => by have := (hrow r hr).2 v hv; omega⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw2 hw3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨by simp, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨⟨by simp, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by rw [length_coordinateList]; omega, fun v hv => ?_⟩,
          ⟨by omega, fun v hv => ?_⟩⟩
        · have := hxle v hv
          omega
        · have := hsg' v hv
          omega
      · refine ⟨by omega, fun r hr => ⟨by have := (hMrow r hr).1; omega, fun v hv => ?_⟩⟩
        have := (hMrow r hr).2 v hv
        omega
      exacts [hwit (by norm_num) hw2.1.1 hw2.1.2, hwit (by norm_num) hw2.2.1.1 hw2.2.1.2,
        hwit (by norm_num) hw2.2.2.1 hw2.2.2.2, hwit le_rfl hw3.1.1 hw3.1.2,
        hwit le_rfl hw3.2.1.1 hw3.2.1.2, hwit le_rfl hw3.2.2.1 hw3.2.2.2]

/-- The bound on the bits of a certificate on at most `N` tetrahedra. -/
noncomputable def sphereCertificateBits : Polynomial ℕ :=
  let N : Polynomial ℕ := 15 * Polynomial.X
  3 * (((N + 1) * (8 * ((128 * N + 8) * (128 * N + 9) + 1) + 16 * N + 1)) *
    ((10 * N) * (10 * N) + 64 * N + 31))

/-- **A chain of at most `2 n` steps has a certificate with polynomially many bits.** -/
theorem exists_sphereCertificate
    (hman : ∀ (k : ℕ) (h : TetrahedralGluing (Fin k)),
      TopManifold.IsClosedManifold 3 h.space → isManifoldList h.numberList = true)
    {k n : ℕ} {g : TetrahedralGluing (Fin n)} (hconn : ConnectedSpace g.space)
    (hg : HasSphereChain k g) (hk : k ≤ 2 * n) {s : ℕ} (hs : n ≤ s) :
    ∃ b : List Bool, b.length ≤ sphereCertificateBits.eval s ∧
      isSphereCertificate g.numberList (certificateNumbers b) = true := by
  obtain ⟨steps, moves, m, h, e, hM, hC, hl, hv, hlen, hsmall⟩ :=
    exists_verifierRun_of_chain hman hg (15 * s) (by omega)
  let A := 128 * (15 * s) + 8
  let V := (10 * (15 * s)).factorial + 64 * (15 * s) + 25
  let G : List (List (List (List ℕ))) → List ℕ := fun S =>
    writeGroups (moves :: S.map fun t => writeGroups (t.map writeGroups))
  have hbound : ∀ G ∈ moves :: steps.map (fun t => writeGroups (t.map writeGroups)),
      G.length ≤ 8 * (A * (A + 1) + 1) + 16 * (15 * s) ∧ ∀ v ∈ G, v ≤ V + 2 := by
    intro G hG
    rcases List.mem_cons.1 hG with rfl | hG
    · exact ⟨hl.trans (Nat.le_add_left _ _), fun v hv' => (hv v hv').trans (by omega)⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hG
    obtain ⟨h8, hM⟩ := hsmall t ht
    refine ⟨(length_writeGroups_le ((List.length_map ..).trans_le h8) fun L hL => ?_).trans
      (Nat.le_add_right _ _), mem_writeGroups_le fun L hL => ?_⟩
    · obtain ⟨M, hM', rfl⟩ := List.mem_map.1 hL
      exact length_writeGroups_le (hM M hM').1 fun r hr => ((hM M hM').2 r hr).1
    · obtain ⟨M, hM', rfl⟩ := List.mem_map.1 hL
      exact mem_writeGroups_le fun r hr => ((hM M hM').2 r hr).2
  have hval : ∀ v ∈ G steps, v < 2 ^ (10 * (15 * s) * (10 * (15 * s)) + 64 * (15 * s) + 29) := by
    intro v hv
    have h1 : v ≤ (10 * (15 * s)).factorial + (64 * (15 * s) + 28) :=
      (mem_writeGroups_le (fun G hG => (hbound G hG).2) v hv).trans (by simp only [V]; omega)
    have h2 : (10 * (15 * s)).factorial ≤ 2 ^ (10 * (15 * s) * (10 * (15 * s))) := by
      rw [pow_mul]
      exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    have h3 := Nat.lt_two_pow_self (n := 64 * (15 * s) + 28)
    have h4 : ∀ a b : ℕ, 2 ^ a + 2 ^ b ≤ 2 ^ (a + b + 1) := fun a b => by
      have := Nat.pow_le_pow_right two_pos (Nat.le_add_right a b)
      have := Nat.pow_le_pow_right two_pos (Nat.le_add_left b a)
      rw [pow_succ]
      omega
    calc v ≤ _ := h1
      _ < _ := Nat.add_lt_add_of_le_of_lt h2 h3
      _ ≤ _ := h4 _ _
  obtain ⟨b, hb, hblen⟩ := exists_certificate_of_bound hval
  refine ⟨b, hblen.trans ?_, ?_⟩
  · have hlenG : (G steps).length ≤
        (k + 1) * (8 * (A * (A + 1) + 1) + 16 * (15 * s) + 1) :=
      length_writeGroups_le (by simpa using hlen) fun G hG => (hbound G hG).1
    simp only [sphereCertificateBits, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (hlenG.trans ?_) le_rfl)
    exact Nat.mul_le_mul (by omega) le_rfl
  · rw [hb]
    have hsteps : certificateSteps (G steps) = steps := by
      simp [certificateSteps, G, readGroups_writeGroups, List.map_map, Function.comp_def]
    have hmoves : certificateMoves (G steps) = moves := by
      simp [certificateMoves, G, readGroups_writeGroups]
    simp only [isSphereCertificate, hsteps, hmoves, e, isGluingList_numberList, hM, hC,
      (isReachedList_iff g).2 hconn, Bool.and_self]

end NormalSurfaces
