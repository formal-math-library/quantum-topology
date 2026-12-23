import Canon.Bridge.Proofs.Complexity.DiagramCode
import Canon.Diagram.Unknotted.Proofs.Recognition
import Canon.Lemmas.NormalSurfaces.Knottedness.Table
import Canon.NormalSurfaces.Knottedness.Proofs.ProgramBridge

/-!
# The verifier of a chain of stages

A certificate of knottedness lists one vector for each step of a hierarchy of patterned complexes.
The verifier computes the stages from the diagram, gives up when a stage has more darts than a
given polynomial allows, and tests the last one.  When the step and the two ends run in polynomial
time and the accepted chains are those of knotted diagrams, with short certificates, knottedness is
in NP.

## Main definitions

* `Knottedness.runChain`, `Knottedness.acceptsChain`, `Knottedness.acceptsFrom`: the verifier on
  decoded certificates.
* `Knottedness.certificateWord`, `readCertificate`: lists of vectors as bits.

## Main results

* `Knottedness.inNP_knotDiagram_of_chain`.
-/

namespace NormalSurfaces.Knottedness

open Complexity Complexity.PCode
open Canon.Complexity (Word IsPolyTimeFun pairCode pairFst pairSnd)

attribute [local instance] Complexity.instPCodeMachineLetter

/-- Whether a table is that of a complex with at most `cap` darts. -/
def isSmallComplex (cap : ℕ) (t : DartTable) : Bool :=
  decide (t.length ≤ cap) && t.isComplex

/-- The stages along a list of vectors, `none` once a step fails or a stage is too large. -/
def runChain (step : DartTable → List ℕ → Option DartTable) (cap : ℕ) (t : DartTable)
    (vs : List (List ℕ)) : Option DartTable :=
  vs.foldl (fun s v => s.bind fun u => (step u v).filter (isSmallComplex cap)) (some t)

/-- Whether the stages along a list of vectors end in one that passes the test. -/
def acceptsChain (step : DartTable → List ℕ → Option DartTable) (final : DartTable → Bool)
    (cap : ℕ) (t : DartTable) (vs : List (List ℕ)) : Bool :=
  (runChain step cap t vs).elim false final

/-- The verifier on a whole certificate: its first vector completes the start, the others are the
steps. -/
def acceptsFrom (start : List Bool → List ℕ → Option DartTable)
    (step : DartTable → List ℕ → Option DartTable) (final : DartTable → Bool) (cap : ℕ)
    (x : List Bool) (vs : List (List ℕ)) : Bool :=
  (start x (vs.head?.getD [])).elim false fun t => acceptsChain step final cap t vs.tail

/-- The code of a small complex is short. -/
theorem size_le_of_isSmallComplex {cap : ℕ} {t : DartTable} (h : isSmallComplex cap t = true) :
    size t ≤ cap * (3 * cap + 3) := by
  simp only [isSmallComplex, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hc⟩ := h
  obtain ⟨C, rfl⟩ := DartTable.isComplex_iff.1 hc
  rw [PatternedComplex.length_table] at hl
  have hrow : ∀ r ∈ C.table, size r ≤ 3 * cap + 2 := by
    intro r hr
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hr
    have h₁ : ∀ x : Fin C.size, size (x : ℕ) ≤ cap := fun x =>
      (size_nat_le _).trans (x.isLt.le.trans hl)
    have := h₁ (C.rot d); have := h₁ (C.flip d); have := h₁ (C.glue d)
    have hf : size (C.kind d).code = 1 := rfl
    have hb : size (C.mark d) = 1 := rfl
    simp only [size_prod]
    omega
  have key : ∀ (l : DartTable), (∀ r ∈ l, size r ≤ 3 * cap + 2) →
      size l ≤ l.length * (3 * cap + 3) := by
    intro l hl'
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      have h₂ := ih fun r hr => hl' r (List.mem_cons_of_mem _ hr)
      have h₃ := hl' a List.mem_cons_self
      have e : (l.length + 1) * (3 * cap + 3) = l.length * (3 * cap + 3) + (3 * cap + 3) := by ring
      rw [size_cons, List.length_cons]
      omega
  exact (key _ hrow).trans (Nat.mul_le_mul_right _ (by rwa [PatternedComplex.length_table]))

section PolyTime

variable {γ : Type} [PCode γ]

/-- The bound on small complexes is tested in polynomial time. -/
theorem polyTime_isSmallComplex {cap : γ → ℕ} {t : γ → DartTable} (hcap : PolyTime cap)
    (ht : PolyTime t) : PolyTime fun c => isSmallComplex (cap c) (t c) :=
  (PolyTime.natLE ht.natLength hcap).band (DartTable.polyTime_isComplex.comp ht)

/-- The stages along a certificate are computed in polynomial time, the bound being in unary. -/
theorem polyTime_runChain {step : DartTable → List ℕ → Option DartTable}
    (hstep : PolyTime fun p : DartTable × List ℕ => step p.1 p.2) {cap : γ → ℕ}
    {t : γ → DartTable} {vs : γ → List (List ℕ)}
    (hcap : PolyTime fun c => List.replicate (cap c) ()) (ht : PolyTime t) (hvs : PolyTime vs) :
    PolyTime fun c => runChain step (cap c) (t c) (vs c) := by
  obtain ⟨qc, hqc⟩ := hcap.size_le
  obtain ⟨qt, hqt⟩ := ht.size_le
  have hbody : PolyTime fun p : γ × Option DartTable × List ℕ =>
      p.2.1.bind fun u => (step u p.2.2).filter (isSmallComplex (cap p.1)) := by
    have hstep' : PolyTime fun q : (γ × Option DartTable × List ℕ) × DartTable =>
        step q.2 q.1.2.2 := hstep.comp (PolyTime.snd'.prodMk PolyTime.fst'.snd.snd)
    have hok : PolyTime fun q : ((γ × Option DartTable × List ℕ) × DartTable) × DartTable =>
        if isSmallComplex (cap q.1.1.1) q.2 then some q.2 else none := by
      refine (PolyTime.bif (polyTime_isSmallComplex ((PolyTime.of_unary hcap).comp
          PolyTime.fst'.fst.fst) PolyTime.snd')
        (show PolyTime fun q : ((γ × Option DartTable × List ℕ) × DartTable) × DartTable =>
          some q.2 from (PolyTime.snd'.cons (polyTime_const [])).head?)
      (polyTime_const none)).congr fun q => ?_
      cases isSmallComplex (cap q.1.1.1) q.2 <;> rfl
    refine (polyTime_optionElim (g := fun (p : γ × Option DartTable × List ℕ) u =>
      (step u p.2.2).elim none fun v => if isSmallComplex (cap p.1) v then some v else none)
      (polyTime_optionElim (g := fun (q : (γ × Option DartTable × List ℕ) × DartTable) v =>
        if isSmallComplex (cap q.1.1) v then some v else none) hok hstep' (polyTime_const none))
      PolyTime.snd'.fst (polyTime_const none)).congr fun p => ?_
    rcases p.2.1 with _ | u
    · rfl
    · rcases h : step u p.2.2 with _ | v <;> simp [h, Option.filter]
  refine polyTime_foldl_of_invariant (f := fun c s v =>
      s.bind fun u => (step u v).filter (isSmallComplex (cap c)))
    hbody (ht.cons (polyTime_const [])).head? hvs
    (fun c _ s => s = none ∨ s = some (t c) ∨
      ∃ u, s = some u ∧ isSmallComplex (cap c) u = true)
    (qt + 1 + (qc * (3 * qc + 3))) (fun c => Or.inr (Or.inl rfl)) (fun c i s hi _ => ?_)
    fun c i s _ hs => ?_
  · rcases s with _ | u
    · exact Or.inl rfl
    · rcases h : step u (vs c)[i] with _ | v
      · exact Or.inl (by simp [h])
      · cases hv : isSmallComplex (cap c) v
        · exact Or.inl (by simp [h, hv])
        · exact Or.inr (Or.inr ⟨v, by simp [h, hv], hv⟩)
  · have hc : cap c ≤ qc.eval (size c) := by simpa [size_replicate_unit] using hqc c
    have hsome : ∀ u : DartTable, size (some u) = size u + 1 := fun u => by
      simp [PCode.size, PCode.enc]
    rcases hs with rfl | rfl | ⟨u, rfl, hu⟩
    · exact Nat.zero_le _
    · have := hqt c
      simp only [hsome, Polynomial.eval_add, Polynomial.eval_one]
      omega
    · have h₁ := (size_le_of_isSmallComplex hu).trans (Nat.mul_le_mul hc (by omega :
        3 * cap c + 3 ≤ 3 * qc.eval (size c) + 3))
      simp only [hsome, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat]
      omega

/-- The verifier runs in polynomial time, the bound being in unary. -/
theorem polyTime_acceptsChain {step : DartTable → List ℕ → Option DartTable}
    (hstep : PolyTime fun p : DartTable × List ℕ => step p.1 p.2) {final : DartTable → Bool}
    (hfinal : PolyTime final) {cap : γ → ℕ} {t : γ → DartTable} {vs : γ → List (List ℕ)}
    (hcap : PolyTime fun c => List.replicate (cap c) ()) (ht : PolyTime t) (hvs : PolyTime vs) :
    PolyTime fun c => acceptsChain step final (cap c) (t c) (vs c) :=
  polyTime_optionElim (g := fun (_ : γ) u => final u) (hfinal.comp PolyTime.snd')
    (polyTime_runChain hstep hcap ht hvs) (polyTime_const false)

/-- The verifier on whole certificates runs in polynomial time. -/
theorem polyTime_acceptsFrom {start : List Bool → List ℕ → Option DartTable}
    (hstart : PolyTime fun p : List Bool × List ℕ => start p.1 p.2)
    {step : DartTable → List ℕ → Option DartTable}
    (hstep : PolyTime fun p : DartTable × List ℕ => step p.1 p.2) {final : DartTable → Bool}
    (hfinal : PolyTime final) {cap : γ → ℕ} {x : γ → List Bool} {vs : γ → List (List ℕ)}
    (hcap : PolyTime fun c => List.replicate (cap c) ()) (hx : PolyTime x) (hvs : PolyTime vs) :
    PolyTime fun c => acceptsFrom start step final (cap c) (x c) (vs c) :=
  polyTime_optionElim (g := fun c t => acceptsChain step final (cap c) t (vs c).tail)
    (polyTime_acceptsChain (γ := γ × DartTable) hstep hfinal (hcap.comp PolyTime.fst')
      PolyTime.snd' (hvs.tail.comp PolyTime.fst'))
    (hstart.comp (hx.prodMk (polyTime_getD.comp (hvs.head?.prodMk (polyTime_const [])))))
    (polyTime_const false)

end PolyTime

/-- The numbers of a certificate: how many vectors, their lengths, their entries. -/
def certificateNumbers (vs : List (List ℕ)) : List ℕ :=
  vs.length :: (vs.map List.length ++ vs.flatten)

/-- A certificate as bits. -/
def certificateWord (vs : List (List ℕ)) : List Bool :=
  (natListCode (certificateNumbers vs)).flatMap letterBlock

/-- The vectors that a string of bits writes. -/
def readCertificate (w : List Bool) : List (List ℕ) :=
  let l := (readNatsBits (unblock w)).1
  splitByLengths (l.tail.take (l.head?.getD 0)) (l.tail.drop (l.head?.getD 0))

/-- Reading a written certificate gives it back. -/
theorem readCertificate_certificateWord (vs : List (List ℕ)) :
    readCertificate (certificateWord vs) = vs := by
  simp [readCertificate, certificateWord, unblock_flatMap, readNatsBits_natListCode,
    certificateNumbers, splitByLengths_flatten]

/-- A certificate is read in polynomial time. -/
theorem polyTime_readCertificate : PolyTime readCertificate := by
  have hl : PolyTime fun w : List Bool => (readNatsBits (unblock w)).1 :=
    (polyTime_readNatsBits.comp polyTime_unblock).fst
  have hk : PolyTime fun w : List Bool => (readNatsBits (unblock w)).1.head?.getD 0 :=
    polyTime_getD.comp (hl.head?.prodMk (polyTime_const 0))
  have hu : PolyTime fun w : List Bool => List.replicate (min
      ((readNatsBits (unblock w)).1.head?.getD 0) (readNatsBits (unblock w)).1.tail.length) () :=
    hk.unaryMin hl.tail.length
  refine (polyTime_splitByLengths.comp ((PolyTime.take hu hl.tail).prodMk
    (PolyTime.drop hu hl.tail))).congr fun w => ?_
  simp only [readCertificate]
  rcases le_or_gt (readNatsBits (unblock w)).1.tail.length
    ((readNatsBits (unblock w)).1.head?.getD 0) with h | h
  · rw [min_eq_right h, List.drop_eq_nil_of_le h, List.drop_length, List.take_length,
      List.take_of_length_le h]
  · rw [min_eq_left h.le]

/-- The length of the word of a certificate in terms of its vectors and their entries. -/
theorem length_certificateWord_le (vs : List (List ℕ)) {m b : ℕ} (hn : vs.length ≤ m)
    (hlen : ∀ v ∈ vs, v.length ≤ m) (hb : ∀ v ∈ vs, ∀ x ∈ v, x < 2 ^ b) :
    (certificateWord vs).length ≤ 3 * ((2 * m + m * m + 1) * (m + b + 2)) := by
  have hflat : vs.flatten.length ≤ vs.length * m := by
    clear hn hb
    induction vs with
    | nil => simp
    | cons v vs ih =>
      have h₁ := hlen v List.mem_cons_self
      have h₂ := ih fun u hu => hlen u (List.mem_cons_of_mem _ hu)
      have e : (vs.length + 1) * m = vs.length * m + m := by ring
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      omega
  have hentry : ∀ x ∈ certificateNumbers vs, Nat.size x ≤ m + b := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have := (Nat.size_le.2 Nat.lt_two_pow_self : Nat.size vs.length ≤ vs.length)
      omega
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      have := (Nat.size_le.2 Nat.lt_two_pow_self : Nat.size v.length ≤ v.length)
      have := hlen v hv
      omega
    · obtain ⟨v, hv, hxv⟩ := List.mem_flatten.1 hx
      have := Nat.size_le.2 (hb v hv x hxv)
      omega
  have hword : ∀ l : List ℕ, (∀ x ∈ l, Nat.size x ≤ m + b) →
      (natListCode l).length ≤ l.length * (m + b + 2) := by
    intro l hl
    induction l with
    | nil => simp [natListCode]
    | cons a l ih =>
      have h₁ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have h₂ := hl a List.mem_cons_self
      have h₃ : (binaryNat a).length ≤ Nat.size a + 1 := by
        rw [binaryNat]
        split_ifs <;> simp [Nat.size_eq_bits_len]
      have e : (l.length + 1) * (m + b + 2) = l.length * (m + b + 2) + (m + b + 2) := by ring
      simp only [natListCode, List.flatMap_cons, List.length_append, List.length_cons] at h₁ ⊢
      simp only [List.length_nil] at *
      omega
  have hnum : (certificateNumbers vs).length ≤ 2 * m + m * m + 1 := by
    have := Nat.mul_le_mul_right m hn
    simp only [certificateNumbers, List.length_cons, List.length_append, List.length_map]
    omega
  rw [certificateWord, length_flatMap_letterBlock]
  exact Nat.mul_le_mul_left 3 ((hword _ hentry).trans (Nat.mul_le_mul_right _ hnum))

open Diagram in
/-- **Knottedness from chains of stages.** Let the start be computed in polynomial time from the
code of the renamed diagram and the first vector of a certificate, let step and test run in
polynomial time, let every accepted chain come from a knotted diagram and let every knotted
diagram have an accepted chain of polynomially many vectors with polynomially many entries of
polynomially many bits.  Then knottedness is in NP on knot diagrams. -/
theorem inNP_knotDiagram_of_chain {start : List Bool → List ℕ → Option DartTable}
    (hstart : PolyTime fun p : List Bool × List ℕ => start p.1 p.2)
    {step : DartTable → List ℕ → Option DartTable}
    (hstep : PolyTime fun p : DartTable × List ℕ => step p.1 p.2)
    {final : DartTable → Bool} (hfinal : PolyTime final) (cap q : Polynomial ℕ)
    (hsound : ∀ (D : PD) (vs : List (List ℕ)), D.IsKnotDiagram →
      acceptsFrom start step final (cap.eval D.toUnoriented.code.length) D.toUnoriented.code
        vs = true → ¬ D.IsUnknotted)
    (hcomplete : ∀ D : PD, D.IsKnotDiagram → ¬ D.IsUnknotted → ∃ vs : List (List ℕ),
      vs.length ≤ q.eval D.toUnoriented.code.length ∧
      (∀ v ∈ vs, v.length ≤ q.eval D.toUnoriented.code.length) ∧
      (∀ v ∈ vs, ∀ x ∈ v, x < 2 ^ q.eval D.toUnoriented.code.length) ∧
      acceptsFrom start step final (cap.eval D.toUnoriented.code.length) D.toUnoriented.code
        vs = true) :
    Complexity.InNP (fun D : {D : PD // D.IsKnotDiagram} => D.1.code)
      (fun D => D.1.numCrossings) {D | ¬ D.1.IsUnknotted} := by
  let f : List Bool → Bool := fun z =>
    acceptsFrom start step final (cap.eval (pairFst z).length) (pairFst z)
      (readCertificate (pairSnd z))
  have hfst := polyTime_of_programComputable Canon.Complexity.programComputable_pairFst
  have hsnd := polyTime_of_programComputable Canon.Complexity.programComputable_pairSnd
  have hf : PolyTime f :=
    polyTime_acceptsFrom hstart hstep hfinal
      (((polyTime_unary_eval cap).comp (polyTime_length.comp hfst)).congr fun z => by simp)
      hfst (polyTime_readCertificate.comp hsnd)
  have hP : ({z | f z = true} : Language Bool) ∈ Canon.Complexity.P :=
    IsPolyTimeFun.mem_P (f := fun w : Word => f w.bits)
      ⟨_, programComputable_of_polyTime (hf.cons (polyTime_const [])), fun _ => rfl⟩
      fun _ => Iff.rfl
  let B : Polynomial ℕ := 3 * ((2 * q + q * q + 1) * (q + q + 2))
  let L : Language Bool :=
    {x | ∃ y : List Bool, y.length ≤ B.eval x.length ∧ f (pairCode x y) = true}
  have hL : L ∈ Canon.Complexity.NP := ⟨B, _, hP, fun _ => Iff.rfl⟩
  refine CodeBridge.inNP_of_mem_NP Subtype.val ⟨Polynomial.X, fun D => ?_⟩
    exists_length_code_le_numCrossings hL fun D => ?_
  · simpa using (Nat.le_add_right _ _).trans
      (CodeBridge.numCrossings_add_loops_le_length_code D.1)
  · constructor
    · intro hD
      obtain ⟨vs, h₁, h₂, h₃, h₄⟩ := hcomplete D.1 D.2 hD
      refine ⟨certificateWord vs, ?_, ?_⟩
      · refine (length_certificateWord_le vs h₁ h₂ h₃).trans (le_of_eq ?_)
        simp [B]
      · simp only [f, Canon.Complexity.pairFst_pairCode, Canon.Complexity.pairSnd_pairCode,
          readCertificate_certificateWord]
        exact h₄
    · rintro ⟨y, -, hy⟩
      simp only [f, Canon.Complexity.pairFst_pairCode, Canon.Complexity.pairSnd_pairCode] at hy
      exact hsound D.1 _ D.2 hy

end NormalSurfaces.Knottedness
