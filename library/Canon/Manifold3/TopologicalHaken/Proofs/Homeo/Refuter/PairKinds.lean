/-
Tests of pairs of vertices of given kinds and their unions.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeMembers

/-!
# Pairs of kinds of vertices

A test of a pair of kinds proves, from certified vertices of the two kinds, their list of members,
and some certificate always passes.  Two kinds without parity keeping isomorphisms have the empty
list, and tests of pairs are joined along sums of kinds on either side.  A test of a kind against
itself gives the test of tables, with a passing table for any two tested sides.

## Main definitions

* `LowDimensionalTopology.Refuter.KindTest.Certifies`, `LowDimensionalTopology.Refuter.KindPairTest`.
* `LowDimensionalTopology.Refuter.KindPairTest.ofDistinct`, `LowDimensionalTopology.Refuter.KindPairTest.sumLeft`,
  `LowDimensionalTopology.Refuter.KindPairTest.sumRight`, `LowDimensionalTopology.Refuter.KindPairTest.pairTest`.

## Main results

* `LowDimensionalTopology.Refuter.KindPairTest.isSoundPairTest`,
  `LowDimensionalTopology.Refuter.KindPairTest.exists_table`.
-/

open LowDimensionalTopology.GraphSystems

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {τ τ' τ₁ τ₂ μ μ₁ μ₂ : Type} [Primcodable τ] [Primcodable τ'] [Primcodable τ₁]
  [Primcodable τ₂]

/-- **A certified vertex of a kind** in a standard code, off the cusps. -/
structure KindTest.Certifies (T : KindTest τ) (c : PieceCode)
    (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    (v : Fin c.1.toGraphCode.numVertices) (κ : τ) : Prop where
  /-- The code is standard. -/
  isStandard : c.isStandard = true
  /-- The homomorphism is its parity. -/
  isCodeParity : IsCodeParity c χ
  /-- The marks are those of the words. -/
  hasMarks : c.1.HasMarks m
  /-- The vertices are tested. -/
  tested : ∀ u, IsTestedVertex c χ m u
  /-- The vertex is no cusp. -/
  notCusp : c.isCusp v = false
  /-- The certificate passes. -/
  passes : T.test c v κ = true

/-- The questions of a test of pairs: two vertices with certificates. -/
abbrev PairArgs (τ τ' : Type) : Type := ((PieceCode × ℕ) × τ) × (PieceCode × ℕ) × τ'

/-- Two kinds without isomorphisms that keep the parities. -/
def AreDistinct (T : KindTest τ) (U : KindTest τ') : Prop :=
  ∀ c c' χ χ' m m' v w κ κ', T.Certifies c χ m v κ → U.Certifies c' χ' m' w κ' →
    ∀ ψ, ¬ KeepsParity (c.markedVertex χ m v) (c'.markedVertex χ' m' w) ψ

/-- Being distinct is symmetric. -/
theorem AreDistinct.symm {T : KindTest τ} {U : KindTest τ'} (h : AreDistinct T U) :
    AreDistinct U T := fun c c' χ χ' m m' v w κ κ' hU hT ψ hψ =>
  h c' c χ' χ m' m w v κ' κ hT hU ψ.symm fun a => by rw [← hψ, ψ.apply_symm_apply]

/-- A kind distinct from two is distinct from their sum. -/
theorem AreDistinct.sum {T : KindTest τ₁} {T' : KindTest τ₂} {U : KindTest τ}
    (h : AreDistinct T U) (h' : AreDistinct T' U) : AreDistinct (T.sum T') U := by
  intro c c' χ χ' m m' v w κ κ' hT hU
  rcases κ with κ | κ
  · exact h c c' χ χ' m m' v w κ κ' ⟨hT.1, hT.2, hT.3, hT.4, hT.5, hT.6⟩ hU
  · exact h' c c' χ χ' m m' v w κ κ' ⟨hT.1, hT.2, hT.3, hT.4, hT.5, hT.6⟩ hU

/-- **A test of the pairs of two kinds.** -/
structure KindPairTest (T : KindTest τ) (U : KindTest τ') (μ : Type) [Primcodable μ] where
  /-- The test. -/
  test : PairArgs τ τ' → (List Member × LiesList) × μ → Bool
  /-- The test is primitive recursive. -/
  primrec_test : Primrec₂ test
  /-- A passing certificate proves the list of members. -/
  sound : ∀ c c' χ χ' m m' v w κ κ' L o q, T.Certifies c χ m v κ → U.Certifies c' χ' m' w κ' →
    test (((c, (v : ℕ)), κ), (c', (w : ℕ)), κ') ((L, o), q) = true →
      IsPairList c c' χ χ' m m' v w L o
  /-- Some certificate passes. -/
  exists_test : ∀ c c' χ χ' m m' v w κ κ', T.Certifies c χ m v κ → U.Certifies c' χ' m' w κ' →
    ∃ y, test (((c, (v : ℕ)), κ), (c', (w : ℕ)), κ') y = true

namespace KindPairTest

/-- **Distinct kinds have the empty list.** -/
def ofDistinct {T : KindTest τ} {U : KindTest τ'} (h : AreDistinct T U) :
    KindPairTest T U Unit where
  test _ y := decide (y.1.1.length = 0)
  primrec_test := ((Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp
    (Primrec.fst.comp Primrec.snd))) (Primrec.const 0)).decide).to₂
  sound c c' χ χ' m m' v w κ κ' L o q hT hU hL := by
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero (of_decide_eq_true hL)
    exact ⟨isMemberList_nil fun ψ _ _ hψ _ => h c c' χ χ' m m' v w κ κ' hT hU ψ hψ,
      fun ψ hψ => absurd hψ (h c c' χ χ' m m' v w κ κ' hT hU ψ)⟩
  exists_test c c' χ χ' m m' v w κ κ' _ _ := ⟨(([], []), ()), rfl⟩

variable [Primcodable μ] [Primcodable μ₁] [Primcodable μ₂]

/-- A computed elimination of a sum is primitive recursive. -/
theorem primrec_sumElim {α ι ι' γ : Type} [Primcodable α] [Primcodable ι] [Primcodable ι']
    [Primcodable γ] {k : α → ι ⊕ ι'} {f : α → ι → γ} {g : α → ι' → γ} (hk : Primrec k)
    (hf : Primrec₂ f) (hg : Primrec₂ g) : Primrec fun a => Sum.elim (f a) (g a) (k a) :=
  (Primrec.sumCasesOn hk hf hg).of_eq fun a => by cases k a <;> rfl

/-- A choice between two computed tests by a side and a certificate of one sort. -/
theorem primrec_matchTest {α β ι ι' : Type} [Primcodable α] [Primcodable β] [Primcodable ι]
    [Primcodable ι'] {k : α → ι ⊕ ι'} {f : α → ι → β × μ₁ → Bool}
    {g : α → ι' → β × μ₂ → Bool} (hk : Primrec k)
    (hf : Primrec fun z : (α × ι) × β × μ₁ => f z.1.1 z.1.2 z.2)
    (hg : Primrec fun z : (α × ι') × β × μ₂ => g z.1.1 z.1.2 z.2) :
    Primrec₂ fun (a : α) (y : β × (μ₁ ⊕ μ₂)) =>
      Sum.elim (fun i => y.2.elim (fun q => f a i (y.1, q)) fun _ => false)
        (fun j => y.2.elim (fun _ => false) fun q => g a j (y.1, q)) (k a) := by
  let γ := α × β × (μ₁ ⊕ μ₂)
  have hsel : Primrec fun z : γ => z.2.2 := Primrec.snd.comp Primrec.snd
  have hf' : Primrec₂ fun (z : γ × ι) (q : μ₁) => f z.1.1 z.2 (z.1.2.1, q) :=
    (hf.comp (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        Primrec.snd))).to₂
  have hg' : Primrec₂ fun (z : γ × ι') (q : μ₂) => g z.1.1 z.2 (z.1.2.1, q) :=
    (hg.comp (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp Primrec.fst)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        Primrec.snd))).to₂
  have h1 : Primrec₂ fun (z : γ) (i : ι) =>
      Sum.elim (fun q => f z.1 i (z.2.1, q)) (fun _ => false) z.2.2 :=
    (primrec_sumElim (α := γ × ι) (k := fun z => z.1.2.2)
      (f := fun z q => f z.1.1 z.2 (z.1.2.1, q)) (g := fun _ _ => false)
      (hsel.comp Primrec.fst) hf' (Primrec₂.const false)).to₂
  have h2 : Primrec₂ fun (z : γ) (j : ι') =>
      Sum.elim (fun _ => false) (fun q => g z.1 j (z.2.1, q)) z.2.2 :=
    (primrec_sumElim (α := γ × ι') (k := fun z => z.1.2.2) (f := fun _ _ => false)
      (g := fun z q => g z.1.1 z.2 (z.1.2.1, q))
      (hsel.comp Primrec.fst) (Primrec₂.const false) hg').to₂
  exact (primrec_sumElim (α := γ) (k := fun z => k z.1)
    (f := fun z i => Sum.elim (fun q => f z.1 i (z.2.1, q)) (fun _ => false) z.2.2)
    (g := fun z j => Sum.elim (fun _ => false) (fun q => g z.1 j (z.2.1, q)) z.2.2)
    (hk.comp Primrec.fst) h1 h2).to₂

section Left

variable {T : KindTest τ₁} {T' : KindTest τ₂} {U : KindTest τ'}

/-- **Tests of two kinds against one make a test of their sum.** -/
def sumLeft (P : KindPairTest T U μ₁) (Q : KindPairTest T' U μ₂) :
    KindPairTest (T.sum T') U (μ₁ ⊕ μ₂) where
  test a y := Sum.elim
    (fun i => y.2.elim (fun q => P.test ((a.1.1, i), a.2) (y.1, q)) fun _ => false)
    (fun j => y.2.elim (fun _ => false) fun q => Q.test ((a.1.1, j), a.2) (y.1, q)) a.1.2
  primrec_test := primrec_matchTest (α := PairArgs (τ₁ ⊕ τ₂) τ')
    (f := fun a i => P.test ((a.1.1, i), a.2)) (g := fun a j => Q.test ((a.1.1, j), a.2))
    (Primrec.snd.comp Primrec.fst)
    (P.primrec_test.comp
      (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.snd)
    (Q.primrec_test.comp
      (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.snd.comp Primrec.fst)).pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.snd)
  sound c c' χ χ' m m' v w κ κ' L o q hT hU h := by
    rcases κ with κ | κ <;> rcases q with q | q <;> simp at h
    · exact P.sound c c' χ χ' m m' v w κ κ' L o q ⟨hT.1, hT.2, hT.3, hT.4, hT.5, hT.6⟩ hU h
    · exact Q.sound c c' χ χ' m m' v w κ κ' L o q ⟨hT.1, hT.2, hT.3, hT.4, hT.5, hT.6⟩ hU h
  exists_test c c' χ χ' m m' v w κ κ' hT hU := by
    rcases κ with κ | κ
    · obtain ⟨⟨x, q⟩, hq⟩ :=
        P.exists_test c c' χ χ' m m' v w κ κ' ⟨hT.1, hT.2, hT.3, hT.4, hT.5, hT.6⟩ hU
      exact ⟨(x, .inl q), hq⟩
    · obtain ⟨⟨x, q⟩, hq⟩ :=
        Q.exists_test c c' χ χ' m m' v w κ κ' ⟨hT.1, hT.2, hT.3, hT.4, hT.5, hT.6⟩ hU
      exact ⟨(x, .inr q), hq⟩

end Left

section Right

variable {T : KindTest τ} {U : KindTest τ₁} {U' : KindTest τ₂}

/-- **Tests of one kind against two make a test against their sum.** -/
def sumRight (P : KindPairTest T U μ₁) (Q : KindPairTest T U' μ₂) :
    KindPairTest T (U.sum U') (μ₁ ⊕ μ₂) where
  test a y := Sum.elim
    (fun i => y.2.elim (fun q => P.test (a.1, a.2.1, i) (y.1, q)) fun _ => false)
    (fun j => y.2.elim (fun _ => false) fun q => Q.test (a.1, a.2.1, j) (y.1, q)) a.2.2
  primrec_test := primrec_matchTest (α := PairArgs τ (τ₁ ⊕ τ₂))
    (f := fun a i => P.test (a.1, a.2.1, i)) (g := fun a j => Q.test (a.1, a.2.1, j))
    (Primrec.snd.comp Primrec.snd)
    (P.primrec_test.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.fst))) Primrec.snd)
    (Q.primrec_test.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.fst))) Primrec.snd)
  sound c c' χ χ' m m' v w κ κ' L o q hT hU h := by
    rcases κ' with κ' | κ' <;> rcases q with q | q <;> simp at h
    · exact P.sound c c' χ χ' m m' v w κ κ' L o q hT ⟨hU.1, hU.2, hU.3, hU.4, hU.5, hU.6⟩ h
    · exact Q.sound c c' χ χ' m m' v w κ κ' L o q hT ⟨hU.1, hU.2, hU.3, hU.4, hU.5, hU.6⟩ h
  exists_test c c' χ χ' m m' v w κ κ' hT hU := by
    rcases κ' with κ' | κ'
    · obtain ⟨⟨x, q⟩, hq⟩ :=
        P.exists_test c c' χ χ' m m' v w κ κ' hT ⟨hU.1, hU.2, hU.3, hU.4, hU.5, hU.6⟩
      exact ⟨(x, .inl q), hq⟩
    · obtain ⟨⟨x, q⟩, hq⟩ :=
        Q.exists_test c c' χ χ' m m' v w κ κ' hT ⟨hU.1, hU.2, hU.3, hU.4, hU.5, hU.6⟩
      exact ⟨(x, .inr q), hq⟩

end Right

variable {T : KindTest τ} (P : KindPairTest T T μ)

/-- The test of pairs of vertices of tested sides. -/
def pairTest (a : (SplitSide (List τ) × SplitSide (List τ)) × ℕ × ℕ)
    (y : (List Member × LiesList) × μ) : Bool :=
  (a.1.1.2[a.2.1]?).elim false fun κ => (a.1.2.2[a.2.2]?).elim false fun κ' =>
    P.test (((a.1.1.1.1, a.2.1), κ), (a.1.2.1.1, a.2.2), κ') y

/-- The certificate at a place of a passing list passes. -/
theorem _root_.LowDimensionalTopology.Refuter.KindTest.test_of_getElem? {c : PieceCode} {κs : List τ}
    (h : T.vertexTest c κs = true) (v : Fin c.1.toGraphCode.numVertices) :
    ∃ κ, κs[(v : ℕ)]? = some κ ∧ T.test c v κ = true := by
  simp only [KindTest.vertexTest, List.all_eq_true, List.mem_range] at h
  specialize h v v.2
  rcases hv : κs[(v : ℕ)]? with _ | κ
  · rw [hv] at h
    simp at h
  · exact ⟨κ, rfl, by rw [hv] at h; exact h⟩

/-- **The test of pairs is sound on tested sides.** -/
theorem isSoundPairTest : IsSoundPairTest T.vertexTest P.pairTest := by
  intro S χ χ' m m' v w L o q hs hs' hc hc' hχ hχ' hm hm' h h' hv hw hq
  obtain ⟨κ, hget, hκ⟩ := KindTest.test_of_getElem? hs v
  obtain ⟨κ', hget', hκ'⟩ := KindTest.test_of_getElem? hs' w
  rw [pairTest, hget, hget', Option.elim_some, Option.elim_some] at hq
  exact P.sound _ _ χ χ' m m' v w κ κ' L o q ⟨hc, hχ, hm, h, hv, hκ⟩
    ⟨hc', hχ', hm', h', hw, hκ'⟩ hq

/-- **Two tested sides have a passing table.** -/
theorem exists_table {p : SignQuestion} {s t : SplitSide (List τ)} (hx : IsPiece p.1.1)
    (hy : IsPiece p.1.2) (hs : sideTest T.vertexTest p.1.1 s = true)
    (ht : sideTest T.vertexTest p.1.2 t = true) : ∃ x, tableTest P.pairTest (s, t) x = true := by
  simp only [sideTest, Bool.and_eq_true] at hs ht
  obtain ⟨⟨hc, hpres⟩, hv⟩ := hs
  obtain ⟨⟨hc', hpres'⟩, hv'⟩ := ht
  obtain ⟨χ, hχ⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hc).2.1
  obtain ⟨χ', hχ'⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hc').2.1
  obtain ⟨m, hm, h⟩ := T.exists_marks hx hc hpres hχ hv
  obtain ⟨m', hm', h'⟩ := T.exists_marks hy hc' hpres' hχ' hv'
  refine exists_tableTest fun v hvlt w hwlt hcv hcw => ?_
  obtain ⟨κ, hget, hκ⟩ := KindTest.test_of_getElem? hv ⟨v, hvlt⟩
  obtain ⟨κ', hget', hκ'⟩ := KindTest.test_of_getElem? hv' ⟨w, hwlt⟩
  obtain ⟨y, hy⟩ := P.exists_test _ _ χ χ' m m' ⟨v, hvlt⟩ ⟨w, hwlt⟩ κ κ'
    ⟨hc, hχ, hm, h, hcv, hκ⟩ ⟨hc', hχ', hm', h', hcw, hκ'⟩
  refine ⟨y, ?_⟩
  rw [pairTest, hget, hget', Option.elim_some, Option.elim_some]
  exact hy

/-- The test with computed certificates at the places is primitive recursive. -/
theorem primrec_placedTest {α : Type} [Primcodable α] {l l' : α → List τ} {i j : α → ℕ}
    {f : α → τ → τ → Bool} (hl : Primrec l) (hl' : Primrec l') (hi : Primrec i) (hj : Primrec j)
    (hf : Primrec fun z : (α × τ) × τ => f z.1.1 z.1.2 z.2) :
    Primrec fun a => ((l a)[i a]?).elim false fun κ => ((l' a)[j a]?).elim false (f a κ) := by
  have h1 : Primrec₂ fun (a : α) (κ : τ) => ((l' a)[j a]?).elim false (f a κ) :=
    (primrec_elimEntry (Primrec.list_getElem?.comp (hl'.comp Primrec.fst) (hj.comp Primrec.fst))
      hf.to₂).to₂
  exact primrec_elimEntry (Primrec.list_getElem?.comp hl hi) h1

/-- **The test of pairs is primitive recursive.** -/
theorem primrec_pairTest : Primrec₂ P.pairTest := by
  let α := ((SplitSide (List τ) × SplitSide (List τ)) × ℕ × ℕ) × (List Member × LiesList) × μ
  have hv : Primrec fun a : α => a.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hw : Primrec fun a : α => a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hS : Primrec fun a : α => a.1.1 := Primrec.fst.comp Primrec.fst
  have hc : Primrec fun a : α => a.1.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp hS))
  have hc' : Primrec fun a : α => a.1.1.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp hS))
  have hz : Primrec fun z : (α × τ) × τ => z.1.1 := Primrec.fst.comp Primrec.fst
  have hargs : Primrec fun z : (α × τ) × τ =>
      (((z.1.1.1.1.1.1.1, z.1.1.1.2.1), z.1.2), (z.1.1.1.1.2.1.1, z.1.1.1.2.2), z.2) :=
    (((hc.comp hz).pair (hv.comp hz)).pair (Primrec.snd.comp Primrec.fst)).pair
      (((hc'.comp hz).pair (hw.comp hz)).pair Primrec.snd)
  exact primrec_placedTest (α := α) (l := fun a => a.1.1.1.2) (l' := fun a => a.1.1.2.2)
    (f := fun a κ κ' => P.test (((a.1.1.1.1.1, a.1.2.1), κ), (a.1.1.2.1.1, a.1.2.2), κ') a.2)
    (Primrec.snd.comp (Primrec.fst.comp hS)) (Primrec.snd.comp (Primrec.snd.comp hS)) hv hw
    (P.primrec_test.comp hargs (Primrec.snd.comp hz))

end KindPairTest

end LowDimensionalTopology.Refuter
