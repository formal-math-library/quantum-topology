/-
The test of the pairs of small vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.UngluedEnds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeWitness
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PairValues
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallKindTest

/-!
# Pairs of small vertices

Off the cusps a small vertex is a Klein or a Moebius vertex.  An isomorphism of two of them that
acts on the ends keeps the type and carries the element outside the end of a Moebius vertex to
one of the same parity.  So the members of a pair are the four signs at equal types and parities,
with the mirrors at Moebius vertices, and none otherwise.

## Main definitions

* `LowDimensionalTopology.Refuter.smallMembers`, `LowDimensionalTopology.Refuter.smallPair`.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred Primrec

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- The small vertex is of Klein type. -/
def smallKlein (c : PieceCode) (v : ℕ) : Bool := decide ((c.kind v).2.2 = some true)

/-- The parity of the element outside the end of a Moebius vertex. -/
def smallBit (c : PieceCode) (v : ℕ) (κ : SmallCert) : Bool :=
  vertexBit c v (κ.1.1.1.1.getD 0 [])

/-- **The members of a pair of small vertices off the cusps.** -/
def smallMembers (a : PairArgs SmallCert SmallCert) : List Member :=
  bif smallKlein a.1.1.1 a.1.1.2 then
    bif smallKlein a.2.1.1 a.2.1.2 then
      signMembers (a.1.1.1.1.endNumber (a.1.1.2, 0)) (a.2.1.1.1.endNumber (a.2.1.2, 0)) []
    else []
  else bif smallKlein a.2.1.1 a.2.1.2 then []
  else bif smallBit a.1.1.1 a.1.1.2 a.1.2 == smallBit a.2.1.1 a.2.1.2 a.2.2 then
    signMembers (a.1.1.1.1.endNumber (a.1.1.2, 0)) (a.2.1.1.1.endNumber (a.2.1.2, 0))
      [(a.1.1.1.mirrorOffset a.1.1.2, a.2.1.1.mirrorOffset a.2.1.2)]
  else []

variable {c : PieceCode}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {v : Fin c.1.toGraphCode.numVertices} {κ : SmallCert}

/-- A certified small vertex has one end, which is glued and marked. -/
theorem ends_of_certifies (h : smallKind.Certifies c χ m v κ) :
    (c.markedVertex χ m v).ends = [c.1.endNumber (v, 0)] ∧
      (c.markedVertex χ m v).ends ⊆ c.1.gluedEnds ∧
        ∃ mk, (c.markedVertex χ m v).mark (c.1.endNumber (v, 0)) = mk ∧
          IsSmallModel c χ v mk := by
  obtain ⟨hs, -, mk, hmk, -, hmodel⟩ := exists_of_smallKindTest h.isCodeParity h.passes
  obtain rfl : mk = m ((v : ℕ), 0) := hmk.unique
    (h.hasMarks ((v : ℕ), 0) (by simp [PieceCode.numEnds_of_isSmall h.isStandard hs])).1
  obtain ⟨he, hg, -⟩ := gluedVertex_ends (χ := χ) (m := m) h.isStandard hs
  exact ⟨he, by simp [he, hg], _, PieceCode.mark_endNumber v 0, hmodel⟩

/-- The data of a certified Klein vertex. -/
theorem exists_klein_of_certifies (h : smallKind.Certifies c χ m v κ)
    (hk : smallKlein c v = true) :
    ∃ ι a t, (c.markedVertex χ m v).mark (c.1.endNumber (v, 0)) = .inl ι ∧
      IsKleinVertex ι.range a t ∧ ι firstVec = a ∧ ι secondVec = t * t ∧
        (c.markedVertex χ m v).mirrors = [] ∧ ∀ x, (c.markedVertex χ m v).parity x = 1 := by
  obtain ⟨-, -, mk, hmark, ⟨-, hmir, ι, a, t, rfl, hK, ha, ht, hp⟩ | ⟨hcu, -⟩ | ⟨hb, -⟩⟩ :=
    ends_of_certifies h
  · exact ⟨ι, a, t, hmark, hK, ha, ht, by simp [PieceCode.markedVertex, hmir], hp⟩
  · simp [h.notCusp] at hcu
  · simp [smallKlein, hb] at hk

/-- The data of a certified Moebius vertex. -/
theorem exists_moebius_of_certifies (h : smallKind.Certifies c χ m v κ)
    (hk : smallKlein c v = false) :
    ∃ ι g, (c.markedVertex χ m v).mark (c.1.endNumber (v, 0)) = .inr ι ∧ IsMoebiusVertex ι g ∧
      (∀ i, (c.markedVertex χ m v).parity (ι (1, sr i)) ≠ 1) ∧
      (c.markedVertex χ m v).mirrors = [c.mirrorOffset v] ∧
      (c.markedVertex χ m v).mirror (c.mirrorOffset v) = ι (1, sr 0) ∧
      (c.markedVertex χ m v).parity g = parityVal (smallBit c v κ) := by
  obtain ⟨-, -, mk, hmark, ⟨hb, -⟩ | ⟨hcu, -⟩ | ⟨-, -, ι, g, rfl, -, hodd, w, hw, hval⟩⟩ :=
    ends_of_certifies h
  · simp [smallKlein, hb] at hk
  · simp [h.notCusp] at hcu
  obtain ⟨hs, -, mk', hmk', -, -⟩ := exists_of_smallKindTest h.isCodeParity h.passes
  have hm0 := h.hasMarks ((v : ℕ), 0) (by simp [PieceCode.numEnds_of_isSmall h.isStandard hs])
  rw [show m ((v : ℕ), 0) = .inr ι from (PieceCode.mark_endNumber v 0).symm.trans hmark] at hm0
  have hr : (c.1.endWords ((v : ℕ), 0)).1 = true := hm0.1.1
  have ht := h.passes
  simp only [smallKind, smallKindTest, Bool.and_eq_true] at ht
  have hM := ht.2
  rw [show decide ((c.kind v).2.2 = some true) = false from hk, hr] at hM
  obtain ⟨e, -, hwords, -, hgen⟩ := exists_of_modelTest h.isCodeParity hM
  obtain ⟨ι₀, h0, h1, h2, hmoeb⟩ := exists_isMoebiusVertex_listed
  have hw0 := hwords 0 (by decide)
  have hw1 := hwords 1 (by decide)
  have hw2 := hwords 2 (by decide)
  simp only [smallModel, smallTargets, cond_false, cond_true, EndWords.gens, hr, Bool.false_or,
    List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ] at hw0 hw1 hw2
  have huniq : MarkedCode.IsMarkOf _ (c.1.endWords ((v : ℕ), 0))
      (.inr (e.toMonoidHom.comp ι₀)) :=
    ⟨hr, (congrArg e (h0.trans (listedVal_append _ _).symm)).trans hw0,
      (congrArg e h1).trans hw1, (congrArg e h2).trans hw2⟩
  obtain rfl : e.toMonoidHom.comp ι₀ = ι := Sum.inr.inj (huniq.unique hm0.1)
  refine ⟨_, _, hmark, hmoeb.map e, hodd, by simp [PieceCode.markedVertex, hw], ?_, hgen 0⟩
  simpa [PieceCode.markedVertex, hw] using hval

/-- **The members of two certified small vertices.** -/
theorem isMemberList_smallMembers {c' : PieceCode}
    {χ' : listedGroup c'.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    {m' : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c'.1.toGraphCode.vertex e.1))}
    {w : Fin c'.1.toGraphCode.numVertices} {κ' : SmallCert}
    (hT : smallKind.Certifies c χ m v κ) (hU : smallKind.Certifies c' χ' m' w κ') :
    IsMemberList (c.markedVertex χ m v) (c'.markedVertex χ' m' w)
        (smallMembers (((c, (v : ℕ)), κ), (c', (w : ℕ)), κ')) (fun _ _ => True) ∧
      FillsEnds (c.markedVertex χ m v) (c'.markedVertex χ' m' w) c.1.gluedEnds := by
  obtain ⟨he, hglued, -⟩ := ends_of_certifies hT
  obtain ⟨he', -, -⟩ := ends_of_certifies hU
  refine ⟨?_, fillsEnds_of_subset hglued⟩
  have hkind : ∀ {mk : MarkedEnd (listedGroup (c.1.toGraphCode.vertex v))}
      {mk' : MarkedEnd (listedGroup (c'.1.toGraphCode.vertex w))},
      (c.markedVertex χ m v).mark (c.1.endNumber (v, 0)) = mk →
      (c'.markedVertex χ' m' w).mark (c'.1.endNumber (w, 0)) = mk' →
      mk.isRight ≠ mk'.isRight →
      IsMemberList (c.markedVertex χ m v) (c'.markedVertex χ' m' w) [] fun _ _ => True := by
    intro mk mk' h1 h2 h3
    refine isMemberList_nil_of_kind (e := c.1.endNumber (v, 0)) (by simp [he]) fun e' he'' => ?_
    rw [he', List.mem_singleton] at he''
    rw [he'', h1, h2]
    exact h3
  unfold smallMembers
  dsimp only
  rcases hk : smallKlein c v <;> rcases hk' : smallKlein c' w <;>
    simp only [cond_true, cond_false]
  · obtain ⟨ι, g, hm, hM, hodd, hj, hr, hg⟩ := exists_moebius_of_certifies hT hk
    obtain ⟨ι', g', hm', hM', hodd', hj', hr', hg'⟩ := exists_moebius_of_certifies hU hk'
    by_cases hb : smallBit c v κ = smallBit c' w κ'
    · rw [show (smallBit c v κ == smallBit c' w κ') = true by simpa using hb, cond_true]
      exact hM.isMemberList hM' he he' hm hm' hj (by simp [hj']) hr hr' hodd hodd'
        (by rw [hg, hg', hb])
    · rw [show (smallBit c v κ == smallBit c' w κ') = false by simpa using hb, cond_false]
      refine isMemberList_nil fun ψ σ M hψ hact => ?_
      obtain ⟨hσ, hA⟩ := hact (c.1.endNumber (v, 0)) (by simp [he])
      rw [he', List.mem_singleton] at hσ
      rw [hσ, hm, hm'] at hA
      obtain ⟨⟨s, d, hsd⟩, x, hx⟩ := hA
      have hpar := hM.parity_eq_of_actsBy hM' hodd' (ψ := ψ) (s := s) (d := d) (x := x) fun y => by
        have h1 := hx y
        rwa [hsd, annulusMatrixMap_signMatrix] at h1
      rw [hψ, hg, hg'] at hpar
      exact hb (parityVal_injective hpar)
  · obtain ⟨ι, g, hm, -⟩ := exists_moebius_of_certifies hT hk
    obtain ⟨ι', a', t', hm', -⟩ := exists_klein_of_certifies hU hk'
    exact hkind hm hm' (by simp)
  · obtain ⟨ι, a, t, hm, -⟩ := exists_klein_of_certifies hT hk
    obtain ⟨ι', g', hm', -⟩ := exists_moebius_of_certifies hU hk'
    exact hkind hm hm' (by simp)
  · obtain ⟨ι, a, t, hm, hK, ha, ht, hj, hp⟩ := exists_klein_of_certifies hT hk
    obtain ⟨ι', a', t', hm', hK', ha', ht', -, hp'⟩ := exists_klein_of_certifies hU hk'
    exact hK.isMemberList ha ht hK' ha' ht' he he' hm hm' hj hp hp'

/-- The parity outside the end is primitive recursive. -/
theorem primrec_smallBit {α : Type} [Primcodable α] {D : α → PieceCode} {U : α → ℕ}
    {L : α → SmallCert} (hD : Primrec D) (hU : Primrec U) (hL : Primrec L) :
    Primrec fun a => smallBit (D a) (U a) (L a) :=
  primrec_vertexBit.comp (g := fun a => ((D a, U a), (L a).1.1.1.1.getD 0 []))
    ((hD.pair hU).pair ((list_getD []).comp
      (fst.comp (fst.comp (fst.comp (fst.comp hL)))) (const 0)))

/-- The type of a small vertex is primitive recursive. -/
theorem primrec_smallKlein {α : Type} [Primcodable α] {D : α → PieceCode} {U : α → ℕ}
    (hD : Primrec D) (hU : Primrec U) : Primrec fun a => smallKlein (D a) (U a) :=
  (Primrec.eq.comp (snd.comp (snd.comp (PieceCode.primrec_kind.comp hD hU)))
    (const (some true))).decide

/-- The number of the end of a small vertex is primitive recursive. -/
theorem primrec_smallNumber {α : Type} [Primcodable α] {D : α → PieceCode} {U : α → ℕ}
    (hD : Primrec D) (hU : Primrec U) : Primrec fun a => (D a).1.endNumber (U a, 0) :=
  MarkedCode.primrec_endNumber.comp (fst.comp hD) (hU.pair (const 0))

/-- The pair of the mirrors of two small vertices is primitive recursive. -/
theorem primrec_smallPlaces {α : Type} [Primcodable α] {D D' : α → PieceCode} {U U' : α → ℕ}
    (hD : Primrec D) (hU : Primrec U) (hD' : Primrec D') (hU' : Primrec U') :
    Primrec fun a => [((D a).mirrorOffset (U a), (D' a).mirrorOffset (U' a))] :=
  list_cons.comp ((PieceCode.primrec_mirrorOffset.comp hD hU).pair
    (PieceCode.primrec_mirrorOffset.comp hD' hU')) (const [])

/-- A choice of members by the types and parities is primitive recursive. -/
theorem primrec_typeChoice {α : Type} [Primcodable α] {k k' b : α → Bool}
    {L L' : α → List Member} (hk : Primrec k) (hk' : Primrec k') (hb : Primrec b)
    (hL : Primrec L) (hL' : Primrec L') : Primrec fun a =>
      bif k a then (bif k' a then L a else []) else bif k' a then [] else bif b a then L' a
      else [] :=
  Primrec.cond hk (Primrec.cond hk' hL (const []))
    (Primrec.cond hk' (const []) (Primrec.cond hb hL' (const [])))

/-- The members of signs at computed ends are primitive recursive. -/
theorem primrec_signsAt {α : Type} [Primcodable α] {e e' : α → ℕ} {m : α → List (ℕ × ℕ)}
    (he : Primrec e) (he' : Primrec e') (hm : Primrec m) :
    Primrec fun a => signMembers (e a) (e' a) (m a) :=
  primrec_signMembers.comp (g := fun a => ((e a, e' a), m a)) ((he.pair he').pair hm)

/-- The members from computed vertices and certificates are primitive recursive. -/
theorem primrec_membersAt {α : Type} [Primcodable α] {C C' : α → PieceCode} {V V' : α → ℕ}
    {K K' : α → SmallCert} (hC : Primrec C) (hC' : Primrec C') (hV : Primrec V)
    (hV' : Primrec V') (hK : Primrec K) (hK' : Primrec K') :
    Primrec fun a => smallMembers (((C a, V a), K a), (C' a, V' a), K' a) :=
  have hn := primrec_smallNumber hC hV
  have hn' := primrec_smallNumber hC' hV'
  primrec_typeChoice (primrec_smallKlein hC hV) (primrec_smallKlein hC' hV')
    (Primrec.beq.comp (primrec_smallBit hC hV hK) (primrec_smallBit hC' hV' hK'))
    (primrec_signsAt hn hn' (const []))
    (primrec_signsAt hn hn' (primrec_smallPlaces hC hV hC' hV'))

/-- The members of pairs of small vertices are primitive recursive. -/
theorem primrec_smallMembers : Primrec smallMembers :=
  primrec_membersAt (α := PairArgs SmallCert SmallCert) (C := fun a => a.1.1.1)
    (C' := fun a => a.2.1.1) (V := fun a => a.1.1.2) (V' := fun a => a.2.1.2)
    (K := fun a => a.1.2) (K' := fun a => a.2.2) (fst.comp (fst.comp fst))
    (fst.comp (fst.comp snd)) (snd.comp (fst.comp fst)) (snd.comp (fst.comp snd)) (snd.comp fst)
    (snd.comp snd)

/-- **The test of the pairs of small vertices.** -/
def smallPair : KindPairTest smallKind smallKind Unit :=
  KindPairTest.ofComputed smallMembers primrec_smallMembers
    fun _ _ _ _ _ _ _ _ _ _ => isMemberList_smallMembers

end LowDimensionalTopology.Refuter
