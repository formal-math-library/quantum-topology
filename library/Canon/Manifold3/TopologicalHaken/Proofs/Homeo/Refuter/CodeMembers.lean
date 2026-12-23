/-
A table of members of two codes of pieces from tests of pairs of vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.Witness.Graph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexTest

/-!
# Certified members of two codes

A test of pairs of vertices whose certificates prove lists of members and filled ends for tested
vertices gives, pair by pair, a test of tables of members, and a passing test is a table of the
two codes.

## Main definitions

* `LowDimensionalTopology.Refuter.IsPairList`, `LowDimensionalTopology.Refuter.IsSoundPairTest`.
* `LowDimensionalTopology.Refuter.tableTest`.

## Main results

* `LowDimensionalTopology.Refuter.isTable_of_tableTest`, `LowDimensionalTopology.Refuter.exists_tableTest`.
* `LowDimensionalTopology.Refuter.primrec_tableTest`.
-/

open LowDimensionalTopology.GraphSystems
open NormalSurfaces.Conjugacy (GenWord)

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology

namespace Refuter

/-- The word maps up to conjugation at the places of a list of members. -/
abbrev LiesList : Type := List (Option (List GenWord))

/-- The pair of vertices has this list of members and fills its unglued ends. -/
structure IsPairList (c c' : PieceCode)
    (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (χ' : listedGroup c'.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1)))
    (m' : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c'.1.toGraphCode.vertex e.1)))
    (v : Fin c.1.toGraphCode.numVertices) (w : Fin c'.1.toGraphCode.numVertices)
    (L : List Member) (o : LiesList) : Prop where
  /-- The list is one of members. -/
  isMemberList : IsMemberList (c.markedVertex χ m v) (c'.markedVertex χ' m' w) L
    fun i => wordLies (o.getD i none)
  /-- The unglued ends are filled. -/
  fillsEnds : FillsEnds (c.markedVertex χ m v) (c'.markedVertex χ' m' w) c.1.gluedEnds

variable {σ μ μ₁ μ₂ : Type}

/-- **A passing certificate proves the list of its pair** on tested sides. -/
def IsSoundPairTest (vertexTest : PieceCode → σ → Bool)
    (pairTest : (SplitSide σ × SplitSide σ) × ℕ × ℕ → (List Member × LiesList) × μ → Bool) :
    Prop :=
  ∀ (S : SplitSide σ × SplitSide σ) χ χ' m m'
    (v : Fin S.1.1.1.1.toGraphCode.numVertices) (w : Fin S.2.1.1.1.toGraphCode.numVertices)
    (L : List Member) (o : LiesList) (q : μ),
    vertexTest S.1.1.1 S.1.2 = true → vertexTest S.2.1.1 S.2.2 = true →
    S.1.1.1.isStandard = true → S.2.1.1.isStandard = true →
    IsCodeParity S.1.1.1 χ → IsCodeParity S.2.1.1 χ' →
    S.1.1.1.1.HasMarks m → S.2.1.1.1.HasMarks m' →
    (∀ u, IsTestedVertex S.1.1.1 χ m u) → (∀ u, IsTestedVertex S.2.1.1 χ' m' u) →
    S.1.1.1.isCusp v = false → S.2.1.1.isCusp w = false →
    pairTest (S, v, w) ((L, o), q) = true → IsPairList S.1.1.1 S.2.1.1 χ χ' m m' v w L o

/-- A table of members, the word maps of their places and a certificate for each pair. -/
abbrev CertifiedTable (μ : Type) : Type := MemberTable × LiesTable × List (List μ)

/-- The word maps of the places of a pair. -/
def pairLies (L : LiesTable) (v w : ℕ) : LiesList := (L.getD v []).getD w []

/-- The test of the entry of a pair. -/
def entryTest
    (pairTest : (SplitSide σ × SplitSide σ) × ℕ × ℕ → (List Member × LiesList) × μ → Bool)
    (S : SplitSide σ × SplitSide σ) (x : CertifiedTable μ) (v w : ℕ) : Bool :=
  ((x.2.2.getD v [])[w]?).elim false fun q =>
    pairTest (S, v, w) (((x.1.getD v []).getD w [], pairLies x.2.1 v w), q)

/-- **The test of a table**: every pair of vertices that are not cusps passes. -/
def tableTest
    (pairTest : (SplitSide σ × SplitSide σ) × ℕ × ℕ → (List Member × LiesList) × μ → Bool)
    (S : SplitSide σ × SplitSide σ) (x : CertifiedTable μ) : Bool :=
  (List.range S.1.1.1.1.toGraphCode.numVertices).all fun v =>
    (List.range S.2.1.1.1.toGraphCode.numVertices).all fun w =>
      S.1.1.1.isCusp v || S.2.1.1.isCusp w || entryTest pairTest S x v w

variable {vertexTest : PieceCode → σ → Bool}
  {pairTest : (SplitSide σ × SplitSide σ) × ℕ × ℕ → (List Member × LiesList) × μ → Bool}
  {S : SplitSide σ × SplitSide σ}

/-- **A passing test gives the table of the two codes.** -/
theorem isTable_of_tableTest (hpair : IsSoundPairTest vertexTest pairTest)
    {x : CertifiedTable μ} (hx : tableTest pairTest S x = true)
    (hs : vertexTest S.1.1.1 S.1.2 = true) (hs' : vertexTest S.2.1.1 S.2.2 = true)
    (hc : S.1.1.1.isStandard = true) (hc' : S.2.1.1.isStandard = true) {χ χ' m m'}
    (hχ : IsCodeParity S.1.1.1 χ) (hχ' : IsCodeParity S.2.1.1 χ')
    (hm : S.1.1.1.1.HasMarks m) (hm' : S.2.1.1.1.HasMarks m')
    (h : ∀ u, IsTestedVertex S.1.1.1 χ m u) (h' : ∀ u, IsTestedVertex S.2.1.1 χ' m' u)
    {K K' : Type} [Group K]
    [Group K'] {D D' : Type} {Γ : GraphGroup K (Fin S.1.1.1.1.toGraphCode.numVertices) D}
    {Γ' : GraphGroup K' (Fin S.2.1.1.1.toGraphCode.numVertices) D'}
    (M : S.1.1.1.1.toGraphCode.Marking Γ) (hV : ∀ v, M.vertexEquiv v = v)
    (M' : S.2.1.1.1.toGraphCode.Marking Γ') (hV' : ∀ v, M'.vertexEquiv v = v)
    (hwf : S.1.1.1.1.isWellFormed = true) (hwf' : S.2.1.1.1.isWellFormed = true) :
    MarkedGraph.IsTable (PieceCode.markedGraph M hV hwf hm χ)
      (PieceCode.markedGraph M' hV' hwf' hm' χ') (PieceCode.endsCode S.1.1.1)
      (PieceCode.endsCode S.2.1.1) x.1 fun v w => wordsLie x.2.1 v w := by
  have key : ∀ (v : Fin S.1.1.1.1.toGraphCode.numVertices)
      (w : Fin S.2.1.1.1.toGraphCode.numVertices),
      S.1.1.1.isCusp v = false → S.2.1.1.isCusp w = false →
      IsPairList S.1.1.1 S.2.1.1 χ χ' m m' v w ((x.1.getD v []).getD w [])
        (pairLies x.2.1 v w) := by
    intro v w hv hw
    simp only [tableTest, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hx
    obtain (h1 | h1) | h1 := hx v v.2 w w.2
    · simp [hv] at h1
    · simp [hw] at h1
    · cases hget : (x.2.2.getD (v : ℕ) [])[(w : ℕ)]? with
      | none =>
        rw [entryTest, hget] at h1
        simp at h1
      | some q =>
        rw [entryTest, hget, Option.elim_some] at h1
        exact hpair S χ χ' m m' v w _ _ q hs hs' hc hc' hχ hχ' hm hm' h h' hv hw h1
  exact PieceCode.isTable M hV M' hV' hwf hm hwf' hm' hc hc' (fun u => (h u).standard)
    (fun u => (h' u).standard) (fun u => (h u).kindData) (fun u => (h' u).kindData)
    (hasCusps_of_isTestedVertex h) (hasCusps_of_isTestedVertex h')
    (fun v w hv hw => (key v w hv hw).isMemberList) fun v w hv hw => (key v w hv hw).fillsEnds

/-- **Tables exist** where every pair has a passing certificate. -/
theorem exists_tableTest
    (h : ∀ v < S.1.1.1.1.toGraphCode.numVertices, ∀ w < S.2.1.1.1.toGraphCode.numVertices,
      S.1.1.1.isCusp v = false → S.2.1.1.isCusp w = false →
        ∃ y, pairTest (S, v, w) y = true) :
    ∃ x, tableTest pairTest S x = true := by
  classical
  let n := S.1.1.1.1.toGraphCode.numVertices
  let n' := S.2.1.1.1.toGraphCode.numVertices
  by_cases hμ : Nonempty μ
  swap
  · refine ⟨([], [], []), ?_⟩
    simp only [tableTest, List.all_eq_true, List.mem_range, Bool.or_eq_true]
    intro v hv w hw
    by_contra hno
    simp only [not_or, Bool.not_eq_true] at hno
    exact hμ ⟨(h v hv w hw hno.1.1 hno.1.2).choose.2⟩
  obtain ⟨q₀⟩ := hμ
  let y : ℕ → ℕ → (List Member × LiesList) × μ := fun v w =>
    if hy : ∃ y, pairTest (S, v, w) y = true then hy.choose else (([], []), q₀)
  refine ⟨((List.range n).map fun v => (List.range n').map fun w => (y v w).1.1,
    (List.range n).map fun v => (List.range n').map fun w => (y v w).1.2,
    (List.range n).map fun v => (List.range n').map fun w => (y v w).2), ?_⟩
  simp only [tableTest, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  intro v hv w hw
  cases hcv : S.1.1.1.isCusp v
  swap
  · exact Or.inl (Or.inl rfl)
  cases hcw : S.2.1.1.isCusp w
  swap
  · exact Or.inl (Or.inr rfl)
  have hy : ∃ y, pairTest (S, v, w) y = true := h v hv w hw hcv hcw
  right
  have hy' : pairTest (S, v, w) (y v w) = true := by
    simp only [y, dif_pos hy]
    exact hy.choose_spec
  simpa [entryTest, pairLies, hv, hw, n, n'] using hy'

section Computability

open Primrec

variable [Primcodable σ] [Primcodable μ] [Primcodable μ₁] [Primcodable μ₂]

/-- A check of pairs of indices below two bounds is primitive recursive. -/
theorem primrec_all_pairs {α : Type} [Primcodable α] {n n' : α → ℕ} {f : (α × ℕ) × ℕ → Bool}
    (hn : Primrec n) (hn' : Primrec n') (hf : Primrec f) :
    Primrec fun a => (List.range (n a)).all fun v => (List.range (n' a)).all fun w =>
      f ((a, v), w) :=
  NormalSurfaces.Conjugacy.primrec_all_range hn
    (NormalSurfaces.Conjugacy.primrec_all_range (hn'.comp fst) hf.to₂).to₂

/-- The entry of a pair in a table is found primitive recursively. -/
theorem primrec_entry {α β : Type} [Primcodable α] [Primcodable β] {L : α → List (List β)}
    {v w : α → ℕ} (hL : Primrec L) (hv : Primrec v) (hw : Primrec w) :
    Primrec fun a => ((L a).getD (v a) [])[w a]? :=
  list_getElem?.comp ((list_getD []).comp hL hv) hw

/-- A computed test of an optional entry is primitive recursive. -/
theorem primrec_elimEntry {α β : Type} [Primcodable α] [Primcodable β] {o : α → Option β}
    {f : α → β → Bool} (ho : Primrec o) (hf : Primrec₂ f) :
    Primrec fun a => (o a).elim false (f a) :=
  (Primrec.option_casesOn ho (Primrec.const false) hf).of_eq fun a => by cases o a <;> rfl

/-- The cusps of a computed side are found primitive recursively. -/
theorem primrec_sideCusp {α : Type} [Primcodable α] {S : α → SplitSide σ} {v : α → ℕ}
    (hS : Primrec S) (hv : Primrec v) : Primrec fun a => (S a).1.1.isCusp (v a) :=
  PieceCode.primrec_isCusp.comp ((fst.comp (fst.comp hS))) hv

/-- The vertices of a computed side are counted primitive recursively. -/
theorem primrec_sideVertices {α : Type} [Primcodable α] {S : α → SplitSide σ} (hS : Primrec S) :
    Primrec fun a => (S a).1.1.1.toGraphCode.numVertices :=
  (list_length.comp (fst.comp (MarkedCode.primrec_toGraphCode.comp
    (fst.comp (fst.comp (fst.comp hS)))))).of_eq fun _ => rfl

/-- The test of an entry in computed data is primitive recursive. -/
theorem primrec_entryTest {α : Type} [Primcodable α]
    (ht : Primrec₂ pairTest) {S : α → SplitSide σ × SplitSide σ}
    {x : α → CertifiedTable μ} {v w : α → ℕ} (hS : Primrec S) (hx : Primrec x)
    (hv : Primrec v) (hw : Primrec w) :
    Primrec fun a => entryTest pairTest (S a) (x a) (v a) (w a) := by
  have hk : Primrec fun a => ((x a).1.getD (v a) []).getD (w a) [] :=
    (list_getD []).comp ((list_getD []).comp (fst.comp hx) hv) hw
  have hargs : Primrec fun a => (S a, v a, w a) := hS.pair (hv.pair hw)
  have hl : Primrec fun a => pairLies (x a).2.1 (v a) (w a) :=
    (list_getD []).comp ((list_getD []).comp (fst.comp (snd.comp hx)) hv) hw
  exact primrec_elimEntry (primrec_entry (snd.comp (snd.comp hx)) hv hw)
    (ht.comp (hargs.comp fst) (((hk.comp fst).pair (hl.comp fst)).pair snd)).to₂

/-- **The test of a table is primitive recursive.** -/
theorem primrec_tableTest (ht : Primrec₂ pairTest) : Primrec₂ (tableTest pairTest) := by
  let α := (SplitSide σ × SplitSide σ) × CertifiedTable μ
  let β := (α × ℕ) × ℕ
  have hS : Primrec fun z : β => z.1.1.1 := fst.comp (fst.comp fst)
  have hx : Primrec fun z : β => z.1.1.2 := snd.comp (fst.comp fst)
  have hv : Primrec fun z : β => z.1.2 := snd.comp fst
  have hcusp : Primrec fun z : β => z.1.1.1.1.1.1.isCusp z.1.2 :=
    primrec_sideCusp (α := β) (S := fun z => z.1.1.1.1) (v := fun z => z.1.2) (fst.comp hS) hv
  have hcusp' : Primrec fun z : β => z.1.1.1.2.1.1.isCusp z.2 :=
    primrec_sideCusp (α := β) (S := fun z => z.1.1.1.2) (v := fun z => z.2) (snd.comp hS) snd
  have hentry : Primrec fun z : β => entryTest pairTest z.1.1.1 z.1.1.2 z.1.2 z.2 :=
    primrec_entryTest (α := β) ht hS hx hv snd
  have hor : Primrec fun z : β => z.1.1.1.1.1.1.isCusp z.1.2 || z.1.1.1.2.1.1.isCusp z.2 ||
      entryTest pairTest z.1.1.1 z.1.1.2 z.1.2 z.2 :=
    Primrec.or.comp (Primrec.or.comp hcusp hcusp') hentry
  exact primrec_all_pairs (α := α)
    (n := fun a => a.1.1.1.1.1.toGraphCode.numVertices)
    (n' := fun a => a.1.2.1.1.1.toGraphCode.numVertices)
    (f := fun z => z.1.1.1.1.1.1.isCusp z.1.2 || z.1.1.1.2.1.1.isCusp z.2 ||
      entryTest pairTest z.1.1.1 z.1.1.2 z.1.2 z.2)
    (primrec_sideVertices (α := α) (S := fun a => a.1.1) (fst.comp fst))
    (primrec_sideVertices (α := α) (S := fun a => a.1.2) (snd.comp fst)) hor

end Computability

end Refuter

end LowDimensionalTopology
