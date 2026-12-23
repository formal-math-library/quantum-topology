/-
Every piece has a certificate of a kind.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.IBundle.Structure
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Peripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.ClosedKinds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexTest

/-!
# The kinds cover the pieces

A code with tested vertices whose group is the mirror group of a piece, the mirrors odd, is
certified as presenting the piece.  Without sides the mirror group is the fundamental group, so a
closed code of this group gives a certificate of a closed special piece.  Hence the kinds cover
all pieces, given what each asks: interval bundles for a boundary group of finite index, closed
codes or split codes for the other closed pieces, split codes for the others.

## Main results

* `LowDimensionalTopology.Refuter.exists_sideTest`, `LowDimensionalTopology.Refuter.exists_closedKindTest`.
* `LowDimensionalTopology.Refuter.exists_tested_code`: a modelled code of the mirror group is tested.
* `LowDimensionalTopology.Refuter.exists_cover`.
-/

open LowDimensionalTopology.ListedGroup LowDimensionalTopology.GraphSystems
open Manifold3 (tetrahedraSpace)

noncomputable section

-- The types of certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {x : PieceInput}

/-- A piece has a base label with walks to all. -/
theorem exists_pieceTree (hx : IsPiece x) :
    ∃ (a : ℕ) (P : List (List ℕ)), treeTest x.1 a P = true := by
  have := hx.pathConnectedSpace
  obtain ⟨p⟩ := hx.connectedSpace.toNonempty
  obtain ⟨m, hm, a, ha, hv⟩ : ∃ m ∈ x.1.2, ∃ a ∈ m, a ≤ x.1.1 := by
    obtain ⟨m, hm, hp⟩ := Set.mem_iUnion₂.1 p.2
    obtain ⟨hlen, -, hle⟩ := hx.isTetrahedronList m hm
    obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := m) (by omega)
    exact ⟨m, hm, a, ha, (hle a ha).2⟩
  exact ⟨a, exists_treeTest ⟨hv, hv, m, hm, ha, ha⟩⟩

/-- **Without sides the mirror group is the fundamental group.** -/
theorem nonempty_pieceGroup_mulEquiv (hx : IsPiece x) (hs : sideList x.1 = []) {a : ℕ}
    {P : List (List ℕ)} (h : treeTest x.1 a P = true) (z : x.space) :
    Nonempty (pieceGroup x P ≃* FundamentalGroup x.space z) := by
  have := hx.pathConnectedSpace
  have hno : ∀ v, ¬ SameMember (x.1.1, sideList x.1) v v := fun v ⟨_, _, m, hm, _⟩ =>
    List.not_mem_nil (hs ▸ hm)
  obtain ⟨e, -⟩ := exists_mirrorEquiv h (fun m hm => exists_superset_of_mem_sideList hm)
    (fun j : Empty => j.elim) (fun j => j.elim) fun v hv => absurd hv (hno v)
  let H : Empty → Subgroup (listedGroup (listPresentation x.1 P)) :=
    fun j => walkSubgroup x.1 P (sideList x.1) j.elim
  have hbase : Function.Bijective (MirrorGroup.incl H) := by
    refine ⟨MirrorGroup.injective_incl H, fun g => ⟨MirrorGroup.toBase H g, ?_⟩⟩
    induction g using MirrorGroup.induction_left with
    | one => simp
    | incl_mul g y hy => rw [map_mul, map_mul, MirrorGroup.toBase_incl, hy]
    | mirror_mul j => exact j.elim
  exact ⟨(e.trans (MulEquiv.ofBijective _ hbase).symm).trans
    ((loopEquiv h (treeTest_iff.1 h).2.1).symm.trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ z))⟩

/-- **A closed code of the group of a piece without sides is a certificate.** -/
theorem exists_closedKindTest (hx : IsPiece x) (hs : sideList x.1 = []) {z : x.space}
    {c : ClosedCode} (hc : isClosedCode c = true)
    (hiso : Nonempty (listedGroup (closedPresentation c) ≃* FundamentalGroup x.space z)) :
    ∃ t, closedKindTest x t = true := by
  obtain ⟨a, P, hP⟩ := exists_pieceTree hx
  obtain ⟨f⟩ := nonempty_pieceGroup_mulEquiv hx hs hP z
  obtain ⟨g⟩ := hiso
  obtain ⟨i, hi, -⟩ := exists_isoTest (f.trans g.symm)
  exact ⟨(c, (a, P), i), by simp [closedKindTest, hs, hc, hP, hi]⟩

variable {σ : Type} {vertexTest : PieceCode → σ → Bool}

/-- **A tested code of the mirror group of a piece is a certificate of a split piece.** -/
theorem exists_sideTest {a : ℕ} {P : List (List ℕ)} (hP : treeTest x.1 a P = true) {C : PieceCode}
    (hC : C.isStandard = true) {χ : listedGroup C.1.toGraphCode.presentation →*
      Multiplicative (ZMod 2)} (hχ : IsCodeParity C χ)
    (e : pieceGroup x P ≃* listedGroup C.1.toGraphCode.presentation)
    (he : IsMirrorParity x P (χ.comp e.toMonoidHom)) {κ : σ} (hκ : vertexTest C κ = true) :
    ∃ s, sideTest vertexTest x s = true := by
  obtain ⟨t, ht, -⟩ := exists_presentedTest hP hχ e he
  exact ⟨((C, t), κ), by simp [sideTest, hC, ht, hκ]⟩

/-- A tested code of the fundamental group with trivial parity is a certificate for a piece
without sides. -/
theorem exists_sideTest_closed (hx : IsPiece x) (hs : sideList x.1 = []) {z : x.space}
    {C : PieceCode} (hC : C.isStandard = true) (hχ : IsCodeParity C 1)
    (Ψ : listedGroup C.1.toGraphCode.presentation ≃* FundamentalGroup x.space z) {κ : σ}
    (hκ : vertexTest C κ = true) : ∃ s, sideTest vertexTest x s = true := by
  obtain ⟨a, P, hP⟩ := exists_pieceTree hx
  obtain ⟨f⟩ := nonempty_pieceGroup_mulEquiv hx hs hP z
  refine exists_sideTest hP hC hχ (f.trans Ψ.symm) (fun k hk => ?_) hκ
  rw [MonoidHom.one_comp, MonoidHom.one_apply, getD_mirrorBits (by simpa [piecePresentation,
    mirrorPresentation] using hk), decide_eq_false (p := SameMember _ _ _) fun ⟨_, _, m, hm, _⟩ =>
      List.not_mem_nil (hs ▸ hm), Bool.and_false]
  rfl

/-- **A modelled code of the mirror group is tested**, when each of its vertices passes the test
of its kind: this is what is asked of bordered split pieces. -/
theorem exists_tested_code {τ : Type} [Primcodable τ] (T : KindTest τ) {O : Type} [Group O]
    {X : Type} [MulAction O X] {G : SimpleGraph X} {χ : O →* Multiplicative (ZMod 2)}
    {M : ∀ y, VertexModel G χ y} {small klein : Set X} {a : ℕ} {P : List (List ℕ)}
    (hP : treeTest x.1 a P = true) (e : pieceGroup x P ≃* O)
    (he : IsMirrorParity x P (χ.comp e.toMonoidHom)) {c : PieceCode}
    {χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
    {m : ∀ i : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex i.1))}
    {Ψ : listedGroup c.1.toGraphCode.presentation ≃* O}
    {pos : Fin c.1.toGraphCode.numVertices → X} (h : IsModelledCode M small klein c χc m Ψ pos)
    (hkind : ∀ v : Fin c.1.toGraphCode.numVertices, ∃ κ, T.test c v κ = true) :
    ∃ (a : ℕ) (P : List (List ℕ)) (C : PieceCode)
      (χ' : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (e' : pieceGroup x P ≃* listedGroup C.1.toGraphCode.presentation) (κ : List τ),
      treeTest x.1 a P = true ∧ C.isStandard = true ∧ IsCodeParity C χ' ∧
      IsMirrorParity x P (χ'.comp e'.toMonoidHom) ∧ T.vertexTest C κ = true := by
  choose κ hκ using hkind
  refine ⟨a, P, c, χc, e.trans Ψ.symm, List.ofFn κ, hP, h.isStandard, h.isCodeParity,
    fun k hk => ?_, ?_⟩
  · rw [← he k hk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      ← h.parity_eq, Ψ.apply_symm_apply]
    rfl
  · simp only [KindTest.vertexTest, List.all_eq_true, List.mem_range]
    intro v hv
    rw [List.getElem?_ofFn, dif_pos hv]
    exact hκ ⟨v, hv⟩

/-- **The kinds cover the pieces.**  The inputs are, in turn, the kind of interval bundles, the
closed dispatcher and the codes of bordered split pieces. -/
theorem exists_cover {β : Type} {bundleTest : PieceInput → β → Bool}
    (hbundle : ∀ x, IsPiece x → IBundle.HasFiniteIndexBoundary x.space →
      ∃ b, bundleTest x b = true)
    (hclosed : ∀ x, IsPiece x → sideList x.1 = [] → ∀ z : x.space,
      (∃ c, isClosedCode c = true ∧
        Nonempty (listedGroup (closedPresentation c) ≃* FundamentalGroup x.space z)) ∨
      ∃ (C : PieceCode) (κ : σ), C.isStandard = true ∧ IsCodeParity C 1 ∧
        Nonempty (listedGroup C.1.toGraphCode.presentation ≃* FundamentalGroup x.space z) ∧
        vertexTest C κ = true)
    (hsplit : ∀ x, IsPiece x → sideList x.1 ≠ [] → ¬ IBundle.HasFiniteIndexBoundary x.space →
      ∃ (a : ℕ) (P : List (List ℕ)) (C : PieceCode)
        (χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
        (e : pieceGroup x P ≃* listedGroup C.1.toGraphCode.presentation) (κ : σ),
        treeTest x.1 a P = true ∧ C.isStandard = true ∧ IsCodeParity C χ ∧
        IsMirrorParity x P (χ.comp e.toMonoidHom) ∧ vertexTest C κ = true)
    (x : PieceInput) (hx : IsPiece x) :
    (∃ s, closedKindTest x s = true) ∨ (∃ b, bundleTest x b = true) ∨
      ∃ s, sideTest vertexTest x s = true := by
  by_cases hfin : IBundle.HasFiniteIndexBoundary x.space
  · exact .inr (.inl (hbundle x hx hfin))
  by_cases hs : sideList x.1 = []
  · obtain ⟨z⟩ := hx.connectedSpace.toNonempty
    rcases hclosed x hx hs z with ⟨c, hc, hiso⟩ | ⟨C, κ, hC, hχ, ⟨Ψ⟩, hκ⟩
    · exact .inl (exists_closedKindTest hx hs hc hiso)
    · exact .inr (.inr (exists_sideTest_closed hx hs hC hχ Ψ hκ))
  · obtain ⟨a, P, C, χ, e, κ, hP, hC, hχ, he, hκ⟩ := hsplit x hx hs hfin
    exact .inr (.inr (exists_sideTest hP hC hχ e he hκ))

end LowDimensionalTopology.Refuter
