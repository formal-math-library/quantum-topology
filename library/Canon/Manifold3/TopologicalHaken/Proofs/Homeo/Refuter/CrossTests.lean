/-
Closed special pieces against pieces with sides and against split pieces.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Bridge
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossBundle
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CrossClosed
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.MirrorParity
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexTest

/-!
# Pieces of different kinds

A signed homeomorphism of pieces gives an isomorphism of their mirror groups that keeps the
parities.  So a piece without sides has none to a piece with sides, and a closed special piece
has none to a split piece: its code would be a standard graph without odd elements.  Neither
has a piece whose mirror group has two odd involutions with a product kept up to inversion, as
those of interval bundles do.

## Main results

* `LowDimensionalTopology.Refuter.not_signedHomeo_of_sides`.
* `LowDimensionalTopology.Refuter.not_signedHomeo_closed_split`.
* `LowDimensionalTopology.Refuter.not_signedHomeo_pair_split`.
-/

open LowDimensionalTopology.ListedGroup LowDimensionalTopology.GraphSystems

noncomputable section

-- The types of descriptions and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

variable {x y : PieceInput} {e : Bool}

/-- A signed homeomorphism gives an isomorphism of mirror groups that keeps the parities. -/
theorem exists_parity_equiv (hx : IsPiece x) (hy : IsPiece y) {a b : ℕ} {P Q : List (List ℕ)}
    (ha : treeTest x.1 a P = true) (hb : treeTest y.1 b Q = true)
    {π : pieceGroup x P →* Multiplicative (ZMod 2)} (hπ : IsMirrorParity x P π)
    {π' : pieceGroup y Q →* Multiplicative (ZMod 2)} (hπ' : IsMirrorParity y Q π')
    (h : SignedHomeo x y e) : ∃ Ψ : pieceGroup x P ≃* pieceGroup y Q, ∀ g, π' (Ψ g) = π g :=
  let ⟨Ψ, _, hΨ⟩ := exists_isGoodMap_of_signedHomeo hx hy ha hb hπ hπ' h
  ⟨Ψ, DFunLike.congr_fun hΨ⟩

/-- **A piece without sides has no signed homeomorphism to or from one with sides.** -/
theorem not_signedHomeo_of_sides (hx : IsPiece x) (hy : IsPiece y) {a b : ℕ}
    {P Q : List (List ℕ)} (ha : treeTest x.1 a P = true) (hb : treeTest y.1 b Q = true)
    (hxs : sideList x.1 = []) (hys : sideList y.1 ≠ []) :
    ¬ SignedHomeo x y e ∧ ¬ SignedHomeo y x e := by
  obtain ⟨π, hπ⟩ := exists_isMirrorParity ha
  obtain ⟨π', hπ'⟩ := exists_isMirrorParity hb
  constructor <;> intro h
  · obtain ⟨Ψ, hΨ⟩ := exists_parity_equiv hx hy ha hb hπ hπ' h
    exact hys (sideList_eq_nil_of_parity_equiv hxs hπ hπ' Ψ hΨ)
  · obtain ⟨Ψ, hΨ⟩ := exists_parity_equiv hy hx hb ha hπ' hπ h
    exact hys (sideList_eq_nil_of_parity_equiv hxs hπ hπ' Ψ.symm fun g => by
      rw [← hΨ, MulEquiv.apply_symm_apply])

/-- **A closed special piece has no signed homeomorphism to or from a split piece.** -/
theorem not_signedHomeo_closed_split {τ : Type} [Primcodable τ] (T : KindTest τ)
    {s : ClosedCert} {t : SplitSide (List τ)} (hx : IsPiece x) (hy : IsPiece y)
    (hs : closedKindTest x s = true) (ht : sideTest T.vertexTest y t = true) :
    ¬ SignedHomeo x y e ∧ ¬ SignedHomeo y x e := by
  obtain ⟨⟨C, t⟩, κs⟩ := t
  obtain ⟨d, ⟨a, P⟩, i⟩ := s
  simp only [closedKindTest, Bool.and_eq_true, decide_eq_true_eq] at hs
  simp only [sideTest, Bool.and_eq_true] at ht
  obtain ⟨⟨⟨hxs, hd⟩, htree⟩, hi⟩ := hs
  obtain ⟨⟨hc, hpres⟩, hvt⟩ := ht
  obtain ⟨ex, -⟩ := exists_mulEquiv_of_isoTest hi
  obtain ⟨χ, hχ⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hc).2.1
  obtain ⟨htree', ey, -, hey⟩ := exists_of_presentedTest hpres hχ
  have hπ' : IsMirrorParity y t.1.2 (χ.comp ey.toMonoidHom) := hey
  obtain ⟨π, hπ⟩ := exists_isMirrorParity htree
  have key : ∀ Ψ : pieceGroup x P ≃* pieceGroup y t.1.2,
      (∀ g, χ (ey (Ψ g)) = π g) → False := by
    intro Ψ hΨ
    have hχ1 : χ = 1 := MonoidHom.ext fun g => by
      obtain ⟨g, rfl⟩ := (Ψ.trans ey).surjective g
      rw [MulEquiv.trans_apply, hΨ, parity_eq_one_of_no_sides hxs hπ]
      rfl
    obtain ⟨m, hm, hv⟩ := T.exists_marks hy hc hpres hχ hvt
    obtain ⟨Γ, M, Φ, -, -, -, hstd⟩ := PieceCode.exists_isStandardGraph hc hm
      (fun v => (hv v).standard) fun v => (hv v).kindData
    refine hstd.false_of_closedCode (by rw [hχ1]; rfl) hd
      (ex.symm.trans ((Ψ.trans ey).trans Φ)) fun hD w _ _ A hn hcomm => ?_
    obtain ⟨v, rfl⟩ := M.vertexEquiv.surjective w
    have hnoGlue : C.1.2 = [] := by
      by_contra hne
      exact hD.elim (⟨0, by simpa [GraphCode.numEdges, MarkedCode.toGraphCode] using
        List.length_pos_iff.2 hne⟩, true)
    have hbot := (hv v).closedVertex
      (fun k _ => by simp [MarkedCode.gluedEnds, MarkedCode.glues, hnoGlue])
      (MonoidHom.ext fun g => by rw [hχ1]; rfl) (A.comap (M.grpEquiv v).toMonoidHom)
      (fun b hb g => by simpa using hn _ hb (M.grpEquiv v g))
      (fun b hb b' hb' => (M.grpEquiv v).injective (by simpa using (hcomm _ hb _ hb').eq))
    refine (Subgroup.eq_bot_iff_forall A).2 fun z hz => ?_
    obtain ⟨z, rfl⟩ := (M.grpEquiv v).surjective z
    rw [(Subgroup.eq_bot_iff_forall _).1 hbot z hz, map_one]
  constructor <;> intro h
  · obtain ⟨Ψ, hΨ⟩ := exists_parity_equiv hx hy htree htree' hπ hπ' h
    exact key Ψ fun g => hΨ g
  · obtain ⟨Ψ, hΨ⟩ := exists_parity_equiv hy hx htree' htree hπ' hπ h
    exact key Ψ.symm fun g => by
      have := hΨ (Ψ.symm g)
      rw [MulEquiv.apply_symm_apply] at this
      exact this.symm

/-- **A piece with an inverted pair of odd involutions has no signed homeomorphism to or from a
split piece**, when tested vertices without glued ends have no such pair. -/
theorem not_signedHomeo_pair_split {τ : Type} [Primcodable τ] (T : KindTest τ)
    (hinv : ∀ (C : PieceCode) χ m v, IsTestedVertex C χ m v →
      (∀ k ∈ (C.markedVertex χ m v).ends, k ∉ C.1.gluedEnds) → ∀ r r',
        r * r = 1 → (C.markedVertex χ m v).parity r ≠ 1 →
        r' * r' = 1 → (C.markedVertex χ m v).parity r' ≠ 1 →
        (∀ g, g * (r * r') * g⁻¹ = r * r' ∨ g * (r * r') * g⁻¹ = (r * r')⁻¹) → r = r')
    {a : ℕ} {P : List (List ℕ)} (hx : IsPiece x) (hy : IsPiece y)
    (ha : treeTest x.1 a P = true) {π : pieceGroup x P →* Multiplicative (ZMod 2)}
    (hπ : IsMirrorParity x P π) {r r' : pieceGroup x P} (hr : r * r = 1) (hodd : π r ≠ 1)
    (hr' : r' * r' = 1) (hodd' : π r' ≠ 1) (hne : r ≠ r')
    (hpair : ∀ g, g * (r * r') * g⁻¹ = r * r' ∨ g * (r * r') * g⁻¹ = (r * r')⁻¹)
    {t : SplitSide (List τ)} (ht : sideTest T.vertexTest y t = true) :
    ¬ SignedHomeo x y e ∧ ¬ SignedHomeo y x e := by
  obtain ⟨⟨C, t⟩, κs⟩ := t
  simp only [sideTest, Bool.and_eq_true] at ht
  obtain ⟨⟨hc, hpres⟩, hvt⟩ := ht
  obtain ⟨χ, hχ⟩ := PieceCode.exists_parityHom (PieceCode.isStandard_iff.1 hc).2.1
  obtain ⟨htree', ey, -, hey⟩ := exists_of_presentedTest hpres hχ
  have hπ' : IsMirrorParity y t.1.2 (χ.comp ey.toMonoidHom) := hey
  have key : ∀ Ψ : pieceGroup x P ≃* pieceGroup y t.1.2,
      (∀ g, χ (ey (Ψ g)) = π g) → False := by
    intro Ψ hΨ
    obtain ⟨m, hm, hv⟩ := T.exists_marks hy hc hpres hχ hvt
    obtain ⟨Γ, M, Φ, -, -, -, hstd⟩ := PieceCode.exists_isStandardGraph hc hm
      (fun v => (hv v).standard) fun v => (hv v).kindData
    let F := (Ψ.trans ey).trans Φ
    have hpar : ∀ g, χ.comp Φ.symm.toMonoidHom (F g) = π g := fun g => by simp [F, hΨ]
    refine hne (F.injective (hstd.eq_of_normalized_pair (by rw [← map_mul, hr, map_one])
      (by rwa [hpar]) (by rw [← map_mul, hr', map_one]) (by rwa [hpar]) (fun g => ?_)
      fun hD w _ z z' hz hzo hz' hzo' hzz => ?_))
    · obtain ⟨g, rfl⟩ := F.surjective g
      simpa only [← map_mul, ← map_inv, F.injective.eq_iff] using hpair g
    · obtain ⟨v, rfl⟩ := M.vertexEquiv.surjective w
      have hnoGlue : C.1.2 = [] := by
        by_contra hne
        exact hD.elim (⟨0, by simpa [GraphCode.numEdges, MarkedCode.toGraphCode] using
          List.length_pos_iff.2 hne⟩, true)
      obtain ⟨z, rfl⟩ := (M.grpEquiv v).surjective z
      obtain ⟨z', rfl⟩ := (M.grpEquiv v).surjective z'
      rw [PieceCode.graphVertex_apply, MarkedVertex.parity_map] at hzo hzo'
      refine congrArg _ (hinv C χ m v (hv v)
        (fun k _ => by simp [MarkedCode.gluedEnds, MarkedCode.glues, hnoGlue]) z z'
        ((M.grpEquiv v).injective (by rw [map_mul, hz, map_one])) hzo
        ((M.grpEquiv v).injective (by rw [map_mul, hz', map_one])) hzo' fun g => ?_)
      simpa only [← map_mul, ← map_inv, (M.grpEquiv v).injective.eq_iff] using hzz (M.grpEquiv v g)
  constructor <;> intro h
  · obtain ⟨Ψ, hΨ⟩ := exists_parity_equiv hx hy ha htree' hπ hπ' h
    exact key Ψ fun g => hΨ g
  · obtain ⟨Ψ, hΨ⟩ := exists_parity_equiv hy hx htree' ha hπ' hπ h
    exact key Ψ.symm fun g => by
      have := hΨ (Ψ.symm g)
      rw [MulEquiv.apply_symm_apply] at this
      exact this.symm

end LowDimensionalTopology.Refuter
