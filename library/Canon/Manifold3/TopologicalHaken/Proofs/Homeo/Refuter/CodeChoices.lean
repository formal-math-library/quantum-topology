/-
Choices of isomorphisms of the groups of two codes of pieces.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeTable
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Transfer

/-!
# Choices of isomorphisms of codes

An isomorphism of the groups of two standard codes that keeps the parity comes, up to one
conjugation, from an isomorphism of their graphs, and that isomorphism lies in a choice with a
solvable system.

## Main results

* `LowDimensionalTopology.PieceCode.exists_choice_of_mulEquiv`.
-/

open Computability Computability.IntegerSystem LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter

noncomputable section

namespace LowDimensionalTopology.PieceCode

variable {c c' : PieceCode}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {χ' : listedGroup c'.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {m' : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c'.1.toGraphCode.vertex e.1))}
  {K K' : Type} [Group K] [Group K'] {D D' : Type}
  {Γ : GraphGroup K (Fin c.1.toGraphCode.numVertices) D}
  {Γ' : GraphGroup K' (Fin c'.1.toGraphCode.numVertices) D'}
  (M : c.1.toGraphCode.Marking Γ) (hV : ∀ v, M.vertexEquiv v = v)
  (M' : c'.1.toGraphCode.Marking Γ') (hV' : ∀ v, M'.vertexEquiv v = v)
  (hwf : c.1.isWellFormed = true) (hm : c.1.HasMarks m)
  (hwf' : c'.1.isWellFormed = true) (hm' : c'.1.HasMarks m')

/-- A numbered vertex of the code in the graph. -/
theorem apply_incl (Φ : listedGroup c.1.toGraphCode.presentation ≃* Γ.Group)
    (hΦ : ∀ v x, Φ (c.1.toGraphCode.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x))
    (v : Fin c.1.toGraphCode.numVertices) (y : listedGroup (c.1.toGraphCode.vertex v)) :
    Φ (c.1.toGraphCode.incl v y) = Γ.vert v (vertexGroupEquiv M hV v y) := by
  rw [hΦ]
  exact GraphGroup.vert_congr (hV v) rfl

/-- The parity of a numbered vertex in the graph. -/
theorem parity_vertexGroupEquiv (Φ : listedGroup c.1.toGraphCode.presentation ≃* Γ.Group)
    (hΦ : ∀ v x, Φ (c.1.toGraphCode.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x))
    {X : ∀ v, MarkedVertex ↥(Γ.grp v)} {small : Set (Fin c.1.toGraphCode.numVertices)}
    {endOf : D → ℕ} (h : IsStandardGraph Γ (χ.comp Φ.symm.toMonoidHom) X small endOf)
    (v : Fin c.1.toGraphCode.numVertices) (y : listedGroup (c.1.toGraphCode.vertex v)) :
    (X v).parity (vertexGroupEquiv M hV v y) = (c.markedVertex χ m v).parity y := by
  rw [← h.parity_eq, ← apply_incl M hV Φ hΦ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rfl

/-- **An isomorphism of the groups of two codes that keeps the parity lies, up to a conjugation,
in a choice with a solvable system.** -/
theorem exists_choice_of_mulEquiv (hc : c.isStandard = true) (hc' : c'.isStandard = true)
    (hv : ∀ v, IsStandardVertex (c.gluedVertex χ m v) (c.isSmall v = true))
    (hv' : ∀ v, IsStandardVertex (c'.gluedVertex χ' m' v) (c'.isSmall v = true))
    (hk : ∀ v, c.HasKindData m v) (hk' : ∀ v, c'.HasKindData m' v)
    {table : MemberTable}
    {lies : ∀ (v : Fin c.1.toGraphCode.numVertices) (w : Fin c'.1.toGraphCode.numVertices),
      ℕ → listedGroup (c.1.toGraphCode.vertex v) ≃* listedGroup (c'.1.toGraphCode.vertex w) → Prop}
    (htable : MarkedGraph.IsTable (markedGraph M hV hwf hm χ) (markedGraph M' hV' hwf' hm' χ')
      (endsCode c) (endsCode c') table lies)
    (Φ : listedGroup c.1.toGraphCode.presentation ≃* Γ.Group)
    (hΦ : ∀ v x, Φ (c.1.toGraphCode.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x))
    (Φ' : listedGroup c'.1.toGraphCode.presentation ≃* Γ'.Group)
    (hΦ' : ∀ v x, Φ' (c'.1.toGraphCode.incl v x) = Γ'.vert (M'.vertexEquiv v) (M'.grpEquiv v x))
    (e : listedGroup c.1.toGraphCode.presentation ≃* listedGroup c'.1.toGraphCode.presentation)
    (he : ∀ g, χ' (e g) = χ g) :
    ∃ k ∈ choices (endsCode c) (endsCode c') table,
      IsSolvable (choiceSystem (endsCode c) (endsCode c') table k) ∧
      ∃ (I : GraphGroup.Iso Γ Γ') (x : Fin c.1.toGraphCode.numVertices → Γ'.Group)
        (Ψ : Γ.Group ≃* Γ'.Group) (p : Fin c.1.toGraphCode.numVertices → Γ'.Group),
        MarkedGraph.InChoice (markedGraph M hV hwf hm χ) (markedGraph M' hV' hwf' hm' χ')
          (endsCode c) table lies k I ∧
        (∀ v a, Φ' (e (Φ.symm (Γ.vert v a))) =
          x v * Γ'.vert _ (I.grpEquiv v a) * (x v)⁻¹) ∧
        p Γ.root = 1 ∧
        (∀ v a, Ψ (Γ.vert v a) = p v * Γ'.vert _ (I.grpEquiv v a) * (p v)⁻¹) ∧
        (∀ d, Ψ (Γ.dart d) = p (Γ.src d) * I.dartValue d * (p (Γ.tgt d))⁻¹) ∧
        ∀ g, Ψ g = (x Γ.root)⁻¹ * Φ' (e (Φ.symm g)) * x Γ.root := by
  have hstd := isStandardGraph M hc hm hv hk Φ hΦ
  have hstd' := isStandardGraph M' hc' hm' hv' hk' Φ' hΦ'
  obtain ⟨I, x, Ψ, p, -, hpar, hev, hp, hΨv, hΨd, hΨ⟩ :=
    hstd.exists_iso_of_mulEquiv hstd' ((Φ.symm.trans e).trans Φ') fun g => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        MulEquiv.symm_apply_apply, he]
  obtain ⟨k, hkmem, hsol, hin⟩ := MarkedGraph.exists_choice (hasNumbers M hV hwf hm hc hv)
    (hasNumbers M' hV' hwf' hm' hc' hv') htable I fun v y => by
      show (c'.markedVertex χ' m' _).parity ((vertexGroupEquiv M' hV' _).symm
        (I.grpEquiv v (vertexGroupEquiv M hV v y))) = (c.markedVertex χ m v).parity y
      rw [← parity_vertexGroupEquiv M hV Φ hΦ hstd v y, ← hpar v,
        ← parity_vertexGroupEquiv M' hV' Φ' hΦ' hstd', MulEquiv.apply_symm_apply]
  exact ⟨k, hkmem, hsol, I, x, Ψ, p, hin, hev, hp, hΨv, hΨd, hΨ⟩

end LowDimensionalTopology.PieceCode
