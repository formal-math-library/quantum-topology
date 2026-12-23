/-
The isomorphisms in one choice are good for the question together.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.Reflection
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.ChoiceSign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.GoodTransfer

/-!
# One choice is good as a whole

An odd involution of the group of a rigid graph fixes a vertex of its tree, as none inverts an
edge, and there it is conjugate to a reflection of the vertex.  So when every reflection of a
vertex is decided and those with surface groups have inner places or mirror ends, two isomorphisms
in one choice are good for a question on pieces that the graphs present together.

## Main results

* `LowDimensionalTopology.Refuter.exists_fixed_vertex`, `LowDimensionalTopology.Refuter.isGoodMap_of_inChoice`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.GraphGroup LowDimensionalTopology.BoundarySign
open LowDimensionalTopology.ListedGroup Computability

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {K K' : Type} [Group K] [Group K'] {n n' : ℕ} {D D' : Type}
  {Γ : GraphGroup K (Fin n) D} {Γ' : GraphGroup K' (Fin n') D'}
  {G : Fin n → Type} {G' : Fin n' → Type} [∀ v, Group (G v)] [∀ v, Group (G' v)]

/-- An involution of the group fixes a vertex of the tree. -/
theorem exists_fixed_vertex {r : Γ.Group} (hr : r * r = 1) :
    ∃ y : Γ.Vertex, r • y = y := by
  rcases exists_fixed_or_inverted Γ.isTree_tree
    ⟨fun y => r • y, fun h => Γ.tree_adj_smul r h⟩
    (fun y => show r • r • y = y by rw [← mul_smul, hr, one_smul]) with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨y, hy⟩
  · exact absurd (show r • r • y = y by rw [← mul_smul, hr, one_smul])
      (Γ.smul_ne_of_adj r (hy : Γ.tree.Adj y (r • y)) rfl)

variable {X : MarkedGraph Γ G} {X' : MarkedGraph Γ' G'} {T T' : EndsCode} {table : MemberTable}
  {lies : ∀ v w, ℕ → G v ≃* G' w → Prop}

/-- An odd involution is a conjugate of an odd involution of a vertex. -/
theorem exists_vertex_reflection {χ : Γ.Group →* Multiplicative (ZMod 2)}
    (hpar : ∀ v y, χ (Γ.vert v (X.equiv v y)) = (X.vertex v).parity y) {r : Γ.Group}
    (hr : χ r = Multiplicative.ofAdd 1) (hr2 : r * r = 1) :
    ∃ (v : Fin n) (Y : Γ.Group) (m : G v), r = Y * Γ.vert v (X.equiv v m) * Y⁻¹ ∧
      (X.vertex v).parity m = Multiplicative.ofAdd 1 ∧ m * m = 1 := by
  obtain ⟨⟨v, Y⟩, hY⟩ := exists_fixed_vertex hr2
  induction Y using QuotientGroup.induction_on with | H Y =>
  obtain ⟨a, ha⟩ := Splitting.smul_eq_iff.1 hY
  obtain ⟨m, rfl⟩ := (X.equiv v).surjective a
  refine ⟨v, Y, m, ha, ?_, ?_⟩
  · rw [← hpar, ← hr, ha, map_mul, map_mul, map_inv, mul_comm (χ Y), mul_inv_cancel_right]
  · apply (X.equiv v).injective
    apply Γ.vert_injective v
    rw [map_mul, map_mul, map_one, map_one]
    have h : Y⁻¹ * (r * r) * Y = 1 := by rw [hr2, mul_one, inv_mul_cancel]
    rw [ha] at h
    simpa [mul_assoc] using h

/-- **Two isomorphisms in one choice are good together.** -/
theorem isGoodMap_of_inChoice (hX : X.HasNumbers T)
    (htable : MarkedGraph.IsTable X X' T T' table lies) {c : Choice}
    (hc : c ∈ choices T T' table) {I J : GraphGroup.Iso Γ Γ'}
    (hI : MarkedGraph.InChoice X X' T table lies c I)
    (hJ : MarkedGraph.InChoice X X' T table lies c J)
    {e e' : Γ.Group ≃* Γ'.Group} {x x' : Fin n → Γ'.Group}
    (hx : ∀ v a, e (Γ.vert v a) = x v * Γ'.vert _ (I.grpEquiv v a) * (x v)⁻¹)
    (hxd : ∀ d, e (Γ.dart d) = x (Γ.src d) * I.dartValue d * (x (Γ.tgt d))⁻¹)
    (hx' : ∀ v a, e' (Γ.vert v a) = x' v * Γ'.vert _ (J.grpEquiv v a) * (x' v)⁻¹)
    (hxd' : ∀ d, e' (Γ.dart d) = x' (Γ.src d) * J.dartValue d * (x' (Γ.tgt d))⁻¹)
    {χ : Γ.Group →* Multiplicative (ZMod 2)} {χ' : Γ'.Group →* Multiplicative (ZMod 2)}
    {small : Set (Fin n)} {t : Fin n → K} (hrig : Splitting.IsRigidGraph Γ χ.ker small t)
    (hpar : ∀ v y, χ (Γ.vert v (X.equiv v y)) = (X.vertex v).parity y)
    (heven : ∀ d, IsEvenEnd (X.vertex (Γ.src d)).parity ((X.vertex _).mark (X.num d)))
    (habs : ∀ v : Fin n, (v : ℕ) ∈ T.2.1 → v ∈ small)
    (hmirrors : ∀ v (m : G v), (X.vertex v).parity m = Multiplicative.ofAdd 1 → m * m = 1 →
      IsDecidedMirror X T v m)
    (hfix : ∀ g, 0 < g → ∀ v (m : G v), (X.vertex v).parity m = Multiplicative.ofAdd 1 →
      m * m = 1 → Nonempty (↥(Subgroup.centralizer {m} ⊓ (X.vertex v).parity.ker) ≃*
        PresentedGroup {Port.SurfaceWord.orientableWord g}) →
      InnerPlace X X' T table lies c v ∨ IsMirrorEnd X T v m)
    {p : (PieceInput × PieceInput) × Bool} {P Q : List (List ℕ)} {a a' : ℕ}
    (hP : IsPiece p.1.1) (hQ : IsPiece p.1.2) (ht : treeTest p.1.1.1 a P = true)
    (ht' : treeTest p.1.2.1 a' Q = true) (E : pieceGroup p.1.1 P ≃* Γ.Group)
    (E' : pieceGroup p.1.2 Q ≃* Γ'.Group) (hπ : IsMirrorParity p.1.1 P (χ.comp E.toMonoidHom))
    (hπ' : IsMirrorParity p.1.2 Q (χ'.comp E'.toMonoidHom))
    (he : IsGoodMap p P Q (E'.symm.toMonoidHom.comp (e.toMonoidHom.comp E.toMonoidHom))) :
    IsGoodMap p P Q (E'.symm.toMonoidHom.comp (e'.toMonoidHom.comp E.toMonoidHom)) := by
  refine isGoodMap_of_cupPairing hP hQ ht ht' E E' hπ hπ' (φ := e') (ψ := e) (fun r hr hr2 => ?_)
    ?_ he
  · obtain ⟨v, Y, m, rfl, hodd, hm2⟩ := exists_vertex_reflection hpar hr hr2
    have h := isConj_of_inChoice hX htable hc hI hJ e e' x x' hx hx' (hmirrors v m hodd hm2)
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    exact ((isConj_iff.2 ⟨_, rfl⟩ : IsConj _ (e' Y * _ * (e' Y)⁻¹)).symm.trans h.symm).trans
      (isConj_iff.2 ⟨_, rfl⟩)
  · intro r r' z z' hr hr2 hr' hr'2 hz hz' b b' hb hb' g eC Tet U s hbd l hl f₁ f₂
    obtain ⟨y, hy⟩ := exists_fixed_vertex hr2
    exact cupPairing_eq_of_inChoice hX htable hc hJ hI e' e x' x hx' hx hrig hpar heven habs hxd'
      hxd hr hr2 hy hr' hr'2 hz hz' b b' hb hb' eC (hfix g) hbd hl f₁ f₂

end LowDimensionalTopology.Refuter
