/-
The map of the tree of the doubled cut of a least mirror surface does not fold.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubleValence
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceEdges
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PlaneCount
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceStar

/-!
# No folding

Let the pieces of the doubled cut of a least mirror surface be toral pieces.  Two edges at a
vertex over one edge of the target would have commutative joint stabiliser, so their plane groups
would be equal and the piece would be virtually boundary, with these two planes only; but beside
each region there are two labels.  So the map of the regions is an injective map of trees.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.IsRegionMap.injective`: the map of the regions is
  injective.
-/

noncomputable section

open Set Topology MulAction
open scoped Manifold ContDiff
open Canon (Labelling Piece TwoSidedCut manifoldBoundary)
open Canon.TreeSplitting (NoInversion PreservesAdj)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.TorusUniqueness (IsToralPiece cutSet)

namespace LowDimensionalTopology.Chambers

/-- In a toral piece that is not virtually boundary two planes fixed by one commutative group
are equal. -/
theorem eq_of_commute_of_planes {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (hvb : ¬ NormalSurfaces.TorusUniqueness.IsVirtuallyBoundary X) {x₀ : X}
    {u v : Piece x₀ (manifoldBoundary 3 X)}
    (h : ∀ g k : FundamentalGroup X x₀, g • u = u → k • v = v → Commute g k) : u = v := by
  refine TorusTheorem.eq_of_relIndex_stabilizer_ne_zero hX hvb u v ?_
  suffices hle : stabilizer (FundamentalGroup X x₀) v ≤ stabilizer (FundamentalGroup X x₀) u by
    rw [Subgroup.relIndex_eq_one.2 hle]
    exact one_ne_zero
  intro k hk
  refine mem_stabilizer_iff.2 (TorusTheorem.eq_of_relIndex_stabilizer_ne_zero hX hvb _ _ ?_)
  have he : stabilizer (FundamentalGroup X x₀) (k • u) = stabilizer (FundamentalGroup X x₀) u := by
    ext g
    simp only [mem_stabilizer_iff]
    constructor
    · intro hg
      have hg' : (k⁻¹ * g * k) • u = u := by rw [mul_smul, mul_smul, hg, inv_smul_smul]
      have hc := (h _ k hg' hk).eq
      have e : k⁻¹ * g * k = g := by
        calc k⁻¹ * g * k = k⁻¹ * g * k * k * k⁻¹ := by group
          _ = k * (k⁻¹ * g * k) * k⁻¹ := by rw [hc]
          _ = g := by group
      rwa [e] at hg'

    · intro hg
      rw [← mul_smul, (h g k hg hk).eq, mul_smul, hg]
  rw [he, Subgroup.relIndex_self]
  exact one_ne_zero

variable {X : Type} {M : Type} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {D : Doubling X M} {a₀ : D.seam} {V : Type*} [MulAction (FundamentalGroup M (D.base a₀)) V]
  [MulAction (FundamentalGroup X (a₀ : X)) V] {T : SimpleGraph V} {φ : TreeFlip D a₀ T}
  {hseam : D.seam = manifoldBoundary 3 X}
  {hcopy : ∀ (g : FundamentalGroup X (a₀ : X)) (v : V),
    g • v = FundamentalGroup.map (D.copy false) a₀ g • v}
  {S : MirrorSurface T (φ.fixedSets hseam hcopy)} {C : TwoSidedCut X} {hC : C.surface = S.surface}
  {hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam}
  {f : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ → V}

namespace MirrorSurface.IsRegionMap

variable [PathConnectedSpace X] [CompactSpace X] [T2Space X] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]
  (hf : S.IsRegionMap hC hCs f) (hS : S.IsLeast)
  (hinv : NoInversion (FundamentalGroup M (D.base a₀)) T)
  (hadj : PreservesAdj (FundamentalGroup M (D.base a₀)) T)
  (hcomm : ∀ ⦃a b : V⦄, T.Adj a b → ∀ g k : FundamentalGroup M (D.base a₀),
    g • a = a → g • b = b → k • a = a → k • b = b → Commute g k)
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hpiece : ∀ x ∈ cutSet (D.doubledCut hCs).collar,
    IsToralPiece ↥(piece (D.doubledCut hCs) x) ∧
      manifoldBoundary 3 ↥(piece (D.doubledCut hCs) x) =
        Subtype.val ⁻¹' ((D.doubledCut hCs).collar '' {p | p.2 = 1 ∨ p.2 = -1}) ∧
      Canon.IsPi1Injective (piece (D.doubledCut hCs) x))
include hf hS hinv hadj hcomm hloc hpiece

/-- Two edges at a vertex do not go to one edge. -/
theorem eq_of_apply_eq {u v w : Piece (D.base a₀) (D.doubledCut hCs).surfaceᶜ}
    (hu : ((D.doubledCut hCs).graph (D.base a₀)).Adj v u)
    (hw : ((D.doubledCut hCs).graph (D.base a₀)).Adj v w) (h : f u = f w) : u = w := by
  have hTadj : ∀ {a}, ((D.doubledCut hCs).graph (D.base a₀)).Adj v a → T.Adj (f v) (f a) := by
    intro a ha
    obtain ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ := ((D.doubledCut hCs).graph_adj_iff hloc).1 ha
    · exact h1 ▸ h2 ▸ hf.adj hS hadj e
    · exact h1 ▸ h2 ▸ (hf.adj hS hadj e).symm
  -- a name of the vertex off the band
  obtain ⟨x, hx, γ, hv⟩ : ∃ (x : M) (hx : x ∈ cutSet (D.doubledCut hCs).collar)
      (γ : Path (D.base a₀) x), v = Piece.of (cutSet_subset_compl _ hx) (qmk γ) := by
    have main : ∀ (e : Piece (D.base a₀) (D.doubledCut hCs).surface) {a : ℝ}
        (ha : a = 1 ∨ a = -1) (ha0 : a ≠ 0), (D.doubledCut hCs).side ha0 e = v →
          ∃ (x : M) (hx : x ∈ cutSet (D.doubledCut hCs).collar) (γ : Path (D.base a₀) x),
            v = Piece.of (cutSet_subset_compl _ hx) (qmk γ) := by
      intro e a ha ha0 he
      obtain ⟨y, hy, p, rfl⟩ := e.exists_of
      have hx : (D.doubledCut hCs).collar (⟨y, hy⟩, a) ∈ cutSet (D.doubledCut hCs).collar := by
        rintro ⟨q, hq, eq⟩
        rw [(D.doubledCut hCs).isOpenEmbedding.injective eq] at hq
        rcases ha with rfl | rfl <;> simp at hq
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
        (p.trans ((D.doubledCut hCs).out ⟨y, hy⟩ a))
      exact ⟨_, hx, γ, by rw [← he, TwoSidedCut.side_of, hγ]⟩
    obtain ⟨e, h1, -⟩ | ⟨e, -, h2⟩ := ((D.doubledCut hCs).graph_adj_iff hloc).1 hu
    · exact main e (.inr rfl) _ h1
    · exact main e (.inl rfl) _ h2
  obtain ⟨hX, hbd, hinj⟩ := hpiece x hx
  obtain ⟨F, hFadj, hFinj, hFsurj, hFsmul⟩ :=
    exists_planes (hx := hx) hloc hbd hinj γ
  rw [← hv] at hFadj hFsurj
  obtain ⟨p, rfl⟩ := hFsurj u hu
  obtain ⟨q, rfl⟩ := hFsurj w hw
  by_contra hne
  have hpq : p ≠ q := fun e => hne (e ▸ rfl)
  by_cases hvb : NormalSurfaces.TorusUniqueness.IsVirtuallyBoundary
      ↥(piece (D.doubledCut hCs) x)
  · -- two planes only: all neighbours have one label
    obtain ⟨e, he⟩ : ∃ e, (D.doubledCut hCs).minus e = v ∨ (D.doubledCut hCs).plus e = v :=
      (((D.doubledCut hCs).graph_adj_iff hloc).1 hu).elim (fun ⟨e, h1, _⟩ => ⟨e, .inl h1⟩)
        fun ⟨e, _, h2⟩ => ⟨e, .inr h2⟩
    have hall : ∀ a, ((D.doubledCut hCs).graph (D.base a₀)).Adj v a → f a = f (F p) :=
        fun a ha => by
      obtain ⟨r, rfl⟩ := hFsurj a ha
      rcases eq_or_eq_of_isVirtuallyBoundary hX hvb hpq r with rfl | rfl
      exacts [rfl, h.symm]
    obtain ⟨e', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hf.exists_ne hS hinv v ⟨e, he⟩ (f (F p))
    · exact h2 (hall _ (h1 ▸ (D.doubledCut hCs).adj_ends hloc e'))
    · exact h2 (hall _ (h1 ▸ ((D.doubledCut hCs).adj_ends hloc e').symm))
  · -- commuting plane groups
    refine hpq (eq_of_commute_of_planes hX hvb fun g k hg hk => ?_)
    have hinjh : Function.Injective (pieceHom hx γ) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp (hinj _)
    refine Commute.of_map (f := pieceHom hx γ) hinjh ?_
    have hfix : ∀ g : FundamentalGroup ↥(piece (D.doubledCut hCs) x) (pieceBase hx),
        pieceHom hx γ g • f v = f v := fun g => by
      rw [← hf.map_smul]
      congr 1
      have hmem : pieceHom hx γ g ∈ (pieceHom hx γ).range := ⟨g, rfl⟩
      rw [range_pieceHom, MulAction.mem_stabilizer_iff, ← hv] at hmem
      exact hmem
    refine hcomm (hTadj (hFadj p)) _ _ (hfix g) ?_ (hfix k) ?_
    · rw [← hf.map_smul, ← hFsmul, hg]
    · rw [h, ← hf.map_smul, ← hFsmul, hk]

/-- **The map of the regions is injective.** -/
theorem injective (hT : T.IsTree) (hG : ((D.doubledCut hCs).graph (D.base a₀)).Connected) :
    Function.Injective f :=
  Canon.injective_hom_of_injOn_neighbours hG hT.isAcyclic
    ⟨f, fun {a b} hab => by
      obtain ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ := ((D.doubledCut hCs).graph_adj_iff hloc).1 hab
      · exact h1 ▸ h2 ▸ hf.adj hS hadj e
      · exact h1 ▸ h2 ▸ (hf.adj hS hadj e).symm⟩
    fun _ _ _ hu hw h => hf.eq_of_apply_eq hS hinv hadj hcomm hloc hpiece hu hw h

end MirrorSurface.IsRegionMap

end LowDimensionalTopology.Chambers

end
