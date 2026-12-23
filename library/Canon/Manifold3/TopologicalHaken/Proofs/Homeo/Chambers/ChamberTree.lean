/-
The tree of chambers of a rigid splitting of a double with its flip.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberRims
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubleTreeIso
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorReduce
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.VertexFibre
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardModels

/-!
# The tree of chambers

Let the group of a double extended by the flip act on a tree by a rigid splitting.  The fixed sets
of the reflections give a least mirror surface in the space doubled.  Its preimage cuts the double
into toral pieces whose tree is the given one: the vertices are the translates of the chambers, and
what fixes an edge is a toral or an annular end.

## Main definitions

* `LowDimensionalTopology.Chambers.ChamberTree`: such a surface with the isomorphism.

## Main results

* `LowDimensionalTopology.Chambers.exists_chamberTree`: it exists.
* `LowDimensionalTopology.Chambers.ChamberTree.exists_rep`: every vertex is a translate of a chamber.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective IsSmoothTwoSidedSurface)
open NormalSurfaces.TorusUniqueness (IsToralPiece cutSet)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter LowDimensionalTopology.Splitting
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M]

/-- A surface in the space doubled whose preimage cuts the double according to a tree of the
extended group. -/
structure ChamberTree (D : Doubling X M) (a₀ : D.seam) {W : Type}
    [MulAction (D.FlipGroup a₀) W] (T : SimpleGraph W) where
  /-- The collared surface. -/
  cut : TwoSidedCut X
  /-- The collar keeps the seam. -/
  collar_mem_seam : ∀ (s : cut.surface) (t : ℝ),
    cut.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam
  /-- The surface is smooth and two-sided. -/
  isSurface : IsSmoothTwoSidedSurface cut.surface
  /-- It is injective on fundamental groups. -/
  isPi1Injective : IsPi1Injective cut.surface
  /-- It is not empty. -/
  surface_nonempty : cut.surface.Nonempty
  /-- Its components are annuli between seam points and tori off the seam. -/
  annulus_or_torus : ∀ y ∈ cut.surface,
    (∃ j : C(Circle × I, X), Injective j ∧ range j = connectedComponentIn cut.surface y ∧
        ∀ p, j p ∈ D.seam ↔ p.2 = 0 ∨ p.2 = 1) ∨
      (Disjoint (connectedComponentIn cut.surface y) D.seam ∧
        Nonempty (connectedComponentIn cut.surface y ≃ₜ Circle × Circle))
  /-- Its preimage is injective on fundamental groups. -/
  isPi1Injective_preimage : IsPi1Injective (D.doubledCut collar_mem_seam).surface
  /-- The pieces of the double are toral, bounded by the ends of the band, and injective. -/
  piece_facts : ∀ x ∈ cutSet (D.doubledCut collar_mem_seam).collar,
    ∀ [ChartedSpace (EuclideanHalfSpace 3) M],
    IsToralPiece ↥(piece (D.doubledCut collar_mem_seam) x) ∧
      manifoldBoundary 3 ↥(piece (D.doubledCut collar_mem_seam) x) =
        Subtype.val ⁻¹' ((D.doubledCut collar_mem_seam).collar '' {p | p.2 = 1 ∨ p.2 = -1}) ∧
      IsPi1Injective (piece (D.doubledCut collar_mem_seam) x)
  /-- A path of the seam homotopic to one in the surface is homotopic to one in a rim. -/
  rim_path : ∀ {u v : X} (d : Path u v), (∀ t, d t ∈ D.seam) → ∀ w : Path u v,
    (∀ t, w t ∈ cut.surface) → d.Homotopic w →
      ∃ r : Path u v, (∀ t, r t ∈ cut.surface) ∧ (∀ t, r t ∈ D.seam) ∧ r.Homotopic w
  /-- The vertices of the regions. -/
  region : Piece (D.base a₀) (D.doubledCut collar_mem_seam).surfaceᶜ → W
  /-- They go along with the group of the double. -/
  region_smul : ∀ (g : FundamentalGroup M (D.base a₀)) P,
    region (g • P) = (SemidirectProduct.inl g : D.FlipGroup a₀) • region P
  /-- They go along with the flip. -/
  region_flip : ∀ P : Piece (D.base a₀) (D.fold ⁻¹' cut.surfaceᶜ),
    region (D.flipPiece a₀ P : Piece (D.base a₀) (D.fold ⁻¹' cut.surfaceᶜ)) =
      D.flipElem a₀ • region P
  /-- Regions and vertices correspond. -/
  bijective : Bijective region
  /-- Neighbouring regions are neighbouring vertices. -/
  adj_iff : ∀ P Q, ((D.doubledCut collar_mem_seam).graph (D.base a₀)).Adj P Q ↔
    T.Adj (region P) (region Q)
  /-- What fixes the ends of an edge is a toral or an annular end. -/
  exists_markedEnd : ∀ a b, T.Adj a b → ∃ m : MarkedEnd (D.FlipGroup a₀), m.Injective ∧
    m.range = stabilizer (D.FlipGroup a₀) a ⊓ stabilizer (D.FlipGroup a₀) b ∧
      IsEvenEnd SemidirectProduct.rightHom m

variable {D : Doubling X M} {a₀ : D.seam} {W : Type} [MulAction (D.FlipGroup a₀) W]
  {T : SimpleGraph W}

omit [T2Space X] [CompactSpace X] in
/-- **Every vertex is a translate of a chamber.** -/
theorem ChamberTree.exists_rep (R : ChamberTree D a₀ T) (w : W) :
    ∃ (x : X) (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x) (g : D.FlipGroup a₀),
      g • R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
        Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = w := by
  obtain ⟨P, rfl⟩ := R.bijective.2 w
  obtain ⟨g, Q, h⟩ := D.exists_copyPiece a₀ (A := R.cut.surfaceᶜ) P
  obtain ⟨x, hx, γ, rfl⟩ := Chambers.exists_rep Q
  rcases h with h | h <;> subst h
  · exact ⟨x, hx, γ, SemidirectProduct.inl g, (R.region_smul g _).symm⟩
  · exact ⟨x, hx, γ, SemidirectProduct.inl g * D.flipElem a₀, by
      rw [R.region_smul, R.region_flip, mul_smul]⟩

variable [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]
  [ConnectedSpace M]

/-- **A rigid splitting of the extended group has a tree of chambers.** -/
theorem exists_chamberTree {small : Set W} {fibre : W → D.FlipGroup a₀}
    (h : IsRigidSplitting
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
      T small fibre)
    (hV : ∃ s : Set W, s.Finite ∧ ∀ x, ∃ g : D.FlipGroup a₀, g • x ∈ s) (hT : ∃ a b, T.Adj a b)
    (hseam : D.seam = manifoldBoundary 3 X) (hbdM : manifoldBoundary 3 M = ∅)
    (hirrM : Manifold3.IsIrreducible M) (horM : Canon.IsOrientableManifold 3 M)
    (hirr : Canon.IsIrreducible X) (hor : Canon.IsOrientableManifold 3 X)
    (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    (hnc : ∀ x : manifoldBoundary 3 X, ¬ IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x).range) :
    Nonempty (ChamberTree D a₀ T) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) X
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)
  -- the actions of the two fundamental groups
  let : MulAction (FundamentalGroup M (D.base a₀)) W := MulAction.compHom W
    (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀)
  let : MulAction (FundamentalGroup X (a₀ : X)) W := MulAction.compHom W
    ((SemidirectProduct.inl : _ →* D.FlipGroup a₀).comp
      (FundamentalGroup.map (D.copy false) (a₀ : X)))
  let φ : TreeFlip D a₀ T := TreeFlip.ofAction h.preservesAdj
  have hcopy : ∀ (g : FundamentalGroup X (a₀ : X)) (v : W),
      g • v = FundamentalGroup.map (D.copy false) a₀ g • v := fun _ _ => rfl
  have hinvM : Canon.TreeSplitting.NoInversion (FundamentalGroup M (D.base a₀)) T :=
    fun g _ _ hab h1 h2 => h.noInversion (SemidirectProduct.inl g) hab h1 h2
  have hadjM : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M (D.base a₀)) T :=
    fun g _ _ hab => h.preservesAdj (SemidirectProduct.inl g) hab
  have hcomm : ∀ ⦃a b : W⦄, T.Adj a b → ∀ g k : FundamentalGroup M (D.base a₀),
      g • a = a → g • b = b → k • a = a → k • b = b → Commute g k :=
    fun a b hab g k h1 h2 h3 h4 => SemidirectProduct.inl_injective (by
      rw [map_mul, map_mul]
      exact h.commute hab _ ⟨g, rfl⟩ _ ⟨k, rfl⟩ h1 h2 h3 h4)
  have hab : ∀ e : W × W, T.Adj e.1 e.2 → ∀ g g' : FundamentalGroup X (a₀ : X), g • e = e →
      g' • e = e → Commute g g' := by
    intro e he g g' hg hg'
    have h1 := hcomm he _ _ (congrArg Prod.fst hg) (congrArg Prod.snd hg) (congrArg Prod.fst hg')
      (congrArg Prod.snd hg')
    have h2 := h1.map (FundamentalGroup.map D.fold (D.base a₀))
    rw [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply] at h2
    have hid : ∀ k : FundamentalGroup X (a₀ : X),
        (FundamentalGroup.map (D.fold.comp (D.copy false)) (a₀ : X) k).toPath.cast
          (D.fold_copy false a₀).symm (D.fold_copy false a₀).symm = k.toPath := fun k => by
      induction k using Path.Homotopic.Quotient.ind with | mk l => ?_
      exact congrArg qmk (Path.ext (funext fun t => D.fold_copy false (l t)))
    refine congrArg FundamentalGroup.fromPath (a₁ := g'.toPath.trans g.toPath)
      (a₂ := g.toPath.trans g'.toPath) ?_
    rw [← hid g, ← hid g', ← trans_cast, ← trans_cast]
    exact congrArg (fun q : FundamentalGroup X _ => q.toPath.cast _ _) h2.eq
  -- the least surface and its cut
  obtain ⟨S₀⟩ := exists_mirrorSurface hirr h.isTree
    (fun g _ _ hab => hadjM _ hab) (fun g _ _ hab h1 h2 => hinvM _ hab h1 h2)
    (φ.fixedSets_isConvex h.isTree hadjM
      (TreeFlip.ofAction_not_adj_mirror h.preservesAdj h.noInversion) hseam hcopy)
  obtain ⟨S, hS⟩ := S₀.exists_isLeast
  obtain ⟨C, hC, hCb⟩ := S.exists_cut
  have hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam :=
    fun s t => by rw [hseam]; exact hCb s t
  obtain ⟨f, hf⟩ := S.exists_isRegionMap hC hCs hloc
  -- the vertices correspond
  have hkey : (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2)).ker =
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  have hdeg : ∀ ⦃v a⦄, T.Adj v a → ∃ b, b ≠ a ∧ T.Adj v b := fun v a hva => by
    by_cases hv : v ∈ small
    · obtain ⟨p, q, -, -, hpq, hiff, -⟩ := h.small_nbrs v hv
      rcases (hiff a).1 hva with rfl | rfl
      exacts [⟨q, hpq.symm, (hiff q).2 (.inr rfl)⟩, ⟨p, hpq, (hiff p).2 (.inl rfl)⟩]
    · exact Refuter.exists_two_neighbours (hkey.symm ▸ h) hv hva
  have hfin : ∃ s : Set W, s.Finite ∧ ∀ x, ∃ g : FundamentalGroup M (D.base a₀), g • x ∈ s := by
    obtain ⟨s, hs, hsx⟩ := hV
    refine ⟨s ∪ (D.flipElem a₀ • ·) '' s, hs.union (hs.image _), fun x => ?_⟩
    obtain ⟨g, hg⟩ := hsx x
    rcases exists_eq_inl g with ⟨-, k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, .inl hg⟩
    · refine ⟨D.flipHom a₀ k, .inr ⟨_, hg, ?_⟩⟩
      show D.flipElem a₀ • (SemidirectProduct.inl k * D.flipElem a₀) • x =
        (SemidirectProduct.inl (D.flipHom a₀ k) : D.FlipGroup a₀) • x
      rw [smul_smul, ← mul_assoc, D.flipElem_mul_inl, mul_assoc, D.flipElem_mul_self, mul_one]
  have hfacts := fun hne x (hx : x ∈ cutSet (D.doubledCut hCs).collar) =>
    hS.piece_facts D hseam hbdM hirrM hirr hor hbinj hnc hab horM hC hCs hne hx
  obtain ⟨F, hF⟩ := hf.exists_iso hS hinvM hadjM hcomm hloc hfacts h.isTree hfin hdeg
  have hbij : Bijective f := hF ▸ F.bijective
  have hadj : ∀ P Q, ((D.doubledCut hCs).graph (D.base a₀)).Adj P Q ↔ T.Adj (f P) (f Q) :=
    fun P Q => hF ▸ F.map_adj_iff.symm
  have hne : S.surface.Nonempty := by
    obtain ⟨a, b, hT⟩ := hT
    obtain ⟨P, rfl⟩ := hbij.2 a
    obtain ⟨Q, rfl⟩ := hbij.2 b
    rcases ((D.doubledCut hCs).graph_adj_iff hloc).1 ((hadj P Q).2 hT) with
      ⟨e, -⟩ | ⟨e, -⟩ <;>
    · obtain ⟨y, hy, -⟩ := e.exists_of
      exact ⟨D.fold y, hC.subset hy⟩
  exact ⟨{
    cut := C
    collar_mem_seam := hCs
    isSurface := by rw [hC]; exact S.isSurface
    isPi1Injective := by rw [hC]; exact S.isPi1Injective
    surface_nonempty := hC ▸ hne
    annulus_or_torus := fun y hy => by
      rw [hC]
      rcases hS.exists_annulus_or_torus hirr hor hbinj hab (hC.subset hy) with
        ⟨j, hj, hr, hrim⟩ | ⟨hdis, hτ⟩
      · exact .inl ⟨j, hj, hr, fun p => by rw [hseam]; exact hrim p⟩
      · exact .inr ⟨hdis.mono_right hseam.le, hτ⟩
    isPi1Injective_preimage :=
      (hS.exists_doubled_tori D hseam hbdM hirrM hirr hor hbinj hnc hab hC hCs).2
    piece_facts := fun x hx => hfacts hne x hx
    rim_path := fun d hd w hw hdw =>
      hS.exists_rim_path D hseam hbdM hirrM hirr hor hbinj hnc hab hC hCs d hd w hw hdw
    region := f
    region_smul := fun g P => hf.map_smul g P
    region_flip := hf.map_flip
    bijective := hbij
    adj_iff := hadj
    exists_markedEnd := fun a b hab' => by
      obtain ⟨P, rfl⟩ := hbij.2 a
      obtain ⟨Q, rfl⟩ := hbij.2 b
      rcases ((D.doubledCut hCs).graph_adj_iff hloc).1 ((hadj P Q).2 hab') with
        ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
        obtain ⟨m, hm, hr, hev⟩ := hS.exists_markedEnd_wall hseam hbdM hirrM hirr hor hbinj hnc
          hab hC (fun g P => hf.map_smul g P) hf.map_flip hbij.1 hloc e
      exacts [⟨m, hm, hr, hev⟩, ⟨m, hm, hr.trans (inf_comm _ _), hev⟩] }⟩

end LowDimensionalTopology.Chambers

end
