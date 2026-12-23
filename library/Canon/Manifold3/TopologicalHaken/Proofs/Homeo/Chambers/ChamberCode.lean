/-
The code of the tree of chambers of a piece.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.BoundaryGroups
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberPeripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FibredCases
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.LatticeModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.RowE
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SmallModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Cover
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.PieceFlip
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SplittingCode

/-!
# The code of a tree of chambers

The extended group of a double with a least torus decomposition has a splitting with chambers.  A
small vertex has a small model, a vertex over a piece without fibre a lattice model, and a fibred
vertex a horizontal model or, where every chamber group holds the fibre, a vertical one.  So a
piece has a code of its mirror group whose vertices pass the tests of the kinds.

## Main results

* `LowDimensionalTopology.Chambers.exists_splittingCode_flip`: the code of the extended group of a double.
* `LowDimensionalTopology.Chambers.exists_chamberCode`: the code of a piece.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open FundamentalGroup (peripheralSubgroupB)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.ListedGroup LowDimensionalTopology.Refuter
open LowDimensionalTopology.Splitting (IsRigidSplitting)
open Path.Homotopic.Quotient renaming mk → qmk

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Chambers

section Double

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {D : Doubling X M} {a₀ : D.seam}

/-- **The extended group of a double with a decomposition has a code with tested vertices**, given
vertical models at the fibred vertices where no reflection inverts the fibre. -/
theorem exists_splittingCode_flip {C₀ : TwoSidedCut M} (hflip : D.IsFlipCut a₀ C₀)
    (hseam : D.seam = manifoldBoundary 3 X) (hbdM : manifoldBoundary 3 M = ∅)
    (hirrM : Manifold3.IsIrreducible M) (horM : Canon.IsOrientableManifold 3 M)
    (hirr : Canon.IsIrreducible X) (hor : Canon.IsOrientableManifold 3 X)
    (hbinj : IsPi1Injective (manifoldBoundary 3 X))
    (hnc : ∀ x : manifoldBoundary 3 X, ¬ IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x).range)
    (hO : Group.IsFinitelyPresented (D.FlipGroup a₀))
    {𝒯 : Set (Set M)} (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty)
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) {CM : TwoSidedCut M}
    (hCM : CM.surface = ⋃₀ 𝒯)
    (hncM : ∀ v : Piece (D.base a₀) CM.surfaceᶜ, ∃ g k : FundamentalGroup M (D.base a₀),
      g • v = v ∧ k • v = v ∧ ¬ Commute g k)
    (hadjM : ∀ v w, (CM.graph (D.base a₀)).Adj v w → v ∈ smallVertices CM (D.base a₀) →
      w ∉ smallVertices CM (D.base a₀))
    (hvertical : ∀ {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} {small : Set W}
        {fib : W → D.FlipGroup a₀}, IsRigidSplitting
          (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
          T small fib → ∀ (R : ChamberTree D a₀ T) {w : W}, w ∉ small →
      ∀ (x : X) (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x) (k : D.FlipGroup a₀)
        (J : Type) (a : J → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)))
        (δ : ∀ j, Path (a j : ↥(piece R.cut x)) (pieceBase hx))
        (e : MirrorGroup (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) ≃*
          stabilizer (D.FlipGroup a₀) w) (c : FundamentalGroup ↥(piece R.cut x) (pieceBase hx)),
        k • R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
          Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = w →
        (∀ s, ∃! j, Joined (a j) s) →
        (∀ z, SemidirectProduct.rightHom (e z : D.FlipGroup a₀) = MirrorGroup.parity _ z) →
        (∀ g, (e (MirrorGroup.incl _ g) : D.FlipGroup a₀) = k * SemidirectProduct.inl
          (FundamentalGroup.map (D.copy false) (a₀ : X) (pieceHom hx γ g)) * k⁻¹) →
        (∀ j, (e (MirrorGroup.mirror _ j) : D.FlipGroup a₀) =
          k * (SemidirectProduct.inl (D.crossing a₀ (a := seamPoint a j)
            (((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm).map (D.copy false))) *
              D.flipElem a₀) * k⁻¹) →
        (e (MirrorGroup.incl _ c) : D.FlipGroup a₀) = fib w → ¬ IsOfFinOrder c →
        (Subgroup.zpowers c).Normal →
        (∀ j, c ∈ peripheralSubgroupB _ (a j) (δ j)) →
        (∀ s : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)),
          ∃ d : Path (s : ↥(piece R.cut x)) (pieceBase hx), c ∈ peripheralSubgroupB _ s d) →
        (∀ b, T.Adj w b → fib w • b = b) →
        ∃ N : VertexModel T
            (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2)) w,
          IsVerticalKindModel N ∧
          ∀ sm : Prop, ¬ sm → IsStandardVertex { N.vertex with ends := N.glued } sm) :
    ∃ (c : PieceCode) (χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (Ψ : listedGroup c.1.toGraphCode.presentation ≃* D.FlipGroup a₀),
      c.isStandard = true ∧ IsCodeParity c χc ∧
      (∀ g, SemidirectProduct.rightHom (Ψ g) = χc g) ∧
      ∃ κs, allKinds.vertexTest c κs = true := by
  classical
  have hM : Manifold.IsOrientableB (𝓡∂ 3) M :=
    Bridge.isOrientableB_halfSpace_of_isOrientableManifold horM
  have hbd : (𝓡∂ 3).boundary M = ∅ := by rw [← Canon.manifoldBoundary_eq_boundary]; exact hbdM
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let F : FibrationChoice M := fun _ hP => hP.some
  obtain ⟨W, act, T, small, fibre, ι, hW, -, -, hrep, hstab, hfib, -, ⟨sE, hsE, hE⟩, hν, ⟨R⟩⟩ :=
    exists_splitting_chamberTree hseam hbdM hirrM horM hirr hor hbinj hnc h hne hleast hCM F hncM
      hadjM
  have hker : (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2)).ker =
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  have hfinE : ∃ s : Finset (W × W),
      ∀ x y, T.Adj x y → ∃ g : D.FlipGroup a₀, (g • x, g • y) ∈ s :=
    ⟨hsE.toFinset, fun x y hxy => (hE x y hxy).imp fun g hg => hsE.mem_toFinset.2 hg⟩
  refine Exists.elim (exists_modelledCode_of_splitting (χ := SemidirectProduct.rightHom)
    (small := small) (fibre := fibre) (by rwa [hker]) hfinE (fun s hs => ?_) (fun w hw => ?_))
    fun N ⟨c, χc, m, Ψ, pos, hc, hκ⟩ =>
      ⟨c, χc, Ψ, hc.isStandard, hc.isCodeParity, hc.parity_eq, hκ⟩
  · -- a small vertex with a moved neighbour has noncommuting even elements
    obtain ⟨a, b, -, -, -, hiff, -⟩ := hW.small_nbrs s hs
    have hsa : T.Adj s a := (hiff a).2 (.inl rfl)
    obtain ⟨N, he, hg, -, -, hstd, hkind, hklein, hconj⟩ :=
      R.exists_smallModel hflip hseam hbinj hW hs hsa fun ⟨g, hg, hga⟩ => by
        obtain ⟨g', hg'⟩ : (g : D.FlipGroup a₀) ∈
            (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range :=
          hker ▸ MonoidHom.mem_ker.2 hg
        obtain ⟨v, rfl⟩ := hrep s (.inr ⟨g', a, hsa, hg' ▸ g.2, hg' ▸ hga⟩)
        obtain ⟨p, q, hp, hq, hpq⟩ := hncM v
        exact ⟨⟨SemidirectProduct.inl p, (hstab p v).2 hp⟩,
          ⟨SemidirectProduct.inl q, (hstab q v).2 hq⟩, SemidirectProduct.rightHom_inl _,
          SemidirectProduct.rightHom_inl _, fun hc => hpq (SemidirectProduct.inl_injective (by
            rw [map_mul, map_mul]; exact congrArg Subtype.val hc.eq))⟩
    exact ⟨N, he, hg, hstd, hkind, hklein, hconj⟩
  · obtain ⟨v, rfl⟩ := hrep w (.inl hw)
    obtain ⟨t, ht, hcase⟩ := hfib v
    obtain ⟨ν, hνadj, hνinj, hνsurj, hνsmul⟩ := hν v
    rcases hcase with htv | ⟨rfl, hnone⟩
    · rcases R.exists_horizontal_or_vertical hflip hseam hbinj hM hirrM hbd h hne hCM htv hW
        (fun g => hstab g v) hw ht hνadj hνinj hνsurj hνsmul with
        ⟨N, hk, hstd, -⟩ | ⟨x, hx, γ, k, J, a, δ, e, c, hk, ha, hpar, hincl, hmir, hc, hinf,
          hnorm, hmem, hall⟩
      · exact ⟨N, hstd, .inr (.inr hk)⟩
      · obtain ⟨N, hN, hstd⟩ := hvertical hW R hw x hx γ k J a δ e c hk ha hpar hincl hmir hc hinf
          hnorm hmem hall fun b hb => by
            rw [ht]
            exact htv.smul_image_adj hM hirrM hbd h hne hCM SemidirectProduct.inl hνsurj hνsmul hb
        exact ⟨N, hstd, .inr (.inl hN)⟩
    · obtain ⟨N, -, hN, hstd⟩ := exists_latticeKindModel_flip hM hirrM hbd h hne hCM hflip hseam
        hor hbinj hW hfinE hO R.exists_markedEnd hstab hw (ht.trans (map_one _)) hnone hνadj
        hνsmul
      exact ⟨N, hstd, .inl hN⟩

end Double

/-- **The double of a piece with a least decomposition has a code with tested vertices**, given
vertical models at the fibred vertices where no reflection inverts the fibre. -/
theorem exists_chamberCode {x : PieceInput} (hx : IsPiece x)
    [ChartedSpace (EuclideanHalfSpace 3) x.space] [IsManifold (𝓡∂ 3) ∞ x.space]
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (horM : Canon.IsOrientableManifold 3 M)
    (hirrM : Manifold3.IsIrreducible M) (hbdM : manifoldBoundary 3 M = ∅)
    {D : Doubling x.space M} (hseam : D.seam = manifoldBoundary 3 x.space) {a₀ : D.seam}
    {C₀ : TwoSidedCut M} (hflip : D.IsFlipCut a₀ C₀) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty)
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒮) {CM : TwoSidedCut M}
    (hCM : CM.surface = ⋃₀ 𝒯)
    (hncM : ∀ v : Piece (D.base a₀) CM.surfaceᶜ, ∃ g k : FundamentalGroup M (D.base a₀),
      g • v = v ∧ k • v = v ∧ ¬ Commute g k)
    (hadjM : ∀ v w, (CM.graph (D.base a₀)).Adj v w → v ∈ smallVertices CM (D.base a₀) →
      w ∉ smallVertices CM (D.base a₀))
    (hvertical : ∀ {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} {small : Set W}
        {fib : W → D.FlipGroup a₀}, IsRigidSplitting
          (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range
          T small fib → ∀ (R : ChamberTree D a₀ T) {w : W}, w ∉ small →
      ∀ (p : x.space) (hp : p ∈ cutSet R.cut.collar) (γ : Path (a₀ : x.space) p)
        (k : D.FlipGroup a₀)
        (J : Type) (a : J → (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut p)))
        (δ : ∀ j, Path (a j : ↥(piece R.cut p)) (pieceBase hp))
        (e : MirrorGroup (fun j => peripheralSubgroupB (Subtype.val ⁻¹' D.seam) (a j) (δ j)) ≃*
          stabilizer (D.FlipGroup a₀) w) (c : FundamentalGroup ↥(piece R.cut p) (pieceBase hp)),
        k • R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hp) (qmk γ)) :
          Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = w →
        (∀ s, ∃! j, Joined (a j) s) →
        (∀ z, SemidirectProduct.rightHom (e z : D.FlipGroup a₀) = MirrorGroup.parity _ z) →
        (∀ g, (e (MirrorGroup.incl _ g) : D.FlipGroup a₀) = k * SemidirectProduct.inl
          (FundamentalGroup.map (D.copy false) (a₀ : x.space) (pieceHom hp γ g)) * k⁻¹) →
        (∀ j, (e (MirrorGroup.mirror _ j) : D.FlipGroup a₀) =
          k * (SemidirectProduct.inl (D.crossing a₀ (a := seamPoint a j)
            (((qmk γ).trans (qmk ((δ j).map continuous_subtype_val)).symm).map (D.copy false))) *
              D.flipElem a₀) * k⁻¹) →
        (e (MirrorGroup.incl _ c) : D.FlipGroup a₀) = fib w → ¬ IsOfFinOrder c →
        (Subgroup.zpowers c).Normal →
        (∀ j, c ∈ peripheralSubgroupB _ (a j) (δ j)) →
        (∀ s : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut p)),
          ∃ d : Path (s : ↥(piece R.cut p)) (pieceBase hp), c ∈ peripheralSubgroupB _ s d) →
        (∀ b, T.Adj w b → fib w • b = b) →
        ∃ N : VertexModel T
            (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2)) w,
          IsVerticalKindModel N ∧
          ∀ sm : Prop, ¬ sm → IsStandardVertex { N.vertex with ends := N.glued } sm) :
    ∃ (c : PieceCode) (χc : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (Ψ : listedGroup c.1.toGraphCode.presentation ≃* D.FlipGroup a₀),
      c.isStandard = true ∧ IsCodeParity c χc ∧
      (∀ g, SemidirectProduct.rightHom (Ψ g) = χc g) ∧
      ∃ κs, allKinds.vertexTest c κs = true := by
  have := hx.pathConnectedSpace
  have := hx.compactSpace
  obtain ⟨a, P, hP⟩ := exists_pieceTree hx
  obtain ⟨e, -⟩ := exists_pieceGroup_flipGroup hx hP hseam hflip
  exact exists_splittingCode_flip hflip hseam hbdM hirrM horM hx.isIrreducible
    hx.isOrientableManifold hx.isPi1Injective
    (not_isCyclic_boundary hx.isOrientableManifold hx.isPi1Injective hx.isEmpty_sphere)
    (isFinitelyPresented_iff_exists_listed.2 ⟨_, ⟨e⟩⟩) h hne hleast hCM hncM hadjM
    fun hW R => hvertical hW R

end LowDimensionalTopology.Chambers

end
