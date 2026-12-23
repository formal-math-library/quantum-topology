/-
Every piece without sides has a code of a closed special piece or a tested code.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolKind
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolvableSides
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedFibred.Codes
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Atoroidal
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedSplit.Tree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeCode
import Canon.Manifold3.TorusDecomposition.Proofs.Minimal

/-!
# The closed pieces

A piece without sides is a closed Haken manifold.  A least torus decomposition of it is empty,
and then it is Seifert fibred or a cocompact lattice, or has a torus with small pieces on both
sides, or gives a rigid splitting with models of the kinds of vertices.  So it has a code of a
closed special piece or a code that passes the test of the four kinds.

## Main results

* `LowDimensionalTopology.ClosedSplit.exists_closed_dispatch`
-/

noncomputable section

-- The types of codes and certificates are long products.
set_option synthInstance.maxSize 4096

open Set Function Topology
open scoped Manifold ContDiff
open Canon (TwoSidedCut)
open LowDimensionalTopology.Refuter
open LowDimensionalTopology.ListedGroup (sideList)

namespace LowDimensionalTopology.ClosedSplit

/-- Nothing is cut along the empty set. -/
theorem eq_univ_of_isCutAlong_empty {M : Type} [TopologicalSpace M] {X : Set M}
    (h : Manifold3.IsCutAlong (∅ : Set M) X) : X = univ := by
  obtain ⟨c, -, -, -, rfl⟩ := h
  exact eq_univ_of_forall fun y => fun ⟨p, _, _⟩ => p.1.2.elim

/-- A manifold with an empty torus decomposition is Seifert fibred or atoroidal. -/
theorem seifertFibration_or_isAtoroidal_of_empty {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ConnectedSpace M]
    (hb : TopManifold.boundary 3 M = ∅)
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) (∅ : Set (Set M))) :
    Nonempty (Manifold3.SeifertFibration M) ∨ Manifold3.IsAtoroidal M := by
  obtain ⟨-, -, -, X, hX, hkind⟩ := h
  rw [sUnion_empty] at hX
  obtain rfl := eq_univ_of_isCutAlong_empty hX
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have h1 := hkind x (mem_univ x)
  rw [isPreconnected_univ.connectedComponentIn (mem_univ x)] at h1
  refine h1.imp (fun ⟨S⟩ => ⟨S.map (Homeomorph.Set.univ M)⟩)
    fun hA f hf => ?_
  let e := Homeomorph.Set.univ M
  obtain ⟨g, -, hg⟩ := hA ((e.symm : C(M, ↥(univ : Set M))).comp f) fun p a b hab => by
    rw [Canon.fundamentalGroup_map_comp_apply, Canon.fundamentalGroup_map_comp_apply] at hab
    exact hf p ((Canon.fundamentalGroup_map_bijective_of_homeomorph e.symm (f p)).1 hab)
  have h2 : e (g (1, 1)) ∈ TopManifold.boundary 3 M :=
    TopManifold.image_boundary (n := 3) e ▸ mem_image_of_mem e (hg (1, 1))
  exact absurd h2 (by simp [hb])

/-- The collar of a torus decomposition is a two-sided cut. -/
theorem exists_cut {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    {𝒯 : Set (Set M)} (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) :
    ∃ C : TwoSidedCut M, C.surface = ⋃₀ 𝒯 := by
  obtain ⟨hfin, -, htor, X, ⟨c, hc, h0, -, -⟩, -⟩ := h
  exact ⟨{
    surface := ⋃₀ 𝒯
    collar := c
    isCompact := hfin.isCompact_sUnion fun T hT => by
      obtain ⟨⟨f, hf, rfl⟩, -⟩ := htor T hT
      exact isCompact_range hf.isEmbedding.continuous
    isOpenEmbedding := hc
    collar_zero := h0 }, rfl⟩

/-- **Codes of the closed pieces.** -/
theorem exists_closed_dispatch {x : PieceInput} (hx : IsPiece x) (hs : sideList x.1 = [])
    (z : x.space) :
    (∃ c, isClosedCode c = true ∧
      Nonempty (listedGroup (closedPresentation c) ≃* FundamentalGroup x.space z)) ∨
    ∃ (C : PieceCode) (κs : List AllCert), C.isStandard = true ∧ IsCodeParity C 1 ∧
      Nonempty (listedGroup C.1.toGraphCode.presentation ≃* FundamentalGroup x.space z) ∧
      allKinds.vertexTest C κs = true := by
  have := hx.compactSpace
  have := hx.connectedSpace
  have := hx.pathConnectedSpace
  have hor := hx.isOrientableManifold
  have hTM := hx.isTopologicalManifold
  have hb0 := hx.manifoldBoundary_eq_empty hs
  have hb : TopManifold.boundary 3 x.space = ∅ := by rw [hTM.boundary_eq_other, hb0]
  have hirr : Manifold3.IsIrreducible x.space := hx.isHaken.2.2.2.2.1
  have := hTM.t2Space
  have : SecondCountableTopology x.space := hTM.secondCountableTopology
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hTM
  let := cs
  have := IsManifold.of_le (I := (𝓡∂ 3)) (M := x.space) (m := 1) (n := ∞) (by simp)
  have hM := Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor
  have hbdM : (𝓡∂ 3).boundary x.space = ∅ := by
    rw [← Canon.manifoldBoundary_eq_boundary, hb0]
  obtain ⟨𝒯, h, hleast⟩ := Manifold3.exists_isTorusDecomposition_minimal_proved x.space hM hirr
    fun p hp => absurd (hbdM ▸ hp) (notMem_empty p)
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · -- no tori
    have hseifert : Manifold3.SeifertFibration x.space → ∃ c, isClosedCode c = true ∧
        Nonempty (listedGroup (closedPresentation c) ≃* FundamentalGroup x.space z) := fun S => by
      obtain ⟨c, hc, ⟨e⟩⟩ := ClosedFibred.exists_code hx.isHaken hb0 S z
      exact ⟨.inl c, hc, ⟨e.symm⟩⟩
    rcases seifertFibration_or_isAtoroidal_of_empty hb h with ⟨⟨S⟩⟩ | ha
    · exact .inl (hseifert S)
    rcases seifertFibration_or_cocompactLattice hor hx.isIrreducible hb ha z with
      ⟨⟨S⟩⟩ | ⟨-, ρ, hρ, hΓ, htrans, hZ⟩
    · exact .inl (hseifert S)
    obtain ⟨C, hC, hχ, hiso, hkind⟩ := exists_closed_latticeCode hx hs hρ hΓ htrans hZ
    choose κ hκ using hkind
    refine .inr ⟨C, List.ofFn fun v => .inl (.inl (.inl (κ v))), hC, hχ, hiso, ?_⟩
    simp only [KindTest.vertexTest, List.all_eq_true, List.mem_range]
    intro v hv
    rw [List.getElem?_ofFn, dif_pos hv]
    exact hκ ⟨v, hv⟩
  obtain ⟨C, hC⟩ := exists_cut h
  rcases Chambers.exists_small_sides_or_noncommutative (x₀ := z) hM hirr hbdM h hne hC hleast with
    ⟨y, hy⟩ | ⟨hnc, hadj⟩
  · exact .inl (Chambers.exists_closedCode_of_sides hM hirr hbdM h hne hC hleast hy)
  obtain ⟨a, P, hP⟩ := exists_pieceTree hx
  obtain ⟨f⟩ := nonempty_pieceGroup_mulEquiv hx hs hP z
  have hO : Group.IsFinitelyPresented (FundamentalGroup x.space z) :=
    isFinitelyPresented_iff_exists_listed.2 ⟨_, ⟨f⟩⟩
  obtain ⟨N, c, χc, m, Ψ, pos, hc, hkind⟩ :=
    exists_modelledCode_of_decomposition hM hirr hbdM h hne hC hleast hnc hadj hO
  obtain ⟨κs, hκ⟩ := hc.exists_vertexTest hkind
  obtain rfl : χc = 1 := MonoidHom.ext fun g => (hc.parity_eq g).symm
  exact .inr ⟨c, κs, hc.isStandard, hc.isCodeParity, ⟨Ψ⟩, hκ⟩

end LowDimensionalTopology.ClosedSplit

end
