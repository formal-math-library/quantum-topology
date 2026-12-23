/-
Codes of pieces with sides that are no interval bundles.
-/
import Canon.Lemmas.Manifold3.TorusDecompositionCut
import Canon.Manifold3.TorusDecomposition.Proofs.Minimal
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberCode
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FibredModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SolvableSides
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.DoubleExists.Irreducible
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HyperbolicDouble
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SeifertDoubleCode

/-!
# Codes of pieces with sides

A piece with sides and without a boundary group of finite index has a double, whose group is not
solvable.  Take a least decomposition of the double along tori.  Without tori the double is
Seifert fibred or atoroidal and the piece has a code with one vertex.  With tori no vertex group is
commutative and no two small vertices are adjacent, so a code modelled on the chambers of the
double gives the code of the piece.

## Main results

* `LowDimensionalTopology.Refuter.exists_splitCode`: the codes.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon (manifoldBoundary TwoSidedCut)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Chambers LowDimensionalTopology.ListedGroup

-- The types of certificates are long products.
set_option synthInstance.maxSize 4096

namespace LowDimensionalTopology.Refuter

/-- **A piece with sides and without a boundary group of finite index has a code** of its mirror
group with tested vertices. -/
theorem exists_splitCode
    {x : PieceInput} (hx : IsPiece x) (hs : sideList x.1 ≠ [])
    (hfin : ¬ IBundle.HasFiniteIndexBoundary x.space) :
    ∃ (a : ℕ) (P : List (List ℕ)) (C : PieceCode)
      (χ : listedGroup C.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
      (e : pieceGroup x P ≃* listedGroup C.1.toGraphCode.presentation) (κ : List AllCert),
      treeTest x.1 a P = true ∧ C.isStandard = true ∧ IsCodeParity C χ ∧
      IsMirrorParity x P (χ.comp e.toMonoidHom) ∧ allKinds.vertexTest C κ = true := by
  classical
  have := hx.pathConnectedSpace
  have := hx.compactSpace
  have hb : (manifoldBoundary 3 x.space).Nonempty := by
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hs
    obtain ⟨v, _, _, ⟨hv, -, -⟩, -, rfl⟩ := mem_sideList.1 hm
    exact ⟨_, (hx.boundaryEquiv.symm
      (labelVertex (c := x.sides) (a := v) ⟨hv, hv, _, hm, by simp, by simp⟩)).2⟩
  obtain ⟨a, P, hP⟩ := exists_pieceTree hx
  -- the double and a smooth structure
  obtain ⟨M, _, D, C₀, hM, hor, _, hirr, hseam, hflip⟩ := hx.exists_doubling hb
  have := hM.t2Space
  have := hM.compactSpace
  have := hM.secondCountableTopology
  have hMT := (TopManifold.isClosedManifold_iff_isTopologicalManifold.1 hM).1
  obtain ⟨cs, _⟩ := Manifold3.exists_smoothStructure_halfSpace hMT
  let := cs
  obtain ⟨csX, _⟩ := Manifold3.exists_smoothStructure_halfSpace hx.isTopologicalManifold
  let := csX
  have hB := Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor
  have hb' : manifoldBoundary 3 M = ∅ := by rw [← hMT.boundary_eq_other, hM.boundary_eq_empty]
  have hbd : (𝓡∂ 3).boundary M = ∅ := by rw [← Canon.manifoldBoundary_eq_boundary, hb']
  obtain ⟨b, hb⟩ := hb
  let a₀ : D.seam := ⟨b, hseam ▸ hb⟩
  -- a least decomposition
  obtain ⟨𝒯, h, hleast⟩ := Manifold3.exists_isTorusDecomposition_minimal_proved M hB hirr
    fun z hz => absurd hz (by simp [hbd])
  obtain ⟨c, hc, h0, hpiece⟩ := NormalSurfaces.TorusFamily.exists_collar h
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨z⟩ := (inferInstance : Nonempty M)
    have hband : (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ = univ := by
      rw [compl_univ_iff, image_eq_empty]
      exact eq_empty_of_forall_notMem fun p _ => by
        obtain ⟨⟨q, hq⟩, -⟩ := p
        simp at hq
    have hu : connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ z = univ := by
      rw [hband, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    let φ := (Homeomorph.setCongr hu).trans (Homeomorph.Set.univ M)
    rcases isEmpty_or_nonempty (Manifold3.SeifertFibration M) with hS | ⟨⟨S⟩⟩
    · rcases hpiece z (by simp) with ⟨⟨S⟩⟩ | ha
      · exact (hS.false (S.map φ)).elim
      · obtain ⟨C, χ, e, hC, hχ, he, hκ⟩ := exists_latticeCode_of_double hx hP hM hor hirr hseam
          (hflip a₀) (ha.of_homeomorph φ) hS
        choose κ hκ using hκ
        refine ⟨a, P, C, χ, e, List.ofFn fun v => Sum.inl (Sum.inl (Sum.inl (κ v))), hP, hC, hχ,
          he, ?_⟩
        simp only [KindTest.vertexTest, List.all_eq_true, List.mem_range]
        intro v hv
        rw [List.getElem?_ofFn, dif_pos hv]
        exact hκ ⟨v, hv⟩
    · exact exists_splitCode_of_seifertDouble hx hP hfin hMT hor (hirr.toOther hMT) hb' hseam
        (hflip a₀) S
  · let C : TwoSidedCut M := ⟨⋃₀ 𝒯, c, (NormalSurfaces.TorusFamily.finite h).isCompact_sUnion
      fun T hT => NormalSurfaces.TorusFamily.isCompact
        (NormalSurfaces.TorusFamily.isIncompressibleTorus_of_mem h hT), hc, h0⟩
    obtain ⟨f, hf⟩ := exists_freeGroup_double (hflip a₀) hseam hfin
    obtain ⟨hnc, hadj⟩ := noncommutative_of_not_isSolvable (x₀ := D.base a₀) (C := C) hB hirr hbd h
      hne rfl hleast (MirrorGroup.not_isSolvable_of_injective_freeGroup hf)
    obtain ⟨c, χc, Ψ, hcs, hχ, hpar, κs, hκ⟩ := exists_chamberCode hx hor hirr hb' hseam (hflip a₀)
      h hne hleast (CM := C) rfl hnc hadj
      fun hW R _ hw p hp γ k J v δ e w hk hv hpar hincl hmir hc hinf hn hmem hreg hnb =>
        R.exists_verticalKindModel hp (hflip a₀) hseam hx.isPi1Injective hx.isOrientableManifold
          hx.isIrreducible hW hw γ k J v δ e w hk hv hpar hincl hmir hc hinf hn hmem hreg hnb
    obtain ⟨e, he⟩ := exists_pieceGroup_flipGroup hx hP hseam (hflip a₀)
    refine ⟨a, P, c, χc, e.trans Ψ.symm, κs, hP, hcs, hχ, fun k hk => ?_, hκ⟩
    rw [← he k hk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
      ← hpar, Ψ.apply_symm_apply]
    rfl

end LowDimensionalTopology.Refuter

end
