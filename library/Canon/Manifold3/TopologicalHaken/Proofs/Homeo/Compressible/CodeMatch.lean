/-
Manifolds with matched codes are homeomorphic.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.SignDegree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BallPieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeEuler
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodePieces
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CodeSign
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.CoreMatch
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscPlacement
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.Recolour

/-!
# Matched codes give homeomorphic manifolds

Signed homeomorphisms of the coded pieces fit together to a homeomorphism of the unions of the
pieces in the cores of the banded lists.  It keeps the colours and multiplies the orientations by
the one sign, and the other components of the cores are balls.  So the banded lists are
homeomorphic, and with them the manifolds.

## Main results

* `LowDimensionalTopology.DiscDatum.isTopologicalManifold_list`: the list of a decomposition is a manifold.
* `LowDimensionalTopology.DiscDatum.nonempty_homeomorph_of_isMatched`.
-/

open AlgebraicTopology Set Topology
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open Manifold3 (IsTetrahedronList IsTopologicalHaken tetrahedraSpace)
open NormalSurfaces (tetraList)
open NormalSurfaces.Haken (componentList)
open Canon (manifoldBoundary manifoldInterior)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

variable {c : ℕ × List (List ℕ)} {D : DiscDatum}

/-- What a passing datum gives. -/
theorem exists_banded_of_isDecomposition (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hD : isDecomposition c D = true) :
    IsTetrahedronList D.1 ∧ isBands D.1 D.2.1 = true ∧
      isSigned (bandedList D) D.2.2.1 = true ∧
      IsTopologicalHaken (tetrahedraSpace (bandedList D)) ∧
      Nonempty (tetrahedraSpace (bandedList D) ≃ₜ tetrahedraSpace c) := by
  obtain ⟨hct, hPt, hB, hs, hh, -⟩ := isDecomposition_iff.1 hD
  have hP := NormalSurfaces.Haken.isTetrahedronList_of_test hPt
  obtain ⟨g⟩ := NormalSurfaces.Haken.nonempty_homeomorph_of_homeoTest
    (isTetrahedronList_bandedList hP hB) (NormalSurfaces.Haken.isTetrahedronList_of_test hct) hh
  exact ⟨hP, hB, hs, Manifold3.isTopologicalHaken_of_homeomorph g.symm hc, ⟨g⟩⟩

/-- **The list of a decomposition is a manifold**: it is the core of the discs. -/
theorem isTopologicalManifold_list (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hD : isDecomposition c D = true) :
    TopManifold.IsTopologicalManifold 3 (tetrahedraSpace D.1) := by
  obtain ⟨hP, hB, -, hX, -⟩ := exists_banded_of_isDecomposition hc hD
  obtain ⟨o⟩ := hX.2.2.2.1
  have := hX.1
  obtain ⟨Θ, -⟩ := exists_bandedCore hP hB
  exact .ofOther (((bandedDiscs hP hB).isOrientableManifold_core
    (NormalSurfaces.Haken.isOrientableManifold_of_orientation hX.2.2.1 o)).of_homeomorph Θ).1

/-- The boundary of a piece in the list is the boundary of the coded piece. -/
theorem mem_boundary_pieceEquiv_iff (hP : IsTetrahedronList D.1)
    {i : Fin (pieceLists D).length} {r : List ℕ} (hr : r ∈ tetraList D.1)
    (hir : (pieceLists D)[i] = componentList (D.1.1, tetraList D.1) r) (q : pieceSet D i) :
    pieceEquiv hP hr hir q ∈ manifoldBoundary 3 (pieceOf D r).space ↔
      (q : tetrahedraSpace D.1) ∈ manifoldBoundary 3 (tetrahedraSpace D.1) := by
  rw [← Canon.image_manifoldBoundary (pieceEquiv hP hr hir),
    (pieceEquiv hP hr hir).injective.mem_set_image]
  exact Canon.mem_manifoldBoundary_subtype_iff (isClopen_pieceSet hP i).isOpen q

/-- The pieces of the core: boundary points are those over boundary points of the list. -/
theorem mem_boundary_coreUnion_iff (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (Θ : (bandedDiscs hP hB).core ≃ₜ tetrahedraSpace D.1)
    (z : (Θ ⁻¹' pieceUnion D : Set (bandedDiscs hP hB).core)) :
    z ∈ manifoldBoundary 3 (Θ ⁻¹' pieceUnion D : Set (bandedDiscs hP hB).core) ↔
      Θ z.1 ∈ manifoldBoundary 3 (tetrahedraSpace D.1) := by
  refine (Canon.mem_manifoldBoundary_subtype_iff
    ((isClopen_pieceUnion hP).preimage Θ.continuous).isOpen z).trans ?_
  rw [← Canon.image_manifoldBoundary Θ, Θ.injective.mem_set_image]

/-- **A coded piece in the core has sign one.** -/
theorem exists_pieceChart (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hX : Canon.IsTopologicalManifoldWithBoundary 3 (tetrahedraSpace (bandedList D)))
    {Θ : (bandedDiscs hP hB).core ≃ₜ tetrahedraSpace D.1}
    (hΘ : ∀ x : (bandedDiscs hP hB).core,
      (x : tetrahedraSpace (bandedList D)).1 ∈ tetrahedraSpace D.1 →
      (∀ k, ∃ j, (x : tetrahedraSpace (bandedList D)).1 (endCorner D.1 D.2.1 k j) = 0) →
        (Θ x : Fin (D.1.1 + 1) → ℝ) = (x : tetrahedraSpace (bandedList D)).1)
    {O : singularChain (manifoldInterior 3 (tetrahedraSpace (bandedList D))) 3 →
      manifoldInterior 3 (tetrahedraSpace (bandedList D)) → Prop}
    (hO : IsSignOrientation (bandedList D) D.2.2.1 O)
    (hC : IsClopen (Θ ⁻¹' pieceUnion D : Set (bandedDiscs hP hB).core))
    {i : Fin (pieceLists D).length} {r : List ℕ} (hr : r ∈ tetraList D.1)
    (hir : (pieceLists D)[i] = componentList (D.1.1, tetraList D.1) r)
    (hx : IsPiece (pieceOf D r))
    {Q : singularChain (manifoldInterior 3 (pieceOf D r).space) 3 →
      manifoldInterior 3 (pieceOf D r).space → Prop}
    (hQ : IsSignOrientation (pieceOf D r).1 (pieceOf D r).2.1 Q) :
    ∃ j : C(manifoldInterior 3 (pieceOf D r).space,
        manifoldInterior 3 (Θ ⁻¹' pieceUnion D : Set (bandedDiscs hP hB).core)),
      HasOrientationSign j Q (pullbackOrientation (subInteriorMap hC.isOpen)
        (pullbackOrientation ((bandedDiscs hP hB).coreInteriorMap hX) O)) 1 ∧
      (∀ y, (Θ (j y).1.1 : Fin (D.1.1 + 1) → ℝ) = y.1.1) ∧
      ∀ z, Θ z.1.1 ∈ pieceSet D i → ∃ y, j y = z := by
  let e := pieceEquiv hP hr hir
  let k : (pieceOf D r).space → (Θ ⁻¹' pieceUnion D : Set (bandedDiscs hP hB).core) := fun y =>
    ⟨Θ.symm (e.symm y).1, by
      show Θ (Θ.symm _) ∈ pieceUnion D
      rw [Θ.apply_symm_apply]
      exact mem_iUnion.2 ⟨i, (e.symm y).2⟩⟩
  have hkc : Continuous k := by fun_prop
  have hΘk : ∀ y, Θ (k y).1 = (e.symm y).1 := fun y => Θ.apply_symm_apply _
  have hkint : ∀ y ∈ manifoldInterior 3 (pieceOf D r).space, k y ∈ manifoldInterior 3 _ :=
    fun y hy => by
      by_contra h
      have h1 := (mem_boundary_coreUnion_iff hP hB Θ (k y)).1 h
      rw [hΘk, ← mem_boundary_pieceEquiv_iff hP hr hir, e.apply_symm_apply] at h1
      exact h1 hy
  let j : C(manifoldInterior 3 (pieceOf D r).space,
      manifoldInterior 3 (Θ ⁻¹' pieceUnion D : Set (bandedDiscs hP hB).core)) :=
    ⟨fun y => ⟨k y.1, hkint y.1 y.2⟩, (hkc.comp continuous_subtype_val).subtype_mk _⟩
  have hjΘ : ∀ y, (Θ (j y).1.1 : Fin (D.1.1 + 1) → ℝ) = y.1.1 := fun y =>
    congrArg Subtype.val (hΘk y.1)
  refine ⟨j, ?_, hjΘ, fun z hz => ?_⟩
  · have hφ : HasOrientationSign
        (((bandedDiscs hP hB).coreInteriorMap hX).comp ((subInteriorMap hC.isOpen).comp j)) Q O 1 :=
      hasOrientationSign_piece hP hB hr hx hΘ hO.1 hO.2 hQ.1 hQ.2 _
        fun y => ⟨(j y).1.1, rfl, hjΘ y⟩
    exact hasOrientationSign_one_iff.2
      (mapsOrientation_pullback (isOpenEmbedding_subInteriorMap hC.isOpen).injective
        (mapsOrientation_pullback ((bandedDiscs hP hB).coreInteriorMap_injective hX)
          (hasOrientationSign_one_iff.1 hφ)))
  · have hy : e ⟨Θ z.1.1, hz⟩ ∈ manifoldInterior 3 (pieceOf D r).space := by
      by_contra h
      exact ((mem_boundary_coreUnion_iff hP hB Θ z.1).2
        ((mem_boundary_pieceEquiv_iff hP hr hir ⟨Θ z.1.1, hz⟩).1 h)) z.2
    refine ⟨⟨_, hy⟩, Subtype.ext (Subtype.ext ?_)⟩
    show Θ.symm (e.symm (e ⟨Θ z.1.1, hz⟩)).1 = z.1.1
    rw [e.symm_apply_apply]
    exact Θ.symm_apply_apply _

/-- A side of a component is a side of the list. -/
theorem mem_sideList_of_piece (hP : IsTetrahedronList D.1) {r : List ℕ} (hr : r ∈ tetraList D.1)
    {u : List ℕ} (hu : u ∈ sideList (componentList (D.1.1, tetraList D.1) r)) :
    u ∈ sideList D.1 := by
  obtain ⟨hinc, h3, hle, h1⟩ := (mem_sideList_iff
    (NormalSurfaces.Haken.isTetrahedronList_componentList (isTetrahedronList_tetraList hP) hr)).1 hu
  obtain ⟨l, hl, hul⟩ := exists_superset_of_mem_sideList hu
  refine (mem_sideList_iff hP).2 ⟨hinc, h3, hle, ?_⟩
  rw [← membersOver_piece hP hr hl hul (by rintro rfl; simp at h3)]
  exact h1

/-- A component of the boundary of the core has a colour. -/
theorem exists_colour {X ι : Type} [Finite ι] [TopologicalSpace X] {col : ι → Set X}
    (hX : Canon.IsTopologicalManifoldWithBoundary 3 X) (S : DiscSystem X)
    (hc : IsBoundaryColouring col) :
    ∃ colour : S.BoundaryPart → ι, ∀ v, S.partSet v ⊆ S.coreColour col (colour v) := by
  have h : ∀ v, ∃ a, S.partSet v ⊆ S.coreColour col a := fun v => by
    have hcc := S.isBoundaryColouring_coreColour hX hc
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe v
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcc.iUnion_eq.ge p.2)
    refine ⟨a, ?_⟩
    have hpre : IsPreconnected (S.partSet (ConnectedComponents.mk p)) := by
      show IsPreconnected (Subtype.val '' _)
      rw [connectedComponents_preimage_singleton]
      exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    exact hcc.subset_of_isPreconnected hpre (by rintro _ ⟨y, -, rfl⟩; exact y.2) ⟨p, rfl, rfl⟩ ha
  choose colour hcolour using h
  exact ⟨colour, hcolour⟩

/-- A colour has a point. -/
theorem colourSet_nonempty (hR : IsTetrahedronList (bandedList D))
    (a : Fin (colourComponents D).length) : (colourSet D a).Nonempty := by
  obtain ⟨r, hr, ha⟩ := exists_colourComponent a
  have hrS := mem_of_mem_componentStarts hr
  obtain ⟨x, hx⟩ := (NormalSurfaces.Haken.isConnected_componentList
    (d := (D.1.1, sideList (bandedList D))) (fun u hu => by
      obtain ⟨-, h3, hle, -⟩ := (mem_sideList_iff hR).1 hu
      exact ⟨fun h => by simp [h] at h3, hle⟩) hrS).nonempty
  rw [← image_colourSet hrS ha] at hx
  obtain ⟨p, hp, -⟩ := hx
  exact ⟨p, hp⟩

/-- The boundary is empty when no colour is listed. -/
theorem boundary_eq_empty_iff (hR : IsTetrahedronList (bandedList D))
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace (bandedList D))) :
    manifoldBoundary 3 (tetrahedraSpace (bandedList D)) = ∅ ↔
      (colourComponents D).length = 0 := by
  rw [← (isBoundaryColouring_colourSet hM).iUnion_eq, iUnion_eq_empty]
  refine ⟨fun h => Nat.eq_zero_of_not_pos fun hpos => ?_,
    fun h a => absurd a.2 (by omega)⟩
  exact (colourSet_nonempty hR ⟨0, hpos⟩).ne_empty (h _)

/-- A closed decomposed manifold is each of its pieces. -/
theorem exists_homeomorph_piece_of_closed (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hD : isDecomposition c D = true) (h0 : (colourComponents D).length = 0) :
    0 < (pieceLists D).length ∧ ∀ (i : Fin (pieceLists D).length) (r : List ℕ),
      r ∈ tetraList D.1 → (pieceLists D)[i] = componentList (D.1.1, tetraList D.1) r →
      Nonempty ((pieceOf D r).space ≃ₜ tetrahedraSpace c) := by
  obtain ⟨hP, hB, -, hX, ⟨g⟩⟩ := exists_banded_of_isDecomposition hc hD
  have hbd := (boundary_eq_empty_iff (isTetrahedronList_bandedList hP hB) hX.2.2.1).2 h0
  have hbands : D.2.1 = [] := by
    by_contra hne
    have i : Fin (bandedDiscs hP hB).num := ⟨0, List.length_pos_of_ne_nil hne⟩
    exact eq_empty_iff_forall_notMem.1 hbd _
      (((bandedDiscs hP hB).band_mem_boundary (i, DiscSystem.rimPoint, 0)).2
        (by simp [DiscSystem.rimPoint]))
  have heq : bandedList D = D.1 := by
    show banded D.1 D.2.1 = D.1
    rw [hbands]
    exact Prod.ext rfl (by simp [banded])
  rw [heq] at hX hbd g
  have := hX.2.1
  have hM := hX.2.2.1
  obtain ⟨p⟩ := (inferInstance : Nonempty (tetrahedraSpace D.1))
  have hp : p ∈ pieceUnion D := by
    by_contra hp
    obtain ⟨f⟩ := nonempty_connectedComponent_homeomorph_closedBall hc hD hM hp
    have hopen : IsOpen (connectedComponent p) := by
      have := hM.toOther.locallyPathConnectedSpace
      exact isOpen_connectedComponent
    obtain ⟨x, hx⟩ : (manifoldBoundary 3 (connectedComponent p)).Nonempty := by
      rw [← Canon.image_manifoldBoundary f.symm]
      refine Nonempty.image _ ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
      rw [Canon.mem_manifoldBoundary_closedBall_iff]
      simp
    exact eq_empty_iff_forall_notMem.1 hbd _
      ((Canon.mem_manifoldBoundary_subtype_iff hopen x).1 hx)
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hp
  refine ⟨i₀.pos, fun i r hr hir => ?_⟩
  have huniv : pieceSet D i = univ := by
    refine (isClopen_pieceSet hP i).eq_univ ?_
    obtain ⟨q, hq⟩ := (NormalSurfaces.Haken.isConnected_componentList
      (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList (isTetrahedronList_tetraList hP))
      hr).nonempty
    exact ⟨((pieceEquiv hP hr hir).symm ⟨q, hq⟩).1, Subtype.prop _⟩
  exact ⟨(pieceEquiv hP hr hir).symm.trans ((Homeomorph.setCongr huniv).trans
    ((Homeomorph.Set.univ _).trans g))⟩

/-- The sign as a unit. -/
theorem exists_unit_signOf (e : Bool) : ∃ u : ℤˣ, (u : ℤ) = signOf e := by
  cases e
  · exact ⟨-1, rfl⟩
  · exact ⟨1, rfl⟩

/-- **Matched codes give homeomorphic manifolds.** -/
theorem nonempty_homeomorph_of_isMatched {d : ℕ × List (List ℕ)} {E : DiscDatum}
    (hc : IsTopologicalHaken (tetrahedraSpace c)) (hd : IsTopologicalHaken (tetrahedraSpace d))
    (hD : isDecomposition c D = true) (hE : isDecomposition d E = true)
    (hmatch : ColouredCode.IsMatched RecolouredHomeo (code D) (code E)) :
    Nonempty (tetrahedraSpace c ≃ₜ tetrahedraSpace d) := by
  obtain ⟨τ', π', b, hgen, hpiece⟩ := hmatch
  have hl1 : ∀ F : DiscDatum, (code F).1.length = (colourComponents F).length := fun F => by
    simp [code]
  have hl2 : ∀ F : DiscDatum, (code F).2.length = (pieceLists F).length := fun F => by
    simp [code]
  let τ : Fin (colourComponents D).length ≃ Fin (colourComponents E).length :=
    (finCongr (hl1 D).symm).trans (τ'.trans (finCongr (hl1 E)))
  let π : Fin (pieceLists D).length ≃ Fin (pieceLists E).length :=
    (finCongr (hl2 D).symm).trans (π'.trans (finCongr (hl2 E)))
  obtain ⟨hP, hB, hs, hX, ⟨g⟩⟩ := exists_banded_of_isDecomposition hc hD
  obtain ⟨hQ, hB', hs', hY, ⟨g'⟩⟩ := exists_banded_of_isDecomposition hd hE
  have hR := isTetrahedronList_bandedList hP hB
  have hR' := isTetrahedronList_bandedList hQ hB'
  have hM := isTopologicalManifold_list hc hD
  have hN := isTopologicalManifold_list hd hE
  -- the pieces and their homeomorphisms
  choose r hr hir hcodeD using fun i => exists_pieceOf (D := D) i (Fin.cast (hl2 D).symm i) rfl
  choose s hs₀ hjs hcodeE using fun j => exists_pieceOf (D := E) j (Fin.cast (hl2 E).symm j) rfl
  let τl : List ℕ := List.ofFn fun a => (τ' a : ℕ)
  have hxD : ∀ i, IsPiece (pieceOf D (r i)) := fun i =>
    isPiece_of_mem_code hc hD hM (hcodeD i ▸ List.getElem_mem _)
  have hxE : ∀ j, IsPiece (pieceOf E (s j)) := fun j =>
    isPiece_of_mem_code hd hE hN (hcodeE j ▸ List.getElem_mem _)
  have hh : ∀ i, SignedHomeo ((pieceOf D (r i)).recolour τl) (pieceOf E (s (π i))) b := fun i => by
    have h := hpiece (Fin.cast (hl2 D).symm i)
    have hpi : π' (Fin.cast (hl2 D).symm i) = Fin.cast (hl2 E).symm (π i) := Fin.ext rfl
    have hy : (code E).2[π' (Fin.cast (hl2 D).symm i)] = pieceOf E (s (π i)) :=
      (congrArg (fun k => (code E).2[k]) hpi).trans (hcodeE _)
    simp only [RecolouredHomeo, hcodeD i, hy] at h
    exact h
  choose h hkeep hsign using hh
  have hrT := fun i => mem_of_mem_componentStarts (hr i)
  have hsT := fun j => mem_of_mem_componentStarts (hs₀ j)
  by_cases h0 : (colourComponents D).length = 0
  · -- the closed case
    obtain ⟨hpos, hpc⟩ := exists_homeomorph_piece_of_closed hc hD h0
    obtain ⟨-, hpd⟩ := exists_homeomorph_piece_of_closed hd hE
      ((Fintype.card_fin _).symm.trans ((Fintype.card_congr τ).symm.trans
        ((Fintype.card_fin _).trans h0)))
    obtain ⟨f⟩ := hpc ⟨0, hpos⟩ _ (hrT _) (hir _)
    obtain ⟨f'⟩ := hpd (π ⟨0, hpos⟩) _ (hsT _) (hjs _)
    exact ⟨f.symm.trans ((h ⟨0, hpos⟩).trans f')⟩
  -- the banded manifolds and their cores
  have := hX.1
  have := hX.2.1
  have := hY.1
  have := hY.2.1
  have hne : ∀ {F : DiscDatum}, IsTetrahedronList (bandedList F) →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace (bandedList F)) →
      (colourComponents F).length ≠ 0 →
      (manifoldBoundary 3 (tetrahedraSpace (bandedList F))).Nonempty := fun {F} hRF hMF hF =>
    nonempty_iff_ne_empty.2 fun h => hF ((boundary_eq_empty_iff hRF hMF).1 h)
  have hbX := hne hR hX.2.2.1 h0
  have hbY := hne hR' hY.2.2.1 fun h => h0 ((Fintype.card_fin _).symm.trans
    ((Fintype.card_congr τ).trans ((Fintype.card_fin _).trans h)))
  obtain ⟨oX⟩ := hX.2.2.2.1
  obtain ⟨oY⟩ := hY.2.2.2.1
  let S := bandedDiscs hP hB
  let T := bandedDiscs hQ hB'
  have hK := (S.isOrientableManifold_core
    (NormalSurfaces.Haken.isOrientableManifold_of_orientation hX.2.2.1 oX)).1
  have hL := (T.isOrientableManifold_core
    (NormalSurfaces.Haken.isOrientableManifold_of_orientation hY.2.2.1 oY)).1
  have := hK.locallyPathConnectedSpace
  have := hL.locallyPathConnectedSpace
  obtain ⟨Θ, -, hΘ⟩ := exists_bandedCore hP hB
  obtain ⟨Θ', -, hΘ'⟩ := exists_bandedCore hQ hB'
  obtain ⟨O, hO⟩ := exists_isSignOrientation hR hX.2.2.1
    (Bool.and_eq_true_iff.1 hs).1
  obtain ⟨O', hO'⟩ := exists_isSignOrientation hR' hY.2.2.1
    (Bool.and_eq_true_iff.1 hs').1
  have hcX := isBoundaryColouring_colourSet (D := D) hX.2.2.1
  have hcY := isBoundaryColouring_colourSet (D := E) hY.2.2.1
  obtain ⟨colour, hcolour⟩ := exists_colour hX.2.2.1.toOther S hcX
  obtain ⟨colour', hcolour'⟩ := exists_colour hY.2.2.1.toOther T hcY
  have hC := (isClopen_pieceUnion hP).preimage Θ.continuous
  have hC' := (isClopen_pieceUnion hQ).preimage Θ'.continuous
  have hball : ∀ {F : DiscDatum} {e : ℕ × List (List ℕ)} (hPF : IsTetrahedronList F.1)
      (hBF : isBands F.1 F.2.1 = true) (Φ : (bandedDiscs hPF hBF).core ≃ₜ tetrahedraSpace F.1),
      IsTopologicalHaken (tetrahedraSpace e) → isDecomposition e F = true →
      ∀ x ∉ Φ ⁻¹' pieceUnion F,
        Nonempty (connectedComponent x ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro F e hPF hBF Φ he hF x hx
    obtain ⟨f⟩ := nonempty_connectedComponent_homeomorph_closedBall he hF
      (isTopologicalManifold_list he hF) hx
    refine ⟨(((Φ.image _).trans (Homeomorph.setCongr ?_))).trans f⟩
    rw [← connectedComponentIn_univ, Φ.image_connectedComponentIn (mem_univ x),
      image_univ_of_surjective Φ.surjective, connectedComponentIn_univ]
  let hp : ∀ i, pieceSet D i ≃ₜ pieceSet E (π i) := fun i =>
    (pieceEquiv hP (hrT i) (hir i)).trans
      ((h i).trans (pieceEquiv hQ (hsT (π i)) (hjs (π i))).symm)
  obtain ⟨H, hH⟩ := exists_pieceUnion_homeomorph hP hQ π hp
  let H' : (Θ ⁻¹' pieceUnion D : Set S.core) ≃ₜ (Θ' ⁻¹' pieceUnion E : Set T.core) :=
    (Θ.subtype fun _ => Iff.rfl).trans (H.trans (Θ'.subtype fun _ => Iff.rfl).symm)
  have hH' : ∀ i (z : (Θ ⁻¹' pieceUnion D : Set S.core)) (hz : Θ z.1 ∈ pieceSet D i),
      (Θ' (H' z).1 : tetrahedraSpace E.1) = (hp i ⟨Θ z.1, hz⟩ : tetrahedraSpace E.1) :=
    fun i z hz => by
      rw [← hH i ⟨Θ z.1, z.2⟩ hz]
      exact Θ'.apply_symm_apply _
  -- each piece has boundary
  have hbd : ∀ i, sideList (pieceOf D (r i)).1 ≠ [] := fun i hnil => by
    obtain ⟨q, hq⟩ := (NormalSurfaces.Haken.isConnected_componentList
      (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList (isTetrahedronList_tetraList hP))
      (hrT i)).nonempty
    let q' := (pieceEquiv hP (hrT i) (hir i)).symm ⟨q, hq⟩
    obtain ⟨v, y, hy, hyv⟩ := S.exists_mem_boundary_component hX.2.2.1.toOther hbX (Θ.symm q'.1)
    have hyi : Θ y ∈ pieceSet D i := by
      refine (isClopen_pieceSet hP i).connectedComponent_subset (x := q'.1) q'.2 ?_
      have h1 := Θ.continuous.image_connectedComponent_subset (Θ.symm q'.1) ⟨y, hy, rfl⟩
      rwa [Θ.apply_symm_apply] at h1
    obtain ⟨y₀, -, rfl⟩ := hyv
    refine eq_empty_iff_forall_notMem.1 ((hxD i).manifoldBoundary_eq_empty hnil) _
      ((mem_boundary_pieceEquiv_iff hP (hrT i) (hir i) ⟨_, hyi⟩).2 ?_)
    rw [← Canon.image_manifoldBoundary Θ]
    exact mem_image_of_mem Θ y₀.2
  obtain ⟨u, hu⟩ := exists_unit_signOf b
  suffices hX' : Nonempty (tetrahedraSpace (bandedList D) ≃ₜ tetrahedraSpace (bandedList E)) by
    obtain ⟨f⟩ := hX'
    exact ⟨g.symm.trans (f.trans g')⟩
  refine DiscSystem.nonempty_homeomorph_of_matched hX.2.2.1.toOther hY.2.2.1.toOther hO.1 hO'.1
    hcX (isPreconnected_colourSet hR) hcY (isPreconnected_colourSet hR') hbX hbY S T hK hL colour
    hcolour colour' hcolour' hC (hball hP hB Θ hc hD) hC' (hball hQ hB' Θ' hd hE) H' (e := u)
    ?_ τ (fun z a hza => ?_) fun a => ?_
  · -- the sign, piece by piece
    have hOC := (hO.1.pullback
      (S.isOpenEmbedding_coreInteriorMap hX.2.2.1.toOther).isLocalHomeomorph).pullback
      (isOpenEmbedding_subInteriorMap hC.isOpen).isLocalHomeomorph
    have hOC' := (hO'.1.pullback
      (T.isOpenEmbedding_coreInteriorMap hY.2.2.1.toOther).isLocalHomeomorph).pullback
      (isOpenEmbedding_subInteriorMap hC'.isOpen).isLocalHomeomorph
    refine HasOrientationSign.of_forall_exists_piece hOC hOC'
      (isOpenEmbedding_interiorMap H').injective fun z => ?_
    obtain ⟨i, hzi⟩ := mem_iUnion.1 z.1.2
    have := (hxD i).compactSpace
    have := (hxE (π i)).compactSpace
    have := (hxD i).connectedSpace
    have := (hxE (π i)).connectedSpace
    obtain ⟨Q, hQo⟩ := exists_isSignOrientation (hxD i).isTetrahedronList
      (hxD i).isTopologicalManifold (hxD i).bounds
    obtain ⟨Q', hQo'⟩ := exists_isSignOrientation (hxE (π i)).isTetrahedronList
      (hxE (π i)).isTopologicalManifold (hxE (π i)).bounds
    obtain ⟨j, hj, hjΘ, hsur⟩ := exists_pieceChart hP hB hX.2.2.1.toOther hΘ hO hC (hrT i) (hir i)
      (hxD i) hQo
    obtain ⟨j', hj', hjΘ', -⟩ := exists_pieceChart hQ hB' hY.2.2.1.toOther hΘ' hO' hC'
      (hsT (π i)) (hjs (π i)) (hxE (π i)) hQo'
    obtain ⟨v, hv⟩ := exists_hasOrientationSign_interiorMap
      (hxD i).isTopologicalManifold.toOther hQo.1 hQo'.1 (h i)
    obtain rfl : v = u := Units.ext ((((hasSign_iff_hasOrientationSign
      ((hxD i).recolour τl) (hxE (π i)) (hbd i) hQo hQo' hv b).1 (hsign i))).trans hu.symm)
    obtain ⟨y, rfl⟩ := hsur z hzi
    refine ⟨_, _, Q, j, y, rfl, hQo.1, hj, ?_⟩
    have hcomp := hv.comp hj'
    rw [one_mul] at hcomp
    rw [show (interiorMap H').comp j = j'.comp (interiorMap (h i)) from ?_]
    · exact hcomp
    refine ContinuousMap.ext fun w => Subtype.ext (Subtype.ext (Θ'.injective (Subtype.ext ?_)))
    have hwi : Θ (j w).1.1 ∈ pieceSet D i := by
      have hw := ((pieceEquiv hP (hrT i) (hir i)).symm w.1).2
      rwa [show ((pieceEquiv hP (hrT i) (hir i)).symm w.1).1 = Θ (j w).1.1 from
        Subtype.ext (hjΘ w).symm] at hw
    refine (congrArg Subtype.val (hH' i (j w).1 hwi)).trans ((?_ : _ = _).trans (hjΘ' _).symm)
    exact congrArg (fun q => (h i q).1)
      (Subtype.ext (hjΘ w) : pieceEquiv hP (hrT i) (hir i) ⟨_, hwi⟩ = w.1)
  · -- the colours
    have hzb : z.1 ∈ manifoldBoundary 3 S.core :=
      (S.isBoundaryColouring_coreColour hX.2.2.1.toOther hcX).iUnion_eq.subset
        (mem_iUnion.2 ⟨a, hza⟩)
    have hzP : Θ z.1 ∈ manifoldBoundary 3 (tetrahedraSpace D.1) := by
      rw [← Canon.image_manifoldBoundary Θ]
      exact mem_image_of_mem Θ hzb
    obtain ⟨i, hzi⟩ := mem_iUnion.1 z.2
    let p := pieceEquiv hP (hrT i) (hir i) ⟨Θ z.1, hzi⟩
    have hpb := (mem_boundary_pieceEquiv_iff hP (hrT i) (hir i) ⟨Θ z.1, hzi⟩).2 hzP
    have hqb : h i p ∈ manifoldBoundary 3 (pieceOf E (s (π i))).space := by
      rw [← Canon.image_manifoldBoundary (h i)]
      exact mem_image_of_mem _ hpb
    obtain ⟨w, hw, hpw⟩ := NormalSurfaces.Haken.mem_tetrahedraSpace_iff.1
      ((hxD i).mem_manifoldBoundary_iff.1 hpb)
    obtain ⟨w', hw', hqw⟩ := NormalSurfaces.Haken.mem_tetrahedraSpace_iff.1
      ((hxE (π i)).mem_manifoldBoundary_iff.1 hqb)
    have hcol : ((pieceOf D (r i)).recolour τl).colourOf w = (pieceOf E (s (π i))).colourOf w' :=
      hkeep i p w hw w' hw'
        (NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2 ⟨w, List.mem_singleton_self w, hpw⟩)
        (NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2 ⟨w', List.mem_singleton_self w', hqw⟩)
    have hwD := mem_sideList_of_piece hP (hrT i) hw
    have hwE := mem_sideList_of_piece hQ (hsT (π i)) hw'
    have hhead : ∀ {F : DiscDatum}, IsTetrahedronList F.1 → ∀ {m : List ℕ}, m ∈ sideList F.1 →
        m.getD 0 0 ∈ m := fun {F} hPF {m} hm => by
      rw [List.getD_eq_getElem _ _ (by rw [((mem_sideList_iff hPF).1 hm).2.1]; norm_num)]
      exact List.getElem_mem _
    have hDa := mem_coreColour_side hP hB hX.2.2.1 hΘ hM hwD (hhead hP hwD) (a := a)
      (x := z.1) (NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2
        ⟨w, List.mem_singleton_self w, hpw⟩) hza
    have hzc := (T.isBoundaryColouring_coreColour hY.2.2.1.toOther hcY).iUnion_eq.ge
      (show (H' z).1 ∈ manifoldBoundary 3 T.core by
        rw [← Canon.image_manifoldBoundary Θ'.symm]
        refine ⟨_, ?_, Θ'.symm_apply_apply _⟩
        rw [hH' i z hzi]
        refine (mem_boundary_pieceEquiv_iff hQ (hsT (π i)) (hjs (π i)) _).1 ?_
        show pieceEquiv hQ (hsT (π i)) (hjs (π i))
          ((pieceEquiv hQ (hsT (π i)) (hjs (π i))).symm (h i p)) ∈ manifoldBoundary 3 _
        erw [Homeomorph.apply_symm_apply]
        exact hqb)
    obtain ⟨a', ha'⟩ := mem_iUnion.1 hzc
    have hEa := mem_coreColour_side hQ hB' hY.2.2.1 hΘ' hN hwE (hhead hQ hwE) (a := a')
      (x := (H' z).1) (by
        rw [hH' i z hzi]
        exact NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2
          ⟨w', List.mem_singleton_self w', hqw⟩) ha'
    suffices hτ : τ a = a' by rwa [hτ]
    refine Fin.ext ?_
    have hle : w.getD 0 0 ≤ (pieceOf D (r i)).1.1 :=
      ((mem_sideList_iff hP).1 hwD).2.2.1 _ (hhead hP hwD)
    simp only [PieceInput.colourOf] at hcol
    rw [PieceInput.getD_recolour _ _ hle] at hcol
    change τl.getD ((colours D).getD (w.getD 0 0) 0) 0 =
      (colours E).getD (w'.getD 0 0) 0 at hcol
    rw [hDa, hEa] at hcol
    refine Eq.trans ?_ hcol
    rw [List.getD_eq_getElem _ _ (by simp [τl, hl1]), List.getElem_ofFn]
    rfl
  · refine eulerCharacteristic_colourSet_eq hR hR' ?_
    have h1 := hgen (Fin.cast (hl1 D).symm a)
    simp only [code, Fin.getElem_fin, List.getElem_map] at h1
    exact h1

end LowDimensionalTopology.DiscDatum
