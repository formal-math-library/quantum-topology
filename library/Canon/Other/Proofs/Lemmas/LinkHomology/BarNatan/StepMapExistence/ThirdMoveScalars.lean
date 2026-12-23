import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorRightColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMove

/-!
# Only zero kills the composites at a third move

A surface spanned by links without handles has genus zero and no closed component, so only the
scalar zero kills its value; in particular only zero kills the value of an edge of a cube. The
entries of a third move in the layer of the isotopy, and from a straight state to the bigon, are
isomorphisms, so only zero kills their composites with edges.

## Main results

* `Canon.LinkHomology.eq_zero_of_smul_pointSurface`, `Canon.LinkHomology.eq_zero_of_smul_edgeEntry`;
* `ReidemeisterThreeData.isIso_linkEntry_rightLink_layer`,
  `ReidemeisterThreeData.isIso_linkEntry_rightLink_bigon`, and the same for the mirrored entries
  of the second configuration.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

variable (k : Type*) [CommRing k] {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar}

/-- Only zero kills the value of the surface of linked points without handles. -/
theorem eq_zero_of_smul_pointSurface {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    {R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop} {c : k}
    (h : localValue k _ _ (c • pointSurface k hD hD' B B' R).1 = 0) : c = 0 := by
  classical
  refine (exists_cobordismCoeff_eq_one (k := k) _ (Cobordism.isUndotted_spanned
    (fun C C' => ∃ p q, R p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C')
    (Sum.elim (fun _ => 0) (Sum.elim (fun C' => ((∅ : Finset (MarkedPoint
      D'.toUnorientedDiagram)).filter fun q => closedCircleOf hD' B' q = C').card) fun _ => 0)))
    (fun p hp => ?_) fun p hp => ?_).elim fun x ⟨y, hxy⟩ => ?_
  · obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨a, (Cobordism.mem_linkClass _).2 (.refl a)⟩
  · obtain ⟨K, -, rfl⟩ := Multiset.mem_map.1 hp
    refine ComponentData.genus_eq (g := 0) ?_
    rw [Finset.sum_eq_zero fun b _ => ?_]
    rcases b with b | b | b
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl]
      exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun q hq =>
        Finset.notMem_empty q (Finset.mem_filter.1 hq).1)
    · rfl
  · have h' := congrArg (fun v => v (Pi.single x 1) y)
      ((map_smul (localValue k (stateSmoothing hD B) (stateSmoothing hD' B')) c _).symm.trans h)
    exact (mul_one c).symm.trans
      ((congrArg (c * ·) ((localValue_single _ x y).trans hxy)).symm.trans h')

/-- Only zero kills the value of an edge of a cube. -/
theorem eq_zero_of_smul_edgeEntry {S T : Finset (Fin D.numCrossings)} (hST : S ⋖ T) {c : k}
    (h : localValue k _ _ (c • edgeEntry k hD S T).1 = 0) : c = 0 := by
  obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 hST
  have e := (edgeEntry_eq hD hST (a := a) (Finset.insert_sdiff_cancel ha)).trans
    (congrArg (_ • ·) (pointSurface_eq_stateSaddle k hD hST).symm)
  have h' := eq_zero_of_smul_pointSurface k ((congrArg (fun z => localValue k _ _ z.1)
    ((congrArg (c • ·) e).trans (smul_smul c _ _))).symm.trans h)
  exact (IsUnit.mul_left_eq_zero (isUnit_one.neg.pow _)).1 h'

namespace ReidemeisterThreeData

variable (M : ReidemeisterThreeData D D') (hD hD')

/-- In the layer of the isotopy the entry of the move is an isomorphism. -/
theorem isIso_linkEntry_rightLink_layer {S : Finset (Fin D.numCrossings)}
    (hS : M.crossingC ∈ S) :
    IsIso (linkEntry k hD hD' S (S.image M.samePlace) (M.rightLink S (S.image M.samePlace))) := by
  classical
  obtain ⟨q, B, rfl⟩ : ∃ q B, S = M.blockState true q B :=
    ⟨(decide (M.crossingA ∈ S), decide (M.crossingB ∈ S)),
      Finset.univ.filter fun x => x.1 ∈ S, M.eq_blockState (fun x => by simp) (by simp) (by simp)
        (by simpa using hS)⟩
  rw [rightLink]
  simp only [if_pos hS, if_pos]
  rw [M.image_blockState, M.isotopyPoint_eq]
  exact Eq.mp (congrArg CategoryTheory.IsIso
    (iso₀_hom_eq_pointSurface k hD hD' (M.isTriangleMove.layerEquiv q) B _
    (M.follows_placeMap hD true q.swap (UnorientedVirtualTangleDiagram.Triangle.matches_layer q)
      (fun s hs => (modelSlot_fixed s hs).2) M.circlesAgree_isotopy)
    fun _ => rfl)) (Iso.isIso_hom _)

/-- From a straight state to the bigon the entry of the move is an isomorphism. -/
theorem isIso_linkEntry_rightLink_bigon {S : Finset (Fin D.numCrossings)}
    (hc : M.crossingC ∉ S) (ha : M.crossingA ∈ S) (hb : M.crossingB ∉ S) :
    IsIso (linkEntry k hD hD' S
      (insert (M.samePlace M.crossingB) ((S.image M.samePlace).erase (M.samePlace M.crossingA)))
      (M.rightLink S (insert (M.samePlace M.crossingB)
        ((S.image M.samePlace).erase (M.samePlace M.crossingA))))) := by
  classical
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨B, rfl⟩ : ∃ B, S = M.blockState false (true, false) B :=
    ⟨Finset.univ.filter fun x => x.1 ∈ S,
      M.eq_blockState (fun x => by simp) (by simpa using ha) (by simpa using hb)
        (by simpa using hc)⟩
  obtain ⟨ho', ha', hb', hc'⟩ := M.mem_blockState' (i := false) (q := (false, true)) (B := B)
  have hbig : insert (M.samePlace M.crossingB)
      (((M.blockState false (true, false) B).image M.samePlace).erase (M.samePlace M.crossingA)) =
      M.blockState' false (true, false) B := by
    rw [M.image_blockState]
    refine M.eq_blockState' (fun x => ?_) ?_ ?_ ?_
    · simp [ho' x, M.samePlace_injective.eq_iff, show x.1 ≠ M.crossingB from Ne.symm (x.2 1),
        show x.1 ≠ M.crossingA from Ne.symm (x.2 0)]
    · simp [M.samePlace_injective.eq_iff, hab]
    · simp
    · simp [hc', M.samePlace_injective.eq_iff, hac.symm, hbc.symm]
  rw [rightLink]
  simp only [if_neg hc, if_pos]
  rw [hbig, M.bigonPoint_eq]
  exact Eq.mp (congrArg CategoryTheory.IsIso
    (iso₀_hom_eq_pointSurface k hD hD' M.isTriangleMove.middleEquiv B _
    (M.follows_placeMap hD false (true, false)
      UnorientedVirtualTangleDiagram.Triangle.matches_middle
      (fun s hs => (modelSlot_fixed s hs).1) M.circlesAgree_bigon)
    fun _ => rfl)) (Iso.isIso_hom _)

variable (N : ReidemeisterThreeData D.mirror D'.mirror)

/-- A unit times an isomorphism is one. -/
private theorem isIso_smul {X Y : UndottedCob k 0} (u : k) (hu : IsUnit u) (f : X ⟶ Y) [IsIso f] :
    IsIso (u • f) := by
  obtain ⟨u, rfl⟩ := hu
  exact ⟨⟨((u⁻¹ : kˣ) : k) • inv f, by simp [Linear.smul_comp, Linear.comp_smul, smul_smul],
    by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]⟩⟩

/-- In the layer of the isotopy the mirrored entry of the move is an isomorphism. -/
theorem isIso_mirrorEntry_rightLink_layer {J : Finset (Fin D.numCrossings)}
    {A : Finset (Fin D'.numCrossings)} (hJ : N.crossingC ∈ (Jᶜ : Finset (Fin D.numCrossings)))
    (hA : (Aᶜ : Finset (Fin D'.numCrossings)) =
      (Jᶜ : Finset (Fin D.numCrossings)).image N.samePlace) :
    IsIso (mirrorEntry k hD' hD A J (N.rightLink (Jᶜ : Finset (Fin D.numCrossings))
      (Aᶜ : Finset (Fin D'.numCrossings)))) := by
  classical
  obtain ⟨q, B, rfl⟩ : ∃ q B, J = N.mirrorBlock true q B := by
    have key : ∀ X : Finset (Fin D.mirror.numCrossings), N.crossingC ∈ X →
        ∃ q B, X = N.blockState true q B := fun X h =>
      ⟨(decide (N.crossingA ∈ X), decide (N.crossingB ∈ X)), Finset.univ.filter fun x => x.1 ∈ X,
        N.eq_blockState (fun x => by simp) (by simp) (by simp) (by simpa using h)⟩
    obtain ⟨q, B, e⟩ := key (Jᶜ : Finset (Fin D.numCrossings)) hJ
    refine ⟨(!q.2, !q.1), Bᶜ, compl_injective (e.trans ?_)⟩
    rw [N.compl_mirrorBlock]
    simp
  obtain rfl : A = N.mirrorBlock' true q.swap B :=
    compl_injective (hA.trans (N.image_compl_mirrorBlock))
  unfold mirrorEntry
  rw [show N.rightLink _ _ = some fun p p' => p' = N.isotopyPoint p from
    (if_pos hJ).trans (if_pos hA), N.isotopyPoint_eq]
  simp only [linkEntry, Option.map_some, Option.elim_some, mirrorPoint_links_eq]
  have e := relabelIso_inv_eq_pointSurface k hD hD' _
    (circleEquiv_closedCircleOf hD hD' (N.isTriangleMove_mirror.layerEquiv q) B _
      (N.follows_mirrorPlaceEquiv hD true q.swap
        (UnorientedVirtualTangleDiagram.Triangle.matches_layer q)
        (fun s hs => (modelSlot_fixed s hs).2) N.circlesAgree_mirror_isotopy)
      fun _ => rfl) (Cobordism.matching_eq_of_isEmpty _ _)
  have := Eq.mp (congrArg CategoryTheory.IsIso e) (Iso.isIso_inv _)
  exact isIso_smul k _ (isUnit_one.neg.pow _) _

/-- From a straight state to the bigon the mirrored entry of the move is an isomorphism. -/
theorem isIso_mirrorEntry_rightLink_bigon {J : Finset (Fin D.numCrossings)}
    {A : Finset (Fin D'.numCrossings)} (hc : N.crossingC ∉ (Jᶜ : Finset (Fin D.numCrossings)))
    (ha : N.crossingA ∈ (Jᶜ : Finset (Fin D.numCrossings)))
    (hb : N.crossingB ∉ (Jᶜ : Finset (Fin D.numCrossings)))
    (hA : (Aᶜ : Finset (Fin D'.numCrossings)) = insert (N.samePlace N.crossingB)
      (((Jᶜ : Finset (Fin D.numCrossings)).image N.samePlace).erase
        (N.samePlace N.crossingA))) :
    IsIso (mirrorEntry k hD' hD A J (N.rightLink (Jᶜ : Finset (Fin D.numCrossings))
      (Aᶜ : Finset (Fin D'.numCrossings)))) := by
  classical
  obtain ⟨hab, hac, hbc⟩ := N.crossing_ne
  obtain ⟨B, rfl⟩ : ∃ B, J = N.mirrorBlock false (true, false) B := by
    have key : ∀ X : Finset (Fin D.mirror.numCrossings), N.crossingC ∉ X → N.crossingA ∈ X →
        N.crossingB ∉ X → ∃ B, X = N.blockState false (true, false) B := fun X hc ha hb =>
      ⟨Finset.univ.filter fun x => x.1 ∈ X, N.eq_blockState (fun x => by simp)
        (by simpa using ha) (by simpa using hb) (by simpa using hc)⟩
    obtain ⟨B, e⟩ := key (Jᶜ : Finset (Fin D.numCrossings)) hc ha hb
    refine ⟨Bᶜ, compl_injective (e.trans ?_)⟩
    rw [N.compl_mirrorBlock]
    simp
  obtain rfl : A = N.mirrorBlock' false (true, false) B := by
    refine compl_injective (hA.trans ?_)
    rw [N.compl_mirrorBlock, N.image_blockState, N.compl_mirrorBlock']
    obtain ⟨ho', ha', hb', hc'⟩ := N.mem_blockState' (i := false) (q := (false, true)) (B := Bᶜ)
    refine N.eq_blockState' (fun x => ?_) ?_ ?_ ?_
    · simp [ho' x, N.samePlace_injective.eq_iff, show x.1 ≠ N.crossingB from Ne.symm (x.2 1),
        show x.1 ≠ N.crossingA from Ne.symm (x.2 0)]
    · simp [N.samePlace_injective.eq_iff, hab]
    · simp
    · simp [hc', N.samePlace_injective.eq_iff, hac.symm, hbc.symm]
  unfold mirrorEntry
  rw [show N.rightLink _ _ = some fun p p' => p' = N.bigonPoint p from
    (if_neg hc).trans (if_pos hA), N.bigonPoint_eq]
  simp only [linkEntry, Option.map_some, Option.elim_some, mirrorPoint_links_eq]
  have e := relabelIso_inv_eq_pointSurface k hD hD' _
    (circleEquiv_closedCircleOf hD hD' N.isTriangleMove_mirror.middleEquiv B _
      (N.follows_mirrorPlaceEquiv hD false (true, false)
        UnorientedVirtualTangleDiagram.Triangle.matches_middle
        (fun s hs => (modelSlot_fixed s hs).1) N.circlesAgree_mirror_bigon) fun _ => rfl)
    (Cobordism.matching_eq_of_isEmpty _ _)
  have := Eq.mp (congrArg CategoryTheory.IsIso e) (Iso.isIso_inv _)
  exact isIso_smul k _ (isUnit_one.neg.pow _) _

end ReidemeisterThreeData

end Canon.LinkHomology
