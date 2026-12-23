import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CutSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Refinement
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SignRigidity
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap

/-!
# A relabelling through cuts

Two diagrams that differ by a relabelling are cut along one arc diagram into pieces that differ by
renumberings. Then the formal map of the relabelling is, up to one sign, the map of the two cuts
given by the renumbering isomorphisms of the pieces.

## Main results

* `Canon.BarNatan.Cut.followsPoints_relabel`;
* `Canon.BarNatan.Cut.map_eq_or_eq_neg_relabel`.
-/

noncomputable section

namespace Canon.BarNatan.Cut

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram LinkHomology Sum

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (σ : ∀ i, Fin (T i).numCrossings ≃ Fin (T' i).numCrossings)
  (τ : ∀ i, Fin (T i).numFreeCircles ≃ Fin (T' i).numFreeCircles) (M : D.Relabelling D')

/-- The points of the renumbered pieces as those of the pieces. -/
abbrev renumberSpot (i : Fin d) : (c'.pieces i).Spot → (c.pieces i).Spot :=
  ((renumberPlace (D := c.pieces i) (D' := c'.pieces i) (σ i)).sumCongr (τ i)).symm

variable {σ M} (hc : ∀ i x, M.crossing (c.crossing ⟨i, x⟩) = c'.crossing ⟨i, σ i x⟩)

include hc in
/-- A relabelling that respects the cuts at the crossings and at the free circles follows the
points. -/
theorem followsPoints_relabel
    (hfree : ∀ B f, ArcCode.fillCircle c.pieces hT A B
        (c.mapSpot c' (c.renumberSpot c' σ τ) (c'.closedPoint (inr (M.circle f)))) =
      ArcCode.fillCircle c.pieces hT A B (c.closedPoint (inr f)))
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    c.FollowsPoints c' hT B (c.renumberSpot c' σ τ) M.point := by
  rintro (⟨x, r⟩ | f)
  · obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective x
    show ArcCode.fillCircle c.pieces hT A B (c.mapSpot c' _ (c'.spot
      (inl (inl (M.crossing (c.crossing ⟨i, a⟩), r))))) =
        ArcCode.fillCircle c.pieces hT A B (c.spot (inl (inl (c.crossing ⟨i, a⟩, r))))
    rw [hc, c'.spot_crossing, c.spot_crossing]
    congr 1
    refine congrArg (inl ∘ inl) (congrArg (Sigma.mk i) ?_)
    exact (Equiv.symm_apply_eq _).2 rfl
  · exact hfree B f

variable {τ} (hsign : ∀ i x, (T' i).isPositive (σ i x) = (T i).isPositive x)
  (hσ : ∀ i, IsRenumbering (D := c.pieces i) (D' := c'.pieces i) (σ i))

include hc in
/-- The states of the cuts go along. -/
theorem state_map (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (c'.state fun i => (B i).map (σ i).toEmbedding) = (c.state B).image M.crossing := by
  ext y
  obtain ⟨y, rfl⟩ := M.crossing.surjective y
  obtain ⟨⟨i, a⟩, rfl⟩ := c.crossing.surjective y
  exact (iff_of_eq (congrArg (fun y => y ∈ c'.state fun i => (B i).map (σ i).toEmbedding)
    (hc i a))).trans (c'.crossing_mem_state.trans ((Finset.mem_map' _).trans
      (c.crossing_mem_state.symm.trans M.crossing.injective.mem_finset_image.symm)))

/-- The summands of the tensor product, renumbered. -/
def renumberSummand (r : ℤ) : TensorLayer ℤ T hT r ≃ TensorLayer ℤ T' hT' r :=
  (Equiv.piCongrRight fun i => Equiv.sigmaCongrRight fun s =>
    (renumberLayer (σ i) (hsign i) s : (T i).Layer s ≃ (T' i).Layer s)).subtypeEquiv fun _ =>
      Iff.rfl

variable (τ)

/-- The circles of the filling at a family of states as those at the renumbered one in the
diagram. -/
def summandCircle (r : ℤ) (z : TensorLayer ℤ T hT r) :
    (A.fillSmoothing (ArcCode.stateFamily c.pieces hT fun i => summandState (z.1 i))).Circle ≃
      (stateSmoothing hD' (c'.state fun i =>
        summandState ((renumberSummand hT hT' hsign r z).1 i))).Circle :=
  (A.circleEquiv (fun i => renumberCircle (σ i) (hσ i) (τ i) (hT i) (hT' i) (summandState (z.1 i)))
      fun i => (hσ i).matching_eq (hT i) (hT' i) _).trans
    (c'.circleEquiv hT' hD' fun i => summandState ((renumberSummand hT hT' hsign r z).1 i))

/-- The renaming cylinders along it. -/
abbrev summandCylinder (r : ℤ) (z : TensorLayer ℤ T hT r) :
    (A.cobFunctor ℤ).obj (fun i => ⟨ArcCode.stateFamily c.pieces hT
        (fun i => summandState (z.1 i)) i⟩) ≅
      ⟨stateSmoothing hD' (c'.state fun i =>
        summandState ((renumberSummand hT hT' hsign r z).1 i))⟩ :=
  UndottedCob.relabelIso (c.summandCircle c' hT hT' hD' τ hsign hσ r z)
    (Cobordism.matching_eq_of_isEmpty _ _)

variable {τ} {f : ∀ i, (T i).bracket ℤ (hT i) ⟶ (T' i).bracket ℤ (hT' i)}
  (hf : ∀ i r (B : (T i).Layer r), (f i).f r B (renumberLayer (σ i) (hsign i) r B) =
    (renumberState ℤ (hσ i) (τ i) (hT i) (hT' i) B.1).hom)
  (hf0 : ∀ i r (B : (T i).Layer r) B', B' ≠ renumberLayer (σ i) (hsign i) r B →
    (f i).f r B B' = 0)

include hf hf0 in
/-- The renumbering isomorphisms of the pieces, tensored, send each summand to the renumbered one
by signed cylinders. -/
theorem renumber_entry (r : ℤ) (z : TensorLayer ℤ T hT r) :
    (∃ n : ℕ, ((A.cobFunctor ℤ).tensorMap f ≫ (c'.iso hT' hD' ℤ).hom).f r z
        (c'.layerEquiv hT' r (renumberSummand hT hT' hsign r z)) =
      ((-1) ^ n : ℤ) • (c.summandCylinder c' hT hT' hD' τ hsign hσ r z).hom) ∧
      ∀ L, L ≠ c'.layerEquiv hT' r (renumberSummand hT hT' hsign r z) →
        ((A.cobFunctor ℤ).tensorMap f ≫ (c'.iso hT' hD' ℤ).hom).f r z L = 0 := by
  set y := renumberSummand hT hT' hsign r z
  have hrow : ∀ y' : TensorLayer ℤ T' hT' r, y' ≠ y →
      ((A.cobFunctor ℤ).tensorMap f).f r z y' = 0 := by
    intro y' hy
    obtain ⟨i, hi⟩ : ∃ i, y'.1 i ≠ y.1 i := by
      by_contra hcon
      exact hy (Subtype.ext (funext fun i => not_not.1 fun e => hcon ⟨i, e⟩))
    have hoff : ∀ b : Σ s, (((T' i).bracket ℤ (hT' i)).X s).ι,
        b ≠ ⟨(z.1 i).1, renumberLayer (σ i) (hsign i) _ (z.1 i).2⟩ →
        HomologicalComplex.homEntry (f i) (z.1 i) b = 0 := by
      rintro ⟨s, a⟩ hb
      by_cases hdeg : (z.1 i).1 = s
      · subst hdeg
        rw [HomologicalComplex.homEntry, HomologicalComplex.degreeMatrix_self]
        exact hf0 i _ _ _ fun e => hb (e ▸ rfl)
      · exact HomologicalComplex.homEntry_of_ne _ hdeg
    exact (Functor.tensorMap_f_apply _ _ r z y').trans
      (Functor.map_eq_zero_of_coord _ i (hoff _ hi))
  refine ⟨?_, fun L hL => (entry_comp (((A.cobFunctor ℤ).tensorMap f).f r)
    ((c'.iso hT' hD' ℤ).hom.f r) z y L hrow).trans
      ((congrArg (_ ≫ ·) (c'.iso_entry_eq_zero hT' hD' hL)).trans Limits.comp_zero)⟩
  obtain ⟨m, hm⟩ := c'.iso_entry (R := ℤ) hT' hD' r y
  refine ⟨(∑ i, invertedPairs (σ i) (summandState (z.1 i))) + m, ?_⟩
  refine (entry_comp (((A.cobFunctor ℤ).tensorMap f).f r) ((c'.iso hT' hD' ℤ).hom.f r) z y _
    hrow).trans ?_
  have hA : ((A.cobFunctor ℤ).tensorMap f).f r z y =
      ((-1) ^ (∑ i, invertedPairs (σ i) (summandState (z.1 i))) : ℤ) •
        (UndottedCob.relabelIso (A.circleEquiv
          (fun i => renumberCircle (σ i) (hσ i) (τ i) (hT i) (hT' i) (summandState (z.1 i)))
            fun i => (hσ i).matching_eq (hT i) (hT' i) _)
          (A.fillSmoothing_matching_eq fun i => (hσ i).matching_eq (hT i) (hT' i) _)).hom := by
    refine (Functor.tensorMap_f_apply _ _ r z _).trans ?_
    refine Eq.trans (congrArg (A.cobFunctor ℤ).map (funext fun i => ?_))
      ((A.cobFunctor_map_smul (fun i => ((-1) ^ invertedPairs (σ i) (summandState (z.1 i)) : ℤ))
        _).trans
        (congrArg₂ (· • ·) (Finset.prod_pow_eq_pow_sum _ _ _) (A.cobFunctor_map_relabel _ _ ℤ)))
    show HomologicalComplex.homEntry (f i) (z.1 i)
      ⟨(z.1 i).1, renumberLayer (σ i) (hsign i) _ (z.1 i).2⟩ = _
    rw [HomologicalComplex.homEntry, HomologicalComplex.degreeMatrix_self]
    exact hf i _ _
  refine (congrArg₂ (· ≫ ·) hA hm).trans ?_
  refine (UndottedCob.neg_one_pow_smul_comp _ _ _ _).trans (congrArg _ ?_)
  exact (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _)
    (UndottedCob.isUndotted_relabel _ _)).trans
      (Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_relabel _ _ _ _)))

variable (hfollow : ∀ B, c.FollowsPoints c' hT B (c.renumberSpot c' σ τ) M.point)
  {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD'}
  (hφ : (MovieStep.relabel M).IsFormalStepMap ℤ hD hD' φ)

include hc hfollow hφ in
/-- The map of the relabelling sends each summand to the renumbered one by signed cylinders. -/
theorem relabel_entry (r : ℤ) (z : TensorLayer ℤ T hT r) :
    (∃ n : ℕ, ((c.iso hT hD ℤ).hom ≫ φ).f r z
        (c'.layerEquiv hT' r (renumberSummand hT hT' hsign r z)) =
      ((-1) ^ n : ℤ) • (c.summandCylinder c' hT hT' hD' τ hsign hσ r z).hom) ∧
      ∀ L, L ≠ c'.layerEquiv hT' r (renumberSummand hT hT' hsign r z) →
        ((c.iso hT hD ℤ).hom ≫ φ).f r z L = 0 := by
  set y := renumberSummand hT hT' hsign r z
  have hrow : ∀ x, x ≠ c.layerEquiv hT r z → (c.iso hT hD ℤ).hom.f r z x = 0 :=
    fun x hx => c.iso_entry_eq_zero hT hD hx
  have hstate : layerState (c'.layerEquiv hT' r y) =
      (layerState (c.layerEquiv hT r z)).image M.crossing :=
    c.state_map c' hc _
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨q, hq⟩ := c.iso_entry (R := ℤ) hT hD r z
    have hθ := fun i => (hσ i).matching_eq (hT i) (hT' i) (summandState (z.1 i))
    have hentry : φ.f r (c.layerEquiv hT r z) (c'.layerEquiv hT' r y) =
        ((-1) ^ inversionsOn M.crossing (layerState (c.layerEquiv hT r z)) : ℤ) •
          (UndottedCob.relabelIso (c.renameCircle c' hT hT' hD hD'
            (fun i => renumberCircle (σ i) (hσ i) (τ i) (hT i) (hT' i) (summandState (z.1 i))) hθ)
            (Cobordism.matching_eq_of_isEmpty _ _)).hom := by
      refine (hφ r _ _).trans ((if_pos hstate).trans (congrArg _ ?_))
      exact c.pointSurface_eq_relabel_fill c' hT hT' hD hD' _ hθ
        (fun i w => ((hσ i).stateComponent_eq (τ i) (hT i) (hT' i) _ _).trans
          (congrArg _ (((renumberPlace (σ i)).sumCongr (τ i)).apply_symm_apply w))) (hfollow _) ℤ
    refine ⟨q + inversionsOn M.crossing (layerState (c.layerEquiv hT r z)), ?_⟩
    refine (entry_comp ((c.iso hT hD ℤ).hom.f r) (φ.f r) z (c.layerEquiv hT r z) _ hrow).trans
      ((congrArg₂ (· ≫ ·) hq hentry).trans ?_)
    refine (UndottedCob.neg_one_pow_smul_comp _ _ _ _).trans (congrArg _ ?_)
    refine (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _)
      (UndottedCob.isUndotted_relabel _ _)).trans ?_
    refine Subtype.ext (congrArg (localClass _)
      ((Cobordism.relabel_comp_relabel _ _ _ _).trans ?_))
    congr 1
    refine (Equiv.trans_assoc _ _ _).symm.trans ?_
    exact (congrArg (fun e => Equiv.trans e _) (Equiv.self_trans_symm _)).trans
      (Equiv.refl_trans _)
  · refine (entry_comp ((c.iso hT hD ℤ).hom.f r) (φ.f r) z (c.layerEquiv hT r z) L hrow).trans ?_
    refine (congrArg (_ ≫ ·) ((hφ r _ L).trans (if_neg fun h => hL ?_))).trans Limits.comp_zero
    exact Subtype.ext (h.trans hstate.symm)

include hc hσ hf hf0 hfollow hφ in
/-- **A relabelling through cuts.** The formal map of a relabelling that respects two cuts is,
up to one sign, the map given by the renumbering isomorphisms of the pieces. -/
theorem map_eq_or_eq_neg_relabel : c.map c' hD hD' f = φ ∨ c.map c' hD hD' f = -φ := by
  suffices (c.iso hT hD ℤ).hom ≫ φ =
      (A.cobFunctor ℤ).tensorMap f ≫ (c'.iso hT' hD' ℤ).hom ∨ (c.iso hT hD ℤ).hom ≫ φ =
      -((A.cobFunctor ℤ).tensorMap f ≫ (c'.iso hT' hD' ℤ).hom) by
    refine this.imp (fun h => ?_) fun h => ?_
    · rw [map, ← h, Iso.inv_hom_id_assoc]
    · rw [map, ← neg_eq_iff_eq_neg.2 h, Preadditive.comp_neg, Iso.inv_hom_id_assoc]
  choose n hn using fun r z => (c.renumber_entry c' hT hT' hD' hsign hσ hf hf0 r z).1
  refine eq_or_eq_neg_of_entries hD' _ _
    (fun r => (renumberSummand hT hT' hsign r).trans (c'.layerEquiv hT' r))
    (fun r z => UndottedCob.signedIso (n r z) (c.summandCylinder c' hT hT' hD' τ hsign hσ r z)) hn
    (fun r z L hL => (c.renumber_entry c' hT hT' hD' hsign hσ hf hf0 r z).2 L hL) (fun r z => ?_)
    fun r z L hL => (c.relabel_entry c' hT hT' hD hD' hc hsign hσ hfollow hφ r z).2 L hL
  obtain ⟨p, hp⟩ := (c.relabel_entry c' hT hT' hD hD' hc hsign hσ hfollow hφ r z).1
  show ((c.iso hT hD ℤ).hom ≫ φ).f r z _ = ((-1) ^ n r z : ℤ) • _ ∨
    ((c.iso hT hD ℤ).hom ≫ φ).f r z _ = -(((-1) ^ n r z : ℤ) • _)
  rcases neg_one_pow_eq_or ℤ (n r z) with e₁ | e₁ <;> rcases neg_one_pow_eq_or ℤ p with e₂ | e₂ <;>
    rw [e₁] <;> rw [e₂] at hp
  · exact .inl hp
  · exact .inr (hp.trans ((neg_one_smul ℤ _).trans (congrArg Neg.neg (one_smul ℤ _).symm)))
  · exact .inr (hp.trans ((one_smul ℤ _).trans ((neg_neg _).symm.trans
      (congrArg Neg.neg (neg_one_smul ℤ _).symm))))
  · exact .inl hp

end Canon.BarNatan.Cut

end
