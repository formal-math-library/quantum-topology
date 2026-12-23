import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketRenumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ExtendedSpanned
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.BracketSymmetry
import Canon.Other.Proofs.Lemmas.LinkHomology.MorseMoves

/-!
# The formal map of a relabelling

Renamed cylinders carry each saddle of a cube to the saddle of the renamed edge, and the sign of
the reordering of the `1`-smoothed crossings turns the signs of the edges into one another. So a
relabelling has a formal chain map.
-/

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram Sum CategoryTheory

variable (k : Type*) [CommRing k] {D D' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) (M : D.Relabelling D')
  (B : Finset (Fin D.numCrossings))

/-- Renamed points lie on one circle of the renamed state exactly when the points lie on one. -/
theorem closedCircleOf_relabel_iff (p q : MarkedPoint D.toUnorientedDiagram) :
    closedCircleOf hD' (B.image M.crossing) (M.point p) =
        closedCircleOf hD' (B.image M.crossing) (M.point q) ↔
      closedCircleOf hD B p = closedCircleOf hD B q := by
  refine (closedCircleOf_eq_iff hD' _ _).trans (Iff.trans ?_ (closedCircleOf_eq_iff hD _ _).symm)
  have h := M.slotMatch.circleOf_point_iff B p q
  rw [show M.slotMatch.stateEquiv B = B.image M.crossing from by
    simp [SlotMatch.stateEquiv, LinkDiagram.Relabelling.slotMatch, Finset.map_eq_image],
    slotMatch_point] at h
  exact h

/-- The circles of a state, renamed. -/
noncomputable def relabelCircle :
    (stateSmoothing hD B).Circle ≃ (stateSmoothing hD' (B.image M.crossing)).Circle :=
  Equiv.ofBijective
    (fun C => closedCircleOf hD' (B.image M.crossing)
      (M.point (Function.surjInv (closedCircleOf_surjective hD) C)))
    ⟨fun C C' h => (Function.surjInv_eq (closedCircleOf_surjective hD) C).symm.trans
        (((closedCircleOf_relabel_iff hD hD' M B _ _).1 h).trans
          (Function.surjInv_eq (closedCircleOf_surjective hD) C')),
      fun C => by
        obtain ⟨q, rfl⟩ := closedCircleOf_surjective hD' C
        obtain ⟨p, rfl⟩ : ∃ p, M.point p = q :=
          (slotMatch_point M) ▸ M.slotMatch.point.surjective q
        exact ⟨closedCircleOf hD B p, (closedCircleOf_relabel_iff hD hD' M B _ _).2
          (Function.surjInv_eq (closedCircleOf_surjective hD) _)⟩⟩

theorem relabelCircle_closedCircleOf (p : MarkedPoint D.toUnorientedDiagram) :
    relabelCircle hD hD' M B (closedCircleOf hD B p) =
      closedCircleOf hD' (B.image M.crossing) (M.point p) :=
  (closedCircleOf_relabel_iff hD hD' M B _ _).2
    (Function.surjInv_eq (closedCircleOf_surjective hD) _)

theorem relabel_matching :
    (stateSmoothing hD' (B.image M.crossing)).matching = (stateSmoothing hD B).matching :=
  PlanarMatching.ext (funext fun x => x.elim (fun i => i.elim0) fun i => i.elim0)

/-- The surface of renamed points is that of the renaming cylinders. -/
theorem pointSurface_relabel :
    pointSurface k hD hD' B (B.image M.crossing) (fun p q => q = M.point p) =
      UndottedCob.ofCobordism
        (Cobordism.relabel (relabelCircle hD hD' M B) (relabel_matching hD hD' M B))
        (UndottedCob.isUndotted_relabel _ _) :=
  pointSurface_eq_relabel k hD hD' _ _ _ (relabelCircle_closedCircleOf hD hD' M B)

/-- Renaming carries the surfaces of the edges along. -/
theorem relabel_comp_stateSaddle {C : Finset (Fin D.numCrossings)} (h : B ⋖ C)
    (h' : B.image M.crossing ⋖ C.image M.crossing) :
    (Cobordism.relabel (relabelCircle hD hD' M B) (relabel_matching hD hD' M B)).comp
        (stateSaddle hD' h') =
      (stateSaddle hD h).comp
        (Cobordism.relabel (relabelCircle hD hD' M C) (relabel_matching hD hD' M C)) := by
  classical
  refine Cobordism.relabel_comp_eq _ _ _ _ _ _ ?_
  refine (spanned_components_stateSaddle hD' h').symm.trans
    ((Cobordism.spanned_components_map _ _ _ _ (fun X Y => ?_) _ _ fun a => ?_).trans
      (congrArg (Multiset.map _) (spanned_components_stateSaddle hD h)))
  · constructor
    · rintro ⟨q, _, rfl, hX, hY⟩
      obtain ⟨p, rfl⟩ : ∃ p, M.point p = q :=
        (slotMatch_point M) ▸ M.slotMatch.point.surjective q
      exact ⟨p, p, rfl, (relabelCircle hD hD' M B).injective
          ((relabelCircle_closedCircleOf hD hD' M B p).trans hX),
        (relabelCircle hD hD' M C).injective
          ((relabelCircle_closedCircleOf hD hD' M C p).trans hY)⟩
    · rintro ⟨p, _, rfl, rfl, rfl⟩
      exact ⟨M.point p, _, rfl, (relabelCircle_closedCircleOf hD hD' M B p).symm,
        (relabelCircle_closedCircleOf hD hD' M C p).symm⟩
  · rcases a with a | a | a <;> rfl

/-- The signed renaming cylinders carry the edges of one cube to those of the other. -/
theorem relabelEntry_comp_edgeEntry (C : Finset (Fin D.numCrossings)) :
    MovieStep.relabelEntry k hD hD' M B (B.image M.crossing) ≫
        edgeEntry k hD' (B.image M.crossing) (C.image M.crossing) =
      edgeEntry k hD B C ≫ MovieStep.relabelEntry k hD hD' M C (C.image M.crossing) := by
  classical
  have hR : ∀ X : Finset (Fin D.numCrossings),
      MovieStep.relabelEntry k hD hD' M X (X.image M.crossing) =
        ((-1) ^ inversionsOn M.crossing X : k) • UndottedCob.ofCobordism
          (Cobordism.relabel (relabelCircle hD hD' M X) (relabel_matching hD hD' M X))
          (UndottedCob.isUndotted_relabel _ _) := fun X =>
    (if_pos rfl).trans (congrArg _ (pointSurface_relabel k hD hD' M X))
  by_cases h : B ⋖ C
  · obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 h
    have ha' : M.crossing a ∉ B.image M.crossing := by simpa using ha
    have hins : (insert a B).image M.crossing = insert (M.crossing a) (B.image M.crossing) :=
      Finset.image_insert _ _ _
    have h' : B.image M.crossing ⋖ (insert a B).image M.crossing :=
      hins ▸ Finset.covBy_insert ha'
    rw [hR, hR]
    refine (congrArg (_ ≫ ·) (edgeEntry_eq hD' h' (a := M.crossing a)
      (hins ▸ Finset.insert_sdiff_cancel ha'))).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _)
      (edgeEntry_eq hD h (a := a) (Finset.insert_sdiff_cancel ha))).symm
    refine (UnorientedVirtualTangleDiagram.smul_ofCobordism_comp _ _ _ _ _ _).trans
      (Eq.trans ?_ (UnorientedVirtualTangleDiagram.smul_ofCobordism_comp _ _ _ _ _ _).symm)
    refine congrArg₂ (· • ·) ?_ ?_
    · rw [← pow_add, ← pow_add]
      refine neg_one_pow_congr ?_
      have hev := M.slotMatch.even_inversionsOn_insert (a := a) (B := B) ha
      have hlt : ∀ (n : ℕ) (S : Finset (Fin n)) (x : Fin n), x ∉ S →
          (S.filter fun c => x < c).card + (S.filter fun c => c < x).card = S.card := by
        intro n S x hx
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h h' => h.asymm h')]
        congr 1
        ext y
        simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hy =>
          (lt_or_gt_of_ne fun e : y = x => hx (e ▸ hy)).symm.imp (⟨hy, ·⟩) (⟨hy, ·⟩)⟩
      have e₁ := hlt _ B a ha
      have e₂ := hlt _ (B.image M.crossing) (M.crossing a) ha'
      rw [Finset.card_image_of_injective _ M.crossing.injective] at e₂
      rw [Finset.map_eq_image] at hev
      change Even (_ + (B.filter fun c => a < c).card +
        ((B.image M.crossing).filter fun c => M.crossing a < c).card) at hev
      simp only [Nat.even_add] at hev ⊢
      have e₁' := congrArg Even e₁
      have e₂' := congrArg Even e₂
      simp only [Nat.even_add, eq_iff_iff] at e₁' e₂'
      tauto
    · congr 1
      exact relabel_comp_stateSaddle hD hD' M B h h'
  · have h' : ¬ B.image M.crossing ⋖ C.image M.crossing := fun h' => h <| by
      obtain ⟨a', ha', e⟩ := Finset.covBy_iff_exists_insert.1 h'
      obtain ⟨a, rfl⟩ := M.crossing.surjective a'
      refine Finset.covBy_iff_exists_insert.2 ⟨a, fun h => ha' (Finset.mem_image_of_mem _ h), ?_⟩
      exact Finset.image_injective M.crossing.injective ((Finset.image_insert _ _ _).trans e)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (edgeEntry_of_not_covBy h)).trans Limits.zero_comp).symm
    exact (congrArg (_ ≫ ·) (edgeEntry_of_not_covBy h')).trans Limits.comp_zero

/-- Every relabelling of planar diagrams has a formal chain map. -/
theorem exists_isFormalStepMap_relabel :
    ∃ φ, (MovieStep.relabel M).IsFormalStepMap k hD hD' φ := by
  classical
  refine exists_hom_of_entries k hD hD' (MovieStep.relabelEntry k hD hD' M) fun r B C' => ?_
  have hneg : (VirtualTangleDiagram.ofLinkDiagram D').numNegative =
      (VirtualTangleDiagram.ofLinkDiagram D).numNegative := numNegative_eq_of_relabelling M
  have hlayer : ∀ (r : ℤ) (X : (VirtualTangleDiagram.ofLinkDiagram D).Layer r),
      (((layerState X).image M.crossing).card : ℤ) -
        (VirtualTangleDiagram.ofLinkDiagram D').numNegative = r := by
    intro r X
    rw [Finset.card_image_of_injective _ M.crossing.injective, hneg]
    exact X.2
  obtain ⟨C, rfl⟩ : ∃ C : (VirtualTangleDiagram.ofLinkDiagram D).Layer (r + 1),
      (⟨_, hlayer _ C⟩ : (VirtualTangleDiagram.ofLinkDiagram D').Layer (r + 1)) = C' := by
    obtain ⟨C', hC'⟩ := C'
    have e : ∀ S : Finset (Fin D'.numCrossings), (S.image M.crossing.symm).image M.crossing = S :=
      fun S => by rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    refine ⟨⟨Finset.image M.crossing.symm C', ?_⟩, Subtype.ext (e C')⟩
    exact (congrArg₂ (fun (m n : ℕ) => (m : ℤ) - n)
      (Finset.card_image_of_injective _ M.crossing.symm.injective) hneg.symm).trans hC'
  refine (Finset.sum_eq_single
    (⟨_, hlayer _ B⟩ : (VirtualTangleDiagram.ofLinkDiagram D').Layer r) (fun B' _ hB' => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans
      (Eq.trans ?_ (Finset.sum_eq_single C (fun C₁ _ hC₁ => ?_)
        fun h => absurd (Finset.mem_univ _) h).symm)
  · rw [show MovieStep.relabelEntry k hD hD' M (layerState B) (layerState B') = 0 from
      if_neg fun e => hB' (Subtype.ext e), Limits.zero_comp]
  · exact relabelEntry_comp_edgeEntry k hD hD' M (layerState B) (layerState C)
  · rw [show MovieStep.relabelEntry k hD hD' M (layerState C₁)
      ((layerState C).image M.crossing) = 0 from if_neg fun e => hC₁ (Subtype.ext
        (Finset.image_injective M.crossing.injective e).symm)]
    exact Limits.comp_zero

end Canon.LinkHomology
