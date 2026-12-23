/-
Digging along bottom-top tangles with both faces parametrised by their evident maps.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsUnique
import Canon.Lemmas.StatementNotions.RelativeCobordism.Digging

/-!
# Evident digging

A cobordism is dug evidently from a tangle when it is the exterior of the tangle with both dug
faces parametrised by their evident maps: the square by itself and a handle by the side of its
tube.  Every tangle digs evidently to some cobordism and every cobordism is so dug from some
tangle.

## Main definitions and results

* `StatementNotions.Tubes.IsEvidentDig`
* `StatementNotions.Tubes.isEvidentDig_iff`
* `StatementNotions.Tubes.IsEvidentDig.equivalent`
-/

open Set Topology FiniteTypeFoundations FiniteTypeFoundations.BottomTopTangle
open scoped unitInterval

noncomputable section

namespace StatementNotions.Tubes

variable {g f : ℕ}

/-- The map `j` shows `M` as the exterior of `T` with both faces parametrised by their evident
maps, the top handles running against the components. -/
structure IsEvidentDig (T : BottomTopTangle g f) (M : Cobordism g f)
    (j : C(M.carrier, T.carrier)) : Prop where
  /-- The exterior is embedded. -/
  isEmbedding : IsEmbedding j
  /-- Its image is the exterior. -/
  range_eq : range j = T.exterior
  /-- The vertical faces correspond. -/
  side_eq : ∀ p, j (M.side p) = T.side p
  /-- The flat part of the top goes to the top face. -/
  top_flat : ∀ x ∈ flatPart g, j (M.top x) = T.param (faceUnder true x)
  /-- A top handle goes to the side of the tube of its component, backwards. -/
  top_tube : ∀ k t ζ, j (M.top (handleTube g (k, t, ζ))) = T.tube (.inl k) (sideParam (σ t) ζ)
  /-- The flat part of the bottom goes to the bottom face. -/
  bottom_flat : ∀ x ∈ flatPart f, j (M.bottom x) = T.param (faceUnder false x)
  /-- A bottom handle goes to the side of the tube of its component. -/
  bottom_tube : ∀ k t ζ, j (M.bottom (handleTube f (k, t, ζ))) = T.tube (.inr k) (sideParam t ζ)

variable {T : BottomTopTangle g f} {M : Cobordism g f} {j : C(M.carrier, T.carrier)}

/-- Evident digging, in coordinates. -/
theorem isEvidentDig_iff : IsEvidentDig T M j ↔
    IsEmbedding j ∧ range j = T.exterior ∧ (∀ p, j (M.side p) = T.side p) ∧
      (∀ (q : standardSurface f) (q' : standardSurface 0),
        (q' : Space) = q → j (M.bottom q) = T.bottom q') ∧
      (∀ (q : standardSurface g) (q' : standardSurface 0),
        (q' : Space) = q → j (M.top q) = T.top q') ∧
      (∀ (i : Fin f) (x : I) (θ : ℝ) (q : standardSurface f),
        (q : Space) = handleTubePoint i x θ →
          j (M.bottom q) = T.tube (.inr i) (sideParam x (Circle.exp θ))) ∧
      ∀ (i : Fin g) (x : I) (θ : ℝ) (q : standardSurface g),
        (q : Space) = handleTubePoint i x θ →
          j (M.top q) = T.tube (.inl i) (sideParam (σ x) (Circle.exp θ)) := by
  constructor
  · refine fun h => ⟨h.isEmbedding, h.range_eq, h.side_eq, fun q q' e => ?_, fun q q' e => ?_,
      fun i x θ q e => ?_, fun i x θ q e => ?_⟩
    · rw [h.bottom_flat q (mem_flatPart_of_coe_eq e), bottom_eq_faceUnder T e]
    · rw [h.top_flat q (mem_flatPart_of_coe_eq e), top_eq_faceUnder T e]
    · rw [eq_handleTube e, h.bottom_tube]
    · rw [eq_handleTube e, h.top_tube]
  · rintro ⟨hj, hr, hs, hb, ht, hbt, htt⟩
    refine ⟨hj, hr, hs, fun x hx => ?_, fun k x ζ => ?_, fun x hx => ?_, fun k x ζ => ?_⟩
    · exact (ht x ⟨x, square_mem x.2.1 x.2.2.1 hx⟩ rfl).trans (top_eq_faceUnder T rfl)
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      exact htt k x θ _ (by rw [handleTube_exp, coe_tubeStrip k x.2])
    · exact (hb x ⟨x, square_mem x.2.1 x.2.2.1 hx⟩ rfl).trans (bottom_eq_faceUnder T rfl)
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      exact hbt k x θ _ (by rw [handleTube_exp, coe_tubeStrip k x.2])

/-- **Every tangle digs evidently to a cobordism.** -/
theorem exists_isEvidentDig (T : BottomTopTangle g f) :
    ∃ (M : Cobordism g f) (j : C(M.carrier, T.carrier)), IsEvidentDig T M j := by
  obtain ⟨M, j, h⟩ := exists_digging T
  exact ⟨M, j, isEvidentDig_iff.2 h⟩

/-- **Every cobordism is dug evidently from a tangle.** -/
theorem exists_tangle_isEvidentDig (M : Cobordism g f) :
    ∃ (T : BottomTopTangle g f) (j : C(M.carrier, T.carrier)), IsEvidentDig T M j := by
  obtain ⟨T, j, h⟩ := exists_tangle_digging M
  exact ⟨T, j, isEvidentDig_iff.2 h⟩

/-- The evident maps of the dug faces are read by the embedding. -/
theorem IsEvidentDig.top_eq (h : IsEvidentDig T M j) {D : C(standardSurface g, T.exterior)}
    (hf : ∀ x ∈ flatPart g, (D x : T.carrier) = T.param (faceUnder true x))
    (ht : ∀ k t ζ, (D (handleTube g (k, t, ζ)) : T.carrier) = T.tube (.inl k) (sideParam (σ t) ζ))
    (x : standardSurface g) : j (M.top x) = D x := by
  rcases (range_handleTube_union_flatPart g).symm.subset (mem_univ x) with ⟨⟨k, t, ζ⟩, rfl⟩ | hx
  · rw [h.top_tube, ht]
  · rw [h.top_flat x hx, hf x hx]

/-- The evident maps of the dug faces are read by the embedding. -/
theorem IsEvidentDig.bottom_eq (h : IsEvidentDig T M j) {D : C(standardSurface f, T.exterior)}
    (hf : ∀ x ∈ flatPart f, (D x : T.carrier) = T.param (faceUnder false x))
    (ht : ∀ k t ζ, (D (handleTube f (k, t, ζ)) : T.carrier) = T.tube (.inr k) (sideParam t ζ))
    (x : standardSurface f) : j (M.bottom x) = D x := by
  rcases (range_handleTube_union_flatPart f).symm.subset (mem_univ x) with ⟨⟨k, t, ζ⟩, rfl⟩ | hx
  · rw [h.bottom_tube, ht]
  · rw [h.bottom_flat x hx, hf x hx]

/-- **One cobordism is dug** from tangles whose boundaries and closed unit discs correspond. -/
theorem IsEvidentDig.equivalent {T' : BottomTopTangle g f} {M' : Cobordism g f}
    {j' : C(M'.carrier, T'.carrier)} (h : IsEvidentDig T M j) (h' : IsEvidentDig T' M' j')
    (F : T.carrier ≃ₜ T'.carrier) (hF : ∀ q, F (T.param q) = T'.param q)
    (hFt : ∀ a p, ‖(p.2 : ℂ)‖ ≤ 1 → F (T.tube a p) = T'.tube a p) : M.Equivalent M' := by
  have hext : F '' T.exterior = T'.exterior := by
    rw [exterior, exterior, image_compl_eq F.bijective, image_iUnion]
    refine congrArg compl (iUnion_congr fun a => ?_)
    rw [openTube, openTube, ← image_comp]
    exact image_congr fun p hp => hFt a p (le_of_lt hp)
  let e : M.carrier ≃ₜ M'.carrier :=
    (h.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)).trans
      ((F.image T.exterior).trans ((Homeomorph.setCongr (hext.trans h'.range_eq.symm)).trans
        h'.isEmbedding.toHomeomorph.symm))
  have he : ∀ x, j' (e x) = F (j x) := fun x =>
    congrArg Subtype.val (h'.isEmbedding.toHomeomorph.apply_symm_apply _)
  refine Cobordism.equivalent_of_homeomorph e fun p =>
    h'.isEmbedding.injective ((he _).trans ?_)
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · show F (j (M.top x)) = j' (M'.top x)
    rcases (range_handleTube_union_flatPart g).symm.subset (mem_univ x) with ⟨⟨k, t, ζ⟩, rfl⟩ | hx
    · rw [h.top_tube, h'.top_tube, hFt _ _ (Circle.norm_coe ζ).le]
    · rw [h.top_flat x hx, h'.top_flat x hx, hF]
  · show F (j (M.side y)) = j' (M'.side y)
    rw [h.side_eq, h'.side_eq]
    exact hF _
  · show F (j (M.bottom x)) = j' (M'.bottom x)
    rcases (range_handleTube_union_flatPart f).symm.subset (mem_univ x) with ⟨⟨k, t, ζ⟩, rfl⟩ | hx
    · rw [h.bottom_tube, h'.bottom_tube, hFt _ _ (Circle.norm_coe ζ).le]
    · rw [h.bottom_flat x hx, h'.bottom_flat x hx, hF]

end StatementNotions.Tubes

end
