import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Reversal
import Canon.Other.Proofs.Lemmas.Knot.UnorientedRepresents

/-!
# The orientations of the code of a link

Two orientations of one code differ on whole components only. So when an unoriented diagram
represents a link, every orientation of it represents the link with some components reversed.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable {D D₀ : LinkDiagram} {ι : Type*} {v : Fin D.numCrossings × Bool → ι × ℝ} {L : Link}

/-- Visits on one circle are joined by edges and straight passage. -/
theorem FollowsOrder.rel_of_fst_eq (hv : D.FollowsOrder v) {x y : Fin D.numCrossings × Bool}
    (h : (v x).1 = (v y).1) :
    generatedSetoid D.edge D.opposite (x.1, D.outSlot x.1 x.2) (y.1, D.outSlot y.1 y.2) := by
  classical
  let B : Fin D.numCrossings × Bool → Finset (Fin D.numCrossings × Bool) := fun w =>
    Finset.univ.filter fun z =>
      (v z).1 = (v w).1 ∧ circleGap (v w).2 (v z).2 < circleGap (v w).2 (v y).2
  suffices key : ∀ (n : ℕ) (w : Fin D.numCrossings × Bool), (B w).card ≤ n → (v w).1 = (v y).1 →
      generatedSetoid D.edge D.opposite (w.1, D.outSlot w.1 w.2) (y.1, D.outSlot y.1 y.2) from
    key _ x le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    obtain ⟨u, hu, huc, hmin⟩ := hv.2 w
    have hstep : generatedSetoid D.edge D.opposite (w.1, D.outSlot w.1 w.2)
        (u.1, D.outSlot u.1 u.2) :=
      .trans _ _ _ (.rel _ _ (.inl hu)) (.rel _ _ (.inr (opposite_inSlot u.1 u.2)))
    rcases (hmin y hw.symm).eq_or_lt with hgap | hgap
    · obtain rfl := hv.eq_of_circleGap_eq huc hw.symm hgap
      exact hstep
    · have hmem : u ∈ B w := Finset.mem_filter.2 ⟨Finset.mem_univ _, huc, hgap⟩
      have hrest := circleGap_sub hgap
      have hsub : B u ⊆ (B w).erase u := fun z hz => by
        obtain ⟨hz₁, hz₂⟩ := (Finset.mem_filter.1 hz).2
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz₁.trans huc, ?_⟩⟩
        · rintro rfl
          rw [circleGap_self] at hz₂
          exact (circleGap_le_one _ _).not_gt hz₂
        · rw [circleGap_add (a := (v w).2) (b := (v u).2) (c := (v z).2)]
          · linarith
          · linarith [circleGap_le_one (v w).2 (v y).2]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at hcard
      have := Finset.card_pos.2 ⟨u, hmem⟩
      exact .trans _ _ _ hstep (ih (n - 1) (by omega) u (by omega) (huc.trans hw))

/-- Every orientation of the code of a projection is the code of a projection of the link with
some components reversed. -/
theorem IsProjectionOf.exists_isProjectionOf_of_isIso (hD : D.IsProjectionOf L)
    (h : D.toUnorientedDiagram.IsIso D₀.toUnorientedDiagram) :
    ∃ r : Fin L.numComponents → Bool, D₀.IsProjectionOf (L.reverseComponents r) := by
  classical
  obtain ⟨hfree₀, e, f, hedge₀⟩ := h
  let φ : Fin D.numCrossings × Fin 4 → Fin D₀.numCrossings × Fin 4 :=
    fun x => (e x.1, x.2 + if f x.1 then 2 else 0)
  have hedge' : ∀ x, φ (D.edge x) = D₀.edge (φ x) := hedge₀
  let δ : Fin D.numCrossings × Fin 4 → Bool := fun x => D₀.isOutgoing (φ x) ^^ D.isOutgoing x
  have hopp : ∀ x, δ (D.opposite x) = δ x := by
    rintro ⟨c, s⟩
    simp only [δ, φ, UnorientedDiagram.opposite, isOutgoing]
    generalize D₀.isPositive (e c) = p'
    generalize D.isPositive c = p
    generalize f c = b
    revert s p' p b
    decide
  have hconst : ∀ {x y}, generatedSetoid D.edge D.opposite x y → δ x = δ y := fun {x y} hxy => by
    induction hxy with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · simp only [δ, hedge', isOutgoing_edge, Bool.not_xor, Bool.xor_not, Bool.not_not]
      · exact (hopp a).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  obtain ⟨C, _, P, hP⟩ := hD.1.exists_finite_crossingList
  obtain ⟨e₁, hv, hfree, hs⟩ := hD.exists_equiv hP
  let v := P ∘ Prod.map e₁ id
  let r : Fin L.numComponents → Bool := fun i =>
    if hi : ∃ x, (v x).1 = i then δ (hi.choose.1, D.outSlot hi.choose.1 hi.choose.2) else false
  have hr : ∀ x, r (v x).1 = δ (x.1, D.outSlot x.1 x.2) := fun x => by
    have hi : ∃ y, (v y).1 = (v x).1 := ⟨x, rfl⟩
    simp only [r, dif_pos hi]
    exact hconst (hv.rel_of_fst_eq hi.choose_spec)
  obtain ⟨D', E, hD', hfree', hsign, hedge⟩ :=
    hD.exists_reverseComponents_slotEquiv hP hv hfree hs r
  refine ⟨r, hD'.of_isIso ⟨hfree'.symm.trans hfree₀, E.symm.trans e, ?_⟩⟩
  -- the two orientations are reversed on the same branches
  have hbranch : ∀ c, f c = r (P (e₁ c, false)).1 ∧
      D₀.isPositive (e c) = (D.isPositive c ^^ (r (P (e₁ c, true)).1 ^^ r (P (e₁ c, false)).1)) :=
    fun c => by
    have h₀ := hr (c, false)
    have h₁ := hr (c, true)
    simp only [v, Function.comp_apply, Prod.map, id, δ, φ, outSlot, isOutgoing] at h₀ h₁
    rw [h₀, h₁]
    generalize D₀.isPositive (e c) = p'
    generalize D.isPositive c = p
    generalize f c = b
    revert p' p b
    decide
  refine ⟨fun c => ?_, fun y => ?_⟩
  · obtain ⟨c, rfl⟩ := E.surjective c
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hsign]
    exact (hbranch c).2
  · obtain ⟨x, rfl⟩ := (UnorientedDiagram.slotEquiv E
      fun c => r (P (e₁ c, false)).1).surjective y
    rw [← hedge x]
    have key : ∀ z, Prod.map (E.symm.trans e) id
        (UnorientedDiagram.slotEquiv E (fun c => r (P (e₁ c, false)).1) z) = φ z := fun z => by
      simp [UnorientedDiagram.slotEquiv, φ, (hbranch z.1).1]
    rw [key, key]
    exact hedge' x

/-- Every orientation of the code of a projection is the code of the link with some components
reversed. -/
theorem IsProjectionOf.exists_represents_of_isIso (hD : D.IsProjectionOf L)
    (h : D.toUnorientedDiagram.IsIso D₀.toUnorientedDiagram) :
    ∃ r : Fin L.numComponents → Bool, D₀.Represents (L.reverseComponents r) :=
  let ⟨r, hr⟩ := hD.exists_isProjectionOf_of_isIso h
  ⟨r, _, Link.isIsotopic_refl _, hr⟩

end LinkDiagram

/-- Every orientation of a diagram of a link is a diagram of a link. -/
theorem UnorientedDiagram.Represents.exists_represents {D : UnorientedDiagram} {L : Link}
    (hD : D.Represents L) {D₀ : LinkDiagram} (h : D₀.toUnorientedDiagram.IsIso D) :
    ∃ L' : Link, L'.numComponents = L.numComponents ∧ D₀.Represents L' := by
  obtain ⟨E, hE, r, L₁, hiso, hE₁⟩ := hD
  obtain ⟨r', hr⟩ := hE₁.exists_represents_of_isIso (hE.trans h.symm)
  exact ⟨L₁.reverseComponents r', hiso.numComponents_eq.symm, hr⟩

end Canon
