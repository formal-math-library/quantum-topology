import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Flow
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Split

/-!
# The split at a circle with bands on both sides

The potential of a side separates the faces and the bands inside the circle from those outside.
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram} {S : Finset (Fin D.numCrossings)}

open scoped Classical in
/-- A circle with bands of `S` on both sides splits `S` into two smaller parts. -/
theorem IsPlanar.exists_sideSplit (hD : D.IsPlanar) {a b : Fin D.numCrossings × Fin 4}
    (ha : D.FacesBand a) (hb : D.FacesBand b) (haS : a.1 ∈ S) (hbS : b.1 ∈ S)
    (hab : D.side b = D.side (D.edge a)) :
    ∃ σ : D.BandSplit S, ∀ P, (σ.part P).card < S.card := by
  obtain ⟨ψ, hψ⟩ := hD.exists_sidePotential (D.side a)
  let α := ψ (D.leftFace ∅ a)
  let lvl : (Fin D.numCrossings × Fin 4) → Bool := fun x => decide (ψ (D.leftFace ∅ x) = α)
  let part : Bool → Finset (Fin D.numCrossings) := fun P => S.filter fun c => lvl (c, 1) = P
  have hside : ∀ x y, D.side x = D.side y → lvl x = lvl y := fun x y h => by
    simp only [lvl]
    rw [leftFace_eq_of_side_eq h fun z _ _ => Finset.notMem_empty _]
  have hface : ∀ x, D.FacesBand x → lvl (x.1, 1) = lvl x := by
    rintro ⟨c, s⟩ (rfl | rfl)
    · rfl
    · simp only [lvl]; rw [leftFace_eq_of_notMem (Finset.notMem_empty c)]
  have hedge : ∀ x, D.circleAt x ≠ D.circleAt a → lvl (D.edge x) = lvl x := fun x hx => by
    have h1 : D.side x ≠ D.side a := fun h => hx (circleAt_eq_of_side_eq h)
    have h2 : D.side (D.edge x) ≠ D.side a := fun h =>
      hx ((circleAt_edge x).symm.trans (circleAt_eq_of_side_eq h))
    have := hψ x
    rw [if_neg h1, if_neg h2, sub_self, sub_eq_zero] at this
    simp only [lvl]
    rw [leftFace_eq_edge ∅ (D.edge x), D.edge_edge, ← this]
  have hpart : ∀ {x P}, x.1 ∈ part P → (D.FacesBand x → lvl x = P) ∧
      (D.circleAt x ≠ D.circleAt a → lvl x = P) := fun {x P} hx => by
    have hl := (Finset.mem_filter.1 hx).2
    refine ⟨fun hf => (hface x hf).symm.trans hl, fun hc => ?_⟩
    by_cases hf : D.FacesBand x
    · exact (hface x hf).symm.trans hl
    · have := hface (D.arcPartner false x) ((facesBand_arcPartner x).2 hf |> fun h => h)
      rw [arcPartner_fst, hl, hside _ _ (side_arcPartner x), hedge x hc] at this
      exact this.symm
  -- on a side the part on the other side of the potential has one face
  have hconst : ∀ x y P, D.side x = D.side y → lvl x ≠ P →
      D.leftFace (part P) x = D.leftFace (part P) y := fun x y P h hP =>
    leftFace_eq_of_side_eq h fun z hz hf hzS =>
      hP ((hside x z hz.symm).trans ((hpart hzS).1 hf))
  let ev : D.GluedFace S → FreeGroup (Σ P, D.GluedFace (part P)) := fun f =>
    FreeGroup.of ⟨decide (ψ (coarsen (Finset.empty_subset S) f) = α),
      coarsen (Finset.filter_subset _ _) f⟩
  have hsyl : ∀ x y, D.side x = D.side y → ∀ P,
      ev (D.leftFace S x) * (ev (D.leftFace S y))⁻¹ =
        syllable P (D.transfer (part P) x y) * syllable (!P) (D.transfer (part !P) x y) := by
    intro x y h P
    have hl := hside x y h
    have e : ∀ z, ev (D.leftFace S z) = FreeGroup.of ⟨lvl z, D.leftFace (part (lvl z)) z⟩ :=
      fun z => rfl
    rw [e, e]
    by_cases hP : lvl x = P
    · subst hP
      rw [transfer_eq_one_iff.2 (hconst x y (!lvl x) h (by simp)), map_one, mul_one]
      rw [← hl]
      simp [transfer, syllable]
    · have hP' : lvl x = !P := Bool.eq_not.2 hP
      rw [transfer_eq_one_iff.2 (hconst x y _ h hP), map_one, one_mul, ← hl, hP']
      simp [transfer, syllable]
  refine ⟨⟨part, fun P => Finset.filter_subset _ _,
    fun c hc => ⟨lvl (c, 1), Finset.mem_filter.2 ⟨hc, rfl⟩⟩, D.circleAt a, ev,
    fun P x y h _ => hsyl x y h P, fun P x y h _ => ?_, fun P x y h hc hx => ?_,
    fun P k x z hxk hz hx hz' hne => ?_, fun P x y h hx hy hne k hk => ?_,
    fun P x y h hx hy => ?_⟩, fun P => Finset.card_lt_card ?_⟩
  · have := hsyl x y h (!P)
    rwa [Bool.not_not] at this
  · exact hconst x y _ h (by rw [(hpart hx).2 hc]; simp)
  · have hP : lvl k = P := by
      by_contra hP
      exact hne (hconst k z P hz.symm hP)
    exact hconst k x _ hxk.symm (by rw [hP]; simp)
  · have hP : lvl x ≠ P := fun hP => hne (hconst x y _ h (by rw [hP]; simp))
    exact (hconst x k P hk.symm hP).symm
  · by_contra hc
    have hyc : D.circleAt y ≠ D.circleAt a := h ▸ hc
    have hlv : lvl x = lvl y := by
      rcases circleAt_eq_iff.1 h with hs | hs
      · exact hside _ _ hs.symm
      · rw [hside _ _ hs, hedge x hc]
    rw [(hpart hx).2 hc, (hpart hy).2 hyc] at hlv
    simp at hlv
  · have hla : lvl a = true := by simp [lvl, α]
    have hlb : lvl b = false := by
      rw [hside b _ hab]
      have h := hψ a
      rw [if_pos rfl, if_neg (side_edge_ne a), sub_zero] at h
      simp only [lvl, decide_eq_false_iff_not, α]
      rw [leftFace_eq_edge ∅ (D.edge a), D.edge_edge]
      intro h'
      linarith
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have e1 := (hpart (x := a) (hsub haS)).1 ha
    have e2 := (hpart (x := b) (hsub hbS)).1 hb
    rw [hla] at e1
    rw [hlb] at e2
    exact Bool.noConfusion (e1.trans e2.symm)

end Canon.UnorientedDiagram

end
