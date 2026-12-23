import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMoveRetract
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMove

/-!
# One unit at all normal states of a third move

The normalised components of a third move commute exactly with the saddles at the crossings off
the triangle, and so do the formal entries. So where such a composite is killed by no scalar, the
units between the two are the same at adjacent normal states, hence at all of them: normal states
differ only off the triangle.

## Main results

* `Canon.ClarkMorrisonWalker.exists_unit_normalState_three`,
  `Canon.ClarkMorrisonWalker.exists_unit_normalState_mirrorThree`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram}

namespace Triangle

variable (T : Triangle D D') {B B' : Finset (Fin D.numCrossings)}

/-- All normal states meet the triangle alike. -/
theorem IsNormalState.mem_iff (hB : T.IsNormalState B) (hB' : T.IsNormalState B')
    {x : Fin D.numCrossings} (hx : x ∈ T.corners) : x ∈ B ↔ x ∈ B' := by
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have key : ∀ {p q : Bool}, decide (x ∈ B) = p → decide (x ∈ B') = q → p = q →
      (x ∈ B ↔ x ∈ B') := fun h h' e => decide_eq_decide.1 (h.trans (e.trans h'.symm))
  obtain ⟨hc, hB⟩ := hB
  obtain ⟨hc', hB'⟩ := hB'
  rcases hx with rfl | rfl | rfl
  · split_ifs at hB hB' with h
    · exact key hB.1 hB'.1 rfl
    · exact decide_eq_decide.1 (by
        have h₁ := hB.1; have h₂ := hB'.1
        simp only [IsDisorientedAt] at h₁ h₂
        revert h₁ h₂
        cases decide (T.a ∈ B) <;> cases decide (T.a ∈ B') <;> cases D.isPositive T.a <;> simp)
  · split_ifs at hB hB' with h
    · exact key hB.2 hB'.2 rfl
    · exact decide_eq_decide.1 (by
        have h₁ := hB.2; have h₂ := hB'.2
        simp only [IsDisorientedAt] at h₁ h₂
        revert h₁ h₂
        cases decide (T.b ∈ B) <;> cases decide (T.b ∈ B') <;> cases D.isPositive T.b <;> simp)
  · exact key hc hc' rfl

/-- Changing a crossing off the triangle keeps a state normal. -/
theorem isNormalState_insert_iff {x : Fin D.numCrossings} (hx : x ∉ T.corners) :
    T.IsNormalState (insert x B) ↔ T.IsNormalState B := by
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  obtain ⟨ha, hb, hc⟩ := hx
  have h : ∀ {y}, x ≠ y → decide (y ∈ insert x B) = decide (y ∈ B) := fun hy =>
    decide_eq_decide.2 ⟨fun h => (Finset.mem_insert.1 h).resolve_left hy.symm,
      Finset.mem_insert_of_mem⟩
  simp only [IsNormalState, InIsotopyLayer, IsDisorientedAt, h ha, h hb, h hc]

open scoped Classical in
/-- A function on states that is unchanged by changing a crossing off the triangle of a normal
state takes one value at all normal states. -/
theorem eq_of_isNormalState {α : Type*} (f : Finset (Fin D.numCrossings) → α)
    (hstep : ∀ B x, T.IsNormalState B → x ∉ T.corners → x ∉ B → f (insert x B) = f B)
    (hB : T.IsNormalState B) (hB' : T.IsNormalState B') : f B = f B' := by
  have base : ∀ s B₀, T.IsNormalState B₀ → (∀ x ∈ s, x ∉ T.corners ∧ x ∉ B₀) →
      f (B₀ ∪ s) = f B₀ ∧ T.IsNormalState (B₀ ∪ s) := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun B₀ h _ => ⟨by rw [Finset.union_empty], by rwa [Finset.union_empty]⟩
    | insert y s hy ih =>
      intro B₀ h₀ hs
      obtain ⟨he, hn⟩ := ih B₀ h₀ fun x hx => hs x (Finset.mem_insert_of_mem hx)
      obtain ⟨hyc, hy₀⟩ := hs y (Finset.mem_insert_self y s)
      rw [Finset.union_insert]
      exact ⟨(hstep _ y hn hyc (by simp [hy, hy₀])).trans he,
        (T.isNormalState_insert_iff hyc).2 hn⟩
  have norm : ∀ {B}, T.IsNormalState B →
      T.IsNormalState (B.filter (· ∈ T.corners)) ∧
        f B = f (B.filter (· ∈ T.corners)) := by
    intro B hB
    have he : B.filter (· ∈ T.corners) ∪ B.filter (· ∉ T.corners) = B :=
      Finset.filter_union_filter_not_eq _ _
    have h₀ : T.IsNormalState (B.filter (· ∈ T.corners)) := by
      have hm : ∀ y ∈ T.corners, decide (y ∈ B.filter (· ∈ T.corners)) = decide (y ∈ B) :=
        fun y hy => decide_eq_decide.2 (by simp [hy])
      simp only [IsNormalState, InIsotopyLayer, IsDisorientedAt, hm T.a (by simp [corners]),
        hm T.b (by simp [corners]), hm T.c (by simp [corners])]
      exact hB
    refine ⟨h₀, Eq.trans ?_ (base (B.filter (· ∉ T.corners)) _ h₀ fun x hx => ?_).1⟩
    · rw [he]
    · simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.2, fun h => hx.2 h.2⟩
  rw [(norm hB).2, (norm hB').2]
  refine congrArg f (Finset.ext fun x => ?_)
  simp only [Finset.mem_filter]
  exact and_congr_left fun hx => IsNormalState.mem_iff T hB hB' hx

end Triangle

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  (M : ReidemeisterThreeData D D') (κ : FormalComparison G hD) (κ' : FormalComparison G hD')

/-- One unit relates the formal entry to a morphism `X B`, say the normalised surface, at all normal
states `B`, if some unit does at each and `X` commutes with the saddles off the triangle by
composites that no scalar kills. -/
theorem exists_unit_normalState_three
    (X : ∀ B, StateHom R ω B (B.image (Triangle.ofThree M).position))
    (hentry : ∀ B, (Triangle.ofThree M).IsNormalState B → ∃ u : Rˣ,
      κ.entry κ' (linkEntry R hD hD' B (B.image (Triangle.ofThree M).position)
          (M.rightLink B (B.image (Triangle.ofThree M).position))) =
        (u : R) • X B)
    (hsquare : ∀ B x, (Triangle.ofThree M).IsNormalState B → x ∉ (Triangle.ofThree M).corners →
      x ∉ B → edgeMap ω D B (insert x B) ≫ X (insert x B) =
        X B ≫ edgeMap ω D' _ _)
    (hfree : ∀ B x, (Triangle.ofThree M).IsNormalState B → x ∉ (Triangle.ofThree M).corners →
      x ∉ B → ∀ c : R, c • (X B ≫
        edgeMap ω D' (B.image (Triangle.ofThree M).position)
          ((insert x B).image (Triangle.ofThree M).position)) = 0 → c = 0) :
    ∃ u : Rˣ, ∀ B, (Triangle.ofThree M).IsNormalState B →
      κ.entry κ' (linkEntry R hD hD' B (B.image (Triangle.ofThree M).position)
          (M.rightLink B (B.image (Triangle.ofThree M).position))) =
        (u : R) • X B := by
  classical
  have hex : ∀ B, ∃ u : Rˣ, (Triangle.ofThree M).IsNormalState B →
      κ.entry κ' (linkEntry R hD hD' B (B.image (Triangle.ofThree M).position)
          (M.rightLink B (B.image (Triangle.ofThree M).position))) = (u : R) • X B := fun B => by
    by_cases h : (Triangle.ofThree M).IsNormalState B
    · exact (hentry B h).imp fun u hu _ => hu
    · exact ⟨1, fun h' => absurd h' h⟩
  choose u hu using hex
  by_cases hne : ∃ B, (Triangle.ofThree M).IsNormalState B
  swap
  · exact ⟨1, fun B hB => absurd ⟨B, hB⟩ hne⟩
  obtain ⟨B₀, hB₀⟩ := hne
  refine ⟨u B₀, fun B hB => ?_⟩
  rw [hu B hB]
  suffices u B = u B₀ by rw [this]
  refine (Triangle.ofThree M).eq_of_isNormalState u (fun S x hS hxc hx => ?_) hB hB₀
  have hc : M.crossingC ∈ S := of_decide_eq_true hS.1
  have hS' := ((Triangle.ofThree M).isNormalState_insert_iff hxc).2 hS
  have h₁ := (κ.entry_comp κ' κ'
    (linkEntry R hD hD' S (S.image M.samePlace) (M.rightLink S (S.image M.samePlace)))
    (edgeMatrix R hD' (S.image M.samePlace) ((insert x S).image M.samePlace))).trans
      ((congrArg₂ (· ≫ ·) (hu S hS) (κ'.entry_edgeMatrix _ _)).trans
        (Linear.smul_comp _ _ _ _ _ _))
  have h₂ := (κ.entry_comp κ κ' (edgeMatrix R hD S (insert x S))
    (linkEntry R hD hD' (insert x S) ((insert x S).image M.samePlace)
      (M.rightLink (insert x S) ((insert x S).image M.samePlace)))).trans
      ((congrArg₂ (· ≫ ·) (κ.entry_edgeMatrix _ _) (hu _ hS')).trans
        ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (_ • ·) (hsquare S x hS hxc hx))))
  have h := (h₁.symm.trans (congrArg (κ.entry κ')
    (M.linkEntry_rightLink_comp_edgeMatrix R hD hD' hc x))).trans h₂
  refine Units.ext (sub_eq_zero.1 (hfree S x hS hxc hx _ ?_))
  rw [sub_smul, sub_eq_zero]
  exact h.symm

variable (N : ReidemeisterThreeData D.mirror D'.mirror)

/-- One unit relates the formal entry to a morphism `X J` at all normal states `J` of the second
configuration, under the same conditions. -/
theorem exists_unit_normalState_mirrorThree
    (X : ∀ J : Finset (Fin D.numCrossings),
      StateHom R ω (J.image (Triangle.ofMirrorThree N).position) J)
    (hentry : ∀ J, (Triangle.ofMirrorThree N).IsNormalState J → ∃ u : Rˣ,
      κ'.entry κ (mirrorEntry R hD' hD (J.image (Triangle.ofMirrorThree N).position) J
          (N.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            ((J.image (Triangle.ofMirrorThree N).position)ᶜ : Finset (Fin D'.numCrossings)))) =
        (u : R) • X J)
    (hsquare : ∀ J x, (Triangle.ofMirrorThree N).IsNormalState J →
      x ∉ (Triangle.ofMirrorThree N).corners → x ∉ J →
      X J ≫ edgeMap ω D J (insert x J) =
        edgeMap ω D' _ _ ≫ X (insert x J))
    (hfree : ∀ J x, (Triangle.ofMirrorThree N).IsNormalState J →
      x ∉ (Triangle.ofMirrorThree N).corners → x ∉ J → ∀ c : R,
      c • (edgeMap ω D' (J.image (Triangle.ofMirrorThree N).position)
          ((insert x J).image (Triangle.ofMirrorThree N).position) ≫
        X (insert x J)) = 0 → c = 0) :
    ∃ u : Rˣ, ∀ J, (Triangle.ofMirrorThree N).IsNormalState J →
      κ'.entry κ (mirrorEntry R hD' hD (J.image (Triangle.ofMirrorThree N).position) J
          (N.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            ((J.image (Triangle.ofMirrorThree N).position)ᶜ : Finset (Fin D'.numCrossings)))) =
        (u : R) • X J := by
  classical
  have hex : ∀ J, ∃ u : Rˣ, (Triangle.ofMirrorThree N).IsNormalState J →
      κ'.entry κ (mirrorEntry R hD' hD (J.image (Triangle.ofMirrorThree N).position) J
          (N.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            ((J.image (Triangle.ofMirrorThree N).position)ᶜ : Finset (Fin D'.numCrossings)))) =
        (u : R) • X J := fun J => by
    by_cases h : (Triangle.ofMirrorThree N).IsNormalState J
    · exact (hentry J h).imp fun u hu _ => hu
    · exact ⟨1, fun h' => absurd h' h⟩
  choose u hu using hex
  by_cases hne : ∃ J, (Triangle.ofMirrorThree N).IsNormalState J
  swap
  · exact ⟨1, fun J hJ => absurd ⟨J, hJ⟩ hne⟩
  obtain ⟨J₀, hJ₀⟩ := hne
  refine ⟨u J₀, fun J hJ => ?_⟩
  rw [hu J hJ]
  suffices u J = u J₀ by rw [this]
  refine (Triangle.ofMirrorThree N).eq_of_isNormalState u (fun S x hS hxc hx => ?_) hJ hJ₀
  have hS' := ((Triangle.ofMirrorThree N).isNormalState_insert_iff hxc).2 hS
  have hc := (mirrorThree_inIsotopyLayer_iff N).1 hS'.1
  have h₁ := (κ'.entry_comp κ' κ
    (edgeMatrix R hD' (S.image (Triangle.ofMirrorThree N).position)
      ((insert x S).image (Triangle.ofMirrorThree N).position))
    (mirrorEntry R hD' hD ((insert x S).image (Triangle.ofMirrorThree N).position) (insert x S)
      (N.rightLink ((insert x S)ᶜ : Finset (Fin D.numCrossings))
        (((insert x S).image (Triangle.ofMirrorThree N).position)ᶜ :
          Finset (Fin D'.numCrossings))))).trans
      ((congrArg₂ (· ≫ ·) (κ'.entry_edgeMatrix _ _) (hu _ hS')).trans
        (Linear.comp_smul _ _ _ _ _ _))
  have h₂ := (κ'.entry_comp κ κ
    (mirrorEntry R hD' hD (S.image (Triangle.ofMirrorThree N).position) S
      (N.rightLink (Sᶜ : Finset (Fin D.numCrossings))
        ((S.image (Triangle.ofMirrorThree N).position)ᶜ : Finset (Fin D'.numCrossings))))
    (edgeMatrix R hD S (insert x S))).trans
      ((congrArg₂ (· ≫ ·) (hu S hS) (κ.entry_edgeMatrix _ _)).trans
        ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (_ • ·) (hsquare S x hS hxc hx))))
  have h := (h₁.symm.trans (congrArg (κ'.entry κ)
    (N.edgeMatrix_comp_mirrorEntry_rightLink R hD hD' hc))).trans h₂
  refine Units.ext (sub_eq_zero.1 (hfree S x hS hxc hx _ ?_))
  rw [sub_smul, sub_eq_zero]
  exact h

end Canon.ClarkMorrisonWalker
