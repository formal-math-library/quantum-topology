import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalUnit
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SlideEdges
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveScalars

/-!
# One unit at the normalised components of a third move

Both configurations of a third move are standard triangles, so their normalised surfaces commute
with the saddles off the triangle. If these surfaces have Euler characteristic zero and the formal
entries at normal states are units times them, the formal entries are one unit times the allowed
components, as only zero kills the composites there.

## Main results

* `Canon.ClarkMorrisonWalker.exists_unit_slideEntry_three`,
  `Canon.ClarkMorrisonWalker.exists_unit_slideEntry_mirrorThree`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram Sum
open VirtualTangleDiagram (ofLinkDiagram)
open Triangle (ofThree ofMirrorThree)

variable {D D' : LinkDiagram}

/-- The triangle of a third move is standard. -/
theorem isStandard_ofThree (M : ReidemeisterThreeData D D') : (ofThree M).IsStandard where
  corner_ne := M.crossing_ne.1
  strictMono _ _ h := h
  lt_corner x hx := by
    have h : ∀ k, x ≠ M.corner k := fun k e =>
      hx ((M.mem_corners_iff x).2 ⟨k, e.symm⟩)
    have h₀ := h 0; have h₁ := h 1; have h₂ := h 2
    have := M.three_le
    simp only [Fin.ne_iff_vne, Fin.lt_def, ofThree, Triangle.a, Triangle.b,
      ReidemeisterThreeData.corner, ReidemeisterThreeData.crossingA,
      ReidemeisterThreeData.crossingB, lastThreeCrossing] at h₀ h₁ h₂ ⊢
    simp at h₀ h₁ h₂ ⊢
    omega
  isPositive_eq c := M.isPositive_eq c
  slide_eq x k hx := (M.slidPoint_inl (x, k)).trans (congrArg _ (M.slideEquiv_of_not (x := (x, k))
    fun j e => hx ((M.mem_corners_iff x).2 ⟨j, e⟩)))
  isOuterPoint x k hx h := by
    obtain ⟨y, -, e⟩ := (M.isSideSlot_oldSides_iff (x, k)).1 h
    exact hx ((M.mem_corners_iff x).2 ⟨y.1, congrArg Prod.fst e⟩)

/-- So is that of a third move in the second configuration. -/
theorem isStandard_ofMirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror) :
    (ofMirrorThree M).IsStandard where
  corner_ne := M.crossing_ne.1
  strictMono _ _ h := h
  lt_corner x hx := (isStandard_ofThree M).lt_corner x hx
  isPositive_eq c := Bool.not_inj (M.isPositive_eq c)
  slide_eq x k hx := (congrArg (mirrorPoint D') (M.slidPoint_inl _)).trans
    (congrArg inl (M.mirrorSlideEquiv_of_not k fun j e =>
      hx ((M.mem_mirror_corners_iff x).2 ⟨j, e⟩)))
  isOuterPoint x k hx h := by
    obtain ⟨y, -, e⟩ := (M.isSideSlot_mirror_oldSides_iff (x, k)).1 h
    exact hx ((M.mem_mirror_corners_iff x).2 ⟨y.1, congrArg Prod.fst e⟩)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive] [G.Linear R]
  [BarNatan.IsValueFaithful G]
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  (κ : FormalComparison G hD) (κ' : FormalComparison G hD')

omit [G.Additive] in
/-- In the first configuration the formal entries at normal states are one unit times allowed
components, if at each such state they are a unit times the normalised surface, of Euler
characteristic zero. -/
theorem exists_unit_slideEntry_three (M : ReidemeisterThreeData D D')
    (hchi : ∀ B, (ofThree M).IsNormalState B →
      (stateSurface ((ofThree M).isSeamPairing_normalMate B (B.image (ofThree M).position))
        (ofThree M).slideOuter).eulerChar = 0)
    (hentry : ∀ B, (ofThree M).IsNormalState B → ∃ u : Rˣ,
      κ.entry κ' (linkEntry R hD hD' B (B.image (ofThree M).position)
          (M.rightLink B (B.image (ofThree M).position))) =
        (u : R) • stateHom R ω ((ofThree M).isSeamPairing_normalMate B
          (B.image (ofThree M).position)) (ofThree M).slideOuter) :
    ∃ u : Rˣ, ∀ B, (ofThree M).IsNormalState B → ∃ (c : R) (f : DisorientedSurface _ _),
      (ofThree M).IsSlideEntry R B (B.image (ofThree M).position) c f ∧
      ∃ hf : f.IsUndotted, κ.entry κ' (linkEntry R hD hD' B (B.image (ofThree M).position)
          (M.rightLink B (B.image (ofThree M).position))) =
        ((u : R) * c) • UndottedDisorientedCob.ofSurface f hf := by
  have hT := isStandard_ofThree M
  have hsquare : ∀ (B : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings),
      (ofThree M).IsNormalState B → x ∉ (ofThree M).corners → x ∉ B →
      edgeMap (R := R) ω D B (insert x B) ≫ stateHom R ω ((ofThree M).isSeamPairing_normalMate
          (insert x B) ((insert x B).image (ofThree M).position)) (ofThree M).slideOuter =
        stateHom R ω ((ofThree M).isSeamPairing_normalMate B (B.image (ofThree M).position))
          (ofThree M).slideOuter ≫ edgeMap ω D' _ _ := fun B x hB hx hxB =>
    hT.edgeMap_comp_normal hx hxB ((hchi B hB).trans
      (hchi _ (((ofThree M).isNormalState_insert_iff hx).2 hB)).symm)
  obtain ⟨u, hu⟩ := exists_unit_normalState_three M κ κ'
    (fun B => stateHom R ω ((ofThree M).isSeamPairing_normalMate B
      (B.image (ofThree M).position)) (ofThree M).slideOuter) hentry hsquare
    fun B x hB hx hxB c hc => by
      have hB' := ((ofThree M).isNormalState_insert_iff hx).2 hB
      obtain ⟨v, hv⟩ := hentry _ hB'
      refine κ.eq_zero_of_smul_threeLayer κ' M (Finset.covBy_insert hxB)
        (of_decide_eq_true hB'.1) ?_
      rw [hv, Linear.comp_smul, hsquare B x hB hx hxB, smul_comm, hc, smul_zero]
  let c₀ : Rˣ := if D.isPositive (ofThree M).c = (ofThree M).isotopyAt then -1 else 1
  have h₀ : (c₀ : R) * c₀ = 1 := by simp only [c₀]; split <;> simp
  refine ⟨u * c₀, fun B hB => ⟨c₀, stateSurface ((ofThree M).isSeamPairing_normalMate B _)
    (ofThree M).slideOuter, ?_, DisorientedSurface.isUndotted_ofLinks _ _, ?_⟩⟩
  · rw [Triangle.IsSlideEntry, if_pos ⟨hB.1, rfl⟩]
    exact ⟨fun _ _ => ⟨by simp only [c₀]; split <;> simp, rfl⟩, fun h => absurd hB h⟩
  · rw [Units.val_mul, mul_assoc, h₀, mul_one]
    exact hu B hB

omit [G.Additive] in
/-- In the second configuration the formal entries at normal states are one unit times allowed
components upside down, under the same conditions. -/
theorem exists_unit_slideEntry_mirrorThree (M : ReidemeisterThreeData D.mirror D'.mirror)
    (hchi : ∀ J, (ofMirrorThree M).IsNormalState J →
      (stateSurface ((ofMirrorThree M).isSeamPairing_normalMate J
        (J.image (ofMirrorThree M).position)) (ofMirrorThree M).slideOuter).eulerChar = 0)
    (hentry : ∀ J, (ofMirrorThree M).IsNormalState J → ∃ (u : Rˣ) (hf : _),
      κ'.entry κ (mirrorEntry R hD' hD (J.image (ofMirrorThree M).position) J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            ((J.image (ofMirrorThree M).position)ᶜ : Finset (Fin D'.numCrossings)))) =
        (u : R) • UndottedDisorientedCob.ofSurface (stateSurface
          ((ofMirrorThree M).isSeamPairing_normalMate J (J.image (ofMirrorThree M).position))
          (ofMirrorThree M).slideOuter).reverse hf) :
    ∃ u : Rˣ, ∀ J, (ofMirrorThree M).IsNormalState J →
      ∃ (c : R) (f : DisorientedSurface _ _),
      (ofMirrorThree M).IsSlideEntry R J (J.image (ofMirrorThree M).position) c f ∧
      ∃ hf : f.reverse.IsUndotted,
        κ'.entry κ (mirrorEntry R hD' hD (J.image (ofMirrorThree M).position) J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            ((J.image (ofMirrorThree M).position)ᶜ : Finset (Fin D'.numCrossings)))) =
        ((u : R) * c) • UndottedDisorientedCob.ofSurface f.reverse hf := by
  have hT := isStandard_ofMirrorThree M
  have hund : ∀ J : Finset (Fin D.numCrossings), (stateSurface
      ((ofMirrorThree M).isSeamPairing_normalMate J (J.image (ofMirrorThree M).position))
        (ofMirrorThree M).slideOuter).reverse.IsUndotted := fun J p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact DisorientedSurface.isUndotted_ofLinks _ _ q hq
  let X : ∀ J : Finset (Fin D.numCrossings),
      StateHom R ω (J.image (ofMirrorThree M).position) J := fun J =>
    UndottedDisorientedCob.ofSurface _ (hund J)
  have hsquare : ∀ (J : Finset (Fin D.numCrossings)) (x : Fin D.numCrossings),
      (ofMirrorThree M).IsNormalState J → x ∉ (ofMirrorThree M).corners → x ∉ J →
      X J ≫ edgeMap ω D J (insert x J) = edgeMap ω D' _ _ ≫ X (insert x J) :=
    fun J x hJ hx hxJ => hT.normal_reverse_comp_edgeMap hx hxJ ((hchi J hJ).trans
      (hchi _ (((ofMirrorThree M).isNormalState_insert_iff hx).2 hJ)).symm) _ _
  have hX : ∀ J, (ofMirrorThree M).IsNormalState J → ∃ u : Rˣ,
      κ'.entry κ (mirrorEntry R hD' hD (J.image (ofMirrorThree M).position) J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            ((J.image (ofMirrorThree M).position)ᶜ : Finset (Fin D'.numCrossings)))) =
        (u : R) • X J := fun J hJ => (hentry J hJ).imp fun u ⟨_, h⟩ => h
  obtain ⟨u, hu⟩ := exists_unit_normalState_mirrorThree κ κ' M X hX hsquare
    fun J x hJ hx hxJ c hc => by
      obtain ⟨v, hv⟩ := hX J hJ
      refine κ.eq_zero_of_smul_mirrorThreeLayer κ' M (Finset.covBy_insert hxJ) hJ.1 ?_
      rw [hv, Linear.smul_comp, hsquare J x hJ hx hxJ, smul_comm, hc, smul_zero]
  let c₀ : Rˣ := if D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt then -1 else 1
  have h₀ : (c₀ : R) * c₀ = 1 := by simp only [c₀]; split <;> simp
  refine ⟨u * c₀, fun J hJ => ⟨c₀,
    stateSurface ((ofMirrorThree M).isSeamPairing_normalMate J _)
    (ofMirrorThree M).slideOuter, ?_, hund J, ?_⟩⟩
  · rw [Triangle.IsSlideEntry, if_pos ⟨hJ.1, rfl⟩]
    exact ⟨fun _ _ => ⟨by simp only [c₀]; split <;> simp, rfl⟩, fun h => absurd hJ h⟩
  · rw [Units.val_mul, mul_assoc, h₀, mul_one]
    exact hu J hJ

end Canon.ClarkMorrisonWalker
