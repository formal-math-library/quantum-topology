import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MovedFilling
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MovedOuterPicture

/-!
# An outer picture carried along a column in one of its holes

An outer picture round a disc has the disc of a column apart from it among its holes and
crossings for the others. A motion of the column that keeps the first disc carries it to the last
time: the hole of the column is filled anew, the fillings of the other holes keep their codes and
so does every filling of the first disc, whose rim follows the surface. A surface that agrees
outside the first disc shares the picture carried.

## Main definitions

* `OuterPicture.withFillings`: an outer picture with other fillings of its holes.

## Main results

* `OuterPicture.Fits.isPiece_moved_coarse`;
* `OuterPicture.Fits.exists_carried_coarse`.
-/

noncomputable section

open Set Function

namespace Canon.OuterPicture

variable {n : ℕ} (P : OuterPicture n)

/-- An outer picture with other fillings of its holes. -/
abbrev withFillings {L : Link} (F : ∀ i, L.HoleFilling (P.place i) (P.ends i)) : OuterPicture n :=
  { P with
    tangle := fun i => (F i).code
    point := fun i => (F i).point
    crossingEnds := fun i => (F i).ends
    innerCircle := fun i => (F i).circle
    isPlanar := fun i => (F i).isPlanar }

namespace Fits

variable {P} {L L₂ L₂' L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {c x : ℝ × ℝ} {r r' ρ a b : ℝ} {i₀ : Fin P.numHoles}

/-- A motion of a column whose disc is one hole and that keeps the first disc carries the piece
along, the other holes being crossings. -/
theorem isPiece_moved_coarse (h : P.Fits L c r ρ) (hi₀ : P.place i₀ = .disc x r')
    (hcr : ∀ i, i ≠ i₀ → ∃ Q, P.place i = .crossing Q) (hcol : T.IsColumn x r' a b)
    (hL : T.IsSliceAt a L) (hL₂ : T.IsSliceAt b L₂)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (M : T.ColumnMotion x r' (0, 0) ρ a b)
    (hM : (∀ u y, (M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      (∀ u y, (M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
      ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u y).1 = circlePlanePoint c r (φ u)) :
    L₂.IsPiece ⟨((0 : ℝ), (0 : ℝ)), ρ, (P.moved M.planeMap M.spaceMap).holes c r⟩
      (P.moved M.planeMap M.spaceMap).lists (fun o => o.elim0)
      (P.moved M.planeMap M.spaceMap).circle P.code.arc := by
  have hhole : (P.holes c r) i₀.succ = .disc x r' := hi₀
  -- off the hole of the column is off its disc
  have hoff : ∀ {l : Fin (P.numHoles + 1)} {Q : ℝ × ℝ}, l ≠ i₀.succ →
      Q ∈ (P.holes c r l).carrier → T.IsMovingPart x r' a b Q := fun {l Q} hne hQ =>
    .inl fun hin => disjoint_left.1 (h.isPiece.proper.disjoint hne) hQ
      (show Q ∈ (P.holes c r i₀.succ).carrier by rw [hhole]; exact le_of_lt (α := ℝ) hin)
  have hint : ∀ Q ∈ PictureRegion.interior ⟨((0 : ℝ), (0 : ℝ)), ρ, P.holes c r⟩,
      T.IsMovingPart x r' a b Q := fun Q hQ => .inl fun hin => hQ.2 <| mem_iUnion.2
    ⟨i₀.succ, show Q ∈ (P.holes c r i₀.succ).carrier by
      rw [hhole]; exact le_of_lt (α := ℝ) hin⟩
  have hends : ∀ z, T.IsMovingPart x r' a b
      ((setsOff P.lists (fun o : Fin 0 => o.elim0) z).1 0,
        (setsOff P.lists (fun o : Fin 0 => o.elim0) z).1 1) := by
    rintro (⟨l, m⟩ | o)
    swap
    · exact o.elim0
    revert m
    refine Fin.cases (fun m => hoff (Fin.succ_ne_zero i₀).symm (h.isRimList.mem_roundDisc m))
      (fun i m => ?_) l
    have hs := h.isPiece.isHoleList i.succ
    change L.IsHoleList (P.place i) (P.ends i) at hs
    rcases eq_or_ne i i₀ with rfl | hne
    · rw [hi₀] at hs
      exact .inl (hs.notMem_openRoundDisc m)
    · obtain ⟨Q, hQ⟩ := hcr i hne
      rw [hQ] at hs
      refine hoff ((Fin.succ_injective _).ne hne) ?_
      show _ ∈ (P.place i).carrier
      rw [hQ]
      exact hs.shadow_eq m
  have hM' := M.isPiece_map hcol hL hL₂ h.isPiece M.planeMap_mem_large_iff
    ⟨fun o => o.elim0, fun j t hjt => absurd (hbig (L₂.curve j t, b)
      (hL₂.1.symm.subset (mem_iUnion.2 ⟨j, t, rfl⟩)) (right_mem_Icc.2 hcol.lt.le))
      fun hlt => lt_irrefl _ (hjt.symm.trans_lt hlt),
      fun o => o.elim0, fun o => o.elim0, fun o => o.elim0, fun o => o.elim0⟩ hint hends
    (Fin.cases (fun c₁ r₁ hi => by
      obtain ⟨rfl, rfl⟩ : c = c₁ ∧ r = r₁ := by simpa [holes] using hi
      exact ⟨hM, fun Q hQ => hoff (Fin.succ_ne_zero i₀).symm (le_of_eq (α := ℝ) hQ), hrimT⟩)
      fun i c₁ r₁ hi => by
      rcases eq_or_ne i i₀ with rfl | hne
      · obtain ⟨rfl, rfl⟩ : x = c₁ ∧ r' = r₁ := by simpa [holes, hi₀] using hi
        exact ⟨⟨M.mem_openRoundDisc_iff, M.mem_roundDisc_iff, M.exists_angle⟩,
          fun _ hQ => .inl fun hlt => lt_irrefl _ (hQ.symm.trans_lt hlt), hcol.rim_transverse⟩
      · obtain ⟨Q, hQ⟩ := hcr i hne
        simp [holes, hQ] at hi)
    fun l Q hi => hoff (fun he => by
      rw [he] at hi
      exact PictureHole.noConfusion (hhole.symm.trans hi))
      (show Q ∈ (P.holes c r l).carrier by rw [show P.holes c r l = .crossing Q from hi]; rfl)
  have hR : PictureRegion.map M.planeMap ⟨((0 : ℝ), (0 : ℝ)), ρ, P.holes c r⟩ =
      ⟨((0 : ℝ), (0 : ℝ)), ρ, (P.moved M.planeMap M.spaceMap).holes c r⟩ := by
    refine congrArg (PictureRegion.mk ((0 : ℝ), (0 : ℝ)) ρ) (funext ?_)
    exact Fin.cases rfl fun _ => rfl
  rw [hR, show (fun o : Fin 0 => Prod.map M.spaceMap id (o.elim0 : PictureEnd)) =
      fun o => o.elim0 from funext fun o => o.elim0,
    show (fun i j => Prod.map M.spaceMap id (P.lists i j)) =
      (P.moved M.planeMap M.spaceMap).lists from funext (Fin.cases rfl fun _ => rfl)] at hM'
  exact hM'

/-- **An outer picture with the disc of a column among its holes is carried along.** It fits the
last slices of both surfaces, the crossings keep their fillings' codes and the rim follows the
surface. -/
theorem exists_carried_coarse (h : P.Fits L c r ρ) (hi₀ : P.place i₀ = .disc x r')
    (hcr : ∀ i, i ≠ i₀ → ∃ Q, P.place i = .crossing Q) (hcol : T.IsColumn x r' a b)
    (hag : LinkCobordism.AgreeOff T T' c r (Icc a b)) (hL : T.IsSliceAt a L)
    (hL₂ : T.IsSliceAt b L₂) (hL₂' : T'.IsSliceAt b L₂')
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (M : T.ColumnMotion x r' (0, 0) ρ a b)
    (hM : (∀ u y, (M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      (∀ u y, (M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
      ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u y).1 = circlePlanePoint c r (φ u)) :
    ∃ F : ∀ i, L₂.HoleFilling ((P.moved M.planeMap M.spaceMap).place i)
        ((P.moved M.planeMap M.spaceMap).ends i),
      (∀ i, i ≠ i₀ → (F i).code = P.tangle i) ∧
        ((P.moved M.planeMap M.spaceMap).withFillings F).Fits L₂ c r ρ ∧
        ((P.moved M.planeMap M.spaceMap).withFillings F).Fits L₂' c r ρ ∧
        T.IsRimMotion c r a b P.rim (P.moved M.planeMap M.spaceMap).rim ∧
        ∀ F₀ : L.HoleFilling (.disc c r) P.rim, ∃ F₂ : L₂.HoleFilling (.disc c r)
          (P.moved M.planeMap M.spaceMap).rim, F₂.code = F₀.code := by
  have hp := h.isPiece_moved_coarse hi₀ hcr hcol hL hL₂ hbig hrimT M hM
  have hfill : ∀ i, ∃ F : L₂.HoleFilling ((P.moved M.planeMap M.spaceMap).place i)
      ((P.moved M.planeMap M.spaceMap).ends i), i ≠ i₀ → F.code = P.tangle i := fun i => by
    rcases eq_or_ne i i₀ with rfl | hne
    · obtain ⟨F⟩ := Link.HoleFilling.nonempty (hL₂.isGeneric hcol.generic_end)
        (H := (P.moved M.planeMap M.spaceMap).place i) (hp.proper.hole_radius_pos i.succ)
        (hp.isHoleList i.succ)
      exact ⟨F, fun hne => (hne rfl).elim⟩
    · obtain ⟨Q, hQ⟩ := hcr i hne
      have hf := (hQ ▸ h.isFilling i).map_crossing (L' := L₂) M.planeMap M.spaceMap
      rw [← hQ] at hf
      exact ⟨⟨_, _, _, _, P.isPlanar i, hf⟩, fun _ => rfl⟩
  choose F hF using hfill
  have hoff : ∀ Q ∈ roundDisc c r, Q ∉ openRoundDisc x r' := fun Q hQ hin =>
    disjoint_left.1 (h.place_disjoint i₀) (show Q ∈ (P.place i₀).carrier by
      rw [hi₀]; exact le_of_lt (α := ℝ) hin) hQ
  have hfit : ((P.moved M.planeMap M.spaceMap).withFillings F).Fits L₂ c r ρ :=
    ⟨hp, fun i => (F i).isFilling⟩
  exact ⟨F, hF, hfit,
    hfit.of_agreesOn (hag.agreesOn hL₂ hL₂' (right_mem_Icc.2 hcol.lt.le)),
    M.isRimMotion_of_keeps hL hcol.lt.le (fun u y => ⟨hM.1 u y, hM.2.1 u y⟩) h.isRimList
      fun j => hoff _ (h.isRimList.mem_roundDisc j),
    fun F₀ => ⟨⟨F₀.code, _, _, _, F₀.isPlanar, M.isFilling_map_of_keeps hcol hL hL₂
      (fun Q hQ => .inl (hoff Q hQ)) hrimT hM F₀.isFilling⟩, rfl⟩⟩

end Fits

end Canon.OuterPicture

end
