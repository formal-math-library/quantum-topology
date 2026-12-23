import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Window
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerStretch

/-!
# A common outer picture over a stretch of two surfaces

Two surfaces that agree outside a disc during the time of a column of both carry one outer picture
with crossings for holes to one outer picture, and their values there go over to maps over the
disc with the properties these values have for every pair of cuts.

## Main results

* `OuterPicture.Section.exists_moved_pair`, `OuterPicture.Section.exists_carried_pair`;
* `LinkCobordism.IsWindowPair.agreeOff`.
-/

noncomputable section

open Set

namespace Canon

/-- The two surfaces of a window pair agree outside its disc at all times. -/
theorem LinkCobordism.IsWindowPair.agreeOff {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁}
    {c : ℝ × ℝ} {r a b : ℝ} (h : IsWindowPair G G' c r a b) (I : Set ℝ) :
    AgreeOff G G' c r I := by
  obtain ⟨a₁, b₁, -, -, hframe, -⟩ := h.agree
  exact fun p u v _ hs => hframe p u v (.inr (.inr hs))

namespace OuterPicture

open CategoryTheory BarNatan

variable {n : ℕ} {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {L₀ L₁ K₀ K₁ : Link}
  {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁} {a b : ℝ} {X X' Y Y' : DrawnDiagram}

/-- **One carried outer picture fits both surfaces.** A motion of the first surface carries an
outer picture to one fitting both, and the held maps followed by the values of the two are held
maps of this through maps over the disc. -/
theorem Section.exists_moved_pair (S : P.Section c r ρ X) (S' : P.Section c r ρ X')
    (hcr : ∀ i, ∃ Q, P.place i = .crossing Q)
    (hag : LinkCobordism.AgreeOff T T' c r (Icc a b))
    (hcol : T.IsColumn c r a b) (hcol' : T'.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hX' : T'.IsSliceAt a X'.link) (hY' : T'.IsSliceAt b Y'.link)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hbig' : ∀ p ∈ T'.carrier, p.2 ∈ Icc a b →
      shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (R R' : ∀ {m : ℕ} {U V : VirtualTangleDiagram m} {hU : U.IsPlanar} {hV : V.IsPlanar},
      (U.bracket ℤ hU ⟶ V.bracket ℤ hV) → Prop)
    {ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ}
    {ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ}
    (hψ : ∀ K : T.ColumnCut c r a b X.drawing Y.drawing,
      ∃ f : K.discBracket ⟶ K.discBracket', R f ∧ ψ = K.map f)
    (hψ' : ∀ K : T'.ColumnCut c r a b X'.drawing Y'.drawing,
      ∃ f : K.discBracket ⟶ K.discBracket', R' f ∧ ψ' = K.map f) :
    ∃ M : T.ColumnMotion c r (0, 0) ρ a b, (P.moved M.planeMap M.spaceMap).Fits Y.link c r ρ ∧
      (P.moved M.planeMap M.spaceMap).Fits Y'.link c r ρ ∧
      T.IsRimMotion c r a b P.rim (P.moved M.planeMap M.spaceMap).rim ∧
      ∀ (S₂ : (P.moved M.planeMap M.spaceMap).Section c r ρ Y)
        (S₂' : (P.moved M.planeMap M.spaceMap).Section c r ρ Y'),
        ∃ (f : S.filling.code.bracket ℤ S.filling.isPlanar ⟶
            S₂.filling.code.bracket ℤ S₂.filling.isPlanar)
          (f' : S'.filling.code.bracket ℤ S'.filling.isPlanar ⟶
            S₂'.filling.code.bracket ℤ S₂'.filling.isPlanar),
          R f ∧ R' f' ∧ ∀ {W : VirtualTangleDiagram n} (hW : W.IsPlanar),
            (∀ u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar,
              S.held hW u ≫ ψ = S₂.held hW (u ≫ f)) ∧
            ∀ u : W.bracket ℤ hW ⟶ S'.filling.code.bracket ℤ S'.filling.isPlanar,
              S'.held hW u ≫ ψ' = S₂'.held hW (u ≫ f') := by
  obtain ⟨M, hfit, hall⟩ := S.exists_carried hcr hcol hX hY hbig (fun _ g => R g) hψ
  obtain ⟨M', hfit', hall'⟩ :=
    S'.exists_carried hcr hcol' hX' hY' hbig' (fun _ g => R' g) hψ'
  have he := S.fits.moved_eq_of_agreeOff hcr hag hcol.lt.le hX hX' X.drawing M M'
  suffices key : ∀ (P' : OuterPicture n), P' = P.moved M'.planeMap M'.spaceMap →
      P' = P.moved M.planeMap M.spaceMap →
      (P.moved M.planeMap M.spaceMap).Fits Y'.link c r ρ ∧
      ∀ S₃ : (P.moved M.planeMap M.spaceMap).Section c r ρ Y',
        ∃ f₃ : S'.filling.code.bracket ℤ S'.filling.isPlanar ⟶
            S₃.filling.code.bracket ℤ S₃.filling.isPlanar,
          R' f₃ ∧ ∀ {W : VirtualTangleDiagram n} {hW : W.IsPlanar}
            (u : W.bracket ℤ hW ⟶ S'.filling.code.bracket ℤ S'.filling.isPlanar),
            HEq (S'.held hW u ≫ ψ') (S₃.held hW (u ≫ f₃)) by
    obtain ⟨hfit₃, hall₃⟩ := key _ rfl he
    refine ⟨M, hfit, hfit₃, M.isRimMotion_of_keeps hX hcol.lt.le
      (fun u y => ⟨M.mem_openRoundDisc_iff u y, M.mem_roundDisc_iff u y⟩)
      S.fits.isRimList S.fits.isRimList.notMem_openRoundDisc, fun S₂ S₃ => ?_⟩
    obtain ⟨f, hf, hmap⟩ := hall S₂
    obtain ⟨f₃, hf₃, hmap₃⟩ := hall₃ S₃
    exact ⟨f, f₃, hf, hf₃, fun {_} _ => ⟨fun u => hmap u, fun u => eq_of_heq (hmap₃ u)⟩⟩
  rintro P' rfl hP'
  rw [← hP']
  refine ⟨hfit', fun S₃ => ?_⟩
  obtain ⟨f, hf, hmap⟩ := hall' S₃
  exact ⟨f, hf, fun u => heq_of_eq (hmap u)⟩

/-- **One outer picture goes along both surfaces.** The held maps from an outer picture followed
by the values of the two are held maps from one carried picture, its rim moved along the first
surface, through maps over the disc. -/
theorem Section.exists_carried_pair (S : P.Section c r ρ X) (S' : P.Section c r ρ X')
    (hcr : ∀ i, ∃ Q, P.place i = .crossing Q)
    (hag : LinkCobordism.AgreeOff T T' c r (Icc a b))
    (hcol : T.IsColumn c r a b) (hcol' : T'.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hX' : T'.IsSliceAt a X'.link) (hY' : T'.IsSliceAt b Y'.link)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hbig' : ∀ p ∈ T'.carrier, p.2 ∈ Icc a b →
      shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (R R' : ∀ {m : ℕ} {U V : VirtualTangleDiagram m} {hU : U.IsPlanar} {hV : V.IsPlanar},
      (U.bracket ℤ hU ⟶ V.bracket ℤ hV) → Prop)
    {ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ}
    {ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ}
    (hψ : ∀ K : T.ColumnCut c r a b X.drawing Y.drawing,
      ∃ f : K.discBracket ⟶ K.discBracket', R f ∧ ψ = K.map f)
    (hψ' : ∀ K : T'.ColumnCut c r a b X'.drawing Y'.drawing,
      ∃ f : K.discBracket ⟶ K.discBracket', R' f ∧ ψ' = K.map f) :
    ∃ P₂ : OuterPicture n, (∀ i, ∃ Q, P₂.place i = .crossing Q) ∧
      P₂.Fits Y.link c r ρ ∧ P₂.Fits Y'.link c r ρ ∧ T.IsRimMotion c r a b P.rim P₂.rim ∧
      ∀ (S₂ : P₂.Section c r ρ Y) (S₂' : P₂.Section c r ρ Y'),
        ∃ (f : S.filling.code.bracket ℤ S.filling.isPlanar ⟶
            S₂.filling.code.bracket ℤ S₂.filling.isPlanar)
          (f' : S'.filling.code.bracket ℤ S'.filling.isPlanar ⟶
            S₂'.filling.code.bracket ℤ S₂'.filling.isPlanar),
          R f ∧ R' f' ∧ ∀ {W : VirtualTangleDiagram n} (hW : W.IsPlanar),
            ∃ μ : P.heldObj hW ⟶ P₂.heldObj hW,
              (∀ u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar,
                S.held hW u ≫ ψ = μ ≫ S₂.held hW (u ≫ f)) ∧
              ∀ u : W.bracket ℤ hW ⟶ S'.filling.code.bracket ℤ S'.filling.isPlanar,
                S'.held hW u ≫ ψ' = μ ≫ S₂'.held hW (u ≫ f') := by
  obtain ⟨M, hfit, hfit', hrim, hall⟩ :=
    S.exists_moved_pair S' hcr hag hcol hcol' hX hY hX' hY' hbig hbig' R R' hψ hψ'
  refine ⟨P.moved M.planeMap M.spaceMap, fun i => ?_, hfit, hfit', hrim, fun S₂ S₂' => ?_⟩
  · obtain ⟨Q, hQ⟩ := hcr i
    exact ⟨M.planeMap Q, by simp [hQ, PictureHole.map]⟩
  · obtain ⟨f, f', hf, hf', hmap⟩ := hall S₂ S₂'
    exact ⟨f, f', hf, hf', fun {W} hW => ⟨𝟙 (P.heldObj hW),
      fun u => ((hmap hW).1 u).trans (Category.id_comp _).symm,
      fun u => ((hmap hW).2 u).trans (Category.id_comp _).symm⟩⟩

end OuterPicture

end Canon

end
