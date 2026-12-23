import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ApartSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.ApartPieces
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.HeldShared

/-!
# Shared normalised values go over columns apart from the disc

Over an elementary column apart from the disc the middle colouring of a held value and the map of
the column is forced: outside the disc by the weights, outside the column by the map. The common
map of held objects becomes one of two diagrams with the fixed code in the disc, which carries the
weights. So shared values stay shared.

## Main results

* `LinkCobordism.HasApartSteps.exists_isHeldShared`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram Sum

attribute [local instance] Mat_.linear

variable {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
  {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}
  {hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)}

/-- Colourings agreeing with one outside the disc agree with each other there. -/
private theorem agree_of_agreesOutside {n : ℕ} {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ}
    {X : DrawnDiagram} (S : P.Section c r ρ X) {W : VirtualTangleDiagram n} {hW : W.IsPlanar}
    {D : LinkDiagram} {cD : Cut P.code (P.pieces W) (ofLinkDiagram D)} {z : PointColouring D}
    {l m : PointColouring X.diagram} (hl : S.AgreesOutside cD hW z l)
    (hm : S.AgreesOutside cD hW z m)
    (sp : P.code.FillSpot fun i => {_w : (S.tangle i).Spot // i ≠ 0}) :
    l (S.cut.cut.spotPoint S.isPlanar_tangle (S.cut.cut.outsideSpot sp)) =
      m (S.cut.cut.spotPoint S.isPlanar_tangle (S.cut.cut.outsideSpot sp)) := by
  have key := fun t => (hl t).symm.trans (hm t)
  rcases sp with (⟨i, v, hi⟩ | z) | q
  · obtain ⟨v', rfl⟩ : ∃ v', castSpot (S.tangle_eq (W := W) i hi).symm v' = v :=
      ⟨castSpot (S.tangle_eq (W := W) i hi) v, by simp [castSpot]⟩
    exact key (inl (inl ⟨i, v', hi⟩))
  exacts [key (inl (inr z)), key (inr q)]

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {c x : ℝ × ℝ} {r r' s t : ℝ} {d : ℤ}
  {side : Bool} {n : ℕ} {W : VirtualTangleDiagram n} {hW : W.IsPlanar}

/-- One surface: a held value over a column apart. -/
private theorem IsHeldValue.comp_apart (hout : IsKeptOutside κ) (hre : IsKeptByRedrawing κ)
    (hdisj : Disjoint (roundDisc x r') (roundDisc c r)) {T : LinkCobordism L₀ L₁} (hT : T.IsFine)
    (hel : T.IsElementaryColumn x r' s t d) {U X Y : DrawnDiagram}
    (hX : T.IsSliceAt s X.link) (hY : T.IsSliceAt t Y.link)
    (K : T.ColumnCut x r' s t X.drawing Y.drawing) {g : K.discBracket ⟶ K.discBracket'}
    (hg : IsDegreeGenerator (d + K.signShift) g) {ρ : ℝ} {P P₂ : OuterPicture n}
    {S : P.Section c r ρ X} {S₂ : P₂.Section c r ρ Y} {D D₂ : LinkDiagram}
    {cD : Cut P.code (P.pieces W) (ofLinkDiagram D)} {hD : (ofLinkDiagram D).IsPlanar}
    {cD₂ : Cut P₂.code (P₂.pieces W) (ofLinkDiagram D₂)} {hD₂ : (ofLinkDiagram D₂).IsPlanar}
    {θ : (normalisedTheory (colouringCycles hκ)).obj U ⟶ gaussianBracket (ofLinkDiagram D) hD}
    {w : CanonicalWeight D} {u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar}
    {ψ : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X}
    (h : IsHeldValue hκ side S cD hD θ w u ψ)
    {v : W.bracket ℤ hW ⟶ S₂.filling.code.bracket ℤ S₂.filling.isPlanar}
    {μ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D₂).bracket ℤ hD₂}
    {ν : P.heldObj hW ⟶ P₂.heldObj hW}
    (hμ : (toKobUpToSign ℤ).map μ = (toKobUpToSign ℤ).map (cD.iso (P.isPlanar_pieces hW) hD ℤ).inv ≫
      ν ≫ (toKobUpToSign ℤ).map (cD₂.iso (P₂.isPlanar_pieces hW) hD₂ ℤ).hom)
    (hν : S.held hW u ≫ K.map g = ν ≫ S₂.held hW v)
    (p : (ofLinkDiagram D₂).Layer 0 → PointColouring D₂ → Prop)
    (hp : ∀ C z, p C z ↔ S₂.AgreesOutside cD₂ hW z (κ Y)) :
    IsHeldValue hκ side S₂ cD₂ hD₂ (θ ≫ gaussianClass μ)
      (restrictWeight p fun C z => weightedValue w C z μ) v
      (ψ ≫ normalised (colouringCycles hκ X) (colouringCycles hκ Y)
        (K.cut.map K.cut' X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
          (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g))) := by
  refine h.comp_outer S₂ ?_ (hT.colourPairing_ne_zero hκ hout hre K hel hX hY hg) p hp
      (fun C l hl hw hne' => ?_)
    fun C₀ C z l hz hl hzY hzl hne' => ?_
  · refine homotopic_of_toKobUpToSign_map_eq ((((toKobUpToSign ℤ).map_comp _ _).trans
      ((congrArg (· ≫ _) (S.toKobUpToSign_map_heldMap cD hD u)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hν)))).trans ?_)
    refine Eq.trans ?_ ((congrArg₂ (· ≫ ·) hμ (S₂.toKobUpToSign_map_heldMap cD₂ hD₂ v)).symm.trans
      ((toKobUpToSign ℤ).map_comp _ _).symm)
    exact (congrArg (_ ≫ ν ≫ ·) (Iso.hom_inv_id_assoc
        ((toKobUpToSign ℤ).mapIso (cD₂.iso (P₂.isPlanar_pieces hW) hD₂ ℤ)) _).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  · obtain ⟨C₁, z, hz, hwz, hzl⟩ := exists_of_weightedValue_ne_zero hw
    refine S.eq_of_agree_outside_apart K hdisj hl.toIsColoured (hκ X).toIsColoured
      (agree_of_agreesOutside S (S.agreesOutside_of_heldMap_ne_zero cD hD hz.toIsColoured
        hl.toIsColoured hzl) (h.agrees C₁ z hwz)) fun sp => ?_
    exact (Cut.agree_outside_of_ne_zero K.cut K.cut' K.isPlanar K.isPlanar'
      (fun _ => K.tangle_eq_of_ne) g hl.toIsColoured (hκ Y).toIsColoured hne' sp).trans
      (hout K hel.toIsColumn hX hY sp).symm
  · have key : ∀ sp, l (K.cut'.spotPoint K.isPlanar'
          (Cut.outsideSpot' (fun _ => K.tangle_eq_of_ne) K.cut' sp)) =
        κ Y (K.cut'.spotPoint K.isPlanar'
          (Cut.outsideSpot' (fun _ => K.tangle_eq_of_ne) K.cut' sp)) := fun sp =>
      (Cut.agree_outside_of_ne_zero K.cut K.cut' K.isPlanar K.isPlanar'
        (fun _ => K.tangle_eq_of_ne) g (hκ X).toIsColoured hl.toIsColoured hne' sp).symm.trans
        (hout K hel.toIsColumn hX hY sp)
    refine S₂.eq_of_agree_outside_apart' K hdisj hl.toIsColoured (hκ Y).toIsColoured
      (agree_of_agreesOutside S₂ hzl hzY) ?_
    rintro ((⟨i, v, hi⟩ | q) | q)
    · obtain ⟨v', rfl⟩ : ∃ v', castSpot (K.tangle_eq_of_ne hi).symm v' = v :=
        ⟨castSpot (K.tangle_eq_of_ne hi) v, by simp [castSpot]⟩
      exact key (inl (inl ⟨i, v', hi⟩))
    exacts [key (inl (inr q)), key (inr q)]

variable {side' : Bool}
  {R : ℝ → (Fin n → PictureEnd) →
    ∀ (A A' : VirtualTangleDiagram n) (hA : A.IsPlanar) (hA' : A'.IsPlanar),
      (W.bracket ℤ hW ⟶ A.bracket ℤ hA) → (W.bracket ℤ hW ⟶ A'.bracket ℤ hA') → Prop}

/-- **Shared normalised values go over a simple elementary column apart from the disc**, where
renumberings over it take the relation from the first time to the last. -/
theorem HasApartSteps.exists_isHeldShared (hsteps : HasApartSteps G G')
    (hG : G.IsFine) (hG' : G'.IsFine) (hout : IsKeptOutside κ) (hre : IsKeptByRedrawing κ)
    (hseen : IsSeenOutside κ)
    (hag : AgreeOff G G' c r (Icc s t)) (hdisj : Disjoint (roundDisc x r') (roundDisc c r))
    (hc : G.IsElementaryColumn x r' s t d) (hc' : G'.IsElementaryColumn x r' s t d)
    (hsimple : G.IsSimpleColumn x r' s t) (hsimple' : G'.IsSimpleColumn x r' s t)
    (hgen : ∀ τ ∈ Icc s t,
      G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r))
    (hwin : ∃ a b, a ≤ s ∧ t ≤ b ∧ G.IsWindow c r a b ∧ G'.IsWindow c r a b)
    (hR : ∀ {e e' : Fin n → PictureEnd} {A A' A₂ A₂' : VirtualTangleDiagram n} {hA : A.IsPlanar}
      {hA' : A'.IsPlanar} {hA₂ : A₂.IsPlanar} {hA₂' : A₂'.IsPlanar},
      G.IsRimMotion c r s t e e' → ∀ (u : W.bracket ℤ hW ⟶ A.bracket ℤ hA)
      (u' : W.bracket ℤ hW ⟶ A'.bracket ℤ hA') (σ : A.bracket ℤ hA ⟶ A₂.bracket ℤ hA₂)
      (σ' : A'.bracket ℤ hA' ⟶ A₂'.bracket ℤ hA₂'), R s e A A' hA hA' u u' →
        IsRenumberingMap σ → IsRenumberingMap σ' →
          R t e' A₂ A₂' hA₂ hA₂' (u ≫ σ) (u' ≫ σ'))
    {U X X' : DrawnDiagram} (hX : G.IsSliceAt s X.link) (hX' : G'.IsSliceAt s X'.link)
    {ψ : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X}
    {ψ' : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj X'}
    (h : ∀ᶠ ρ in atTop, IsHeldShared hκ side side' c r ρ R s ψ ψ') :
    ∃ (Y Y' : DrawnDiagram) (χ : (normalisedTheory (colouringCycles hκ)).obj X ⟶
        (normalisedTheory (colouringCycles hκ)).obj Y)
      (χ' : (normalisedTheory (colouringCycles hκ)).obj X' ⟶
        (normalisedTheory (colouringCycles hκ)).obj Y'),
      (normalisedTheory (colouringCycles hκ)).HasValue G s X t Y χ ∧
      (normalisedTheory (colouringCycles hκ)).HasValue G' s X' t Y' χ' ∧
      ∀ᶠ ρ in atTop, IsHeldShared hκ side side' c r ρ R t (ψ ≫ χ) (ψ' ≫ χ') := by
  obtain ⟨Y, Y', K, K', g, g', hY, hY', hg, hg', hall⟩ :=
    hsteps c r s t x r' d hag hdisj hc hc' hsimple hsimple' hgen hwin hX hX'
  refine ⟨Y, Y', _, _,
    by simpa using ((ColumnTheory.HasValueWithin.refl (Θ := normalisedTheory (colouringCycles hκ))
        hX).step hc (P := fun _ _ _ _ => True)
        trivial hY K ⟨g, hg, rfl⟩),
    by simpa using ((ColumnTheory.HasValueWithin.refl (Θ := normalisedTheory (colouringCycles hκ))
        hX').step hc' (P := fun _ _ _ _ => True)
        trivial hY' K' ⟨g', hg', rfl⟩), ?_⟩
  filter_upwards [h, hall]
    with ρ ⟨P, S, S', D, hD, cD, θ, w, u, u', hcr, hflag, hu, hv, hv'⟩ hρ
  obtain ⟨P₂, hcr₂, hrim, S₂, S₂', σ, σ', hσ, hσ', hν⟩ := hρ S S' hcr
  obtain ⟨ν, hν₁, hν₂⟩ := hν hW
  have hflag₂ : ∀ o, W.isInward o = !(P₂.rim o).2 := fun o =>
    (hflag o).trans (congrArg Bool.not (hrim o).1)
  obtain ⟨D₂, hD₂, ⟨cD₂⟩⟩ := S₂.fits.exists_diagram_cut hW hflag₂
  obtain ⟨μ', hμ'⟩ := (UpToSign.quotient _).map_surjective
    ((toKobUpToSign ℤ).map (cD.iso (P.isPlanar_pieces hW) hD ℤ).inv ≫ ν ≫
      (toKobUpToSign ℤ).map (cD₂.iso (P₂.isPlanar_pieces hW) hD₂ ℤ).hom)
  obtain ⟨μ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective μ'
  have hμ : (toKobUpToSign ℤ).map μ = _ := hμ'
  let p := fun (_ : (ofLinkDiagram D₂).Layer 0) (z : PointColouring D₂) =>
    S₂.AgreesOutside cD₂ hW z (κ Y)
  have hseen₂ := hseen S₂ S₂' (hag.agreesOn hY hY' (right_mem_Icc.2 hc.toIsColumn.lt.le))
    (W := W)
  exact ⟨P₂, S₂, S₂', D₂, hD₂, cD₂, _, _, u ≫ σ, u' ≫ σ', hcr₂, hflag₂,
    hR hrim u u' σ σ' hu hσ hσ',
    hv.comp_apart hout hre hdisj hG hc hX hY K hg hμ (hν₁ u) p (fun _ _ => Iff.rfl),
    hv'.comp_apart hout hre hdisj hG' hc' hX' hY' K' hg' hμ (hν₂ u') p (fun _ z =>
      forall_congr' fun s => ⟨fun h => h.trans (hseen₂ s), fun h => h.trans (hseen₂ s).symm⟩)⟩

end Canon.LinkCobordism

end
