import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KindWindow

/-!
# Window neighbours have one value

Two fine surfaces differing in one window have one value, as soon as shared values stay shared
over simple elementary columns apart from the disc, with renumberings as maps over it, and the
maps of the degree of a Morse window between descending tangles have a generator.

## Main definitions

* `LinkCobordism.SharesApart`;
* `LinkCobordism.HasMorseGenerators`.

## Main results

* `LinkCobordism.IsWindowPair.eq_of_hasValue`, `LinkCobordism.WindowStep.value_eq`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link}

/-- Over a simple elementary column during the time of a window of both surfaces and apart from its
disc, outside which they agree, values shared by a relation stay shared by one to which
renumbering maps carry it, the numbering of the rim following the surface. -/
def SharesApart (G G' : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r : ℝ) (s t : ℝ) (x : ℝ × ℝ) (r' : ℝ) (k : ℤ), 0 < r →
    AgreeOff G G' c r (Icc s t) → Disjoint (roundDisc x r') (roundDisc c r) →
    G.IsElementaryColumn x r' s t k → G'.IsElementaryColumn x r' s t k →
    G.IsSimpleColumn x r' s t → G'.IsSimpleColumn x r' s t →
    (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
    (∃ a b, a ≤ s ∧ t ≤ b ∧ G.IsWindow c r a b ∧ G'.IsWindow c r a b) →
    ∀ {U X X' : DrawnDiagram} {n : ℕ} {W : VirtualTangleDiagram n} {hW : W.IsPlanar}
      (R : ℝ → (Fin n → PictureEnd) →
        ∀ (A A' : VirtualTangleDiagram n) (hA : A.IsPlanar) (hA' : A'.IsPlanar),
        (W.bracket ℤ hW ⟶ A.bracket ℤ hA) → (W.bracket ℤ hW ⟶ A'.bracket ℤ hA') → Prop),
      (∀ {e e' : Fin n → PictureEnd} {A A' B B' : VirtualTangleDiagram n} {hA : A.IsPlanar}
        {hA' : A'.IsPlanar} {hB : B.IsPlanar} {hB' : B'.IsPlanar},
        G.IsRimMotion c r s t e e' → ∀ (u : W.bracket ℤ hW ⟶ A.bracket ℤ hA)
        (u' : W.bracket ℤ hW ⟶ A'.bracket ℤ hA') (f : A.bracket ℤ hA ⟶ B.bracket ℤ hB)
        (f' : A'.bracket ℤ hA' ⟶ B'.bracket ℤ hB'), R s e A A' hA hA' u u' →
          VirtualTangleDiagram.IsRenumberingMap f → VirtualTangleDiagram.IsRenumberingMap f' →
            R t e' B B' hB hB' (u ≫ f) (u' ≫ f')) →
      G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        ∀ {φ : U.undottedBracket ℤ ⟶ X.undottedBracket ℤ}
            {φ' : U.undottedBracket ℤ ⟶ X'.undottedBracket ℤ},
          (∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R s φ φ') →
          ∃ (Y Y' : DrawnDiagram) (ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ)
              (ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ),
            G.HasValue s X t Y ψ ∧ G'.HasValue s X' t Y' ψ' ∧
            ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ R t (φ ≫ ψ) (φ' ≫ ψ')

/-- Between fillings of the disc of a Morse window at its two times, the numbering of the rim
following the surface, the maps of the degree of its critical point and the change of the signs
have a generator. -/
def HasMorseGenerators (G : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r a b : ℝ), G.IsLayeredWindow c r a b →
    ∀ d : ℤ, (∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
        d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∨
            IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) ∨
          d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∧
            ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) →
      ∀ {U V : DrawnDiagram}, G.IsSliceAt a U.link → G.IsGenericOver a univ →
        G.IsSliceAt b V.link → G.IsGenericOver b univ → ∀ {n : ℕ} {e e' : Fin n → PictureEnd}
          (F : U.link.HoleFilling (.disc c r) e) (F' : V.link.HoleFilling (.disc c r) e'),
            G.IsRimMotion c r a b e e' →
            ∃ g : F.code.bracket ℤ F.isPlanar ⟶ F'.code.bracket ℤ F'.isPlanar,
              IsDegreeGenerator (d + (F.code.signSum - F'.code.signSum)) g

variable {X Y : DrawnDiagram} {G G' : LinkCobordism X.link Y.link} {c : ℝ × ℝ} {r a b : ℝ}

/-- **Values in the window of a pair are equal.** -/
theorem IsWindowPair.eq_of_hasValue (hp : IsWindowPair G G' c r a b) (hG : G.IsFine)
    (hG' : G'.IsFine) (hE : G.HasSmallValues) (hL : G.ColumnsAbsorb) (hE' : G'.HasSmallValues)
    (hL' : G'.ColumnsAbsorb) (hshare : SharesApart G G') (hgen : G'.HasMorseGenerators)
    {U V : DrawnDiagram} (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link)
    (hV : G.IsSliceAt b V.link) (hV' : G'.IsSliceAt b V.link)
    {φ φ' : U.undottedBracket ℤ ⟶ V.undottedBracket ℤ} (hφ : G.HasValue a U b V φ)
    (hφ' : G'.HasValue a U b V φ') : φ = φ' := by
  obtain ⟨hw, hw'⟩ := hp.isWindow
  have ha : a ∈ Icc a b := left_mem_Icc.2 hw.lt.le
  obtain ⟨n, e, he⟩ := hw.exists_isRimList ha hU
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hU.isGeneric hp.generic_start.1)
    (fun _ _ he => (PictureHole.disc.inj he).2 ▸ hw.radius_pos) he
  obtain ⟨χ, hχ⟩ := hE.exists_hasEulerChar hG (hw.subset ha) hU
  have hr := hw.radius_pos
  rcases hp.kind with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · refine hp.eq_of_isotopyWindow hG hG' hE hL hE' hL' h h' hU hU' hV hV' F hχ
      (fun s t x r' k has htb hdisj hc hc' hsc hsc' hgenr {X₁ X₁'} hX hX' {φ₀ φ₀'} hsh =>
        ?_) hφ hφ'
    refine hshare c r s t x r' k hr (hp.agreeOff _) hdisj hc hc' hsc hsc' hgenr
      ⟨a, b, has, htb, hw, hw'⟩ _ ?_ hX hX' hsh
    exact fun hrim u u' f f' hu hf hf' => ⟨hu.1.comp_renumber hG hG'
      (fun p hp _ _ hpc => absurd hpc (h.regular p hp))
      (fun p hp _ _ hpc => absurd hpc (h'.regular p hp)) has htb hc hc' hgenr hf hf',
      hu.2.trans (hrim.congr (hp.agreeOff _)) has hc.lt.le⟩
  · obtain ⟨-, hone, -⟩ := h.toIsMorseWindow.exists_degree
    obtain ⟨-, hone', -⟩ := h'.toIsMorseWindow.exists_degree
    refine hp.eq_of_morseWindow hG hG' hE hL hE' hL' h.toIsMorseWindow h'.toIsMorseWindow
      hU hU' hV hV' F hχ
      (fun d' hd' {_} hrim T =>
        hgen c r a b h' d' hd' hU' hp.generic_start.2 hV' hp.generic_end.2 F T hrim)
      (fun d d' s t x r' k has htb hdisj hc hc' hsc hsc' hgenr {X₁ X₁'} hX hX' {φ₀ φ₀'} hsh =>
        ?_) hφ hφ'
    refine hshare c r s t x r' k hr (hp.agreeOff _) hdisj hc hc' hsc hsc' hgenr
      ⟨a, b, has, htb, hw, hw'⟩ _ ?_ hX hX' hsh
    exact fun hrim u u' f f' hu hf hf' =>
      ⟨hu.1.comp_renumber hG hG' hone hone' has htb hc hc' hgenr hf hf',
        hu.2.trans (hrim.congr (hp.agreeOff _)) has hc.lt.le⟩
  · refine hp.eq_of_isFlatWindow hG hG' hE hL hE' hL' h h' hU hU' hV hV'
      (fun side side' {n e} F s t x r' k has htb hdisj hc hc' hsc hsc' hgenr {X₁ X₁'} hX hX'
        {φ₀ φ₀'} hsh => ?_) hφ hφ'
    refine hshare c r s t x r' k hr (hp.agreeOff _) hdisj hc hc' hsc hsc' hgenr
      ⟨a, b, has, htb, hw, hw'⟩ _ ?_ hX hX' hsh
    have : IsEmpty (Fin F.code.numCrossings) := (h.tangle_eq (mem_insert _ _) hU F.isFilling).1
    intro e₁ e₂ A A' B B' hA hA' hB hB' _ u u' f f' hu hf hf'
    exact IsFlatShared.comp_renumber hu hG hG' hc hc' hf hf'

/-- **Fine neighbours have one value.** -/
theorem WindowStep.value_eq (h : WindowStep G G') (hG : G.IsFine) (hG' : G'.IsFine)
    (hE : G.HasSmallValues) (hL : G.ColumnsAbsorb) (hE' : G'.HasSmallValues)
    (hL' : G'.ColumnsAbsorb) (hshare : SharesApart G G') (hgen : G'.HasMorseGenerators)
    {φ φ' : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ} (hφ : G.HasValue 0 X 1 Y φ)
    (hφ' : G'.HasValue 0 X 1 Y φ') : φ = φ' :=
  ColumnTheory.eq_of_windowStep isLawful_formalKhTheory hG hG' h hE hL hE' hL'
    (fun _ _ _ _ hp _ _ hU hU' hV hV' _ _ hψ hψ' =>
      hp.eq_of_hasValue hG hG' hE hL hE' hL' hshare hgen hU hU' hV hV' hψ hψ') hφ hφ'

end Canon.LinkCobordism

end
