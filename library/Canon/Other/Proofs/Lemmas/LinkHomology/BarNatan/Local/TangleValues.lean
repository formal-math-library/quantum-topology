import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.ShiftedAgreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.TangleTransplant
import Canon.Other.Proofs.Lemmas.Knot.Picture.CleanRadius
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FaithfulClosing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.AgreeingValues
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CommonShift
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertedColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlacedColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.Closings

/-!
# Maps of cobordisms of tangle diagrams exist

Inside the disc of a cobordism of tangle diagrams a slightly smaller concentric one has a clean
rim and still holds all that is not a product. Surfaces into which the cobordism is placed are,
after one small shift, fine and alike over the smaller disc, so the maps of their movies are one
map over it put into their diagrams. A faithful closing shows that this map, placed into the disc,
does not depend on the surface.

## Main results

* `Canon.TangleCobordism.exists_isMap_isHomogeneousMap`: every cobordism of tangle diagrams has a
  map, homogeneous of the degree of the cobordism shifted by the signs.
-/

noncomputable section

open Set

namespace Canon

open CategoryTheory BarNatan LinkHomology

/-- A map between brackets of matching codes read between the others. -/
private theorem exists_mapTo {n n' : ℕ} {A B : VirtualTangleDiagram n}
    {A' B' : VirtualTangleDiagram n'} {hA : A.IsPlanar} {hB : B.IsPlanar} {hA' : A'.IsPlanar}
    {hB' : B'.IsPlanar} (hn : n = n') (h₁ : HEq A A') (h₂ : HEq B B')
    (f : A.bracket ℤ hA ⟶ B.bracket ℤ hB) :
    ∃ g : A'.bracket ℤ hA' ⟶ B'.bracket ℤ hB', HEq f g ∧
      (A.signSum - B.signSum = A'.signSum - B'.signSum) ∧
      ∀ d, IsHomogeneousMap d f → IsHomogeneousMap d g := by
  subst hn
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  exact ⟨f, HEq.rfl, rfl, fun _ h => h⟩

namespace TangleCobordism

variable {X₀ Y₀ : DrawnDiagram} {c : ℝ × ℝ} {r r₁ : ℝ} {b : ℕ} {W W' : DrawnTangle b}

/-- **One map over the disc serves two placements**: the movies of two cobordisms that agree over
a bigger disc with one of tangle diagrams and are products outside the disc have the maps of one
map over it. -/
theorem exists_common_map (C : TangleCobordism X₀ Y₀ c r₁ W W') (hr : r₁ < r)
    {X Y X' Y' : DrawnDiagram} {S T : LinkCobordism X.link Y.link}
    {S' T' : LinkCobordism X'.link Y'.link} (hS : S.IsSupportedOver c r₁)
    (hS' : S'.IsSupportedOver c r₁) (hag : S.AgreesOver C.toLinkCobordism c r)
    (hag' : S'.AgreesOver C.toLinkCobordism c r) (hT : S.IsIsotopicRelBoundary T)
    (hT' : S'.IsIsotopicRelBoundary T') {J : X.MovieBetween Y T} {J' : X'.MovieBetween Y' T'}
    {φ φ' : _}
    (hφ : J.IsFormalMovieMap ℤ X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram φ)
    (hφ' : J'.IsFormalMovieMap ℤ X'.drawing.isPlanar_ofLinkDiagram
      Y'.drawing.isPlanar_ofLinkDiagram φ')
    {c₂ c₂' : ℝ × ℝ} {r₂ r₂' : ℝ}
    (I : DrawnTangle.Insertion X Y c c₂ r₁ r₂ W W' X.asTangle Y.asTangle)
    (I' : DrawnTangle.Insertion X' Y' c c₂' r₁ r₂' W W' X'.asTangle Y'.asTangle)
    (hin : ∀ i s, X.link.shadow i s ∈ openRoundDisc c₂ r₂)
    (hin' : ∀ i s, X'.link.shadow i s ∈ openRoundDisc c₂' r₂') :
    ∃ f : W.MapTo W', IsHomogeneousMap (W.code.signSum - W'.code.signSum + C.degree) f ∧
      (toKobUpToSign ℤ).map (I.map f) = (toKobUpToSign ℤ).map φ ∧
      (toKobUpToSign ℤ).map (I'.map f) = (toKobUpToSign ℤ).map φ' := by
  have hr₁ : 0 < r₁ := C.isOver.isPiece.proper.radius_pos
  obtain ⟨ε₁, hε₁, hcut⟩ := hS.exists_placedCut I.isOver I.isOver' C.rim_eq
  obtain ⟨ε₂, hε₂, hcut'⟩ := hS'.exists_placedCut I'.isOver I'.isOver' C.rim_eq
  let ε := min (min ε₁ ε₂) (min (1 / 2) ((r - r₁) / 3))
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min one_half_pos (by linarith))
  let Xs : Bool → DrawnDiagram := fun i => cond i X X'
  let Ys : Bool → DrawnDiagram := fun i => cond i Y Y'
  obtain ⟨v, hv, hG⟩ := LinkCobordism.exists_shift_forall_hasValue (X := Xs) (Y := Ys)
    (fun i => match i with | true => S | false => S')
    (fun i => match i with | true => T | false => T')
    (fun i => match i with | true => hT | false => hT')
    (fun i => match i with | true => J | false => J')
    (fun i => match i with | true => φ | false => φ')
    (fun i => match i with | true => hφ | false => hφ') hε
  obtain ⟨G, hSG, hfine, hval⟩ := hG true
  obtain ⟨G', hSG', hfine', hval'⟩ := hG false
  have hhalf : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨hcol, K, hfix, hrim, hF, hF'⟩ :=
    hcut v (hv.mono ((min_le_left _ _).trans (min_le_left _ _))) G hSG
  obtain ⟨hcol', K', hfix', hrim', hG₀, hG₁⟩ :=
    hcut' v (hv.mono ((min_le_left _ _).trans (min_le_right _ _))) G' hSG'
  have hSS' : S.AgreesOver S' c r :=
    hag.trans ⟨fun p hp => (hag'.mem_iff p hp).symm,
      fun p u w hp => (hag'.isPositiveFrame_iff p u w hp).symm⟩
  have hle : ε ≤ (r - r₁) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g, g', χ, hgg, hχ, hdeg, hv₁, hv₂⟩ :=
    (hSS'.agreeOn_of_isShifted hSG hSG' hv hhalf hr₁.le (by linarith)).exists_value hfine hcol
      hcol' G.slice_zero G.slice_one G'.slice_zero G'.slice_one K K' (hrim.trans hrim'.symm)
      (hF.trans hG₀.symm) (hF'.trans hG₁.symm)
  obtain ⟨f, hgf, hsum, hhom⟩ :=
    exists_mapTo (hA' := W.isPlanar) (hB' := W'.isPlanar) hF.1 hF.2.1 hF'.2.1 g
  have hsub : roundDisc c r₁ ⊆ openRoundDisc c r := fun P hP =>
    lt_of_le_of_lt hP (pow_lt_pow_left₀ hr hr₁.le two_ne_zero)
  have hχC : χ = C.degree := by
    rw [← C.eulerCharacteristic_eq_degree hS (hag.mono hsub)]
    rw [LinkCobordism.below_one] at hχ
    exact (hSG.hasEulerChar hv hhalf hχ).eulerCharacteristic_eq.symm
  have hY : ∀ {X Y : DrawnDiagram} {S : LinkCobordism X.link Y.link} {c₂ : ℝ × ℝ} {r₂ : ℝ}
      (_ : DrawnTangle.Insertion X Y c c₂ r₁ r₂ W W' X.asTangle Y.asTangle),
      S.IsSupportedOver c r₁ → (∀ i s, X.link.shadow i s ∈ openRoundDisc c₂ r₂) →
      ∀ i s, Y.link.shadow i s ∈ openRoundDisc c₂ r₂ := fun I hS hin => by
    obtain ⟨a, ha, hout⟩ := hS.agreesOn
    exact (hout.mono (compl_subset_compl.2 (openRoundDisc_mono c ha.1.le ha.2.le))).shadow_mem
      (I.isPiece.proper.subset 0) hin
  refine ⟨f, ?_, ?_, ?_⟩
  · have e : W.code.signSum - W'.code.signSum + C.degree = χ + K.signShift := by
      rw [← hχC, add_comm]
      exact congrArg (χ + ·) hsum.symm
    exact e ▸ hhom _ hdeg
  · exact (K.map_eq_insertion_map hfix I hin (hY I hS hin) hrim hF hF' g f hgf).symm.trans
      (LinkCobordism.ColumnTheory.HasValueWithin.unique LinkCobordism.isLawful_formalKhTheory
        (LinkCobordism.IsFine.hasSmallValues hfine) (LinkCobordism.IsFine.columnsAbsorb hfine)
        hv₁ hval)
  · exact (K'.map_eq_insertion_map hfix' I' hin' (hY I' hS' hin') hrim' hG₀ hG₁ g' f
      (hgg.symm.trans hgf)).symm.trans
      (LinkCobordism.ColumnTheory.HasValueWithin.unique LinkCobordism.isLawful_formalKhTheory
        (LinkCobordism.IsFine.hasSmallValues hfine') (LinkCobordism.IsFine.columnsAbsorb hfine')
        hv₂ hval')

/-- **Every cobordism of tangle diagrams has a map**, homogeneous of the degree of the cobordism
shifted by the signs. -/
theorem exists_isMap_isHomogeneousMap (C : TangleCobordism X₀ Y₀ c r W W') :
    ∃ f, C.IsMap f ∧ IsHomogeneousMap (W.code.signSum - W'.code.signSum + C.degree) f := by
  obtain ⟨O, XM, hc, hr, hfaith, ⟨P⟩, hXM⟩ := DrawnTangle.exists_faithful_closing C.isOver
  obtain ⟨YM, Q, SM, hYM, hSM, hagM⟩ := C.exists_filledTransplant hc hr P hXM
  obtain ⟨TM, hTM, JM, φM, hφM⟩ := SM.toLinkCobordism.exists_isotopic_formalMovieMap
  subst hc hr
  obtain ⟨a, ⟨ha₀, har⟩, hout⟩ := C.isSupported
  obtain ⟨r₁, hr₁, hclean⟩ := X₀.drawing.generic.exists_cleanRadius O.center ha₀.le har
  have hpos : 0 < r₁ := ha₀.trans hr₁.1
  have hsupp : C.toLinkCobordism.IsSupportedOver O.center r₁ := ⟨a, ⟨ha₀, hr₁.1⟩, hout⟩
  obtain ⟨b₁, W₁, hW₁⟩ := DrawnTangle.exists_isOver X₀.drawing.generic hpos
    (fun i s hs => (hclean i s hs).1) fun i j s t hs => (hclean i s hs).2 j t
  obtain ⟨a₁, ha₁, hag₁⟩ := hsupp.agreesOn
  have hoff : (openRoundDisc O.center r₁)ᶜ ⊆ (openRoundDisc O.center a₁)ᶜ := fun x hx hmem =>
    hx (lt_of_lt_of_le hmem (pow_le_pow_left₀ ha₁.1.le ha₁.2.le 2))
  obtain ⟨W₁', hW₁', hrim₁⟩ := DrawnTangle.exists_isOver_of_isRimList Y₀.drawing.generic hpos
    (hag₁.isRimList hW₁.isPiece.isRimList fun x hx => hoff hx.2)
  let C₁ : TangleCobordism X₀ Y₀ O.center r₁ W₁ W₁' :=
    ⟨C.toCollaredCobordism, hsupp, hW₁, hW₁', hrim₁⟩
  have hsub : roundDisc O.center r₁ ⊆ openRoundDisc O.center O.radius := fun Q hQ =>
    lt_of_le_of_lt hQ (pow_lt_pow_left₀ hr₁.2 hpos.le two_ne_zero)
  obtain ⟨J⟩ := DrawnTangle.exists_insertion (hag₁.mono hoff) hW₁ hW₁' hrim₁ C.isOver C.isOver'
    C.rim_eq hsub
  -- every placement of the cobordism is one of the smaller one
  have place : ∀ {X Y : DrawnDiagram} {S : LinkCobordism X.link Y.link},
      S.IsSupportedOver O.center O.radius →
      S.AgreesOver C.toLinkCobordism O.center O.radius → ∀ {c' : ℝ × ℝ} {r' : ℝ}
      (I : DrawnTangle.Insertion X Y O.center c' O.radius r' W W' X.asTangle Y.asTangle),
      S.IsSupportedOver O.center r₁ ∧
        ∃ K : DrawnTangle.Insertion X Y O.center c' r₁ r' W₁ W₁' X.asTangle Y.asTangle,
          ∀ f : W₁.MapTo W₁',
            (toKobUpToSign ℤ).map (K.map f) = (toKobUpToSign ℤ).map (I.map (J.map f)) := by
    intro X Y S hS hag c' r' I
    obtain ⟨hX, hY⟩ := hag.agreesOn C.isSupported C.isOver.isPiece.isRimList
    have hS₁ : S.IsSupportedOver O.center r₁ := hsupp.of_agreesOver hS hag
    obtain ⟨a', ha', hout'⟩ := hS₁.agreesOn
    exact ⟨hS₁, J.exists_composite I hX hY (hout'.mono fun x hx hmem =>
      hx (lt_of_lt_of_le hmem (pow_le_pow_left₀ ha'.1.le ha'.2.le 2)))⟩
  obtain ⟨hSM₁, IM, hIM⟩ := place hSM hagM (P.insertion Q C.rim_eq)
  obtain ⟨f₁, hdeg, hf₁, -⟩ := C₁.exists_common_map hr₁.2 hSM₁ hSM₁ hagM hagM hTM hTM hφM hφM
    IM IM P.shadow_mem P.shadow_mem
  refine ⟨J.map f₁, fun X Y S hS hmem hframe c' r' I hin T hT M φ hφ => ?_, ?_⟩
  · obtain ⟨hS₁, K, hK⟩ := place hS ⟨hmem, hframe⟩ I
    obtain ⟨f', -, hf', hf'M⟩ := C₁.exists_common_map hr₁.2 hS₁ hSM₁ ⟨hmem, hframe⟩ hagM hT hTM
      hφ hφM K IM hin P.shadow_mem
    have hhom : Nonempty (Homotopy (J.map f₁) (J.map f')) ∨
        Nonempty (Homotopy (J.map f₁) (-J.map f')) :=
      hfaith W' C.rim_eq XM YM P Q _ _
        (((hIM f₁).symm.trans hf₁).trans (hf'M.symm.trans (hIM f')))
    exact ((I.toKobUpToSign_map_congr hhom).trans (hK f').symm).trans hf'
  · have hsum : W.code.signSum - W'.code.signSum = W₁.code.signSum - W₁'.code.signSum :=
      J.cut.signSum_sub_eq J.cut' (i₀ := 0) fun i hi => by
        induction i using Fin.cases with
        | zero => exact absurd rfl hi
        | succ x => rfl
    rw [hsum]
    have h := J.cut.isHomogeneousMap_map J.cut' W.isPlanar W'.isPlanar
      (Fin.cases (W₁.code.signSum - W₁'.code.signSum + C.degree) fun _ => 0)
      (f := f₁.family fun x => (J.outsideEnds x 1).2) fun i => by
        induction i using Fin.cases with
        | zero => exact hdeg
        | succ x => exact isHomogeneousMap_id _
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const_zero, add_zero] at h
    exact h

end TangleCobordism

end Canon

end
