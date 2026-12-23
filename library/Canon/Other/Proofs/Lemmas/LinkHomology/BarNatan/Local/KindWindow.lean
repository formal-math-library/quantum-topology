import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerShared
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KindPairMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowSteps

/-!
# Values in isotopy and Morse windows

In a pair of windows with at most one critical point each, the maps over the disc stand in the
relation of pairs of the kinds of these points, the numbering of the rim following the surfaces.
So the values over the time of the windows are equal, if they go over the apart columns and the
maps of the degree at the end have a generator.

## Main definitions

* `LinkCobordism.IsKindShared`.

## Main results

* `LinkCobordism.IsKindPairMap.comp_renumber`: the step over a column apart from the disc;
* `LinkCobordism.IsWindowPair.eq_of_kindPair`;
* `LinkCobordism.IsWindowPair.eq_of_isotopyWindow`, `LinkCobordism.IsWindowPair.eq_of_morseWindow`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link} {T G G' : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b t : ℝ} {d d' : ℤ}
  {U V : DrawnDiagram} {n : ℕ} {e : Fin n → PictureEnd}

/-- At a time of general position nothing critical is over the disc. -/
theorem IsGenericOver.not_isCriticalPoint_of_mem (hgen : T.IsGenericOver t univ) {p : SpaceTime}
    (hp : p ∈ T.columnPiece c r t t) : ¬ T.IsCriticalPoint p :=
  (hgen.1 p ⟨hp.1, le_antisymm hp.2.2.2 hp.2.2.1, mem_univ _⟩).1

/-- At a time of general position the two identities are a pair of kind maps. -/
theorem isKindPairMap_id {W : VirtualTangleDiagram n} {hW : W.IsPlanar}
    (hgen : G.IsGenericOver t univ) (hgen' : G'.IsGenericOver t univ) :
    IsKindPairMap G G' d d' c r t t (𝟙 (W.bracket ℤ hW)) (𝟙 (W.bracket ℤ hW)) := by
  have hid : ∀ {H : LinkCobordism L₀ L₁} {e : ℤ}, H.IsGenericOver t univ →
      H.IsWindowKindMap e c r t t (𝟙 (W.bracket ℤ hW)) := fun h =>
    ⟨fun _ => by rw [sub_self]; exact isInvertibleMap_eqToHom rfl,
      fun ⟨p, hp, hpc⟩ => absurd hpc (h.not_isCriticalPoint_of_mem hp)⟩
  exact ⟨hid hgen, hid hgen', 0, 0, 0,
    .inl ⟨fun p hp => hgen.not_isCriticalPoint_of_mem hp, rfl⟩,
    .inl ⟨fun p hp => hgen'.not_isCriticalPoint_of_mem hp, rfl⟩, by simp, by simp⟩

/-- Renumbering maps over the disc during an elementary column apart from it prolong a pair. -/
theorem IsKindPairMap.comp_renumber {W A A' B B' : VirtualTangleDiagram n} {hW : W.IsPlanar}
    {hA : A.IsPlanar} {hA' : A'.IsPlanar} {hB : B.IsPlanar} {hB' : B'.IsPlanar} {s : ℝ}
    {u : W.bracket ℤ hW ⟶ A.bracket ℤ hA} {u' : W.bracket ℤ hW ⟶ A'.bracket ℤ hA'}
    (hu : IsKindPairMap G G' d d' c r a s u u') (hG : G.IsFine) (hG' : G'.IsFine)
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (has : a ≤ s) (htb : t ≤ b) {x : ℝ × ℝ} {r' : ℝ} {k : ℤ}
    (hcol : G.IsElementaryColumn x r' s t k) (hcol' : G'.IsElementaryColumn x r' s t k)
    (hgen : ∀ τ ∈ Icc s t,
      G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r))
    {f : A.bracket ℤ hA ⟶ B.bracket ℤ hB} (hf : VirtualTangleDiagram.IsRenumberingMap f)
    {f' : A'.bracket ℤ hA' ⟶ B'.bracket ℤ hB'} (hf' : VirtualTangleDiagram.IsRenumberingMap f') :
    IsKindPairMap G G' d d' c r a t (u ≫ f) (u' ≫ f') :=
  hu.comp (isKindPairMap_of_renumber
      (fun p hp hpc => ((hgen p.2 hp.2.2).1.1 p ⟨hp.1, rfl, hp.2.1⟩).1 hpc)
      (fun p hp hpc => ((hgen p.2 hp.2.2).2.1 p ⟨hp.1, rfl, hp.2.1⟩).1 hpc) hf hf'
      (fun _ => hcol.hasEulerChar_below hG) fun _ => hcol'.hasEulerChar_below hG')
    hone hone' (fun p hp hpc he => (hcol.generic_start.1 p ⟨hp.1, he, mem_univ _⟩).1 hpc)
    (fun p hp hpc he => (hcol'.generic_start.1 p ⟨hp.1, he, mem_univ _⟩).1 hpc) le_rfl has
    hcol.lt.le htb

/-- The relation of the maps over the disc at a time and numbering of the rim by which the values
of two windows with one critical point at most are shared: a pair of kind maps since the first
time, the numbering carried along the second surface. -/
def IsKindShared (G G' : LinkCobordism L₀ L₁) (d d' : ℤ) (c : ℝ × ℝ) (r a : ℝ)
    (e : Fin n → PictureEnd) {W : VirtualTangleDiagram n} {hW : W.IsPlanar} (τ : ℝ)
    (eτ : Fin n → PictureEnd) (A A' : VirtualTangleDiagram n) (hA : A.IsPlanar)
    (hA' : A'.IsPlanar) (u : W.bracket ℤ hW ⟶ A.bracket ℤ hA)
    (u' : W.bracket ℤ hW ⟶ A'.bracket ℤ hA') : Prop :=
  IsKindPairMap G G' d d' c r a τ u u' ∧ G'.IsRimMotion c r a τ e eτ

/-- **Values in a pair of windows with one critical point at most** are equal, where they go over
the columns apart from the disc and the maps over the disc at the end agree up to sign. -/
theorem IsWindowPair.eq_of_kindPair (hp : IsWindowPair G G' c r a b) (hG : G.IsFine)
    (hG' : G'.IsFine) (hE : G.HasSmallValues) (hL : G.ColumnsAbsorb) (hE' : G'.HasSmallValues)
    (hL' : G'.ColumnsAbsorb)
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (hdeg : ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p) ∨
        d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G.carrier p)
    (hdeg' : ∀ p ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      d' = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) G'.carrier p ∨
          IsLocalMaxOn (fun q : SpaceTime => q.2) G'.carrier p) ∨
        d' = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G'.carrier p ∧
          ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G'.carrier p)
    (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
    (hV' : G'.IsSliceAt b V.link) (F : U.link.HoleFilling (.disc c r) e)
    (houter : ∀ s t x r' k, a ≤ s → t ≤ b → Disjoint (roundDisc x r') (roundDisc c r) →
      G.IsElementaryColumn x r' s t k → G'.IsElementaryColumn x r' s t k →
      G.IsSimpleColumn x r' s t → G'.IsSimpleColumn x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
      ∀ {X X' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        ∀ {φ : U.undottedBracket ℤ ⟶ X.undottedBracket ℤ}
            {φ' : U.undottedBracket ℤ ⟶ X'.undottedBracket ℤ},
          (∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ
            (IsKindShared (W := F.code) (hW := F.isPlanar) G G' d d' c r a e) s φ φ') →
          ∃ (Y Y' : DrawnDiagram) (ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ)
              (ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ),
            G.HasValue s X t Y ψ ∧ G'.HasValue s X' t Y' ψ' ∧
            ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ
              (IsKindShared (W := F.code) (hW := F.isPlanar) G G' d d' c r a e) t
              (φ ≫ ψ) (φ' ≫ ψ'))
    (hend : ∀ {e' : Fin n → PictureEnd} (T T' : V.link.HoleFilling (.disc c r) e')
      (u : F.code.bracket ℤ F.isPlanar ⟶ T.code.bracket ℤ T.isPlanar)
      (u' : F.code.bracket ℤ F.isPlanar ⟶ T'.code.bracket ℤ T'.isPlanar)
      (σ : T.code.bracket ℤ T.isPlanar ⟶ T'.code.bracket ℤ T'.isPlanar),
      VirtualTangleDiagram.IsRenumberingMap σ → IsKindPairMap G G' d d' c r a b u u' →
        G'.IsRimMotion c r a b e e' →
        Nonempty (Homotopy (u ≫ σ) u') ∨ Nonempty (Homotopy (u ≫ σ) (-u')))
    {φ φ' : U.undottedBracket ℤ ⟶ V.undottedBracket ℤ} (hφ : G.HasValue a U b V φ)
    (hφ' : G'.HasValue a U b V φ') : φ = φ' := by
  refine hp.eq_of_forall_stretch hG hG' hE hL hE' hL' hU hU' hV hV' F
    (IsKindShared G G' d d' c r a e) ⟨isKindPairMap_id hp.generic_start.1 hp.generic_start.2, ?_⟩
    ?_ houter (fun T T' u u' σ hσ hu => hend T T' u u' σ hσ hu.1 hu.2) hφ hφ'
  · have he := F.isTangleIn.1.isRimList
    refine isRimMotion_refl fun j => ⟨?_, le_antisymm (he.mem_roundDisc j)
      (not_lt.1 (he.notMem_openRoundDisc j))⟩
    obtain ⟨i, u, hu, -⟩ := he.1 j
    exact hU'.1.symm.subset (hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
  intro s t has htb hcol hcol' X X' Y Y' hX hX' ψ ψ' hψ hψ' φ₀ φ₀' hsh
  have hsub : ∀ {H : LinkCobordism L₀ L₁} {p : SpaceTime},
      p ∈ H.columnPiece c r s t → p ∈ H.columnPiece c r a b := fun hp =>
    ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩
  refine (hp.agreeOff (Icc s t)).eventually_isSharedValue hcol hcol' hX hψ.isSliceAt_right hX'
    hψ'.isSliceAt_right (fun g => G.IsWindowKindMap d c r s t g)
    (fun g => G'.IsWindowKindMap d' c r s t g) ?_ (fun K => ?_) (fun K => ?_) hsh
  · intro e₁ e₂ A A' B B' hA hA' hB hB' hrim u u' f f' hu hf hf'
    refine ⟨?_, hu.2.trans (hrim.congr (hp.agreeOff _)) has hcol.lt.le⟩
    refine hu.1.comp (isKindPairMap_of_columns hf hf' ?_ ?_) hone hone' (fun p hp hpc he => ?_)
      (fun p hp hpc he => ?_) le_rfl has hcol.lt.le htb
    · exact hcol.exists_hasLocalDegree hG (fun p hp q hq => hone p (hsub hp) q (hsub hq))
        fun p hp => hdeg p (hsub hp)
    · exact hcol'.exists_hasLocalDegree hG' (fun p hp q hq => hone' p (hsub hp) q (hsub hq))
        fun p hp => hdeg' p (hsub hp)
    · exact (hcol.generic_start.1 p ⟨hp.1, he, mem_univ _⟩).1 hpc
    · exact (hcol'.generic_start.1 p ⟨hp.1, he, mem_univ _⟩).1 hpc
  · exact hψ.exists_windowKindMap hG hE hL hcol hX hψ.isSliceAt_right
      (fun p hp q hq => hone p (hsub hp) q (hsub hq)) (fun p hp => hdeg p (hsub hp)) K
  · exact hψ'.exists_windowKindMap hG' hE' hL' hcol' hX' hψ'.isSliceAt_right
      (fun p hp q hq => hone' p (hsub hp) q (hsub hq)) (fun p hp => hdeg' p (hsub hp)) K

/-- **Values in a pair of isotopy windows are equal**, where they go over the columns apart from
the disc. -/
theorem IsWindowPair.eq_of_isotopyWindow (hp : IsWindowPair G G' c r a b) (hG : G.IsFine)
    (hG' : G'.IsFine) (hE : G.HasSmallValues) (hL : G.ColumnsAbsorb) (hE' : G'.HasSmallValues)
    (hL' : G'.ColumnsAbsorb) (h : G.IsIsotopyWindow c r a b) (h' : G'.IsIsotopyWindow c r a b)
    (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
    (hV' : G'.IsSliceAt b V.link) (F : U.link.HoleFilling (.disc c r) e) {χ : ℤ}
    (hχ : HasEulerChar (G.below a) χ)
    (houter : ∀ s t x r' k, a ≤ s → t ≤ b → Disjoint (roundDisc x r') (roundDisc c r) →
      G.IsElementaryColumn x r' s t k → G'.IsElementaryColumn x r' s t k →
      G.IsSimpleColumn x r' s t → G'.IsSimpleColumn x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
      ∀ {X X' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        ∀ {φ : U.undottedBracket ℤ ⟶ X.undottedBracket ℤ}
            {φ' : U.undottedBracket ℤ ⟶ X'.undottedBracket ℤ},
          (∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ
            (IsKindShared (W := F.code) (hW := F.isPlanar) G G' 0 0 c r a e) s φ φ') →
          ∃ (Y Y' : DrawnDiagram) (ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ)
              (ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ),
            G.HasValue s X t Y ψ ∧ G'.HasValue s X' t Y' ψ' ∧
            ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ
              (IsKindShared (W := F.code) (hW := F.isPlanar) G G' 0 0 c r a e) t
              (φ ≫ ψ) (φ' ≫ ψ'))
    {φ φ' : U.undottedBracket ℤ ⟶ V.undottedBracket ℤ} (hφ : G.HasValue a U b V φ)
    (hφ' : G'.HasValue a U b V φ') : φ = φ' :=
  hp.eq_of_kindPair hG hG' hE hL hE' hL' (fun p hp _ _ hpc => absurd hpc (h.regular p hp))
    (fun p hp _ _ hpc => absurd hpc (h'.regular p hp))
    (fun p hp hpc => absurd hpc (h.regular p hp)) (fun p hp hpc => absurd hpc (h'.regular p hp))
    hU hU' hV hV' F houter
    (fun _ _ _ _ _ hσ hu _ => hu.homotopic_or_homotopic_neg_of_isotopy hp h' hU' hχ hσ) hφ hφ'

/-- **Values in a pair of Morse windows are equal**, where they go over the columns apart from
the disc and the maps of the degree of the second window between the fillings at the two times
have a generator. -/
theorem IsWindowPair.eq_of_morseWindow (hp : IsWindowPair G G' c r a b) (hG : G.IsFine)
    (hG' : G'.IsFine) (hE : G.HasSmallValues) (hL : G.ColumnsAbsorb) (hE' : G'.HasSmallValues)
    (hL' : G'.ColumnsAbsorb) (h : G.IsMorseWindow c r a b) (h' : G'.IsMorseWindow c r a b)
    (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
    (hV' : G'.IsSliceAt b V.link) (F : U.link.HoleFilling (.disc c r) e) {χ : ℤ}
    (hχ : HasEulerChar (G.below a) χ)
    (hgen : ∀ d' : ℤ, (∀ p ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
        d' = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) G'.carrier p ∨
            IsLocalMaxOn (fun q : SpaceTime => q.2) G'.carrier p) ∨
          d' = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) G'.carrier p ∧
            ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) G'.carrier p) →
      ∀ {e' : Fin n → PictureEnd}, G'.IsRimMotion c r a b e e' →
        ∀ T : V.link.HoleFilling (.disc c r) e',
        ∃ g : F.code.bracket ℤ F.isPlanar ⟶ T.code.bracket ℤ T.isPlanar,
          IsDegreeGenerator (d' + (F.code.signSum - T.code.signSum)) g)
    (houter : ∀ d d' s t x r' k, a ≤ s → t ≤ b → Disjoint (roundDisc x r') (roundDisc c r) →
      G.IsElementaryColumn x r' s t k → G'.IsElementaryColumn x r' s t k →
      G.IsSimpleColumn x r' s t → G'.IsSimpleColumn x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
      ∀ {X X' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        ∀ {φ : U.undottedBracket ℤ ⟶ X.undottedBracket ℤ}
            {φ' : U.undottedBracket ℤ ⟶ X'.undottedBracket ℤ},
          (∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ
            (IsKindShared (W := F.code) (hW := F.isPlanar) G G' d d' c r a e) s φ φ') →
          ∃ (Y Y' : DrawnDiagram) (ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ)
              (ψ' : X'.undottedBracket ℤ ⟶ Y'.undottedBracket ℤ),
            G.HasValue s X t Y ψ ∧ G'.HasValue s X' t Y' ψ' ∧
            ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ
              (IsKindShared (W := F.code) (hW := F.isPlanar) G G' d d' c r a e) t
              (φ ≫ ψ) (φ' ≫ ψ'))
    {φ φ' : U.undottedBracket ℤ ⟶ V.undottedBracket ℤ} (hφ : G.HasValue a U b V φ)
    (hφ' : G'.HasValue a U b V φ') : φ = φ' := by
  obtain ⟨d, hone, hdeg⟩ := h.exists_degree
  obtain ⟨d', hone', hdeg'⟩ := h'.exists_degree
  refine hp.eq_of_kindPair hG hG' hE hL hE' hL' hone hone' hdeg hdeg' hU hU' hV hV' F
    (houter d d') (fun T T' u u' σ hσ hu hrim => hu.homotopic_or_homotopic_neg hp hχ hσ ?_) hφ hφ'
  rintro e (⟨hno, -⟩ | ⟨-, rfl⟩)
  · obtain ⟨p, hp', hnd, -⟩ := h'.exists_critical
    exact absurd hnd.1 (hno p hp')
  · exact hgen e hdeg' hrim T'

end Canon.LinkCobordism

end
