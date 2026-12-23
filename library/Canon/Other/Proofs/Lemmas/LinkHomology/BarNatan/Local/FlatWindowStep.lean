import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatPairMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerShared
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowSteps

/-!
# Values in a pair of flat windows

Values shared outside the disc of two flat windows by maps over the disc of the flat kind stay so
over columns of the disc. So, where they do over columns apart from it, the two values over the
time of the windows are one.

## Main definitions

* `LinkCobordism.IsFlatShared`.

## Main results

* `LinkCobordism.HasValueWithin.exists_flatMap`;
* `LinkCobordism.IsFlatShared.comp_renumber`: the step over a column apart from the disc;
* `LinkCobordism.IsWindowPair.eq_of_isFlatWindow`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b u v : ℝ}

/-- A map over the disc during a part of the time of a flat window: its target is crossingless, it
reaches the end of the side and has as degree the change of the Euler characteristic below. -/
def IsFlatMap (T : LinkCobordism L₀ L₁) (side : Bool) (u v : ℝ) {n : ℕ}
    {U V : VirtualTangleDiagram n} {hU : U.IsPlanar} {hV : V.IsPlanar}
    (f : U.bracket ℤ hU ⟶ V.bracket ℤ hV) : Prop :=
  IsEmpty (Fin V.numCrossings) ∧ ∃ d, IsReachingMap side d f ∧
    ∀ χ, HasEulerChar (T.below u) χ → HasEulerChar (T.below v) (χ + d)

/-- **Values over a column on the disc of a flat window** are the maps of the column given by
flat maps. -/
theorem HasValueWithin.exists_flatMap {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop} {X Y : DrawnDiagram}
    {ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ} (hψ : T.HasValueWithin P u X v Y ψ)
    (h : T.IsFlatWindow c r a b) (hT : T.IsFine) (hE : T.HasSmallValues) (hL : T.ColumnsAbsorb)
    (huv : Icc u v ⊆ Icc a b) {side : Bool}
    (hside : ∀ p ∈ T.columnPiece c r a b,
      if side then ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p
      else ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p)
    (hcol : T.IsColumn c r u v) (hX : T.IsSliceAt u X.link) (hY : T.IsSliceAt v Y.link)
    (K : T.ColumnCut c r u v X.drawing Y.drawing) :
    ∃ f : K.discBracket ⟶ K.discBracket', T.IsFlatMap side u v f ∧ ψ = K.map f := by
  obtain ⟨δ, hδ, hinner⟩ := hcol.exists_small_inner hT
  obtain ⟨φ, hφ⟩ := hE δ 0 hδ u v X Y hcol.lt.le (fun _ => hcol.subset) hX hY
  obtain rfl : φ = ψ := hφ.unique isLawful_formalKhTheory hE hL hψ
  obtain ⟨d, f, rfl, hf, hd⟩ := h.exists_reachingMap hT huv hside K hcol hX hY hinner hφ
  exact ⟨f, ⟨h.isEmpty_section huv (K.finish hcol hY), d, hf, hd⟩, rfl⟩

variable {G G' : LinkCobordism L₀ L₁} {side side' : Bool} {n : ℕ} {W : VirtualTangleDiagram n}
  {hW : W.IsPlanar}

/-- The relation of the maps over the disc by which the values of two flat windows are shared. -/
def IsFlatShared (G G' : LinkCobordism L₀ L₁) (side side' : Bool) (a t : ℝ)
    (U U' : VirtualTangleDiagram n) (hU : U.IsPlanar) (hU' : U'.IsPlanar)
    (u : W.bracket ℤ hW ⟶ U.bracket ℤ hU) (u' : W.bracket ℤ hW ⟶ U'.bracket ℤ hU') : Prop :=
  IsEmpty (Fin U.numCrossings) ∧ IsEmpty (Fin U'.numCrossings) ∧
    IsFlatPairMap G G' side side' a t u u'

/-- It goes on through flat maps. -/
theorem IsFlatShared.comp [IsEmpty (Fin W.numCrossings)] {U U' V V' : VirtualTangleDiagram n}
    {hU : U.IsPlanar} {hU' : U'.IsPlanar} {hV : V.IsPlanar} {hV' : V'.IsPlanar} {s t : ℝ}
    {p : W.bracket ℤ hW ⟶ U.bracket ℤ hU} {p' : W.bracket ℤ hW ⟶ U'.bracket ℤ hU'}
    {f : U.bracket ℤ hU ⟶ V.bracket ℤ hV} {f' : U'.bracket ℤ hU' ⟶ V'.bracket ℤ hV'}
    (hp : IsFlatShared G G' side side' a s U U' hU hU' p p') (hf : G.IsFlatMap side s t f)
    (hf' : G'.IsFlatMap side' s t f') :
    IsFlatShared G G' side side' a t V V' hV hV' (p ≫ f) (p' ≫ f') := by
  obtain ⟨_, _, hpair⟩ := hp
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hf'⟩ := hf'
  exact ⟨‹_›, ‹_›, hpair.comp (isFlatPairMap_of_exists hf hf')⟩

/-- Renumbering maps over the disc during an elementary column apart from it prolong it. -/
theorem IsFlatShared.comp_renumber [IsEmpty (Fin W.numCrossings)]
    {U U' V V' : VirtualTangleDiagram n}
    {hU : U.IsPlanar} {hU' : U'.IsPlanar} {hV : V.IsPlanar} {hV' : V'.IsPlanar} {s t : ℝ}
    {p : W.bracket ℤ hW ⟶ U.bracket ℤ hU} {p' : W.bracket ℤ hW ⟶ U'.bracket ℤ hU'}
    (hp : IsFlatShared G G' side side' a s U U' hU hU' p p') (hG : G.IsFine) (hG' : G'.IsFine)
    {x : ℝ × ℝ} {r' : ℝ} {k : ℤ} (hcol : G.IsElementaryColumn x r' s t k)
    (hcol' : G'.IsElementaryColumn x r' s t k)
    {f : U.bracket ℤ hU ⟶ V.bracket ℤ hV} (hf : VirtualTangleDiagram.IsRenumberingMap f)
    {f' : U'.bracket ℤ hU' ⟶ V'.bracket ℤ hV'} (hf' : VirtualTangleDiagram.IsRenumberingMap f') :
    IsFlatShared G G' side side' a t V V' hV hV' (p ≫ f) (p' ≫ f') := by
  obtain ⟨_, _, hpair⟩ := hp
  obtain ⟨σ, -⟩ := id hf
  obtain ⟨σ', -⟩ := id hf'
  have := σ.symm.isEmpty
  have := σ'.symm.isEmpty
  exact ⟨‹_›, ‹_›, hpair.comp (isFlatPairMap_of_renumber hf hf'
    (fun _ => hcol.hasEulerChar_below hG) fun _ => hcol'.hasEulerChar_below hG')⟩

variable {X Y : DrawnDiagram} {G G' : LinkCobordism X.link Y.link}

/-- **A pair of flat windows keeps the value**: between common drawings at their two times the
values of the two surfaces agree, where shared values stay shared over the columns apart from
the disc. -/
theorem IsWindowPair.eq_of_isFlatWindow (hp : IsWindowPair G G' c r a b) (hG : G.IsFine)
    (hG' : G'.IsFine) (hE : G.HasSmallValues) (hL : G.ColumnsAbsorb) (hE' : G'.HasSmallValues)
    (hL' : G'.ColumnsAbsorb) (h : G.IsFlatWindow c r a b) (h' : G'.IsFlatWindow c r a b)
    {U V : DrawnDiagram} (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link)
    (hV : G.IsSliceAt b V.link) (hV' : G'.IsSliceAt b V.link)
    (houter : ∀ (side side' : Bool) {n : ℕ} {e : Fin n → PictureEnd}
      (F : U.link.HoleFilling (.disc c r) e) (s t : ℝ) (x : ℝ × ℝ) (r' : ℝ) (d : ℤ),
      a ≤ s → t ≤ b →
      Disjoint (roundDisc x r') (roundDisc c r) →
      G.IsElementaryColumn x r' s t d → G'.IsElementaryColumn x r' s t d →
      G.IsSimpleColumn x r' s t → G'.IsSimpleColumn x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
      ∀ {X₁ X₁' : DrawnDiagram}, G.IsSliceAt s X₁.link → G'.IsSliceAt s X₁'.link →
        ∀ {φ : U.undottedBracket ℤ ⟶ X₁.undottedBracket ℤ}
            {φ' : U.undottedBracket ℤ ⟶ X₁'.undottedBracket ℤ},
          (∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ
            (fun τ _ => IsFlatShared (W := F.code) (hW := F.isPlanar) G G' side side' a τ) s φ φ') →
          ∃ (Y₁ Y₁' : DrawnDiagram) (ψ : X₁.undottedBracket ℤ ⟶ Y₁.undottedBracket ℤ)
              (ψ' : X₁'.undottedBracket ℤ ⟶ Y₁'.undottedBracket ℤ),
            G.HasValue s X₁ t Y₁ ψ ∧ G'.HasValue s X₁' t Y₁' ψ' ∧
            ∀ᶠ ρ in atTop, OuterPicture.IsSharedValue c r ρ
              (fun τ _ => IsFlatShared (W := F.code) (hW := F.isPlanar) G G' side side' a τ) t
              (φ ≫ ψ) (φ' ≫ ψ'))
    {φ φ' : U.undottedBracket ℤ ⟶ V.undottedBracket ℤ} (hφ : G.HasValue a U b V φ)
    (hφ' : G'.HasValue a U b V φ') : φ = φ' := by
  obtain ⟨side, hside⟩ := h.exists_side
  obtain ⟨side', hside'⟩ := h'.exists_side
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.lt.le
  obtain ⟨n, e, he⟩ := h.toIsWindow.exists_isRimList ha hU
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hU.isGeneric hp.generic_start.1)
    (fun _ _ he => (PictureHole.disc.inj he).2 ▸ h.radius_pos) he
  have : IsEmpty (Fin F.code.numCrossings) := (h.tangle_eq (mem_insert _ _) hU F.isFilling).1
  obtain ⟨χ, hχ⟩ := hE.exists_hasEulerChar hG (h.subset ha) hU
  refine hp.eq_of_forall_stretch hG hG' hE hL hE' hL' hU hU' hV hV' F
    (fun τ _ => IsFlatShared (W := F.code) (hW := F.isPlanar) G G' side side' a τ) ?_ ?_
    (fun s t x r' d => houter side side' F s t x r' d) ?_ hφ hφ'
  · exact ⟨this, this, isFlatPairMap_of_exists ⟨0, isReachingMap_id, fun χ hχ => by simpa⟩
      ⟨0, isReachingMap_id, fun χ hχ => by simpa⟩⟩
  · intro s t has htb hc hc' X₁ X₁' Y₁ Y₁' hX hX' ψ ψ' hψ hψ' φ φ' hsh
    exact (hp.agreeOff _).eventually_isSharedValue hc hc' hX hψ.isSliceAt_right hX'
      hψ'.isSliceAt_right (fun f => G.IsFlatMap side s t f) (fun f => G'.IsFlatMap side' s t f)
      (fun _ p p' f f' hp hf hf' => hp.comp hf hf')
      (hψ.exists_flatMap h hG hE hL (Icc_subset_Icc has htb) hside hc hX hψ.isSliceAt_right)
      (hψ'.exists_flatMap h' hG' hE' hL' (Icc_subset_Icc has htb) hside' hc' hX'
        hψ'.isSliceAt_right) hsh
  · intro e' F₁ F₂ u u' σ hσ hR
    exact (hR.2.2.eq_or_eq_neg hp h hU hV hχ hσ).imp (fun e => ⟨Homotopy.ofEq e⟩)
      fun e => ⟨Homotopy.ofEq e⟩

end Canon.LinkCobordism

end
