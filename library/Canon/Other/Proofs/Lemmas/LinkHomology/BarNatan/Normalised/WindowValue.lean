import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.WindowStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnAbsorption
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.OuterStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.HeldApart
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Lawful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.SidedValue

/-!
# Window neighbours have one normalised value

In the window of a pair the normalised values of the two surfaces are shared outside the disc by
the relations of the formal case, with weighted colourings that fix the sign. So window neighbours
have one normalised value, where the colourings are kept outside discs and by redrawings and
depend outside a disc on the picture there only.

## Main results

* `LinkCobordism.IsWindowPair.normalised_eq_of_hasValue`;
* `LinkCobordism.WindowStep.normalised_eq`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

variable {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
  {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}
  {hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)} {L₀ L₁ : Link}
  {G G' : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {U V : DrawnDiagram}

/-- Two normalised values in a window are equal when a relation between the maps over the disc
goes on over columns on it and renumberings during columns apart, and fixes the maps at the last
time. -/
private theorem IsWindowPair.normalised_eq_of_relation (hp : IsWindowPair G G' c r a b)
    (hG : G.IsFine) (hG' : G'.IsFine) (hout : IsKeptOutside κ) (hre : IsKeptByRedrawing κ)
    (hseen : IsSeenOutside κ)
    {side side' : Bool} (hside : G.HasSide side c r a b) (hside' : G'.HasSide side' c r a b)
    (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
    (hV' : G'.IsSliceAt b V.link) {n : ℕ} {e : Fin n → PictureEnd}
    (F : U.link.HoleFilling (.disc c r) e)
    (R : ℝ → (Fin n → PictureEnd) →
      ∀ (A A' : VirtualTangleDiagram n) (hA : A.IsPlanar) (hA' : A'.IsPlanar),
      (F.code.bracket ℤ F.isPlanar ⟶ A.bracket ℤ hA) →
        (F.code.bracket ℤ F.isPlanar ⟶ A'.bracket ℤ hA') → Prop)
    (hstart : R a e _ _ F.isPlanar F.isPlanar (𝟙 _) (𝟙 _))
    (Q Q' : ℝ → ℝ → ∀ {m : ℕ} {A A' : VirtualTangleDiagram m} {hA : A.IsPlanar}
      {hA' : A'.IsPlanar}, (A.bracket ℤ hA ⟶ A'.bracket ℤ hA') → Prop)
    (hR : ∀ s t, a ≤ s → t ≤ b → G.IsColumn c r s t → G'.IsColumn c r s t →
      ∀ {e₁ e₂ : Fin n → PictureEnd} {A A' A₂ A₂' : VirtualTangleDiagram n} {hA : A.IsPlanar}
        {hA' : A'.IsPlanar} {hA₂ : A₂.IsPlanar} {hA₂' : A₂'.IsPlanar},
        G.IsRimMotion c r s t e₁ e₂ → ∀ (u : F.code.bracket ℤ F.isPlanar ⟶ A.bracket ℤ hA)
        (u' : F.code.bracket ℤ F.isPlanar ⟶ A'.bracket ℤ hA')
        (g : A.bracket ℤ hA ⟶ A₂.bracket ℤ hA₂) (g' : A'.bracket ℤ hA' ⟶ A₂'.bracket ℤ hA₂'),
          R s e₁ A A' hA hA' u u' → Q s t g → Q' s t g' →
            R t e₂ A₂ A₂' hA₂ hA₂' (u ≫ g) (u' ≫ g'))
    (hQ : ∀ s t, a ≤ s → t ≤ b → G.IsColumn c r s t → ∀ {X Y : DrawnDiagram}
      {φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ}, G.HasValue s X t Y φ →
        ∀ K : G.ColumnCut c r s t X.drawing Y.drawing,
          ∃ g : K.discBracket ⟶ K.discBracket', Q s t g ∧ φ = K.map g)
    (hQ' : ∀ s t, a ≤ s → t ≤ b → G'.IsColumn c r s t → ∀ {X Y : DrawnDiagram}
      {φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ}, G'.HasValue s X t Y φ →
        ∀ K : G'.ColumnCut c r s t X.drawing Y.drawing,
          ∃ g : K.discBracket ⟶ K.discBracket', Q' s t g ∧ φ = K.map g)
    (hrenumber : ∀ s t x r' k, a ≤ s → t ≤ b → G.IsElementaryColumn x r' s t k →
      G'.IsElementaryColumn x r' s t k →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
      ∀ {e₁ e₂ : Fin n → PictureEnd} {A A' A₂ A₂' : VirtualTangleDiagram n} {hA : A.IsPlanar}
        {hA' : A'.IsPlanar} {hA₂ : A₂.IsPlanar} {hA₂' : A₂'.IsPlanar},
        G.IsRimMotion c r s t e₁ e₂ → ∀ (u : F.code.bracket ℤ F.isPlanar ⟶ A.bracket ℤ hA)
        (u' : F.code.bracket ℤ F.isPlanar ⟶ A'.bracket ℤ hA')
        (σ : A.bracket ℤ hA ⟶ A₂.bracket ℤ hA₂) (σ' : A'.bracket ℤ hA' ⟶ A₂'.bracket ℤ hA₂'),
          R s e₁ A A' hA hA' u u' → IsRenumberingMap σ → IsRenumberingMap σ' →
            R t e₂ A₂ A₂' hA₂ hA₂' (u ≫ σ) (u' ≫ σ'))
    (hend : ∀ {e' : Fin n → PictureEnd} (T T' : V.link.HoleFilling (.disc c r) e')
      (u : F.code.bracket ℤ F.isPlanar ⟶ T.code.bracket ℤ T.isPlanar)
      (u' : F.code.bracket ℤ F.isPlanar ⟶ T'.code.bracket ℤ T'.isPlanar)
      (σ : T.code.bracket ℤ T.isPlanar ⟶ T'.code.bracket ℤ T'.isPlanar),
      IsRenumberingMap σ → R b e' T.code T'.code T.isPlanar T'.isPlanar u u' →
        Nonempty (Homotopy (u ≫ σ) u') ∨ Nonempty (Homotopy (u ≫ σ) (-u')))
    {φ φ' : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj V}
    (hφ : (normalisedTheory (colouringCycles hκ)).HasValue G a U b V φ)
    (hφ' : (normalisedTheory (colouringCycles hκ)).HasValue G' a U b V φ') : φ = φ' := by
  have hcol := multipliesAtColumns_colourCycle hκ hout hre
  obtain ⟨hw, hw'⟩ := hp.isWindow
  -- stretches so small that their columns are simple
  obtain ⟨δ₁, hδ₁, hsimple⟩ := hG.exists_small_simple
  obtain ⟨δ₂, hδ₂, hsimple'⟩ := hG'.exists_small_simple
  refine ColumnTheory.eq_of_stretches (isLawful_normalisedTheory hcol) hp
    (hG.hasSmallValues_normalisedTheory hcol)
    (columnsAbsorb_normalisedTheory hcol hG.columnsAbsorb)
    (hG'.hasSmallValues_normalisedTheory hcol)
    (columnsAbsorb_normalisedTheory hcol hG'.columnsAbsorb) hU hU' hV hV'
    (fun τ _ _ ψ ψ' => ∀ᶠ ρ in atTop, IsHeldShared hκ side side' c r ρ R τ ψ ψ') ?_ ?_
    (lt_min hδ₁ hδ₂) ?_ (fun h => let ⟨_, h⟩ := h.exists; h.eq hend) hφ hφ'
  · filter_upwards [eventually_forall_mem_openRoundDisc G c r, eventually_gt_atTop 0]
      with ρ hρ hρ0
    have hsh : ∀ i z, U.link.shadow i z ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := fun i z =>
      hρ.1 (U.link.curve i z, a) (hU.1.symm.subset (mem_iUnion.2 ⟨i, z, rfl⟩))
    obtain ⟨P, hP, rfl, hplace⟩ := OuterPicture.exists_fits (hU.isGeneric hp.generic_start.1) hsh
      hρ0 hw.radius_pos hρ.2 F.isTangleIn.1.isRimList
    obtain ⟨S, rfl⟩ := OuterPicture.exists_section hP hsh F
    obtain ⟨cD, w, hheld⟩ := exists_isHeldValue_id (hκ := hκ) S
    exact ⟨P, S, S, U.diagram, _, cD, 𝟙 _, w, 𝟙 _, 𝟙 _, hplace,
      S.filling.isFilling.isInward_eq, hstart, hheld side, hheld side'⟩
  · intro s t has htb hc hc' X X' Y Y' hX hX' ψ ψ' hψ hψ' φ φ' hsh
    obtain ⟨f, hf, rfl, hf₁, hf₂, hf₃⟩ :=
      hside.exists_forced hout hre hG hc (Icc_subset_Icc has htb) hψ
    obtain ⟨f', hf', rfl, hf₁', hf₂', hf₃'⟩ :=
      hside'.exists_forced hout hre hG' hc' (Icc_subset_Icc has htb) hψ'
    exact (hp.agreeOff _).eventually_isHeldShared hc hc' hX hψ.isSliceAt_right hX'
      hψ'.isSliceAt_right (fun g => Q s t g) (fun g => Q' s t g) (hR s t has htb hc hc')
      (hQ s t has htb hc hf) (hQ' s t has htb hc' hf') ⟨hf₁, hf₂, hf₃⟩ ⟨hf₁', hf₂', hf₃'⟩ hsh
  · intro s t x r' d has htb hdisj hc hc' hsmall hsmall' hgen X X' hX hX' φ φ' hsh
    exact (hG.hasApartSteps hG').exists_isHeldShared hG hG' hout hre hseen
        (hp.agreeOff _) hdisj hc hc'
      (hsimple (hsmall.mono (min_le_left _ _) le_rfl))
      (hsimple' (hsmall'.mono (min_le_right _ _) le_rfl)) hgen
      ⟨a, b, has, htb, hw, hw'⟩ (hrenumber s t x r' d has htb hc hc' hgen) hX hX' hsh

/-- Normalised values in two windows with one critical point at most over the disc are equal. -/
private theorem IsWindowPair.normalised_eq_of_kindPair (hp : IsWindowPair G G' c r a b)
    (hG : G.IsFine) (hG' : G'.IsFine) (hout : IsKeptOutside κ) (hre : IsKeptByRedrawing κ)
    (hseen : IsSeenOutside κ)
    {side side' : Bool} (hside : G.HasSide side c r a b) (hside' : G'.HasSide side' c r a b)
    {d d' : ℤ}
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
    (hV' : G'.IsSliceAt b V.link) {n : ℕ} {e : Fin n → PictureEnd}
    (F : U.link.HoleFilling (.disc c r) e)
    (hend : ∀ {e' : Fin n → PictureEnd} (T T' : V.link.HoleFilling (.disc c r) e')
      (u : F.code.bracket ℤ F.isPlanar ⟶ T.code.bracket ℤ T.isPlanar)
      (u' : F.code.bracket ℤ F.isPlanar ⟶ T'.code.bracket ℤ T'.isPlanar)
      (σ : T.code.bracket ℤ T.isPlanar ⟶ T'.code.bracket ℤ T'.isPlanar),
      IsRenumberingMap σ → IsKindPairMap G G' d d' c r a b u u' →
        G'.IsRimMotion c r a b e e' →
        Nonempty (Homotopy (u ≫ σ) u') ∨ Nonempty (Homotopy (u ≫ σ) (-u')))
    {φ φ' : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj V}
    (hφ : (normalisedTheory (colouringCycles hκ)).HasValue G a U b V φ)
    (hφ' : (normalisedTheory (colouringCycles hκ)).HasValue G' a U b V φ') : φ = φ' := by
  have hsub : ∀ {H : LinkCobordism L₀ L₁} {s t : ℝ}, a ≤ s → t ≤ b → ∀ {p : SpaceTime},
      p ∈ H.columnPiece c r s t → p ∈ H.columnPiece c r a b := fun has htb _ hp =>
    ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩
  refine hp.normalised_eq_of_relation hG hG' hout hre hseen hside hside' hU hU' hV hV' F
    (IsKindShared G G' d d' c r a e) ⟨isKindPairMap_id hp.generic_start.1 hp.generic_start.2, ?_⟩
    (fun s t {_ _ _ _ _} g => G.IsWindowKindMap d c r s t g)
    (fun s t {_ _ _ _ _} g => G'.IsWindowKindMap d' c r s t g) ?_ ?_ ?_ ?_
    (fun T T' u u' σ hσ hu => hend T T' u u' σ hσ hu.1 hu.2) hφ hφ'
  · have he := F.isTangleIn.1.isRimList
    refine isRimMotion_refl fun j => ⟨?_, le_antisymm (he.mem_roundDisc j)
      (not_lt.1 (he.notMem_openRoundDisc j))⟩
    obtain ⟨i, u, hu, -⟩ := he.1 j
    exact hU'.1.symm.subset (hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
  · intro s t has htb hcol hcol' e₁ e₂ A A' A₂ A₂' hA hA' hA₂ hA₂' hrim u u' f f' hu hf hf'
    refine ⟨?_, hu.2.trans (hrim.congr (hp.agreeOff _)) has hcol.lt.le⟩
    refine hu.1.comp (isKindPairMap_of_columns hf hf' ?_ ?_) hone hone' (fun p hp hpc he => ?_)
      (fun p hp hpc he => ?_) le_rfl has hcol.lt.le htb
    · exact hcol.exists_hasLocalDegree hG
        (fun p hp q hq => hone p (hsub has htb hp) q (hsub has htb hq))
        fun p hp => hdeg p (hsub has htb hp)
    · exact hcol'.exists_hasLocalDegree hG'
        (fun p hp q hq => hone' p (hsub has htb hp) q (hsub has htb hq))
        fun p hp => hdeg' p (hsub has htb hp)
    · exact (hcol.generic_start.1 p ⟨hp.1, he, mem_univ _⟩).1 hpc
    · exact (hcol'.generic_start.1 p ⟨hp.1, he, mem_univ _⟩).1 hpc
  · intro s t has htb hcol X Y φ hφ K
    exact hφ.exists_windowKindMap hG hG.hasSmallValues hG.columnsAbsorb hcol hφ.isSliceAt_left
      hφ.isSliceAt_right (fun p hp q hq => hone p (hsub has htb hp) q (hsub has htb hq))
      (fun p hp => hdeg p (hsub has htb hp)) K
  · intro s t has htb hcol X Y φ hφ K
    exact hφ.exists_windowKindMap hG' hG'.hasSmallValues hG'.columnsAbsorb hcol hφ.isSliceAt_left
      hφ.isSliceAt_right (fun p hp q hq => hone' p (hsub has htb hp) q (hsub has htb hq))
      (fun p hp => hdeg' p (hsub has htb hp)) K
  · intro s t x r' k has htb hc hc' hgen e₁ e₂ A A' A₂ A₂' hA hA' hA₂ hA₂' hrim u u' f f' hu hf hf'
    exact ⟨hu.1.comp_renumber hG hG' hone hone' has htb hc hc' hgen hf hf',
      hu.2.trans (hrim.congr (hp.agreeOff _)) has hc.lt.le⟩

variable {X Y : DrawnDiagram} {G G' : LinkCobordism X.link Y.link}

/-- **Normalised values in the window of a pair are equal.** -/
theorem IsWindowPair.normalised_eq_of_hasValue (hp : IsWindowPair G G' c r a b) (hG : G.IsFine)
    (hG' : G'.IsFine) (hout : IsKeptOutside κ) (hre : IsKeptByRedrawing κ)
    (hseen : IsSeenOutside κ)
    (hgen : G'.HasMorseGenerators) (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link)
    (hV : G.IsSliceAt b V.link) (hV' : G'.IsSliceAt b V.link)
    {φ φ' : (normalisedTheory (colouringCycles hκ)).obj U ⟶
      (normalisedTheory (colouringCycles hκ)).obj V}
    (hφ : (normalisedTheory (colouringCycles hκ)).HasValue G a U b V φ)
    (hφ' : (normalisedTheory (colouringCycles hκ)).HasValue G' a U b V φ') : φ = φ' := by
  obtain ⟨hw, hw'⟩ := hp.isWindow
  have ha : a ∈ Icc a b := left_mem_Icc.2 hw.lt.le
  obtain ⟨n, e, he⟩ := hw.exists_isRimList ha hU
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hU.isGeneric hp.generic_start.1)
    (fun _ _ he => (PictureHole.disc.inj he).2 ▸ hw.radius_pos) he
  obtain ⟨χ, hχ⟩ := hG.hasSmallValues.exists_hasEulerChar hG (hw.subset ha) hU
  rcases hp.kind with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact hp.normalised_eq_of_kindPair hG hG' hout hre hseen
      (side := true) (side' := true) (.of_isIsotopyWindow h) (.of_isIsotopyWindow h')
      (d := 0) (d' := 0) (fun p hp _ _ hpc => absurd hpc (h.regular p hp))
      (fun p hp _ _ hpc => absurd hpc (h'.regular p hp))
      (fun p hp hpc => absurd hpc (h.regular p hp)) (fun p hp hpc => absurd hpc (h'.regular p hp))
      hU hU' hV hV' F
      (fun _ _ _ _ _ hσ hu _ => hu.homotopic_or_homotopic_neg_of_isotopy hp h' hU' hχ hσ) hφ hφ'
  · obtain ⟨side, hside⟩ := h.exists_hasSide
    obtain ⟨side', hside'⟩ := h'.exists_hasSide
    obtain ⟨d, hone, hdeg⟩ := h.exists_degree
    obtain ⟨d', hone', hdeg'⟩ := h'.exists_degree
    refine hp.normalised_eq_of_kindPair hG hG' hout hre hseen hside hside' hone hone'
      hdeg hdeg' hU hU' hV hV' F
      (fun T T' u u' σ hσ hu hrim => hu.homotopic_or_homotopic_neg hp hχ hσ ?_) hφ hφ'
    rintro k (⟨hno, -⟩ | ⟨-, rfl⟩)
    · obtain ⟨p, hp', hnd, -⟩ := h'.exists_critical
      exact absurd hnd.1 (hno p hp')
    · exact hgen c r a b h' k hdeg' hU' hp.generic_start.2 hV' hp.generic_end.2 F T' hrim
  · obtain ⟨side, hside⟩ := h.exists_side
    obtain ⟨side', hside'⟩ := h'.exists_side
    have : IsEmpty (Fin F.code.numCrossings) := (h.tangle_eq (mem_insert _ _) hU F.isFilling).1
    refine hp.normalised_eq_of_relation hG hG' hout hre hseen
      (fun p hp _ => hside p hp) (fun p hp _ => hside' p hp) hU hU' hV hV' F
      (fun τ _ => IsFlatShared (W := F.code) (hW := F.isPlanar) G G' side side' a τ)
      ⟨this, this, isFlatPairMap_of_exists ⟨0, isReachingMap_id, fun χ hχ => by simpa⟩
        ⟨0, isReachingMap_id, fun χ hχ => by simpa⟩⟩
      (fun s t {_ _ _ _ _} g => G.IsFlatMap side s t g)
      (fun s t {_ _ _ _ _} g => G'.IsFlatMap side' s t g) ?_ ?_ ?_ ?_ ?_ hφ hφ'
    · intro s t _ _ _ _ e₁ e₂ A A' A₂ A₂' hA hA' hA₂ hA₂' _ u u' f f' hu hf hf'
      exact hu.comp hf hf'
    · intro s t has htb hcol X Y φ hφ K
      exact hφ.exists_flatMap h hG hG.hasSmallValues hG.columnsAbsorb (Icc_subset_Icc has htb)
        hside hcol hφ.isSliceAt_left hφ.isSliceAt_right K
    · intro s t has htb hcol X Y φ hφ K
      exact hφ.exists_flatMap h' hG' hG'.hasSmallValues hG'.columnsAbsorb (Icc_subset_Icc has htb)
        hside' hcol hφ.isSliceAt_left hφ.isSliceAt_right K
    · intro s t x r' k _ _ hc hc' _ e₁ e₂ A A' A₂ A₂' hA hA' hA₂ hA₂' _ u u' f f' hu hf hf'
      exact hu.comp_renumber hG hG' hc hc' hf hf'
    · intro e' T T' u u' σ hσ hR
      exact (hR.2.2.eq_or_eq_neg hp h hU hV hχ hσ).imp (fun e => ⟨Homotopy.ofEq e⟩)
        fun e => ⟨Homotopy.ofEq e⟩

/-- **Fine neighbours have one normalised value.** -/
theorem WindowStep.normalised_eq
    (h : WindowStep G G') (hG : G.IsFine) (hG' : G'.IsFine) (hout : IsKeptOutside κ)
    (hre : IsKeptByRedrawing κ) (hseen : IsSeenOutside κ)
    (hgen : G'.HasMorseGenerators)
    {φ φ' : (normalisedTheory (colouringCycles hκ)).obj X ⟶
      (normalisedTheory (colouringCycles hκ)).obj Y}
    (hφ : (normalisedTheory (colouringCycles hκ)).HasValue G 0 X 1 Y φ)
    (hφ' : (normalisedTheory (colouringCycles hκ)).HasValue G' 0 X 1 Y φ') : φ = φ' := by
  have hcol := multipliesAtColumns_colourCycle hκ hout hre
  exact ColumnTheory.eq_of_windowStep (isLawful_normalisedTheory hcol) hG hG' h
    (hG.hasSmallValues_normalisedTheory hcol)
    (columnsAbsorb_normalisedTheory hcol hG.columnsAbsorb)
    (hG'.hasSmallValues_normalisedTheory hcol)
    (columnsAbsorb_normalisedTheory hcol hG'.columnsAbsorb)
    (fun _ _ _ _ hp _ _ hU hU' hV hV' _ _ hψ hψ' =>
      hp.normalised_eq_of_hasValue hG hG' hout hre hseen hgen hU hU' hV hV' hψ hψ')
    hφ hφ'

end Canon.LinkCobordism

end
