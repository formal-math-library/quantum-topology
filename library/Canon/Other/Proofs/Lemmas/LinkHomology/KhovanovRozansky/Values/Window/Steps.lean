import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.WindowStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PairStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Ends
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.InnerStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.KindHeld

/-!
# Values in isotopy and Morse windows, stretch by stretch

In a pair of windows with at most one critical point each the values of the two surfaces are held
outside the disc by pure maps of the kinds of these points. So the values over the time of the
windows are equal where the values over columns of the disc are induced by such maps, they stay
held over columns apart and the pieces at the last time have a generator of the degree.

## Main definitions

* `LinkHomology.KhovanovRozansky.HasPureKindValues`: values over columns of a disc are given by
  pure kind maps;
* `LinkHomology.KhovanovRozansky.GoesApart`: held kind pairs go on over columns apart.

## Main results

* `LinkCobordism.IsWindowPair.columnRule_eq_of_isotopyWindow`,
  `LinkCobordism.IsWindowPair.columnRule_eq_of_morseWindow`.
-/

noncomputable section

open Set Filter

namespace Canon

open CategoryTheory LinkCobordism LinkHomology.KhovanovRozansky

namespace LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link}

/-- The critical points over a disc are of degree `d`. -/
abbrev HasCriticalDegree (T : LinkCobordism L₀ L₁) (d : ℤ) (c : ℝ × ℝ) (r a b : ℝ) : Prop :=
  ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
    d = 1 ∧ (IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p) ∨
      d = -1 ∧ ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p

/-- At most one point over a disc is critical. -/
abbrev HasOneCriticalPoint (T : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r a b : ℝ) : Prop :=
  ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
    T.IsCriticalPoint q → p = q

/-- The time of a column lies in that of an isotopy or layered Morse window of its disc between
times of general position. -/
def IsInKindWindow (T : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r s t : ℝ) : Prop :=
  ∃ a b, a ≤ s ∧ t ≤ b ∧ T.IsGenericOver a univ ∧ T.IsGenericOver b univ ∧
    (T.IsIsotopyWindow c r a b ∨ T.IsLayeredWindow c r a b)

/-- Over a column in an isotopy or layered Morse window every value is induced, for every pair
of cuts, by a pure map of the kind of what happens. -/
def HasPureKindValues (n : ℕ) (T : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r s t : ℝ) (d : ℤ), T.IsColumn c r s t → IsInKindWindow T c r s t →
    HasOneCriticalPoint T c r s t →
    HasCriticalDegree T d c r s t → ∀ {X Y : DrawnDiagram}, T.IsSliceAt s X.link →
      T.IsSliceAt t Y.link → ∀ {ψ : (ColumnRule.theory (columnRule n)).obj X ⟶
          (ColumnRule.theory (columnRule n)).obj Y},
        (ColumnRule.theory (columnRule n)).HasValue T s X t Y ψ →
          ∀ K : T.ColumnCut c r s t X.drawing Y.drawing, ∃ e g χ,
            T.HasLocalDegree d c r s t e ∧
            IsKindMap T n d c r s t (DiscCut.replacement K.sharesPieces_discCut) g ∧
            DiscCut.IsPureMap n ((1 - n) * e) K.sharesPieces_discCut g ∧
            (DiscCut.replacement K.sharesPieces_discCut).Induces n ((1 - n) * e) g χ ∧
            ψ = χ.upToFactor

/-- Values held by pairs of kind maps of a planar piece since the first time of a pair of windows
stay held over all small enough elementary columns apart from the disc. -/
def GoesApart (n : ℕ) (G G' : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r a b : ℝ), IsWindowPair G G' c r a b → ∀ d d' : ℤ,
    HasOneCriticalPoint G c r a b → HasOneCriticalPoint G' c r a b →
    HasCriticalDegree G d c r a b → HasCriticalDegree G' d' c r a b →
    ∀ {m : ℕ} (e : Fin m → PictureEnd) (T₀ : VirtualTangleDiagram m), T₀.IsPlanar →
      ∃ δ > 0, ∀ s t x r' k,
      a ≤ s → t ≤ b → Disjoint (roundDisc x r') (roundDisc c r) →
      G.IsElementaryColumn x r' s t k → G'.IsElementaryColumn x r' s t k →
      G.IsSmallColumn δ 0 x r' s t → G'.IsSmallColumn δ 0 x r' s t →
      (∀ τ ∈ Icc s t, G.IsGenericOver τ (roundDisc c r) ∧ G'.IsGenericOver τ (roundDisc c r)) →
      ∀ {U X X' : DrawnDiagram}, G.IsSliceAt s X.link → G'.IsSliceAt s X'.link →
        ∀ {φ : (ColumnRule.theory (columnRule n)).obj U ⟶
            (ColumnRule.theory (columnRule n)).obj X}
          {φ' : (ColumnRule.theory (columnRule n)).obj U ⟶
            (ColumnRule.theory (columnRule n)).obj X'},
          (∀ᶠ ρ in atTop, IsHeldValue m n c r ρ (IsKindHeld G G' n d d' c r a e T₀) s φ φ') →
          ∃ (Y Y' : DrawnDiagram) (ψ : (ColumnRule.theory (columnRule n)).obj X ⟶
              (ColumnRule.theory (columnRule n)).obj Y)
            (ψ' : (ColumnRule.theory (columnRule n)).obj X' ⟶
              (ColumnRule.theory (columnRule n)).obj Y'),
            (ColumnRule.theory (columnRule n)).HasValue G s X t Y ψ ∧
            (ColumnRule.theory (columnRule n)).HasValue G' s X' t Y' ψ' ∧
            ∀ᶠ ρ in atTop, IsHeldValue m n c r ρ (IsKindHeld G G' n d d' c r a e T₀) t
              (φ ≫ ψ) (φ' ≫ ψ')

end LinkHomology.KhovanovRozansky

namespace LinkCobordism

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {n : ℕ} {d d' : ℤ}
  {U V : DrawnDiagram} {m : ℕ} {e : Fin m → PictureEnd}

/-- Values in a pair of windows with at most one critical point each are equal, where held pairs
give one class at the last time. -/
private theorem IsWindowPair.columnRule_eq_of_kinds (hn : 0 < n)
    (hp : IsWindowPair G G' c r a b) (hG : G.IsFine) (hG' : G'.IsFine)
    (hE : (ColumnRule.theory (columnRule n)).HasSmallValues G)
    (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb G)
    (hE' : (ColumnRule.theory (columnRule n)).HasSmallValues G')
    (hL' : (ColumnRule.theory (columnRule n)).ColumnsAbsorb G')
    (hK : HasPureKindValues n G) (hK' : HasPureKindValues n G') (hA : GoesApart n G G')
    (hone : HasOneCriticalPoint G c r a b) (hone' : HasOneCriticalPoint G' c r a b)
    (hdeg : HasCriticalDegree G d c r a b) (hdeg' : HasCriticalDegree G' d' c r a b)
    (hkind : G.IsIsotopyWindow c r a b ∨ G.IsLayeredWindow c r a b)
    (hkind' : G'.IsIsotopyWindow c r a b ∨ G'.IsLayeredWindow c r a b)
    (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
    (hV' : G'.IsSliceAt b V.link) (F : U.link.HoleFilling (.disc c r) e)
    (hend : ∀ {P : OuterPicture m} {l : P.Listing} {ρ : ℝ} {S S' : P.ListedSection l c r ρ V}
      {H : LinkDiagram} {C : DiscCut l.code H} {h : C.SharesPieces S.discCut}
      {h' : C.SharesPieces S'.discCut} {q q' : ℤ}
      {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain}
      {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
      {ψ ψ' : GradedMap n H V.diagram}, (∀ i, ∃ Q, P.place i = .crossing Q) →
      IsKindHeld G G' n d d' c r a e F.code b P.rim h h' f f' →
      DiscCut.IsPureMap n q h f → (DiscCut.replacement h).Induces n q f ψ →
      DiscCut.IsPureMap n q' h' f' → (DiscCut.replacement h').Induces n q' f' ψ' →
        ψ.upToFactor = ψ'.upToFactor)
    {φ φ' : (ColumnRule.theory (columnRule n)).obj U ⟶ (ColumnRule.theory (columnRule n)).obj V}
    (hφ : (ColumnRule.theory (columnRule n)).HasValue G a U b V φ)
    (hφ' : (ColumnRule.theory (columnRule n)).HasValue G' a U b V φ') : φ = φ' := by
  obtain ⟨hw, -⟩ := hp.isWindow
  have hdisc : ∀ᶠ ρ in atTop, (∀ p ∈ G.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ) ∧
      (∀ p ∈ G'.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ) ∧
      roundDisc c r ⊆ openRoundDisc (0, 0) ρ :=
    ((eventually_forall_mem_openRoundDisc G c r).and
      (eventually_forall_mem_openRoundDisc G' c r)).mono fun _ h => ⟨h.1.1, h.2.1, h.1.2⟩
  obtain ⟨δ, hδ, houter⟩ := hA c r a b hp d d' hone hone' hdeg hdeg' e F.code F.isPlanar
  refine ColumnTheory.eq_of_stretches (isLawful_columnRule hn) hp hE hL hE' hL' hU hU' hV hV'
    (fun τ _ _ φ φ' => ∀ᶠ ρ in atTop,
      IsHeldValue m n c r ρ (IsKindHeld G G' n d d' c r a e F.code) τ φ φ')
    ?_ ?_ hδ (fun s t x r' k has htb hdisj hc hc' hs hs' hgen =>
      houter s t x r' k has htb hdisj hc hc' hs hs' hgen) ?_ hφ hφ'
  · filter_upwards [hdisc, eventually_gt_atTop 0] with ρ hρ hρ0
    have hshadow : ∀ i u, U.link.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := fun i u =>
      hρ.1 (U.link.curve i u, a) (hU.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))
    have he := F.isTangleIn.1.isRimList
    have hgenU := hU.isGeneric hp.generic_start.1
    obtain ⟨P, hP, rfl, hplace⟩ :=
      OuterPicture.exists_fits hgenU hshadow hρ0 hw.radius_pos hρ.2.2 he
    obtain ⟨l⟩ := OuterPicture.exists_listing hP hgenU
    obtain ⟨S, rfl⟩ := OuterPicture.exists_listedSection l hP hshadow F
    refine ⟨P, hplace, l, S, S, U.diagram, S.discCut, .refl _, .refl _, GradedMap.id n U.diagram,
      0, 0, LinearMap.id, LinearMap.id, GradedMap.id n U.diagram, GradedMap.id n U.diagram,
      isKindHeld_id hp.generic_start.1 hp.generic_start.2 (isRimMotion_refl fun j => ⟨?_,
        le_antisymm (he.mem_roundDisc j) (not_lt.1 (he.notMem_openRoundDisc j))⟩)
        (sigma_disc_eq S),
      S.discCut.isPureMap_id n, S.discCut.isPureMap_id n, S.discCut.induces_id n,
      S.discCut.induces_id n, ?_, ?_⟩
    · obtain ⟨i, u, hu, -⟩ := he.1 j
      exact hU'.1.symm.subset (hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
    all_goals rw [GradedMap.id_comp, GradedMap.upToFactor_id]
  · intro s t has htb hcol hcol' X X' Y Y' hX hX' ψ ψ' hψ hψ' φ₀ φ₀' hsh
    have hsub : ∀ {J : LinkCobordism L₀ L₁} {p : SpaceTime},
        p ∈ J.columnPiece c r s t → p ∈ J.columnPiece c r a b := fun hp =>
      ⟨hp.1, hp.2.1, has.trans hp.2.2.1, hp.2.2.2.trans htb⟩
    have h1 : HasOneCriticalPoint G c r s t := fun p hp q hq => hone p (hsub hp) q (hsub hq)
    have h1' : HasOneCriticalPoint G' c r s t := fun p hp q hq => hone' p (hsub hp) q (hsub hq)
    have hd : HasCriticalDegree G d c r s t := fun p hp => hdeg p (hsub hp)
    have hd' : HasCriticalDegree G' d' c r s t := fun p hp => hdeg' p (hsub hp)
    obtain ⟨e₁, he₁, hχ₁⟩ := hcol.exists_hasLocalDegree hG h1 hd
    obtain ⟨e₁', he₁', hχ₁'⟩ := hcol'.exists_hasLocalDegree hG' h1' hd'
    have hag := hp.agreeOff (Icc s t)
    filter_upwards [hdisc, hsh] with ρ hρ hheld
    refine hag.isHeldValue_comp hcol hcol' hX hψ.isSliceAt_right hX' hψ'.isSliceAt_right
      (fun p hp _ => hρ.1 p hp) (fun p hp _ => hρ.2.1 p hp)
      (fun h g => IsKindMap G n d c r s t (DiscCut.replacement h) g)
      (fun {N k A D D' C C'} h g => IsKindMap G' n d' c r s t (DiscCut.replacement h) g ∧
        ∀ e', G'.HasLocalDegree d' c r s t e' → resolutionParity D' - resolutionParity D =
          (e' : ZMod 2) + C.disc.numCrossings + C'.disc.numCrossings)
      ?_ (fun K _ => ?_) (fun K _ => ?_) hheld
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' k₁ k₁' f f' g g' hrim hR hg hg'
      exact hR.comp
        ⟨hg, hg'.1, e₁, e₁', 0, he₁, he₁', by simpa using! hχ₁, by simpa using! hχ₁'⟩ hg'.2
        (hrim.congr hag) hone hone' (hcol.generic_start.mono (subset_univ _))
        (hcol'.generic_start.mono (subset_univ _)) has hcol.lt.le htb
    · obtain ⟨e', g, χ, -, hg, hgp, hgi, rfl⟩ :=
        hK c r s t d hcol ⟨a, b, has, htb, hp.generic_start.1, hp.generic_end.1, hkind⟩ h1 hd hX
          hψ.isSliceAt_right hψ K
      exact ⟨_, g, χ, hg, hgp, hgi, rfl⟩
    · obtain ⟨e', g, χ, -, hg, hgp, hgi, rfl⟩ :=
        hK' c r s t d' hcol' ⟨a, b, has, htb, hp.generic_start.2, hp.generic_end.2, hkind'⟩ h1' hd'
          hX' hψ'.isSliceAt_right hψ' K
      refine ⟨_, g, χ, ⟨hg, fun e₂ he₂ => ?_⟩, hgp, hgi, rfl⟩
      have hodd : ∀ p ∈ G'.columnPiece c r s t, G'.IsCriticalPoint p → (d' : ZMod 2) = 1 :=
        fun p hp hpc => by rcases hd' p hp hpc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      have hk := hcol'.natCast_numComponents hG' he₂ h1' hodd hX' hψ'.isSliceAt_right
      rw [← X'.drawing.isProjectionOf.numComponents_eq,
        ← Y'.drawing.isProjectionOf.numComponents_eq] at hk
      show _ = (e₂ : ZMod 2) + (K.tangle K.discHole).numCrossings +
        (K.tangle' K.discHole).numCrossings
      rw [K.resolutionParity_sub_eq, Nat.cast_add, hk]
      linear_combination (X'.diagram.numComponents : ZMod 2) *
        (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
  · intro φ₀ φ₀' hsh
    obtain ⟨ρ, P, hplace, l, S, S', H, C, h, h', θ, q, q', f, f', ψ, ψ', hR, hfp, hfp', hψ, hψ',
      rfl, rfl⟩ := hsh.exists
    rw [GradedMap.upToFactor_comp, GradedMap.upToFactor_comp,
      hend hplace hR hfp hψ hfp' hψ']

variable (hn : 0 < n) (hp : IsWindowPair G G' c r a b) (hG : G.IsFine) (hG' : G'.IsFine)
  (hE : (ColumnRule.theory (columnRule n)).HasSmallValues G)
  (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb G)
  (hE' : (ColumnRule.theory (columnRule n)).HasSmallValues G')
  (hL' : (ColumnRule.theory (columnRule n)).ColumnsAbsorb G')
  (hK : HasPureKindValues n G) (hK' : HasPureKindValues n G') (hA : GoesApart n G G')
  (hU : G.IsSliceAt a U.link) (hU' : G'.IsSliceAt a U.link) (hV : G.IsSliceAt b V.link)
  (hV' : G'.IsSliceAt b V.link) (F : U.link.HoleFilling (.disc c r) e) {χ : ℤ}
  (hχ : HasEulerChar (G.below a) χ)

include hn hp hG hG' hE hL hE' hL' hK hK' hA hU hU' hV hV' F hχ

/-- **Values in a pair of isotopy windows are equal.** -/
theorem IsWindowPair.columnRule_eq_of_isotopyWindow (h : G.IsIsotopyWindow c r a b)
    (h' : G'.IsIsotopyWindow c r a b)
    {φ φ' : (ColumnRule.theory (columnRule n)).obj U ⟶ (ColumnRule.theory (columnRule n)).obj V}
    (hφ : (ColumnRule.theory (columnRule n)).HasValue G a U b V φ)
    (hφ' : (ColumnRule.theory (columnRule n)).HasValue G' a U b V φ') : φ = φ' :=
  hp.columnRule_eq_of_kinds (d := 0) (d' := 0) hn hG hG' hE hL hE' hL' hK hK' hA
    (fun p hp _ _ hpc => absurd hpc (h.regular p hp))
    (fun p hp _ _ hpc => absurd hpc (h'.regular p hp))
    (fun p hp hpc => absurd hpc (h.regular p hp)) (fun p hp hpc => absurd hpc (h'.regular p hp))
    (.inl h) (.inl h') hU hU' hV hV' F (fun hcr hR hfp hψ hfp' hψ' =>
      hR.upToFactor_eq_of_isotopy hcr hp hχ h h'
      (h.hasGenerator hn hU hp.generic_start.1 F) hfp hψ hfp' hψ') hφ hφ'

/-- **Values in a pair of layered Morse windows are equal**, where the fillings at the two times
have a generator of the degree of the second window. -/
theorem IsWindowPair.columnRule_eq_of_morseWindow (h : G.IsLayeredWindow c r a b)
    (h' : G'.IsLayeredWindow c r a b)
    (hgen : ∀ d' : ℤ, HasCriticalDegree G' d' c r a b → ∀ {e' : Fin m → PictureEnd},
      G'.IsRimMotion c r a b e e' → ∀ F' : V.link.HoleFilling (.disc c r) e',
        HasGenerator n F.code F'.code d')
    {φ φ' : (ColumnRule.theory (columnRule n)).obj U ⟶ (ColumnRule.theory (columnRule n)).obj V}
    (hφ : (ColumnRule.theory (columnRule n)).HasValue G a U b V φ)
    (hφ' : (ColumnRule.theory (columnRule n)).HasValue G' a U b V φ') : φ = φ' := by
  obtain ⟨d, hone, hdeg⟩ := h.toIsMorseWindow.exists_degree
  obtain ⟨d', hone', hdeg'⟩ := h'.toIsMorseWindow.exists_degree
  exact hp.columnRule_eq_of_kinds hn hG hG' hE hL hE' hL' hK hK' hA hone hone' hdeg hdeg'
    (.inr h) (.inr h') hU hU' hV hV' F
    (fun hcr hR hfp hψ hfp' hψ' => hR.upToFactor_eq_of_morse hcr hp hχ h.toIsMorseWindow
      h'.toIsMorseWindow hone hone' (hgen d' hdeg' hR.2.1) hfp hψ hfp' hψ') hφ hφ'

end LinkCobordism

end Canon

end
