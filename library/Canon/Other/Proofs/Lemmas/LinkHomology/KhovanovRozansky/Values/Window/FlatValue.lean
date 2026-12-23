import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ValueEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.SidedValue
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatHeld
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Value

/-!
# Values in flat windows

In a pair of flat windows the values of the two surfaces are held outside the disc by pure maps of
the flat kinds of their sides, and their degrees are the changes of the Euler characteristics
below. So the values over the time of the windows are equal, where values over columns of the disc
are such maps and held pairs go on over columns apart.

## Main definitions

* `LinkHomology.KhovanovRozansky.HasFlatKindValues`, `LinkHomology.KhovanovRozansky.FlatGoesApart`.

## Main results

* `LinkHomology.KhovanovRozansky.exists_degree_of_hasValue`: the degree of a value;
* `LinkHomology.KhovanovRozansky.hasFlatEquality_of_flatKinds`.
-/

noncomputable section

open Set Filter

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory LinkCobordism

variable {L₀ L₁ : Link} {n : ℕ}

/-- A value over a stretch of time is the class of a map of degree `(1 - n)` times the change of
the Euler characteristic below. -/
theorem exists_degree_of_hasValue {T : LinkCobordism L₀ L₁} {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}
    {s t : ℝ} {X Y : DrawnDiagram}
    {φ : (ColumnRule.theory (columnRule n)).obj X ⟶ (ColumnRule.theory (columnRule n)).obj Y}
    (h : (ColumnRule.theory (columnRule n)).HasValueWithin T P s X t Y φ) (hT : T.IsFine) {χ : ℤ}
    (hχ : HasEulerChar (T.below s) χ) :
    ∃ (φ₀ : GradedMap n X.diagram Y.diagram) (χ' : ℤ), φ₀.upToFactor = φ ∧
      HasEulerChar (T.below t) χ' ∧ φ₀.degree = (1 - (n : ℤ)) * (χ' - χ) := by
  induction h with
  | refl h => exact ⟨_, χ, GradedMap.upToFactor_id _, hχ, by rw [sub_self, mul_zero]; rfl⟩
  | step _ column _ _ K hg ih =>
    obtain ⟨φ₀, χ', rfl, hχ', hd⟩ := ih
    obtain ⟨g₀, ⟨-, f, -, -, hind⟩, rfl⟩ := hg
    refine ⟨GradedMap.comp φ₀ g₀, _, GradedMap.upToFactor_comp _ _,
      column.hasEulerChar_below hT hχ', ?_⟩
    show φ₀.degree + g₀.degree = _
    rw [hd, hind.1]
    ring
  | redraw _ M _ _ hg ih =>
    obtain ⟨φ₀, χ', rfl, hχ', hd⟩ := ih
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    obtain ⟨_, _, _, _, hind⟩ := (isStepMap_relabel_iff n).1 hg₀
    refine ⟨GradedMap.comp φ₀ g₀, χ', GradedMap.upToFactor_comp _ _, hχ', ?_⟩
    show φ₀.degree + g₀.degree = _
    rw [hd, hind.1, add_zero]

/-- Over a column inside a flat window of a side every value is induced, for every pair of cuts
with two ends over the disc, by a pure map of the flat kind of that side of the change of the
Euler characteristic below. -/
def HasFlatKindValues (hn : 1 ≤ n) (T : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r a b : ℝ) (side : Bool), T.IsFlatWindow c r a b → T.HasSide side c r a b →
    ∀ s t, a ≤ s → t ≤ b → T.IsColumn c r s t → ∀ {X Y : DrawnDiagram}, T.IsSliceAt s X.link →
      T.IsSliceAt t Y.link → ∀ {ψ : (ColumnRule.theory (columnRule n)).obj X ⟶
          (ColumnRule.theory (columnRule n)).obj Y},
        (ColumnRule.theory (columnRule n)).HasValue T s X t Y ψ →
          ∀ K : T.ColumnCut c r s t X.drawing Y.drawing, K.numEnds K.discHole = 2 →
            ∃ d g χ,
            DiscCut.IsFlatMap hn side ((1 - n) * d) K.sharesPieces_discCut g ∧
            (∀ χ₀, HasEulerChar (T.below s) χ₀ → HasEulerChar (T.below t) (χ₀ + d)) ∧
            (DiscCut.replacement K.sharesPieces_discCut).Induces n ((1 - n) * d) g χ ∧
            ψ = χ.upToFactor

/-- Values held by pairs of the flat kinds of a planar piece since the first time of a pair of
flat windows stay held over all small enough elementary columns apart from the disc. -/
def FlatGoesApart (hn : 1 ≤ n) (G G' : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r a b : ℝ), IsWindowPair G G' c r a b → G.IsFlatWindow c r a b →
    G'.IsFlatWindow c r a b → ∀ side side' : Bool, G.HasSide side c r a b →
    G'.HasSide side' c r a b → ∀ {m : ℕ} (T₀ : VirtualTangleDiagram m), T₀.IsPlanar →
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
          (∀ᶠ ρ in atTop, IsHeldValue m n c r ρ (IsFlatHeld G G' hn side side' a T₀) s φ φ') →
          ∃ (Y Y' : DrawnDiagram) (ψ : (ColumnRule.theory (columnRule n)).obj X ⟶
              (ColumnRule.theory (columnRule n)).obj Y)
            (ψ' : (ColumnRule.theory (columnRule n)).obj X' ⟶
              (ColumnRule.theory (columnRule n)).obj Y'),
            (ColumnRule.theory (columnRule n)).HasValue G s X t Y ψ ∧
            (ColumnRule.theory (columnRule n)).HasValue G' s X' t Y' ψ' ∧
            ∀ᶠ ρ in atTop, IsHeldValue m n c r ρ (IsFlatHeld G G' hn side side' a T₀) t
              (φ ≫ ψ) (φ' ≫ ψ')

/-- **Values in pairs of flat windows are equal**, where values over columns of the disc are of
the flat kinds and held pairs go on over columns apart. -/
theorem hasFlatEquality_of_flatKinds {X₀ Y₀ : DrawnDiagram}
    {G G' : LinkCobordism X₀.link Y₀.link} (hn : 1 ≤ n) (hG : G.IsFine) (hG' : G'.IsFine)
    (hE : (ColumnRule.theory (columnRule n)).HasSmallValues G)
    (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb G)
    (hE' : (ColumnRule.theory (columnRule n)).HasSmallValues G')
    (hL' : (ColumnRule.theory (columnRule n)).ColumnsAbsorb G')
    (hK : HasFlatKindValues hn G) (hK' : HasFlatKindValues hn G')
    (hA : FlatGoesApart hn G G') : HasFlatEquality n G G' := by
  intro c r a b hp h h' U V hU hU' hV hV' φ φ' hφ hφ'
  obtain ⟨hw, -⟩ := hp.isWindow
  obtain ⟨side, hs₀⟩ := h.exists_side
  obtain ⟨side', hs₀'⟩ := h'.exists_side
  have hside : G.HasSide side c r a b := fun p hp _ => hs₀ p hp
  have hside' : G'.HasSide side' c r a b := fun p hp _ => hs₀' p hp
  have ha : a ∈ Icc a b := left_mem_Icc.2 hw.lt.le
  obtain ⟨m, e, he⟩ := hw.exists_isRimList ha hU
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hU.isGeneric hp.generic_start.1)
    (fun _ _ he => (PictureHole.disc.inj he).2 ▸ hw.radius_pos) he
  obtain ⟨hcode, hfree, hm⟩ := h.tangle_eq (mem_insert _ _) hU F.isFilling
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ, HasEulerChar (G.below a) χ :=
    let ⟨_, hv⟩ := hE 1 1 one_pos 0 a X₀ U (hw.subset ha).1
      (fun _ => Icc_subset_Icc le_rfl (hw.subset ha).2) G.slice_zero hU
    ColumnTheory.HasValueWithin.exists_hasEulerChar hv hG G.hasEulerChar_below_zero
  obtain ⟨χ₀', hχ₀'⟩ : ∃ χ, HasEulerChar (G'.below a) χ :=
    let ⟨_, hv⟩ := hE' 1 1 one_pos 0 a X₀ U (hw.subset ha).1
      (fun _ => Icc_subset_Icc le_rfl (hw.subset ha).2) G'.slice_zero hU'
    ColumnTheory.HasValueWithin.exists_hasEulerChar hv hG' G'.hasEulerChar_below_zero
  have hdisc : ∀ᶠ ρ in atTop, (∀ p ∈ G.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ) ∧
      (∀ p ∈ G'.carrier, shadowPoint p ∈ openRoundDisc (0, 0) ρ) ∧
      roundDisc c r ⊆ openRoundDisc (0, 0) ρ :=
    ((eventually_forall_mem_openRoundDisc G c r).and
      (eventually_forall_mem_openRoundDisc G' c r)).mono fun _ h => ⟨h.1.1, h.2.1, h.1.2⟩
  obtain ⟨δ, hδ, houter⟩ := hA c r a b hp h h' side side' hside hside' F.code F.isPlanar
  refine ColumnTheory.eq_of_stretches (isLawful_columnRule hn) hp hE hL hE' hL' hU hU' hV hV'
    (fun τ X X' φ φ' => (ColumnRule.theory (columnRule n)).HasValue G a U τ X φ ∧
      (ColumnRule.theory (columnRule n)).HasValue G' a U τ X' φ' ∧
      ∀ᶠ ρ in atTop, IsHeldValue m n c r ρ (IsFlatHeld G G' hn side side' a F.code) τ φ φ')
    ⟨.refl hU, .refl hU', ?_⟩ ?_ hδ
    (fun s t x r' k has htb hdisj hc hc' hs hs' hgen {_ _} hX hX' {_ _} ⟨hv, hv', hsh⟩ =>
      let ⟨Y, Y', ψ, ψ', hψ, hψ', hnext⟩ :=
        houter s t x r' k has htb hdisj hc hc' hs hs' hgen hX hX' hsh
      ⟨Y, Y', ψ, ψ', hψ, hψ', hv.trans hψ, hv'.trans hψ', hnext⟩) ?_ hφ hφ'
  · filter_upwards [hdisc, eventually_gt_atTop 0] with ρ hρ hρ0
    have hshadow : ∀ i u, U.link.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := fun i u =>
      hρ.1 (U.link.curve i u, a) (hU.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))
    have hgenU := hU.isGeneric hp.generic_start.1
    obtain ⟨P, hP, rfl, hplace⟩ :=
      OuterPicture.exists_fits hgenU hshadow hρ0 hw.radius_pos hρ.2.2 F.isTangleIn.1.isRimList
    obtain ⟨l⟩ := OuterPicture.exists_listing hP hgenU
    obtain ⟨S, rfl⟩ := OuterPicture.exists_listedSection l hP hshadow F
    refine ⟨P, hplace, l, S, S, U.diagram, S.discCut, .refl _, .refl _, GradedMap.id n U.diagram,
      0, 0, LinearMap.id, LinearMap.id, GradedMap.id n U.diagram, GradedMap.id n U.diagram,
      isFlatHeld_id hm hcode hfree (sigma_disc_eq S),
      S.discCut.isPureMap_id n, S.discCut.isPureMap_id n, S.discCut.induces_id n,
      S.discCut.induces_id n, ?_, ?_⟩
    all_goals rw [GradedMap.id_comp, GradedMap.upToFactor_id]
  · intro s t has htb hcol hcol' X X' Y Y' hX hX' ψ ψ' hψ hψ' φ₀ φ₀' ⟨hv, hv', hsh⟩
    refine ⟨hv.trans hψ, hv'.trans hψ', ?_⟩
    filter_upwards [hdisc, hsh] with ρ hρ hheld
    refine (hp.agreeOff (Icc s t)).isHeldValue_comp hcol hcol' hX hψ.isSliceAt_right hX'
      hψ'.isSliceAt_right (fun p hp _ => hρ.1 p hp) (fun p hp _ => hρ.2.1 p hp)
      (fun h g => ∃ d, DiscCut.IsFlatMap hn side ((1 - n) * d) h g ∧
        ∀ χ, HasEulerChar (G.below s) χ → HasEulerChar (G.below t) (χ + d))
      (fun h g => ∃ d, DiscCut.IsFlatMap hn side' ((1 - n) * d) h g ∧
        ∀ χ, HasEulerChar (G'.below s) χ → HasEulerChar (G'.below t) (χ + d))
      ?_ (fun K hends => ?_) (fun K hends => ?_) hheld
    · rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f f' g g' - hR ⟨d, hd, hχ⟩ ⟨d', hd', hχ'⟩
      exact hR.comp ⟨d, d', 0, hd, hd', by simpa using! hχ, by simpa using! hχ'⟩
    · obtain ⟨d, g, χ, hg, hχ, hgi, rfl⟩ :=
        hK c r a b side h hside s t has htb hcol hX hψ.isSliceAt_right hψ K (hends.trans hm)
      exact ⟨_, g, χ, ⟨d, hg, hχ⟩, hg.1, hgi, rfl⟩
    · obtain ⟨d, g, χ, hg, hχ, hgi, rfl⟩ :=
        hK' c r a b side' h' hside' s t has htb hcol' hX' hψ'.isSliceAt_right hψ' K (hends.trans hm)
      exact ⟨_, g, χ, ⟨d, hg, hχ⟩, hg.1, hgi, rfl⟩
  · intro φ₀ φ₀' ⟨hv, hv', hsh⟩
    obtain ⟨ρ, P, hplace, l, S, S', H, C, j, j', θ, q, q', f, f', ψ, ψ', hR, hfp, hfp', hψ, hψ',
      rfl, rfl⟩ := hsh.exists
    obtain ⟨α, χ₁, hα, hχ₁, hd⟩ := exists_degree_of_hasValue hv hG hχ₀
    obtain ⟨α', χ₁', hα', hχ₁', hd'⟩ := exists_degree_of_hasValue hv' hG' hχ₀'
    have hchange : χ₁ - χ₀ = χ₁' - χ₀' :=
      hp.eq_of_hasEulerChar_below hχ₀ (by simpa using! hχ₁) fun χ hχ => by
        obtain rfl := hχ.eulerCharacteristic_eq.symm.trans hχ₀'.eulerCharacteristic_eq
        simpa using! hχ₁'
    have hdeg : ψ.degree = ψ'.degree := by
      obtain ⟨x, -, hx⟩ := GradedMap.upToFactor_eq_iff.1 hα
      obtain ⟨x', -, hx'⟩ := GradedMap.upToFactor_eq_iff.1 hα'
      have e : θ.degree + ψ.degree = α.degree := congrArg GradedMap.degree hx
      have e' : θ.degree + ψ'.degree = α'.degree := congrArg GradedMap.degree hx'
      rw [hd, hchange, ← hd'] at e
      linarith
    rw [GradedMap.upToFactor_comp, GradedMap.upToFactor_comp,
      hR.upToFactor_eq hplace hp hχ₀ hm hcode hfree
        (fun W => let ⟨h₁, h₂, _⟩ := h.tangle_eq (mem_insert_of_mem _ rfl) hV W.isFilling
          ⟨h₁, h₂⟩)
        hfp hψ hfp' hψ' hdeg]

end Canon.LinkHomology.KhovanovRozansky

end
