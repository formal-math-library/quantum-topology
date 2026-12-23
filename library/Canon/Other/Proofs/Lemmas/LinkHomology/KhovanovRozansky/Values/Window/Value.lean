import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LayeredExtremum
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LayeredSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ValueEuler
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.ColumnValue
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.MorseGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Steps

/-!
# Window neighbours have one value

Two fine surfaces that differ in one window have one value for the maps of columns, where values
over columns of a disc are pure kind maps, held pairs go on over columns apart and values in pairs
of flat windows are equal. The fillings of layered Morse windows always have generators.

## Main definitions

* `LinkHomology.KhovanovRozansky.HasLayeredGenerators`;
* `LinkHomology.KhovanovRozansky.HasFlatEquality`.

## Main results

* `LinkHomology.KhovanovRozansky.hasPureKindValues_of_steps`,
  `LinkHomology.KhovanovRozansky.hasLayeredGenerators`;
* `LinkCobordism.WindowStep.columnRule_eq`: the hypothesis `hwindow` of `functorial_of_local`.
-/

noncomputable section

open Set

namespace Canon

open CategoryTheory LinkCobordism LinkHomology.KhovanovRozansky

namespace LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link}

/-- Values over columns in kind windows are pure kind maps where those of the small columns inside
the disc are, between sections. -/
theorem hasPureKindValues_of_steps {n : ℕ} (hn : 0 < n) {T : LinkCobordism L₀ L₁} (hT : T.IsFine)
    (hE : (ColumnRule.theory (columnRule n)).HasSmallValues T)
    (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb T)
    (hstep : ∀ (c : ℝ × ℝ) (r s t : ℝ) (d : ℤ) {X Y : DrawnDiagram}
      (K : T.ColumnCut c r s t X.drawing Y.drawing), T.IsColumn c r s t →
      IsInKindWindow T c r s t → HasOneCriticalPoint T c r s t → HasCriticalDegree T d c r s t →
      T.IsSliceAt s X.link → T.IsSliceAt t Y.link →
      ∃ δ > 0, ∀ {u v : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d' : ℤ} {W W' : DrawnDiagram}
        (S : K.Section u W) (S' : K.Section v W'), T.IsSmallColumn δ 0 c' r' u v →
        T.IsElementaryColumn c' r' u v d' → roundDisc c' r' ⊆ openRoundDisc c r →
        ∀ (K' : T.ColumnCut c' r' u v W.drawing W'.drawing) {φ}, columnRule n K' d' φ →
          IsInducedByKindMap n d S S' φ) : HasPureKindValues n T :=
  fun c r s t d hcol hwin hone hdeg _ _ hX hY _ hψ K =>
    K.exists_isPureMap_of_hasValue hn hT hE hL hcol hX hY hone
      (hstep c r s t d K hcol hwin hone hdeg hX hY) hψ

/-- Between fillings of the disc of a layered Morse window at its two times, the numbering of the
rim following the surface, there is a generator of the degree of the critical point. -/
def HasLayeredGenerators (n : ℕ) (G : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r a b : ℝ), G.IsLayeredWindow c r a b → ∀ d : ℤ,
    HasCriticalDegree G d c r a b → ∀ {U V : Link}, G.IsSliceAt a U → G.IsGenericOver a univ →
      G.IsSliceAt b V → G.IsGenericOver b univ → ∀ {m : ℕ} {e e' : Fin m → PictureEnd}
        (F : U.HoleFilling (.disc c r) e) (F' : V.HoleFilling (.disc c r) e'),
          G.IsRimMotion c r a b e e' → HasGenerator n F.code F'.code d

/-- Layered windows have generators: the fillings at their two times have presentations that
differ by a circle, or as before and after a saddle. -/
theorem hasLayeredGenerators {n : ℕ} (hn : 0 < n) (G : LinkCobordism L₀ L₁) :
    HasLayeredGenerators n G :=
  fun _ _ _ _ h _ hd _ _ hU hUg hV hVg _ _ _ F F' hrim => hasGenerator_of_layeredWindow hn h
    (fun hp => h.havePresentations_of_extremum hp hU hUg hV hVg F F' hrim)
    (fun hp => h.havePresentations_of_saddle hp hU hUg hV hVg F F' hrim) hd

/-- Values over the time of a pair of flat windows, between common drawings, are equal. -/
def HasFlatEquality (n : ℕ) (G G' : LinkCobordism L₀ L₁) : Prop :=
  ∀ (c : ℝ × ℝ) (r a b : ℝ), IsWindowPair G G' c r a b → G.IsFlatWindow c r a b →
    G'.IsFlatWindow c r a b → ∀ {U V : DrawnDiagram}, G.IsSliceAt a U.link →
      G'.IsSliceAt a U.link → G.IsSliceAt b V.link → G'.IsSliceAt b V.link →
        ∀ {φ φ' : (ColumnRule.theory (columnRule n)).obj U ⟶
            (ColumnRule.theory (columnRule n)).obj V},
          (ColumnRule.theory (columnRule n)).HasValue G a U b V φ →
            (ColumnRule.theory (columnRule n)).HasValue G' a U b V φ' → φ = φ'

end LinkHomology.KhovanovRozansky

namespace LinkCobordism

variable {n : ℕ} {X Y : DrawnDiagram} {G G' : LinkCobordism X.link Y.link}

/-- **Fine neighbours have one value** for the maps of columns. -/
theorem WindowStep.columnRule_eq (hn : 0 < n) (h : WindowStep G G') (hG : G.IsFine)
    (hG' : G'.IsFine) (hE : (ColumnRule.theory (columnRule n)).HasSmallValues G)
    (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb G)
    (hE' : (ColumnRule.theory (columnRule n)).HasSmallValues G')
    (hL' : (ColumnRule.theory (columnRule n)).ColumnsAbsorb G')
    (hK : HasPureKindValues n G) (hK' : HasPureKindValues n G') (hA : GoesApart n G G')
    (hflat : HasFlatEquality n G G')
    {φ φ' : (ColumnRule.theory (columnRule n)).obj X ⟶ (ColumnRule.theory (columnRule n)).obj Y}
    (hφ : (ColumnRule.theory (columnRule n)).HasValue G 0 X 1 Y φ)
    (hφ' : (ColumnRule.theory (columnRule n)).HasValue G' 0 X 1 Y φ') : φ = φ' := by
  refine ColumnTheory.eq_of_windowStep (isLawful_columnRule hn) hG hG' h hE hL hE' hL'
    (fun c r a b hp U V hU hU' hV hV' ψ ψ' hψ hψ' => ?_) hφ hφ'
  obtain ⟨hw, -⟩ := hp.isWindow
  have ha : a ∈ Icc a b := left_mem_Icc.2 hw.lt.le
  obtain ⟨m, e, he⟩ := hw.exists_isRimList ha hU
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (H := .disc c r) (hU.isGeneric hp.generic_start.1)
    (fun _ _ he => (PictureHole.disc.inj he).2 ▸ hw.radius_pos) he
  obtain ⟨χ, hχ⟩ : ∃ χ, HasEulerChar (G.below a) χ :=
    let ⟨_, hv⟩ := hE 1 1 one_pos 0 a X U (hw.subset ha).1
      (fun _ => Icc_subset_Icc le_rfl (hw.subset ha).2) G.slice_zero hU
    ColumnTheory.HasValueWithin.exists_hasEulerChar hv hG G.hasEulerChar_below_zero
  rcases hp.kind with ⟨k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩
  · exact hp.columnRule_eq_of_isotopyWindow hn hG hG' hE hL hE' hL' hK hK' hA hU hU' hV hV' F hχ
      k k' hψ hψ'
  · exact hp.columnRule_eq_of_morseWindow hn hG hG' hE hL hE' hL' hK hK' hA hU hU' hV hV' F hχ
      k k'
      (fun d' hd' {_} hrim F' =>
        hasLayeredGenerators hn G' c r a b k' d' hd' hU' hp.generic_start.2 hV'
          hp.generic_end.2 F F' hrim)
      hψ hψ'
  · exact hflat c r a b hp k k' hU hU' hV hV' hψ hψ'

end LinkCobordism

end Canon

end
