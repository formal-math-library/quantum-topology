import Canon.Lemmas.Tangle.CapCupPlanar
import Canon.Lemmas.Tangle.FramedStacking
import Canon.Lemmas.Tangle.Coloured.ValueBasic
import Canon.Lemmas.Tangle.Coloured.Elementary
import Canon.Lemmas.Tangle.Coloured.ValueCup
import Canon.Lemmas.Tangle.Coloured.ValueSlab
import Canon.Lemmas.Tangle.Ribbon.TwistClass

/-!
# A cap with a full twist and its closure

* `TangleB.IsProduct.components_eq_of_freeEndIsotopic`: products of tangles that are isotopic
  with free ends have the same numbers of components.
* `TangleB.FT.cval_twistedCap`: its value in a ribbon category.
* `TangleB.FT.exists_twistedCap`: the cap whose first strand makes a full twist has no closed
  component, joins its two ends, and closes with a cup to a knot.
-/

open Set

namespace TangleB

/-- Products of factors that are isotopic with free ends have the same numbers of arcs and of
closed curves. -/
theorem IsProduct.components_eq_of_freeEndIsotopic {a₁ c₁ a₂ c₂ a c a' c' : ℕ}
    {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂} {T : TangleB a c} {T' : TangleB a' c'}
    (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T') (i₁ : S₁.FreeEndIsotopic S₁')
    (i₂ : S₂.FreeEndIsotopic S₂') : a = a' ∧ c = c' := by
  obtain ⟨R₁, R₂, R, j₁, j₂, -, hR, hv₁, hv₂⟩ := h.exists_hasVerticalEnds
  obtain ⟨R₁', R₂', R', j₁', j₂', -, hR', hv₁', hv₂'⟩ := h'.exists_hasVerticalEnds
  obtain ⟨T'', -, hw, hh, hoc⟩ := hR.exists_freeEndIsotopic hR' hv₁ hv₁' hv₂ hv₂'
    (j₁.isotopic.freeEndIsotopic.symm.trans (i₁.trans j₁'.isotopic.freeEndIsotopic))
    (j₂.isotopic.freeEndIsotopic.symm.trans (i₂.trans j₂'.isotopic.freeEndIsotopic))
  exact eq_and_eq_of_carrier_eq hw hh
    (by rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, hoc])

namespace FT

open RibbonCat CategoryTheory

/-- The cap whose first strand makes a full twist. -/
noncomputable def twistedCap : TangleB.FT.of [false, true] ⟶ TangleB.FT.of [] :=
  FramedHom.stacking.comp (FramedHom.stacking.tensor
    (FramedHom.stacking.real
      ((twistPt false).hom : RibbonCat.ofList [false] ⟶ RibbonCat.ofList [false]) :
        FramedHom [false] [false]) (FramedHom.strands [true])) (FramedHom.cap true)

/-- The cap with a full twist has no closed component, admits one colour at its two ends, and a
cup below it closes it to a knot. -/
theorem exists_twistedCap :
    FramedHom.NoCircles twistedCap ∧ (∀ {S : Type} (x : S),
      FramedHom.Admits twistedCap [x, x] ([] : List S)) ∧
      ∃ U : FramedTangleB 0 1, FramedHom.IsClassOf
        ((FramedHom.cup false : TangleB.FT.of [] ⟶ TangleB.FT.of [false, true]) ≫ twistedCap)
          U := by
  let V := (FramedTangleB.strands [false, true]).twistArcs
    fun i => if (i : ℕ) = ([] : List Bool).length then (1 : ℤ) else 0
  have hV : (FramedHom.stacking.tensor (FramedHom.stacking.real
      ((twistPt false).hom : RibbonCat.ofList [false] ⟶ RibbonCat.ofList [false]) :
        FramedHom [false] [false]) (FramedHom.strands [true])).IsClassOf V := by
    have h := FramedHom.stacking.isClassOf_tensor_twistArcs 1 false [] [true]
    rw [FramedHom.stacking.strands_nil_tensor, zpow_one] at h
    exact h
  have hc : (FramedHom.cap true).IsClassOf (FramedTangleB.cap true) :=
    FramedHom.isClassOf_mk _ _
  obtain ⟨S₁, S₂, m, n, T, i₁, i₂, hP, -, -, -, -⟩ :=
    FramedTangleB.exists_isotopic_isProduct
      (T₁ := FramedTangleB.cap true) (T₂ := V) (hc.1.1.trans hV.1.2.symm)
  have hS₁ := hc.of_freeEndIsotopic i₁.freeEndIsotopic
  have hS₂ := hV.of_freeEndIsotopic i₂.isotopic.freeEndIsotopic
  have hT' : T.HasEnds [false, true] [] :=
    ⟨hP.1.botWord_eq.trans hS₂.1.1, hP.1.topWord_eq.trans hS₁.1.2⟩
  have e : twistedCap = FramedHom.mk T hT' := ((FramedHom.stacking.isComp_iff _ _ _).1
    ⟨_, _, _, _, _, _, S₂, S₁, T, hS₂, hS₁, FramedHom.isClassOf_mk T hT', hP⟩).symm
  have hT : FramedHom.IsClassOf twistedCap T := ⟨hT', e⟩
  obtain ⟨S, P, iS, hSP, iP⟩ := (TangleB.cap true).exists_isotopic_isProduct_strands
  have hword : (TangleB.cap true).botWord = [false, true] := hc.1.1
  rw [hword] at hSP
  obtain ⟨rfl, rfl⟩ := hP.1.components_eq_of_freeEndIsotopic hSP
    (i₁.freeEndIsotopic.toTangleB.symm.trans iS.freeEndIsotopic)
    (i₂.isotopic.freeEndIsotopic.toTangleB.symm)
  have iT : T.toTangleB.FreeEndIsotopic (TangleB.cap true) :=
    (hP.1.freeEndIsotopic_congr hSP
      (i₁.freeEndIsotopic.toTangleB.symm.trans iS.freeEndIsotopic)
      (i₂.isotopic.freeEndIsotopic.toTangleB.symm)).trans iP.freeEndIsotopic
  refine ⟨⟨_, T, hT⟩, fun x => hT.admits_iff.2 (iT.admits_iff.2
    ((TangleB.admits_cap_iff true).2 ⟨x, rfl, rfl⟩)), ?_⟩
  have hcup : (FramedHom.cup false).IsClassOf (FramedTangleB.cup false) :=
    FramedHom.isClassOf_mk _ _
  obtain ⟨T₁, T₂, m, n, U, k₁, k₂, hU, -, -, -, -⟩ :=
    FramedTangleB.exists_isotopic_isProduct (T₁ := T) (T₂ := FramedTangleB.cup false)
      (hT.1.1.trans hcup.1.2.symm)
  obtain ⟨W, hW⟩ := TangleB.exists_circle_isProduct_cap_cup_true
  obtain ⟨rfl, rfl⟩ := hU.1.components_eq_of_freeEndIsotopic hW
    (k₁.freeEndIsotopic.toTangleB.symm.trans iT) (k₂.isotopic.freeEndIsotopic.toTangleB.symm)
  exact ⟨U, isClassOf_comp_of_isProduct (hcup.of_freeEndIsotopic k₂.isotopic.freeEndIsotopic)
    (hT.of_freeEndIsotopic k₁.freeEndIsotopic) hU⟩

end FT

end TangleB

namespace TangleB.FT

open RibbonCat CategoryTheory MonoidalCategory

universe v u

/-- The value of the cap with a full twist is the value of the twisted strand followed by the
value of the cap. -/
theorem cval_twistedCap {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hc : FramedHom.NoCircles twistedCap) (Y : C) :
    FramedHom.cval hθ twistedCap [(Y, false), (Y, true)] [] =
      FramedHom.cval hθ (FramedHom.stacking.tensor (FramedHom.stacking.real
        ((twistPt false).hom : RibbonCat.ofList [false] ⟶ RibbonCat.ofList [false]) :
          FramedHom [false] [false]) (FramedHom.strands [true]))
          ([(Y, false)] ++ [(Y, true)]) ([(Y, false)] ++ [(Y, true)]) ≫
        FramedHom.cval hθ (FramedHom.cap true) [(Y, false), (Y, true)] [] := by
  have hn : Nonempty C := ⟨𝟙_ C⟩
  refine FramedHom.cval_comp hθ hc ((FramedHom.stacking.admits_tensor_iff _ _).2
    ⟨[Y], [Y], [Y], [Y], rfl, rfl, (FramedHom.admits_real_twistPt false).2 ⟨rfl, rfl⟩,
      FramedHom.admits_strands_map [(Y, true)]⟩) ?_ rfl rfl rfl
  exact (FramedHom.isClassOf_mk _ _).admits_iff.2
    ((TangleB.admits_cap_iff true).2 ⟨Y, rfl, rfl⟩)

end TangleB.FT
