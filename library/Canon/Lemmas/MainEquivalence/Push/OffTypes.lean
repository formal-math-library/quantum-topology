import Canon.Lemmas.MainEquivalence.Push.ModificationPush
import Canon.Lemmas.MainEquivalence.Push.OffZeros
import Canon.Lemmas.MainEquivalence.Push.TypeMaps
import Canon.MainEquivalence.ConstantType

/-!
# The type of a bundle and its push off the zeros of the section

Where the section is invertible a bundle is isomorphic to its push, and the type of a point of the
bundle is determined by that of its image.

## Main results

* `MainEquivalence.TypePush.Push.exists_typePair`: the types of points.
* `MainEquivalence.TypePush.Push.comp_toType_eq`: bundles with the same push.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

section Torsors

variable {k : Type u} [CommRing k] {P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} {c : Contraction P} {c' : Contraction M}
  {Y Y₀ Z Z₀ W : Over (Spec (CommRingCat.of k))}
  {f : Y ⟶ Z} {q : Y ⟶ Y₀} {v : W ⟶ Y} {L : SchemeTorsor (lineUnits k) Z} {s : SectionOfLine L}

/-- A frame of the line at a point over the part where the section is invertible. -/
theorem SectionOfLine.exists_units_comp (h : ∃ u, (L.pullback f).pullbackFst v ≫
      (s.pullback f).toFun = u ≫ lineUnitsInclusion k) {T : Over (Spec (CommRingCat.of k))}
    {l : T ⟶ L.tot} {r : T ⟶ W} (hl : l ≫ L.proj = r ≫ v ≫ f) :
    ∃ u, l ≫ s.toFun = u ≫ lineUnitsInclusion k := by
  obtain ⟨u, hu⟩ := h
  have h₁ : l ≫ L.proj = (r ≫ v) ≫ f := hl.trans (Category.assoc _ _ _).symm
  let l₁ := (L.isPullback_pullbackFst f).lift l (r ≫ v) h₁
  have h₂ : l₁ ≫ (L.pullback f).proj = r ≫ v := IsPullback.lift_snd ..
  refine ⟨((L.pullback f).isPullback_pullbackFst v).lift l₁ r h₂ ≫ u, ?_⟩
  rw [Category.assoc, ← hu, IsPullback.lift_fst_assoc]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.toFun) (IsPullback.lift_fst ..))).symm

/-- A map of torsors, moved by the value of the section, at points of the push. -/
theorem PushMap.IsOffMap.exists_pair (hc : c.IsCompatible c' π) {E : SchemeTorsor P Y}
    {F : SchemeTorsor P Y₀} {T : SchemeTorsor M Z} {T₀ : SchemeTorsor M Z₀}
    {m : PushMap c (s.pullback f) E q F} {a : MapOver v (F.pullback (v ≫ q)) E}
    (h : m.IsOffMap v a) {e : E.tot ⟶ T.tot} {e₀ : F.tot ⟶ T₀.tot}
    (he₀ : F.act ≫ e₀ = lift (fst _ _ ≫ e₀) (snd _ _ ≫ π) ≫ T₀.act)
    {r : (E.prod (L.pullback f)).tot ⟶ (T.prod L).tot} (hr₁ : r ≫ T.prodFst L = E.prodFst _ ≫ e)
    (hr₂ : r ≫ T.prodSnd L = E.prodSnd _ ≫ L.pullbackFst f) {w : (T.prod L).tot ⟶ T₀.tot}
    (hw : m.hom ≫ e₀ = r ≫ w) {V : Over (Spec (CommRingCat.of k))}
    {y : V ⟶ (F.pullback (v ≫ q)).tot} {l : V ⟶ L.tot} {u : V ⟶ lineUnits k}
    (hl : l ≫ L.proj = y ≫ (F.pullback (v ≫ q)).proj ≫ v ≫ f)
    (hu : l ≫ s.toFun = u ≫ lineUnitsInclusion k) :
    ∃ x : V ⟶ (T.prod L).tot, x ≫ T.prodFst L = y ≫ a.hom ≫ e ∧ x ≫ T.prodSnd L = l ∧
      lift (x ≫ w) (u ≫ c'.cocharacter) ≫ T₀.act = y ≫ F.pullbackFst _ ≫ e₀ := by
  have hl' : l ≫ L.proj = (y ≫ (F.pullback (v ≫ q)).proj ≫ v) ≫ f := by
    simpa only [Category.assoc] using hl
  let l' := (L.isPullback_pullbackFst f).lift l _ hl'
  have hl₁ : l' ≫ L.pullbackFst f = l := IsPullback.lift_fst ..
  have hl₂ : l' ≫ (L.pullback f).proj = y ≫ (F.pullback _).proj ≫ v := IsPullback.lift_snd ..
  have hy : (y ≫ a.hom) ≫ E.proj = l' ≫ (L.pullback f).proj := by
    rw [Category.assoc, a.isPullback.w, hl₂]
  let z := (E.isPullback_prodFst (L.pullback f)).lift (y ≫ a.hom) l' hy
  have hz₁ : z ≫ E.prodFst _ = y ≫ a.hom := IsPullback.lift_fst ..
  have hz₂ : z ≫ E.prodSnd _ = l' := IsPullback.lift_snd ..
  have hz : l' ≫ L.pullbackFst f ≫ s.toFun = u ≫ lineUnitsInclusion k := by
    rw [reassoc_of% hl₁, hu]
  obtain ⟨y', hy₁, hy₂, hy₃⟩ := h.exists_point (x := z) (u := u) (r := y ≫ (F.pullback _).proj)
    (by rw [reassoc_of% hz₂]; exact hz)
    (by rw [SchemeTorsor.prod_proj, reassoc_of% hz₁, a.isPullback.w, Category.assoc])
  obtain rfl : y' = y := a.isPullback.hom_ext (hy₃.trans hz₁) hy₁
  refine ⟨z ≫ r, ?_, ?_, ?_⟩
  · rw [Category.assoc, hr₁, reassoc_of% hz₁]
  · rw [Category.assoc, hr₂, reassoc_of% hz₂, hl₁]
  · rw [reassoc_of% hy₂, he₀, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
      Category.assoc, Category.assoc, hw, hc.cocharacter_comp]

end Torsors

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}

/-- The image of the type of a point, moved by the value of the section, is the type of the
image. -/
theorem TypePush.Push.exists_typePair (hc : c.IsCompatible c' π) {E : BundlesOfType X π V}
    {b : BundlesOfType X π V₀} {p : t.Push c E b} {W : Over (Spec (CommRingCat.of k))}
    {v : W ⟶ X ⊗ (algSpec (.of k)).obj (op E.right.algebra)}
    {a : MapOver v (b.right.torsor.pullback (v ≫ X ◁ (algSpec (.of k)).map p.base.op))
      E.right.torsor} (h : p.map.IsOffMap v a) {T : Over (Spec (CommRingCat.of k))}
    {y : T ⟶ (b.right.torsor.pullback (v ≫ X ◁ (algSpec (.of k)).map p.base.op)).tot}
    {l : T ⟶ t.line.tot} {u : T ⟶ lineUnits k} (hl : l ≫ t.line.proj = y ≫
      (b.right.torsor.pullback _).proj ≫ v ≫ X ◁ (algSpec (.of k)).map E.hom.map.op)
    (hu : l ≫ t.sec.toFun = u ≫ lineUnitsInclusion k) :
    ∃ x : T ⟶ (V.torsor.prod t.line).tot,
      x ≫ V.torsor.prodFst t.line = y ≫ a.hom ≫ E.toType ∧ x ≫ V.torsor.prodSnd t.line = l ∧
        lift (x ≫ t.map.hom) (u ≫ c'.cocharacter) ≫ V₀.torsor.act =
          y ≫ b.right.torsor.pullbackFst _ ≫ b.toType :=
  h.exists_pair hc b.act_toType (pairMap_fst E) (pairMap_snd E) p.hom_toType hl hu

/-- **Points of bundles with the same image in the push**, off the zeros of the section, have the
same type. -/
theorem TypePush.Push.comp_toType_eq (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
    {E₁ E₂ : BundlesOfType X π V} {b : BundlesOfType X π V₀} {p₁ : t.Push c E₁ b}
    {p₂ : t.Push c E₂ b} {W₁ W₂ : Over (Spec (CommRingCat.of k))}
    {v₁ : W₁ ⟶ X ⊗ (algSpec (.of k)).obj (op E₁.right.algebra)}
    {v₂ : W₂ ⟶ X ⊗ (algSpec (.of k)).obj (op E₂.right.algebra)}
    {a₁ : MapOver v₁ (b.right.torsor.pullback (v₁ ≫ X ◁ (algSpec (.of k)).map p₁.base.op))
      E₁.right.torsor}
    {a₂ : MapOver v₂ (b.right.torsor.pullback (v₂ ≫ X ◁ (algSpec (.of k)).map p₂.base.op))
      E₂.right.torsor} (h₁ : p₁.map.IsOffMap v₁ a₁) (h₂ : p₂.map.IsOffMap v₂ a₂)
    (hs : ∃ u, (t.line.pullback (X ◁ (algSpec (.of k)).map E₁.hom.map.op)).pullbackFst v₁ ≫
      (t.sec.pullback _).toFun = u ≫ lineUnitsInclusion k) {T : Over (Spec (CommRingCat.of k))}
    {y₁ : T ⟶ (b.right.torsor.pullback (v₁ ≫ X ◁ (algSpec (.of k)).map p₁.base.op)).tot}
    {y₂ : T ⟶ (b.right.torsor.pullback (v₂ ≫ X ◁ (algSpec (.of k)).map p₂.base.op)).tot}
    (hy : y₁ ≫ b.right.torsor.pullbackFst _ = y₂ ≫ b.right.torsor.pullbackFst _)
    (hy' : y₁ ≫ (b.right.torsor.pullback _).proj ≫ v₁ ≫
        X ◁ (algSpec (.of k)).map E₁.hom.map.op =
      y₂ ≫ (b.right.torsor.pullback _).proj ≫ v₂ ≫ X ◁ (algSpec (.of k)).map E₂.hom.map.op) :
    y₁ ≫ a₁.hom ≫ E₁.toType = y₂ ≫ a₂.hom ≫ E₂.toType := by
  have := c'.isMonHom
  -- frames of the line over a covering
  let r := y₁ ≫ (b.right.torsor.pullback _).proj ≫ v₁ ≫ X ◁ (algSpec (.of k)).map E₁.hom.map.op
  let L := t.line.pullback r
  have := L.flat
  have := L.surjective
  have := L.locallyOfFinitePresentation
  have : Epi L.proj := Over.epi_of_epi_left L.proj
  have hl : t.line.pullbackFst r ≫ t.line.proj = L.proj ≫ r := t.line.pullbackFst_proj r
  obtain ⟨u, hu⟩ := SectionOfLine.exists_units_comp hs
    (r := L.proj ≫ y₁ ≫ (b.right.torsor.pullback _).proj) (hl.trans ((congrArg (L.proj ≫ ·)
      (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
  obtain ⟨x₁, hx₁, hx₁', e₁⟩ := exists_typePair hc h₁ (y := L.proj ≫ y₁)
    (l := t.line.pullbackFst r) (hl.trans (Category.assoc _ _ _).symm) hu
  obtain ⟨x₂, hx₂, hx₂', e₂⟩ := exists_typePair hc h₂ (y := L.proj ≫ y₂)
    (l := t.line.pullbackFst r) (hl.trans ((congrArg (L.proj ≫ ·) hy').trans
      (Category.assoc _ _ _).symm)) hu
  have H := SchemeTorsor.isPullback_of_twist t.map.hom_proj (t.map.act_hom.trans
    (congrArg (fun κ => lift (fst _ _ ≫ t.map.hom) κ ≫ V₀.torsor.act)
      (pushCocycle_eq_centralMul hc' t.sec V.torsor)))
  have e : x₁ = x₂ := H.hom_ext (SchemeTorsor.point_eq_of_act_eq (e₁.trans (.trans (by
    rw [Category.assoc, Category.assoc, reassoc_of% hy]) e₂.symm))) (hx₁'.trans hx₂'.symm)
  exact (cancel_epi L.proj).1 ((Category.assoc _ _ _).symm.trans (hx₁.symm.trans
    ((congrArg (· ≫ V.torsor.prodFst t.line) e).trans (hx₂.trans (Category.assoc _ _ _)))))

end MainEquivalence

end
