import Canon.Lemmas.CategoryTheory.CompHEq
import Canon.Lemmas.MainEquivalence.Push.Composites

/-!
# Composites of pushes after base changes

Composites of pushes of bundles respect base changes of all three bundles.

## Main results

* `MainEquivalence.TypePush.Push.precomp_trans`: base changes of the bundle in the middle.
* `MainEquivalence.TypePush.Push.baseChange_trans`: base changes of the first bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

section Torsors

variable {k : Type u} [CommRing k] {P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {Y Y' Y₀ Y₁ : Over (Spec (CommRingCat.of k))} {q : Y ⟶ Y₀} {q' : Y' ⟶ Y₀} {f : Y' ⟶ Y}

/-- Restrictions of a map of torsors respect maps of inverse images. -/
theorem hom_comp_restrict_hom {T : SchemeTorsor P Y} {T₀ : SchemeTorsor P Y₀} (l : MapOver q T T₀)
    {V V' U : Over (Spec (CommRingCat.of k))} {v : V ⟶ Y} {v' : V' ⟶ Y} {u : U ⟶ Y₀} {a : V ⟶ U}
    {a' : V' ⟶ U} (w : a ≫ u = v ≫ q) (w' : a' ≫ u = v' ≫ q) {g : V' ⟶ V} (hg : g ≫ a = a')
    {x : MapOver g (T.pullback v') (T.pullback v)}
    (hx : x.hom ≫ T.pullbackFst v = T.pullbackFst v') :
    x.hom ≫ (l.restrict a w).hom = (l.restrict a' w').hom := by
  refine (T₀.isPullback_pullbackFst u).hom_ext ?_ ?_
  · rw [Category.assoc, MapOver.restrict_hom_fst, MapOver.restrict_hom_fst, reassoc_of% hx]
  · rw [Category.assoc, MapOver.restrict_hom_proj, MapOver.restrict_hom_proj, ← hg,
      reassoc_of% x.isPullback.w]

/-- Composites of pushes of a base change of torsors. -/
theorem PushMap.pushBaseChange_trans {c₁ c c₀ : Contraction P} {L : SchemeTorsor (lineUnits k) Y}
    {L' : SchemeTorsor (lineUnits k) Y'} {L₀ : SchemeTorsor (lineUnits k) Y₀} {s : SectionOfLine L}
    {s' : SectionOfLine L'} {s₀ : SectionOfLine L₀} {E : SchemeTorsor P Y} {E' : SchemeTorsor P Y'}
    {F : SchemeTorsor P Y₀} {F₁ : SchemeTorsor P Y₁} (m : PushMap c s E q F) (e : MapOver f E' E)
    (d : MapOver f L' L) {hd : d.hom ≫ s.toFun = s'.toFun} {hq : f ≫ q = q'}
    (h : c₁.IsComposite c c₀) {l : MapOver q L L₀} (hl : l.hom ≫ s₀.toFun = s.toFun)
    {l' : MapOver q' L' L₀} (hl' : l'.hom ≫ s₀.toFun = s'.toFun) (w : d.hom ≫ l.hom = l'.hom)
    {q₀ : Y₀ ⟶ Y₁} (m₀ : PushMap c₀ s₀ F q₀ F₁) {q₁ : Y ⟶ Y₁} {q₁' q₂ : Y' ⟶ Y₁} (h₁ : q ≫ q₀ = q₁)
    (h₁' : q' ≫ q₀ = q₁') (h₂ : f ≫ q₁ = q₂) :
    ((pushBaseChange m e d hd hq).trans h l' hl' m₀ h₁').hom =
      (pushBaseChange (m.trans h l hl m₀ h₁) e d hd h₂).hom := by
  refine Eq.trans (congrArg (· ≫ m₀.hom) ?_) (Category.assoc _ _ _)
  refine (F.isPullback_prodFst L₀).hom_ext ?_ ?_
  · refine (PushMap.toPairs_fst _ l').trans ?_
    rw [Category.assoc, m.toPairs_fst]
    rfl
  · rw [PushMap.toPairs_snd, Category.assoc, m.toPairs_snd, pairs_snd_assoc, w]

end Torsors

namespace TypePush

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {c₁ c c₀ : Contraction P} {c₁' c' c₀' : Contraction M} {V V₀ V₁ : BunPoint X M}
  {t : TypePush c' V V₀} {h' : c₁'.IsComposite c' c₀'} {t₀ : TypePush c₀' V₀ V₁}
  {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun} {E E' : BundlesOfType X π V}
  {F F' : BundlesOfType X π V₀} {E₁ : BundlesOfType X π V₁} (h : c₁.IsComposite c c₀)

/-- Base changes of the first push of a bundle. -/
theorem Push.precomp_trans (p : t.Push c E F') (n : F ⟶ F') (q : t₀.Push c₀ F E₁) :
    (p.precomp n).trans (h' := h') (hl := hl) h q = p.trans h (q.baseChange n) := by
  refine Push.ext (Category.assoc _ _ _).symm (q.comp_baseChange_hom n ?_ ?_).symm
  · exact (p.map.toPairs_fst_assoc _ _).trans ((p.precomp n).map.toPairs_fst _).symm
  · refine (p.map.toPairs_snd_assoc _ _).trans ?_
    refine Eq.trans ?_ ((p.precomp n).map.toPairs_snd_assoc _ _).symm
    exact congrArg (_ ≫ ·) ((l.restrict_hom_fst _ p.whiskerLeft_comp).trans
      (l.restrict_hom_fst _ (p.precomp n).whiskerLeft_comp).symm)

/-- Composites of pushes of a base change. -/
theorem Push.baseChange_trans (p : t.Push c E F) (m : E ⟶ E') (q : t₀.Push c₀ F E₁) :
    (p.baseChange m).trans (h' := h') (hl := hl) h q = (p.trans h q).baseChange m := by
  refine Push.ext (Category.assoc _ _ _).symm
    (PushMap.pushBaseChange_trans p.map m.right.torsor (t.lineMap m) h
      (p.restrict_hom_toFun hl) ((p.baseChange m).restrict_hom_toFun hl) ?_ q.map
      (whiskerLeft_algSpec_comp X _ _) (whiskerLeft_algSpec_comp X _ _)
      (whiskerLeft_algSpec_comp X _ _))
  exact comp_eq_of_heq (hom_comp_restrict_hom l p.whiskerLeft_comp
    (p.baseChange m).whiskerLeft_comp (whiskerLeft_algSpec_comp X _ _) (lineMap_hom_fst m))
    rfl rfl rfl .rfl .rfl .rfl

end TypePush

end MainEquivalence

end
