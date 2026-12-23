import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushPairs
import Canon.Lemmas.MainEquivalence.Push.OffComposites
import Canon.Lemmas.MainEquivalence.Torsors.ComposedRestrictions

/-!
# Composites of pushes on the part where a section has no zeros

The isomorphism of a bundle with its push along a section, on the part where this has no zeros, is
multiplicative: for a composite of two pushes it is the composite of the two isomorphisms. The same
holds for the bundles that are induced along a homomorphism of groups.

## Main results

* `MainEquivalence.TypePush.Push.toPushed_trans`
* `MainEquivalence.TypePush.Push.inducedArrow_trans`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence.TypePush

variable {k : Type u} [CommRing k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c c₀ c₁ : Contraction P} {c' c₀' c₁' : Contraction M}
  {V V₀ V₁ : BunPoint X M} {t : TypePush c' V V₀} {t₀ : TypePush c₀' V₀ V₁}
  {h' : c₁'.IsComposite c' c₀'} {l : MapOver (X ◁ (algSpec (.of k)).map t.base.op) t.line t₀.line}
  {hl : l.hom ≫ t₀.sec.toFun = t.sec.toFun} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀} {E₁ : BundlesOfType X π V₁}
  (p : t.Push c E E₀) (h : c₁.IsComposite c c₀) (p₀ : t₀.Push c₀ E₀ E₁) (r : t.SectionMap s)
  (r₀ : t₀.SectionMap s) (hr : r₀.base ≫ t.base = r.base)

/-- **The isomorphism of a bundle with a composite of pushes** is a composite, where the section has
no zeros. -/
theorem Push.toPushed_trans :
    ((MapOver.ofPullback E₀.right.torsor (s.partMap (r₀.base ≫ E₀.hom.map))).lift (p.toPushed r)
      (familyPullbackMap s.partToBase p.base (p.comp_base r hr))
        (familyPullbackMap_toCurve _ _ _)).hom ≫ (p₀.toPushed r₀).hom =
      ((p.trans (h' := h') (hl := hl) h p₀).toPushed r.trans).hom := by
  let g := familyPullbackMap s.partToBase p.base (p.comp_base r hr)
  have hg : g ≫ s.partMap (r₀.base ≫ E₀.hom.map) = s.partMap (r.base ≫ E.hom.map) ≫
      X ◁ (algSpec (.of k)).map p.base.op := familyPullbackMap_toCurve _ _ _
  have hq : g ≫ s.partMap (r₀.base ≫ E₀.hom.map) ≫ X ◁ (algSpec (.of k)).map p₀.base.op =
      s.partMap (r.base ≫ E.hom.map) ≫ X ◁ (algSpec (.of k)).map (p₀.base ≫ p.base).op :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X _ _))))
  let o := (MapOver.ofPullback E₁.right.torsor _).lift (.ofPullback _ _) g hq
  have ho : o.hom ≫ E₁.right.torsor.pullbackFst _ = E₁.right.torsor.pullbackFst _ :=
    MapOver.lift_hom_fst ..
  let b := (MapOver.ofPullback E₀.right.torsor (s.partMap (r.base ≫ E.hom.map) ≫
    X ◁ (algSpec (.of k)).map p.base.op)).lift (o.comp (p₀.offMap r₀)) (𝟙 _)
      ((Category.id_comp _).trans hg.symm)
  have hb : b.hom ≫ E₀.right.torsor.pullbackFst _ = o.hom ≫ (p₀.offMap r₀).hom :=
    MapOver.lift_hom_fst ..
  let a := b.compOver (p.offMap r) (Category.id_comp _)
  have hl' : (l.restrict _ p.whiskerLeft_comp).hom ≫ (t₀.sec.pullback _).toFun =
      (t.sec.pullback (X ◁ (algSpec (.of k)).map E.hom.map.op)).toFun :=
    (l.restrict_hom_fst_assoc _ p.whiskerLeft_comp _).trans (congrArg (_ ≫ ·) hl)
  have h₀ : (p.map.trans h (l.restrict _ p.whiskerLeft_comp) hl' p₀.map
      (whiskerLeft_algSpec_comp X p₀.base p.base)).IsOffMap (s.partMap (r.base ≫ E.hom.map)) a :=
    PushMap.IsOffMap.trans h hl' (whiskerLeft_algSpec_comp X p₀.base p.base) hg
      (p.isOffMap_offMap r) (p₀.isOffMap_offMap r₀) ho hb rfl
  have ha : a = (p.trans (h' := h') (hl := hl) h p₀).offMap r.trans :=
    ((p.trans (h' := h') (hl := hl) h p₀).existsUnique_offMap r.trans).unique h₀
      ((p.trans (h' := h') (hl := hl) h p₀).isOffMap_offMap r.trans)
  exact lift_comp_of_isos hg ho hb (congrArg MapOver.hom ha)

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] (j : P ⟶ G)
  [IsMonHom j] {g : E₁.right.algebra ⟶ S}

/-- **The arrow from a composite of pushes** is a composite. -/
theorem Push.inducedArrow_trans (h₀ : g ≫ r₀.base ≫ E₀.hom.map = p₀.base)
    (h₁ : g ≫ (r.trans (h := h') (hl := hl)).base ≫ E.hom.map =
      (p.trans (h' := h') (hl := hl) h p₀).base) :
    (p.trans (h' := h') (hl := hl) h p₀).inducedArrow r.trans j h₁ =
      p₀.inducedArrow r₀ j h₀ ≫ p.partArrow r j hr := by
  refine s.partBundle_hom_ext (E := (inducedFunctor X j).obj E₁.right) (g := g) ?_
  have e₁ := s.partBundleHom_fst (E := (inducedFunctor X j).obj E₁.right) h₁
    (inducedRestriction j ((p.trans (h' := h') (hl := hl) h p₀).toPushed r.trans))
  have e₂ := s.partBundleHom_fst (E := (inducedFunctor X j).obj E₁.right) h₀
    (inducedRestriction j (p₀.toPushed r₀))
  have hq : familyPullbackMap s.partToBase p.base (p.comp_base r hr) ≫
      s.partMap (r₀.base ≫ E₀.hom.map) ≫ X ◁ (algSpec (.of k)).map p₀.base.op =
      s.partMap (r.base ≫ E.hom.map) ≫ X ◁ (algSpec (.of k)).map (p₀.base ≫ p.base).op :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (familyPullbackMap_toCurve _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X _ _))))
  have key := lift_inducedRestriction j (p.toPushed r) (p₀.toPushed r₀)
    (familyPullbackMap_toCurve _ _ _) hq (p.toPushed_trans (h' := h') (hl := hl) h p₀ r r₀ hr)
  refine e₁.trans (key.symm.trans ((congrArg (_ ≫ ·) e₂.symm).trans (Category.assoc _ _ _).symm))

end MainEquivalence.TypePush

end
