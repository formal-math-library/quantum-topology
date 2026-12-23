import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.ClassifyingGm
import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.UnitCocycle.Gluing

/-!
# The unit by which two morphisms to a trivial line bundle differ

On affine schemes the automorphisms over identities of a trivial line bundle are the units of the
algebra. So two morphisms of the classifying stack of `𝔾ₘ` over one map of algebras with a
trivial line bundle as target differ by a unit, which is multiplicative, natural and faithful.

## Main definitions and results

* `LanglandsSpectral.RK1.IsTrivialised y`, `LanglandsSpectral.RK1.verticalScalar`.
* `LanglandsSpectral.RK1.unitDifference`, with `unitDifference_trans`, `unitDifference_comp`,
  `unitDifference_precomp`, `eq_of_unitDifference_eq_one` and `exists_unitDifference_eq`.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry ClassicalLanglands
open SatakeTheory.RankOne.LanglandsStatement.RankOne (functionUnitsEquiv functionUnitsEquiv_map)
open SatakeTheory.RankOne.UnitCocycle (push)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

/-- Endomorphisms over identities of a point of a pseudofunctor compose in the fibre. -/
theorem verticalEndEquiv_comp {𝒮 : Type*} [Category* 𝒮] {F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{u, u + 1}}
    {x : Pseudofunctor.Grothendieck F}
    (g g' gg : {g : x ⟶ x // (Pseudofunctor.Grothendieck.forget F).map g = 𝟙 _})
    (h : g.1 ≫ g'.1 = gg.1) :
    Pseudofunctor.Grothendieck.verticalEndEquiv x gg =
      Pseudofunctor.Grothendieck.verticalEndEquiv x g ≫
        Pseudofunctor.Grothendieck.verticalEndEquiv x g' := by
  let e := Pseudofunctor.Grothendieck.verticalEndEquiv x
  refine e.apply_eq_iff_eq_symm_apply.2 (Subtype.ext ?_)
  exact h.symm.trans ((congrArg₂ (· ≫ ·)
    (congrArg Subtype.val (e.symm_apply_apply g)).symm
    (congrArg Subtype.val (e.symm_apply_apply g')).symm).trans
      ((Pseudofunctor.Grothendieck.fibreInclusion F x.base).map_comp _ _).symm)

/-- Endomorphisms over identities of a point of the prestack of a pseudofunctor compose in the
fibre. -/
theorem ofPseudofunctorVerticalEquiv_comp {k : Type u} [CommRing k]
    {F : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}} (hF : ∀ R, IsGroupoid (F.obj R))
    {x : (ClassicalPrestack.ofPseudofunctor F hF).obj} (g g' : x ⟶ x)
    (hg : (ClassicalPrestack.ofPseudofunctor F hF).p.map g = 𝟙 _)
    (hg' : (ClassicalPrestack.ofPseudofunctor F hF).p.map g' = 𝟙 _)
    (hgg : (ClassicalPrestack.ofPseudofunctor F hF).p.map (g ≫ g') = 𝟙 _) :
    ClassicalPrestack.ofPseudofunctorVerticalEquiv F hF x ⟨g ≫ g', hgg⟩ =
      ClassicalPrestack.ofPseudofunctorVerticalEquiv F hF x ⟨g, hg⟩ ≫
        ClassicalPrestack.ofPseudofunctorVerticalEquiv F hF x ⟨g', hg'⟩ :=
  verticalEndEquiv_comp (F := F) (x := x) ⟨g, hg⟩ ⟨g', hg'⟩ ⟨g ≫ g', hgg⟩ rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The functions of automorphisms of a trivialised module multiply. -/
theorem trivialisationScalar_trans {Y : Scheme.{u}} {M : Y.Modules}
    (e : M ≅ SheafOfModules.unit Y.ringCatSheaf) (f g : M ≅ M) :
    Scheme.Modules.trivialisationScalar e (f ≪≫ g) =
      Scheme.Modules.trivialisationScalar e f * Scheme.Modules.trivialisationScalar e g := by
  refine Units.ext ((congrArg Scheme.Modules.unitEndEval ?_).trans
    (Scheme.Modules.unitEndEval_comp _ _))
  change e.inv ≫ (f.hom ≫ g.hom) ≫ e.hom = (e.inv ≫ f.hom ≫ e.hom) ≫ e.inv ≫ g.hom ≫ e.hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end SatakeTheory.RankOne.LanglandsSpectral

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

variable {k : CommRingCat.{u}}

/-- The line bundle of a point is trivial. -/
def IsTrivialised (y : (classifyingGm k).obj) : Prop :=
  Nonempty ((gmBundle y).1 ≅ SheafOfModules.unit _)

/-- Trivial line bundles map to trivial ones. -/
theorem IsTrivialised.of_hom {x y : (classifyingGm k).obj} (hx : IsTrivialised x) (h : x ⟶ y) :
    IsTrivialised y :=
  hx.map fun e => ((ObjectProperty.ι _).mapIso h.fiber.iso).symm ≪≫
    (Scheme.Modules.pullback ((algSpec k).map h.base.op).left).mapIso e ≪≫
      Scheme.Modules.pullbackUnitIso _

/-- **The automorphisms over the identity of a trivial line bundle are the units.** -/
def verticalScalar {y : (classifyingGm k).obj} (hy : IsTrivialised y) :
    {g : y ⟶ y // (classifyingGm k).p.map g = 𝟙 _} ≃ ((classifyingGm k).p.obj y)ˣ :=
  (classifyingGmVerticalEquiv y).trans ((fibreEndEquivGm y).trans
    ((Scheme.Modules.trivialisationScalar hy.some).trans (functionUnitsEquiv y.base)))

/-- Automorphisms in the fibre compose as automorphisms of the line bundle. -/
theorem fibreEndEquivGm_comp (y : (classifyingGm k).obj) (φ ψ : y.fiber ⟶ y.fiber) :
    fibreEndEquivGm y (φ ≫ ψ) = fibreEndEquivGm y φ ≪≫ fibreEndEquivGm y ψ :=
  Iso.ext ((ObjectProperty.ι _).map_comp φ.iso.hom ψ.iso.hom)

/-- The units of automorphisms multiply. -/
theorem verticalScalar_comp {y : (classifyingGm k).obj} (hy : IsTrivialised y) (g g' : y ⟶ y)
    (hg : (classifyingGm k).p.map g = 𝟙 _) (hg' : (classifyingGm k).p.map g' = 𝟙 _)
    (hgg : (classifyingGm k).p.map (g ≫ g') = 𝟙 _) :
    verticalScalar hy ⟨g ≫ g', hgg⟩ = verticalScalar hy ⟨g, hg⟩ * verticalScalar hy ⟨g', hg'⟩ := by
  have e : fibreEndEquivGm y (classifyingGmVerticalEquiv y ⟨g ≫ g', hgg⟩) =
      fibreEndEquivGm y (classifyingGmVerticalEquiv y ⟨g, hg⟩) ≪≫
        fibreEndEquivGm y (classifyingGmVerticalEquiv y ⟨g', hg'⟩) :=
    (congrArg (fibreEndEquivGm y) (ofPseudofunctorVerticalEquiv_comp
      (isGroupoid_classifyingGmPoints k) g g' hg hg' hgg)).trans (fibreEndEquivGm_comp y _ _)
  exact (congrArg (fun t => functionUnitsEquiv y.base
    (Scheme.Modules.trivialisationScalar hy.some t)) e).trans
      ((congrArg (functionUnitsEquiv y.base)
        (trivialisationScalar_trans hy.some _ _)).trans
          (Units.ext (map_mul (Scheme.ΓSpecIso (CommRingCat.of y.base)).commRingCatIsoToRingEquiv
            _ _)))

/-- **The units of automorphisms are natural.** -/
theorem verticalScalar_natural {x y : (classifyingGm k).obj} (hx : IsTrivialised x)
    (hy : IsTrivialised y) (h : x ⟶ y) (g : x ⟶ x) (hg : (classifyingGm k).p.map g = 𝟙 _)
    (g' : y ⟶ y) (hg' : (classifyingGm k).p.map g' = 𝟙 _) (eq : h ≫ g' = g ≫ h) :
    verticalScalar hy ⟨g', hg'⟩ =
      push (classifyingGm k).p h (verticalScalar hx ⟨g, hg⟩) := by
  have hc := ClassicalPrestack.ofPseudofunctorVerticalEquiv_comm (classifyingGmPoints k)
    (isGroupoid_classifyingGmPoints k) h g hg g' hg' eq
  have key := Scheme.Modules.trivialisationScalar_pullback
    ((algSpec k).map h.base.op).left hx.some hy.some
    ((ObjectProperty.ι _).mapIso h.fiber.iso) _ _ (pullback_fibreEndEquivGm_comp h _ _ hc)
  exact (congrArg (functionUnitsEquiv y.base) key).trans (functionUnitsEquiv_map h.base _)

section Difference

variable {a y : (classifyingGm k).obj} (hy : IsTrivialised y)

/-- Two morphisms over one map of algebras differ by one automorphism over the identity. -/
theorem existsUnique_vertical (f g : a ⟶ y)
    (h : (classifyingGm k).p.map f = (classifyingGm k).p.map g) :
    ∃! v : y ⟶ y, (classifyingGm k).p.map v = 𝟙 _ ∧ f ≫ v = g :=
  ClassicalPrestack.existsUnique_factor _ f g (𝟙 _) ((Category.comp_id _).trans h)

/-- The unit by which two morphisms over one map of algebras differ. -/
def unitDifference (f g : a ⟶ y) (h : (classifyingGm k).p.map f = (classifyingGm k).p.map g) :
    ((classifyingGm k).p.obj y)ˣ :=
  verticalScalar hy
    ⟨(existsUnique_vertical f g h).choose, (existsUnique_vertical f g h).choose_spec.1.1⟩

/-- The difference is the unit of any automorphism carrying the first morphism to the second. -/
theorem unitDifference_eq (f g : a ⟶ y)
    (h : (classifyingGm k).p.map f = (classifyingGm k).p.map g) (v : y ⟶ y)
    (hv : (classifyingGm k).p.map v = 𝟙 _) (e : f ≫ v = g) :
    unitDifference hy f g h = verticalScalar hy ⟨v, hv⟩ :=
  congrArg (verticalScalar hy) (Subtype.ext
    (a1 := ⟨(existsUnique_vertical f g h).choose, (existsUnique_vertical f g h).choose_spec.1.1⟩)
    (a2 := ⟨v, hv⟩) ((existsUnique_vertical f g h).choose_spec.2 v ⟨hv, e⟩).symm)

/-- The differences multiply. -/
theorem unitDifference_trans (f g g' : a ⟶ y)
    (h : (classifyingGm k).p.map f = (classifyingGm k).p.map g)
    (h' : (classifyingGm k).p.map g = (classifyingGm k).p.map g') :
    unitDifference hy f g' (h.trans h') = unitDifference hy f g h * unitDifference hy g g' h' := by
  obtain ⟨⟨hv, e⟩, -⟩ := (existsUnique_vertical f g h).choose_spec
  obtain ⟨⟨hv', e'⟩, -⟩ := (existsUnique_vertical g g' h').choose_spec
  have hvv : (classifyingGm k).p.map ((existsUnique_vertical f g h).choose ≫
      (existsUnique_vertical g g' h').choose) = 𝟙 _ := by
    rw [Functor.map_comp, hv, hv', Category.comp_id]
  exact (unitDifference_eq hy f g' _ _ hvv (by rw [← Category.assoc, e, e'])).trans
    (verticalScalar_comp hy _ _ hv hv' hvv)

/-- A morphism does not differ from itself. -/
theorem unitDifference_self (f : a ⟶ y) : unitDifference hy f f rfl = 1 :=
  left_eq_mul.1 (unitDifference_trans hy f f f rfl rfl)

/-- Precomposition keeps the difference. -/
theorem unitDifference_precomp {b : (classifyingGm k).obj} (e : b ⟶ a) (f g : a ⟶ y)
    (h : (classifyingGm k).p.map f = (classifyingGm k).p.map g)
    (h' : (classifyingGm k).p.map (e ≫ f) = (classifyingGm k).p.map (e ≫ g)) :
    unitDifference hy (e ≫ f) (e ≫ g) h' = unitDifference hy f g h := by
  obtain ⟨⟨hv, hfv⟩, -⟩ := (existsUnique_vertical f g h).choose_spec
  exact (unitDifference_eq hy _ _ h' _ hv (by rw [Category.assoc, hfv]))

/-- Composition pushes the difference forward. -/
theorem unitDifference_comp {y' : (classifyingGm k).obj} (hy' : IsTrivialised y') (t : y ⟶ y')
    (f g : a ⟶ y) (h : (classifyingGm k).p.map f = (classifyingGm k).p.map g)
    (h' : (classifyingGm k).p.map (f ≫ t) = (classifyingGm k).p.map (g ≫ t)) :
    unitDifference hy' (f ≫ t) (g ≫ t) h' =
      push (classifyingGm k).p t (unitDifference hy f g h) := by
  obtain ⟨⟨hv, hfv⟩, -⟩ := (existsUnique_vertical f g h).choose_spec
  obtain ⟨v', ⟨hv', e'⟩, -⟩ := existsUnique_vertical t
    ((existsUnique_vertical f g h).choose ≫ t) (by rw [Functor.map_comp, hv, Category.id_comp])
  exact (unitDifference_eq hy' _ _ h' v' hv'
    (by rw [Category.assoc, e', ← Category.assoc, hfv])).trans
      (verticalScalar_natural hy hy' t _ hv v' hv' e')

/-- Morphisms differing by one are equal. -/
theorem eq_of_unitDifference_eq_one (f g : a ⟶ y)
    (h : (classifyingGm k).p.map f = (classifyingGm k).p.map g)
    (h₁ : unitDifference hy f g h = 1) : f = g := by
  obtain ⟨⟨hv, hfv⟩, -⟩ := (existsUnique_vertical f g h).choose_spec
  have e : (existsUnique_vertical f g h).choose = 𝟙 y := congrArg Subtype.val
    ((verticalScalar hy).injective (h₁.trans ((unitDifference_self hy (𝟙 y)).symm.trans
      (unitDifference_eq hy (𝟙 y) (𝟙 y) rfl (𝟙 y) (CategoryTheory.Functor.map_id _ _)
        (Category.comp_id _))) : _ = verticalScalar hy ⟨𝟙 y, CategoryTheory.Functor.map_id _ _⟩))
  rw [← hfv, e, Category.comp_id]

/-- Every unit is a difference. -/
theorem exists_unitDifference_eq (f : a ⟶ y) (r : ((classifyingGm k).p.obj y)ˣ) :
    ∃ (g : a ⟶ y) (h : (classifyingGm k).p.map f = (classifyingGm k).p.map g),
      unitDifference hy f g h = r := by
  let v := (verticalScalar hy).symm r
  have h : (classifyingGm k).p.map f = (classifyingGm k).p.map (f ≫ v.1) := by
    rw [Functor.map_comp, v.2, Category.comp_id]
  exact ⟨f ≫ v.1, h, (unitDifference_eq hy f _ h v.1 v.2 rfl).trans
    ((verticalScalar hy).apply_symm_apply r)⟩

end Difference

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
