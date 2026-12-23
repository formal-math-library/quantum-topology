import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges
import Canon.Lemmas.SatakeTheory.Tori.Localisation.LabelledReading

/-!
# Values of families of sections read at points over operations

The family of sections that lies over one object is read as sections over the points of the identity
of the object, and sections over the base of the diagram are read as sections given by points.

## Main results

* `SatakeTheory.LabelledPoints.comp_levelBase`: the base of the points over one object.
* `SatakeTheory.LabelledPoints.valueIncl_readFamily`: the values over one object.
* `SatakeTheory.LabelledPoints.baseFamily_readFamily`: sections over the base.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.replacement LanglandsSpectral
open InfinityCat.MarkedPair (sectionsOver restriction familyOver)
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace SatakeTheory

variable {D O : Type w} [Category.{0} D] [Category.{0} O] {π : O ⥤ FinPtd.{w}} {g : D ⥤ O}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {ζ : imagePoints g ω ⟶ K} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {P : (ULiftHom.{w} D)ᵒᵖ ⥤ SSet.{w}}
  {ε : P ⟶ (Functor.const _).obj K}

/-- The values of a restricted simplex of sections. -/
theorem lift_restriction {C K L X S : SSet.{w}} {q : X ⟶ S} {u : C ⟶ S} {v : K ⟶ S} (r : C ⟶ K)
    (h : r ≫ v = u) (c : L ⟶ C) {n : SimplexCategory} (l : L ⟶ SSet.stdSimplex.obj n)
    (x : (sectionsOver q v : SSet.{w}).obj (op n)) :
    lift c l ≫ C ◁ SSet.yonedaEquiv.symm ((restriction q r h).app _ x) ≫ familyOver q u =
      lift (c ≫ r) (l ≫ SSet.yonedaEquiv.symm x) ≫ familyOver q v := by
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MarkedPair.restriction_family, whisker_exchange_assoc, lift_whiskerRight_assoc,
    lift_whiskerLeft_assoc]

/-- The value of a map at a pair of simplices. -/
theorem yonedaEquiv_symm_app_pair {X Y Z : SSet.{w}} (f : X ⊗ Y ⟶ Z) {d : SimplexCategory}
    (x : X.obj (op d)) (y : Y.obj (op d)) :
    (SSet.yonedaEquiv.symm (f.app (op d) (x, y)) : SSet.stdSimplex.obj d ⟶ Z) =
      lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y) ≫ f := by
  refine (SSet.yonedaEquiv_symm_comp (X := X ⊗ Y) (x, y) f).symm.trans
    (congrArg (· ≫ f) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
  · exact (SSet.yonedaEquiv_symm_comp (X := X ⊗ Y) (x, y) (fst X Y)).trans (lift_fst _ _).symm
  · exact (SSet.yonedaEquiv_symm_comp (X := X ⊗ Y) (x, y) (snd X Y)).trans (lift_snd _ _).symm

namespace LabelledPoints

variable (Λ : LabelledPoints ζ ε) (h : HasOnePosition (g ⋙ π)) (hζ : ζ ≫ a = pullback.snd _ _ ≫ β)
  [Quasicategory B] (hp : IsCoCartesianFibration p)

omit [Quasicategory B] in
include h hζ in
/-- The points over a single operator lie over its base. -/
theorem comp_levelBase {d : D}
    {ξ : partPoints ω (constantChain (ComposableArrows.mk₀ d ⋙ g) 0) ⟶
      P.obj (op (ULiftHom.objUp d))}
    (hξ : Λ.map (ComposableArrows.mk₀ d) = ξ ≫ inclusion P (ULiftHom.objUp d)) :
    ξ ≫ levelBase ε (lift a (SSet.const (NFin.pt 1))) (ULiftHom.objUp d) =
      vertexBase ω β (ComposableArrows.mk₀ d ⋙ g) := by
  have e : ξ ≫ ε.app _ = toImagePoints ω (ComposableArrows.mk₀ d) ≫ ζ := by
    rw [← Λ.map_desc, hξ]
    rfl
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (congrArg (· ≫ fst _ _) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans ?_))
    refine (congrArg (· ≫ a) e).trans ((Category.assoc _ _ _).trans
      ((congrArg (toImagePoints ω (ComposableArrows.mk₀ d) ≫ ·) hζ).trans ?_))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ β) (pullback.lift_snd _ _ _)).trans (lift_fst _ _).symm)
  · refine (congrArg (· ≫ snd _ _) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans ?_))
    refine (SSet.comp_const _ _).trans (Eq.trans ?_ (lift_snd _ _).symm)
    have e := congrArg (fun F => pullback.fst (nerveMap (SubOperation.toOperation
      (ComposableArrows.mk₀ d ⋙ g))) ω ≫ nerveMap F) (h.toFinPtd_eq (ComposableArrows.mk₀ d))
    exact e.symm

/-- **Families over one object** are read at the points of its identity. -/
theorem valueIncl_readFamily {d : D}
    {ξ : partPoints ω (constantChain (ComposableArrows.mk₀ d ⋙ g) 0) ⟶
      P.obj (op (ULiftHom.objUp d))}
    (hξ : Λ.map (ComposableArrows.mk₀ d) = ξ ≫ inclusion P (ULiftHom.objUp d))
    (hv : ξ ≫ levelBase ε (lift a (SSet.const (NFin.pt 1))) (ULiftHom.objUp d) =
      vertexBase ω β (ComposableArrows.mk₀ d ⋙ g)) :
    Monadicity.valueIncl _ (ULiftHom.objUp d) ≫ Λ.readFamily h hζ hp =
      restriction p ξ hv ≫ toFamily ω β p (ComposableArrows.mk₀ d ⋙ g) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  let F := sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε
  let r : RelativeNerveSimplex F m.unop := (Monadicity.valueIncl F (ULiftHom.objUp d)).app m x
  let c := collapse ω (ComposableArrows.mk₀ d ⋙ g) m.unop.len
  let l : partPoints ω (constantChain (ComposableArrows.mk₀ d ⋙ g) m.unop.len) ⟶ Δ[m.unop.len] :=
    pullback.fst _ _ ≫ SubOperation.levelMap _
  have e₁ : levels ω g r =
      (l ≫ SSet.yonedaEquiv.symm x) ≫ Monadicity.valueIncl _ (ULiftHom.objUp d) := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun t => pullback.fst _ _ ≫ SubOperation.levelMap _ ≫ t)
      (SSet.yonedaEquiv_symm_comp x (Monadicity.valueIncl F (ULiftHom.objUp d))).symm
  have e₂ : Λ.map (lowerChain r) = (c ≫ ξ) ≫ inclusion P (ULiftHom.objUp d) := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← hξ]
    exact (Λ.restrict_map (SimplexCategory.const m.unop ⦋0⦌ 0) (ComposableArrows.mk₀ d)).symm
  refine congrArg (Sigma.mk (lowerChain r ⋙ g)) (Subtype.ext
    ((pairing_congr (Λ.levels_proj r) rfl e₁ e₂).trans ((pairing_valueIncl _ _ _).trans ?_)))
  change lift (c ≫ ξ) (l ≫ SSet.yonedaEquiv.symm x) ≫ familyOver p _ =
    lift c l ≫ _ ◁ SSet.yonedaEquiv.symm ((restriction p ξ hv).app m x) ≫ familyOver p _
  exact (lift_restriction ξ hv c l x).symm

section Base

variable [Quasicategory (B ⊗ NFin.{w})]
  {c : sectionsAlong p a ⟶ sectionsOver p (lift a (SSet.const (NFin.pt 1)))}
  (hc : K ◁ c ≫ familyOver p _ = sectionsEvaluation p a)

omit [Quasicategory B] in
include hc in
/-- The values of the restrictions of a section along `K`. -/
theorem readSection_baseFamily {d : SimplexCategory}
    (r : RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d)
    (k : (nerve (ULiftHom.{w} D)).obj (op d))
    (x : (sectionsAlong p a).obj (op d)) (hk : r.chain = k)
    (hr : r = (baseFamily _ ε hp).app (op d) (k, c.app _ x)) :
    Λ.readSection r = readSimplex ω p a ζ x (lowerChain r) := by
  let l : partPoints ω (lowerChain r ⋙ g) ⟶ SSet.stdSimplex.obj d :=
    pullback.fst _ _ ≫ SubOperation.levelMap _
  have e₀ : (SSet.yonedaEquiv.symm r : SSet.stdSimplex.obj d ⟶
      relativeNerve (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε)) =
        lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm (c.app _ x)) ≫ baseFamily _ ε hp :=
    (congrArg SSet.yonedaEquiv.symm hr).trans (yonedaEquiv_symm_app_pair _ _ _)
  have e₁ : Λ.map (lowerChain r) ≫ replacement.proj P = l ≫ SSet.yonedaEquiv.symm k := by
    rw [Λ.map_proj, ← hk]
    exact (Category.assoc _ _ _).symm
  have e : levels ω g r = lift (Λ.map (lowerChain r) ≫ replacement.proj P)
      (l ≫ SSet.yonedaEquiv.symm (c.app _ x)) ≫ baseFamily _ ε hp := by
    rw [e₁]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (l ≫ ·) e₀).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ baseFamily _ ε hp) ?_)
    exact comp_lift _ _ _
  refine (pairing_congr _ _ e rfl).trans ((pairing_baseFamily hp _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun t => readPoints ω ζ _ ≫ K ◁ SSet.yonedaEquiv.symm x ≫ t) hc)
  have e₂ : lift (Λ.map (lowerChain r) ≫ desc ε) (l ≫ SSet.yonedaEquiv.symm (c.app _ x)) =
      readPoints ω ζ (lowerChain r) ≫ K ◁ SSet.yonedaEquiv.symm x ≫ K ◁ c := by
    refine Eq.trans ?_ (congrArg (readPoints ω ζ (lowerChain r) ≫ ·)
      (MonoidalCategory.whiskerLeft_comp _ _ _))
    refine Eq.trans ?_ (lift_whiskerLeft _ _ _).symm
    exact congrArg₂ lift (Λ.map_desc _) (congrArg (l ≫ ·) (SSet.yonedaEquiv_symm_comp x c).symm)
  refine (congrArg (· ≫ familyOver p _) e₂).trans ?_
  simp only [Category.assoc]

include hc in
/-- **Readings of sections along `K`** are readings of their restrictions to the values of the
diagram. -/
theorem baseFamily_readFamily :
    nerve (ULiftHom.{w} D) ◁ c ≫ baseFamily _ ε hp ≫ Λ.readFamily h hζ hp =
      (lowerNerve D).hom ▷ _ ≫ (β_ _ _).hom ≫ reading ω β p a h ζ hζ := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨k, x⟩ => ?_
  let r : RelativeNerveSimplex (sectionsDiagram p (lift a (SSet.const (NFin.pt 1))) ε) d.unop :=
    (baseFamily _ ε hp).app d (k, c.app _ x)
  have key : ∀ (k' : (nerve (ULiftHom.{w} D)).obj d) (_ : r.chain = k')
      (_ : r = (baseFamily _ ε hp).app d (k', c.app _ x)), (Λ.readFamily h hζ hp).app d r =
        (reading ω β p a h ζ hζ).app d (x, (lowerNerve D).hom.app d k') := by
    rintro _ rfl hr
    exact congrArg (Sigma.mk (lowerChain r ⋙ g))
      (Subtype.ext (Λ.readSection_baseFamily hp hc r _ x rfl hr))
  exact key k (Monadicity.simplexAt_chain (k := d.unop) (baseFamily _ ε hp)
    (restriction_sectionsIso_proj hp) (k, c.app _ x)) rfl

end Base

end LabelledPoints

end SatakeTheory

end
