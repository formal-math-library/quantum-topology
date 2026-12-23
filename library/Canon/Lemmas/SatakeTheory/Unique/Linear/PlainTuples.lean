import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.Lemmas.SatakeTheory.Existence.MiddleSpace
import Canon.Lemmas.SatakeTheory.RestrictFamily
import Canon.Lemmas.SatakeTheory.Unique.Linear.DoubledFamily
import Canon.Lemmas.SatakeTheory.Unique.Linear.TupleFamily

/-!
# Sheaves on tuples do not see the kinds of colours

The tuples of points over an operation are those over the operation on base colours.  So the sheaves
on tuples are the base change of themselves along the functor that reads all colours as base
colours, and a sheaf has copies beside its structure sheaf.

## Main definitions and results

* `SatakeTheory.BesideBase.plainTuples`, `SatakeTheory.BesideBase.isPullback_plainTuples`: the tuples
  over the operation on base colours.
* `SatakeTheory.BesideBase.exists_baseChange`: a family on such spaces is a base change of itself,
  `SatakeTheory.BesideBase.exists_isPullback_tupleFamily`: so are the sheaves on tuples.
* `SatakeTheory.BesideBase.hasDoubling_tupleFamily`: sheaves beside their structure sheaves.
-/

universe u w

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite Limits MonoidalCategory
  DerivedGeometry InfinityCat CartesianMonoidalCategory LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.BesideBase

/-- The operation on base colours under an operation. -/
def plainOperation : FactorisationOperation.{w} ⥤ FactorisationOperation.{w} :=
  operationImage forgetKinds FactorisationOperad.toFinPtd

section Family

variable {B E W : SSet.{w}} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- **Families on spaces that do not see the kinds of colours** are base changes of themselves, and
so are the sections given by the coefficients. -/
theorem exists_baseChange {ω : W ⟶ nerve FactorisationOperation.{w}} {g : W ⟶ W}
    (sq : IsPullback g ω ω (nerveMap plainOperation)) (hg : g ≫ β = β) :
    ∃ b : correspondenceFamily (π := FactorisationOperad.toFinPtd) ω β p ⟶
        correspondenceFamily (π := FactorisationOperad.toFinPtd) ω β p,
      IsPullback b (correspondenceFamily.proj ω β p) (correspondenceFamily.proj ω β p)
        (nerveMap forgetKinds) ∧
      ∀ (U : B ⊗ NFin.{w} ⟶ E) (hU : U ≫ p = 𝟙 _)
        (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e)),
        sectionFamilyOf ω β U hU hUc ≫ b = nerveMap forgetKinds ≫ sectionFamilyOf ω β U hU hUc := by
  let Φ : pullback (correspondenceFamily.proj ω β p) (nerveMap forgetKinds) ⟶
      correspondenceFamily (π := FactorisationOperad.toFinPtd) ω β p :=
    restrictFamily (G := forgetKinds) (π := FactorisationOperad.toFinPtd) (ω' := ω) p g sq.w hg
  have : IsIso Φ := isIso_restrictFamily (G := forgetKinds) (π := FactorisationOperad.toFinPtd)
    (ω' := ω) p g sq.w hg sq.flip
  have hΦ : Φ ≫ correspondenceFamily.proj ω β p = pullback.snd _ _ := rfl
  refine ⟨inv Φ ≫ pullback.fst _ _, ?_, fun U hU hUc => ?_⟩
  · exact IsPullback.of_iso (IsPullback.of_hasPullback (correspondenceFamily.proj ω β p)
      (nerveMap forgetKinds)) (asIso Φ) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
      (by simp [hΦ]) (by simp) (by simp)
  · let s := sectionFamilyOf (π := FactorisationOperad.toFinPtd) ω β U hU hUc
    have hw : (nerveMap forgetKinds ≫ s) ≫ correspondenceFamily.proj ω β p =
        𝟙 _ ≫ nerveMap forgetKinds := by
      rw [Category.assoc, sectionFamilyOf_proj, Category.comp_id, Category.id_comp]
    have hs : pullback.lift _ _ hw ≫ Φ = s := by
      refine NatTrans.ext (funext fun ⟨d⟩ => ConcreteCategory.hom_ext _ _ fun σ => ?_)
      refine (restrictFamily_app (G := forgetKinds) (π := FactorisationOperad.toFinPtd) (ω' := ω)
        p g sq.w hg ((pullback.lift _ _ hw).app _ σ) (σ := σ) _
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ hw) (op d)) σ)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ hw) (op d)) σ)).trans
        (congrArg (Sigma.mk σ) (Subtype.ext ?_))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U)
        (partPointsImage_base (G := forgetKinds) (π := FactorisationOperad.toFinPtd) (ω' := ω) g
          sq.w hg σ))
    refine (congrArg (· ≫ inv Φ ≫ pullback.fst _ _) hs.symm).trans ?_
    rw [Category.assoc, IsIso.hom_inv_id_assoc, pullback.lift_fst]

/-- Simplices over chains of tuples without colours are determined by these chains. -/
theorem simplex_ext_of_isEmpty {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {ω : W ⟶ nerve (Operation π)} {d : SimplexCategoryᵒᵖ} {x y : CorrespondenceSimplex ω β p d}
    (h : x.1 = y.1) (h₀ : ∀ i, IsEmpty (Fin (π.obj (x.1.obj i)).card)) : x = y := by
  refine CorrespondenceSimplex.ext ω β p h ?_
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  let r : SubOperation π x.1 := ((pullback.fst _ ω).app m z : ComposableArrows _ _).obj 0
  exact ((h₀ _).false r.root).elim

/-- Maps to objects without colours are determined by their operators. -/
theorem hom_ext_of_noColours {ω : W ⟶ nerve FactorisationOperation.{w}} {T : SSet.{w}}
    {t : T ⟶ nerve FactorisationOperad.{w}}
    {x y : T ⟶ correspondenceFamily (π := FactorisationOperad.toFinPtd) ω β p}
    (hx : x ≫ correspondenceFamily.proj ω β p =
      t ≫ nerveMap ((CategoryTheory.Functor.const _).obj noColours))
    (hxy : y ≫ correspondenceFamily.proj ω β p = x ≫ correspondenceFamily.proj ω β p) : x = y := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hxy d) z
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hx d) z
  refine simplex_ext_of_isEmpty (x := x.app d z) (y := y.app d z) h₁.symm fun i => ?_
  have h₃ : (FactorisationOperad.toFinPtd.obj ((x.app d z).1.obj i)).card = 0 :=
    congrArg (fun c : ComposableArrows FactorisationOperad.{w} d.unop.len =>
      (FactorisationOperad.toFinPtd.obj (c.obj i)).card) h₂
  exact h₃ ▸ Fin.isEmpty'

end Family

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The tuples over an operation, as tuples over the operation on base colours. -/
def plainTuples : (operationTuples X).left ⟶ (operationTuples X).left :=
  pullback.map _ _ _ _ (nerveMap plainOperation ▷ animatedAlgebras k)
    (nerveMap (Functor.Elements.precomp (plainOperation.prod (𝟭 _)) (operationTupleFunctor X)))
    (nerveMap (plainOperation.prod (𝟭 _))) rfl rfl

/-- These are all the tuples over the operation on base colours. -/
theorem isPullback_plainTuples : IsPullback (plainTuples X) (operationTuples X).hom
    (operationTuples X).hom (nerveMap plainOperation ▷ animatedAlgebras k) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (v₁₃ := nerveMap (CategoryOfElements.π _))
    (h₂₂ := reducedChains) ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
  have h := (IsPullback.of_hasPullback (reducedChains (k := k))
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).flip.paste_horiz
      (isPullback_nerveMap_elements_precomp (plainOperation.prod (𝟭 _)) (operationTupleFunctor X))
  exact Eq.mpr (congrArg (IsPullback · _ _ _) (pullback.lift_snd _ _ _)) h

theorem plainTuples_toAlgebras :
    plainTuples X ≫ operationTuples.toAlgebras X = operationTuples.toAlgebras X := by
  rw [← Category.assoc, (isPullback_plainTuples X).w, Category.assoc, whiskerRight_snd]

/-- **The family of sheaves on tuples is a base change of itself** along the functor that reads all
colours as base colours, and so are the structure sheaves. -/
theorem exists_isPullback_tupleFamily [CharZero k] : ∃ b : tupleFamily X ⟶ tupleFamily X,
    IsPullback b (tupleFamily.proj X) (tupleFamily.proj X) (nerveMap forgetKinds) ∧
      unitTuples X ≫ b = nerveMap forgetKinds ≫ unitTuples X := by
  have sq := (isPullback_dgPointsOverMap (plainTuples X) (plainTuples_toAlgebras X)).paste_vert
    ((isPullback_plainTuples X).paste_vert
      (isPullback_fst_whiskerRight (nerveMap plainOperation) (animatedAlgebras k)).flip)
  obtain ⟨b, hb, ho⟩ := exists_baseChange (p := moduleFamilyProj k)
    (β := pullback.snd (operationTuples.toAlgebras X) (toAnimated k)) sq (pullback.lift_snd _ _ _)
  exact ⟨b, hb, ho _ _ _⟩

/-- **Sheaves on tuples beside their structure sheaves.** -/
theorem hasDoubling_tupleFamily [CharZero k] :
    HasDoubling (tupleFamily.proj X) (unitTuples X) := by
  obtain ⟨b, hb, ho⟩ := exists_isPullback_tupleFamily X
  exact hasDoubling (isCoCartesianFibration_tupleFamily X) (unitTuples_proj X)
    (isCoCartesianEdge_unitTuples X) hb ho fun x y hx hxy => hom_ext_of_noColours hx hxy

end SatakeTheory.BesideBase

end
