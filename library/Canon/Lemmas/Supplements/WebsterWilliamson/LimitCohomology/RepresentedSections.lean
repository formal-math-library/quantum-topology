import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.WeilSections
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.QuotientModules
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RegularSystem

/-!
# The Weil sheaf that represents the global sections

The constant Weil sheaf with values in the group ring of the Weil group represents the global
sections over the algebraic closure. So it corresponds to the constant sheaf, and to the same Weil
sheaf with other coefficients.

## Main definition

* `WebsterWilliamson.WeilModule.regular S F R`: the constant Weil sheaf.

## Main results

* `WebsterWilliamson.WeilModule.exists_constant_bijective`: the maps of the constant sheaf.
* `WebsterWilliamson.WeilModule.exists_restrictScalars_bijective`: the restriction of scalars.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson.WeilModule

open Weil QuotientStack

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The constant Weil sheaf with values in the functions on the powers of the Frobenius
automorphism. -/
def regular : WeilModule S F R :=
  (first S F R).obj (regularSystem S F R)

/-- Its constant section that belongs to the identity. -/
def regularElement : (sections S F R).obj (regular S F R) :=
  (pushforward S F R).map ((firstAdjunction S F R).unit.app _) (Weil.regularSection S F R 0)

variable {S F R}

/-- The maps of the regular Weil sheaf are the global sections. -/
theorem bijective_map_regularElement (V : WeilModule S F R) :
    Function.Bijective fun f : regular S F R ⟶ V ↦
      (sections S F R).map f (regularElement S F R) :=
  (Weil.bijective_map_regularSection ((const S F R).obj V)).comp
    ((firstAdjunction S F R).homEquiv _ _).bijective

/-- The global section that a map of the constant sheaf gives. -/
def constantElement {V : WeilModule S F R}
    (f : (constantSheaf S F R).obj (.of R R) ⟶ (forget S F R).obj V) : (sections S F R).obj V :=
  (⟨fun _ p ↦ f.hom.app p (LocallyConstant.const (PrimeSpectrum p.unop.ring) (1 : R)),
    fun _ p _ g ↦ congr($(f.hom.naturality g)
      (LocallyConstant.const (PrimeSpectrum p.unop.ring) (1 : R))).symm, fun _ _ _ _ ↦ rfl⟩ :
    globalSections ((const S F R).obj V).obj.a)

/-- The maps of the constant sheaf are the global sections. -/
theorem bijective_constantElement (V : WeilModule S F R) :
    Function.Bijective (constantElement (V := V)) := by
  have h := bijective_constantHom (.of R R) ((forget S F R).obj V)
  refine ⟨fun f g hfg ↦ h.1 (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
    (LinearMap.ext_ring congr(($hfg).1 (op 0) p)))),
    fun (s : globalSections ((const S F R).obj V).obj.a) ↦ ?_⟩
  let a : (Functor.const _).obj (.of R R) ⟶ ((forget S F R).obj V).obj :=
    { app p := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (s.1 (op 0) p))
      naturality p q f := ModuleCat.hom_ext (LinearMap.ext_ring ((one_smul _ _).trans
        ((s.2.1 (op 0) f).symm.trans (congrArg _ (one_smul _ _).symm)))) }
  obtain ⟨f, hf⟩ := h.2 a
  exact ⟨f, Subtype.ext (funext₂ fun m p ↦ congr(($hf).app p (1 : R)).trans
    ((one_smul _ _).trans (s.2.2 (homOfLE m.unop.zero_le).op p).symm))⟩

variable (S F R) in
/-- The maps of the regular Weil sheaf to a Weil sheaf are those of the constant sheaf. -/
theorem exists_constant_bijective :
    ∃ u : (constantSheaf S F R).obj (.of R R) ⟶ (forget S F R).obj (regular S F R),
      ∀ V, Function.Bijective fun f : regular S F R ⟶ V ↦ u ≫ (forget S F R).map f := by
  obtain ⟨u, hu⟩ := (bijective_constantElement (regular S F R)).2 (regularElement S F R)
  refine ⟨u, fun V ↦ ((bijective_constantElement V).of_comp_iff' _).1 ?_⟩
  have h := bijective_map_regularElement V
  rw [← hu] at h
  exact h

variable {R' : Type} [CommRing R'] (φ : R →+* R')

/-- The global sections do not change under restriction of scalars. -/
def restrictSections (V : WeilModule S F R') :
    (sections S F R').obj V ≃ (sections S F R).obj ((restrictScalars S F φ).obj V) where
  toFun (s : globalSections ((const S F R').obj V).obj.a) :=
    (⟨s.1, s.2.1, s.2.2⟩ :
      globalSections ((const S F R).obj ((restrictScalars S F φ).obj V)).obj.a)
  invFun (s : globalSections ((const S F R).obj ((restrictScalars S F φ).obj V)).obj.a) :=
    (⟨s.1, s.2.1, s.2.2⟩ : globalSections ((const S F R').obj V).obj.a)

variable (S F) in
/-- The maps of the regular Weil sheaf do not change under restriction of scalars. -/
theorem exists_restrictScalars_bijective :
    ∃ u : regular S F R ⟶ (restrictScalars S F φ).obj (regular S F R'), ∀ V,
      Function.Bijective fun f : regular S F R' ⟶ V ↦ u ≫ (restrictScalars S F φ).map f := by
  obtain ⟨u, hu⟩ := (bijective_map_regularElement ((restrictScalars S F φ).obj _)).2
    (restrictSections φ _ (regularElement S F R'))
  refine ⟨u, fun V ↦ ((bijective_map_regularElement _).of_comp_iff' _).1 ?_⟩
  have h := (restrictSections φ V).bijective.comp (bijective_map_regularElement V)
  convert h using 1
  funext f
  exact congrArg ((sections S F R).map ((restrictScalars S F φ).map f)) hu

end WebsterWilliamson.WeilModule
