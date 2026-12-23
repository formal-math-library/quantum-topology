import Canon.Lemmas.CategoryTheory.Sites.ComposeEssImage
import Canon.Lemmas.CategoryTheory.StableSystem.Thickenings
import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.WeilModules

/-!
# Weil sheaves of modules over a quotient ring

The Weil sheaves of modules over the ring `R / (c)` are the Weil sheaves of modules over `R` that
`c` kills. They are constructible over `R / (c)`, if they are so over `R`.

## Main definition

* `WebsterWilliamson.WeilModule.restrictScalars S F φ`: the restriction of scalars.

## Main results

* `WebsterWilliamson.WeilModule.essImage_restrictScalars`
* `WebsterWilliamson.constructibleSheaf_of_restrictSheaf`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')

namespace WeilModule

/-- The restriction of scalars of sheaves of modules. -/
abbrev restrictSheaf : Sheaf (QuotientStack.lisseEtaleTopology S F) (ModuleCat.{0} R') ⥤
    Sheaf (QuotientStack.lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  sheafCompose _ (ModuleCat.restrictScalars φ)

/-- The restriction of scalars of Weil sheaves. -/
def restrictScalars : WeilModule S F R' ⥤ WeilModule S F R where
  obj V := ⟨⟨(restrictSheaf S F φ).obj V.obj.a, (restrictSheaf S F φ).map V.obj.str⟩,
    have : IsIso V.obj.str := V.property
    Functor.map_isIso (restrictSheaf S F φ) V.obj.str⟩
  map f := ObjectProperty.homMk
    { f := (restrictSheaf S F φ).map f.hom.f
      h := congrArg (fun g ↦ (restrictSheaf S F φ).map g) f.hom.h }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (restrictScalars S F φ).Additive where

instance : (restrictScalars S F φ).Faithful where
  map_injective h := hom_ext ((restrictSheaf S F φ).map_injective congr(($h).hom.f))

variable {φ} in
theorem full_restrictScalars (hφ : Function.Surjective φ) : (restrictScalars S F φ).Full where
  map_surjective {V W} f := by
    have := StableSystemCat.full_restrictScalars hφ
    obtain ⟨g, hg⟩ := (restrictSheaf S F φ).map_surjective f.hom.f
    have h := f.hom.h
    rw [← hg] at h
    exact ⟨ObjectProperty.homMk ⟨g, (restrictSheaf S F φ).map_injective h⟩, hom_ext hg⟩

/-- The Weil sheaves of modules over `R / (c)` are the Weil sheaves of modules over `R` that `c`
kills. -/
theorem essImage_restrictScalars {c : ℕ} {V : WeilModule S F R} (hV : c • 𝟙 V = 0) :
    (restrictScalars S F (Ideal.Quotient.mk (Ideal.span {(c : R)}))).essImage V := by
  let φ := Ideal.Quotient.mk (Ideal.span {(c : R)})
  have := StableSystemCat.full_restrictScalars (f := φ) Ideal.Quotient.mk_surjective
  obtain ⟨K, ⟨i⟩⟩ : (restrictSheaf S F φ).essImage V.obj.a := by
    refine Sheaf.essImage_sheafCompose _ (fun P ↦ Presheaf.isSheaf_of_isSheaf_comp _ _ _) fun U ↦ ?_
    refine StableSystemCat.exists_restrictScalars_iso _ ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    refine Module.mem_annihilator.2 fun x ↦ ?_
    rw [Nat.cast_smul_eq_nsmul]
    exact congr(($(hV)).hom.f.hom.app U x)
  have : IsIso V.obj.str := V.property
  let g : (restrictSheaf S F φ).obj ((frobeniusSheafPullback S F _).obj K) ⟶
      (restrictSheaf S F φ).obj K :=
    (frobeniusSheafPullback S F R).map i.hom ≫ V.obj.str ≫ i.inv
  obtain ⟨f, hf⟩ := (restrictSheaf S F φ).map_surjective g
  have hg : IsIso g :=
    inferInstanceAs (IsIso ((frobeniusSheafPullback S F R).map i.hom ≫ V.obj.str ≫ i.inv))
  have : IsIso ((restrictSheaf S F φ).map f) := hf ▸ hg
  let W : WeilModule S F _ := ⟨⟨K, f⟩, isIso_of_fully_faithful (restrictSheaf S F φ) f⟩
  refine ⟨W, ⟨ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk i ?_)⟩⟩
  refine Eq.trans ?_ (congrArg (· ≫ i.hom) hf.symm)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) i.inv_hom_id).trans (Category.comp_id _))))).symm

end WeilModule

open Supplements.WebsterWilliamson in
variable {φ} in
/-- A sheaf of modules over a quotient of `R` is constructible, if it is so over `R`. -/
theorem constructibleSheaf_of_restrictSheaf [IsAlgClosure k F] (hφ : Function.Surjective φ)
    {K : Sheaf (QuotientStack.lisseEtaleTopology S F) (ModuleCat.{0} R')}
    (hK : constructibleSheaf S F R ((WeilModule.restrictSheaf S F φ).obj K)) :
    constructibleSheaf S F R' K := by
  obtain ⟨h, h'⟩ := constructibleSheaf_iff.1 hK
  refine constructibleSheaf_iff.2 ⟨fun p Z hZ hZ' ↦ ?_, h'⟩
  obtain ⟨U, hU, hU', hZU⟩ := h p Z hZ hZ'
  refine ⟨U, hU, hU', fun P hP ↦ ?_⟩
  obtain ⟨q, f, hf, hP', V, hV, h⟩ := hZU P hP
  exact ⟨q, f, hf, hP', { V with
    smul_mem' := fun c x hx ↦ by
      obtain ⟨c, rfl⟩ := hφ c
      exact V.smul_mem c hx }, hV, h⟩

end WebsterWilliamson
