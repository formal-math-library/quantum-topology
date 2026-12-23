import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.BaseChangeGluing

/-!
# Functions that a map does not change

Let `h` be an endomorphism of a prestack `U` over `V`. It acts on the base changes of `U` to the
affines over `V`, and so on the functions there.

## Main definitions

* `SatakeTheory.MainEquivalence.pathReplacementMap`: maps over `V` on path replacements.
* `SatakeTheory.MainEquivalence.chartBaseChangeMap`: maps over `V` on base changes.
* `SatakeTheory.MainEquivalence.HasFiniteFixedFunctions`: finitely many functions that do not change.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open Limits (pullback.fst pullback.snd)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Ring

variable {k : Type u} [CommRing k] {V U U' : Prestack k} {f : U ⟶ V} {f' : U' ⟶ V}
  (h : U' ⟶ U) (w : h ≫ f = f')

/-- **Maps over `V` on path replacements.** -/
def pathReplacementMap : pathReplacement f' ⟶ pathReplacement f :=
  ObjectProperty.homMk (pathFibreProduct.mapTerms (𝟙 V.obj) h.hom (𝟙 V.obj) rfl
    ((Category.comp_id f'.hom).trans (congrArg (·.hom) w).symm))

theorem pathReplacementMap_proj :
    pathReplacementMap h w ≫ pathReplacement.proj f = pathReplacement.proj f' := by
  refine ObjectProperty.hom_ext _ ?_
  exact (pathFibreProduct.mapTerms_fst (f := (𝟙 V : V ⟶ V).hom) (g := f'.hom)
    (f' := (𝟙 V : V ⟶ V).hom) (g' := f.hom) (𝟙 V.obj) h.hom (𝟙 V.obj) rfl
    ((Category.comp_id f'.hom).trans (congrArg (·.hom) w).symm)).trans (Category.comp_id _)

theorem incl_pathReplacementMap :
    pathReplacement.incl f' ≫ pathReplacementMap h w = h ≫ pathReplacement.incl f := by
  obtain ⟨a₁, a₂, a₃⟩ := pathFibreProduct.lift_projections (f := 𝟙 V.obj) f'.hom (𝟙 U'.obj)
    ((Category.comp_id f'.hom).trans (Category.id_comp f'.hom).symm)
  obtain ⟨b₁, b₂, b₃⟩ := pathFibreProduct.lift_projections (f := 𝟙 V.obj) f.hom (𝟙 U.obj)
    ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm)
  have w' : h.hom ≫ f.hom = f'.hom := congrArg (·.hom) w
  have e : f'.hom ≫ 𝟙 V.obj = h.hom ≫ f.hom := (Category.comp_id _).trans w'.symm
  have c₁ := congrArg CommaMorphism.left (pathFibreProduct.mapTerms_fst (f := 𝟙 V.obj)
    (f' := 𝟙 V.obj) (𝟙 V.obj) h.hom (𝟙 V.obj) rfl e)
  have c₂ := congrArg CommaMorphism.left (pathFibreProduct.mapTerms_snd (f := 𝟙 V.obj)
    (f' := 𝟙 V.obj) (𝟙 V.obj) h.hom (𝟙 V.obj) rfl e)
  have c₃ := pathFibreProduct.mapTerms_homotopy (f := 𝟙 V.obj)
    (f' := 𝟙 V.obj) (𝟙 V.obj) h.hom (𝟙 V.obj) rfl e
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine pathFibreProduct.hom_ext (f := 𝟙 V.obj) (g := f.hom) ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) c₁).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a₁).trans ?_)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) b₁)).symm
    exact (Category.comp_id _).trans (congrArg CommaMorphism.left w').symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) c₂).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a₂).trans ?_)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) b₂)).symm
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine (comp_whiskerRight_assoc _ _ _ _).trans ((congrArg (_ ≫ ·) c₃).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a₃).trans ?_)).trans
      ((comp_whiskerRight_assoc _ _ _ _).trans (congrArg (_ ≫ ·) b₃)).symm
    refine Eq.trans ?_ (whiskerRight_fst_assoc _ _ _).symm
    refine (Category.comp_id _).trans (congrArg (fst _ _ ≫ ·) ?_)
    exact (congrArg (· ≫ _) (congrArg CommaMorphism.left w').symm).trans (Category.assoc _ _ _)

end Ring

variable {k : Type u} [Field k] [CharZero k] {V U U' : Prestack k} {f : U ⟶ V} {f' : U' ⟶ V}

/-- **Maps over `V` on base changes** to a chart. -/
def chartBaseChangeMap (x : DiscretePoint V.proj) (h : U' ⟶ U) (w : h ≫ f = f') :
    chartBaseChange x f' ⟶ chartBaseChange x f :=
  Over.homMk (Limits.pullback.map (chartMap V x.pt) (Hom.points (pathReplacement.proj f'))
    (chartMap V x.pt) (Hom.points (pathReplacement.proj f)) (𝟙 _)
    (Hom.points (pathReplacementMap h w)) (𝟙 _) (by simp) (by
      rw [Category.comp_id, ← pathReplacementMap_proj h w]
      rfl)) (by
      change _ ≫ pullback.fst _ _ ≫ _ = _
      rw [Limits.pullback.lift_fst_assoc, Category.comp_id]
      rfl)

/-- **Finitely many fixed functions.** Over the chart `x` the functions on `U` that a map `h` over
`V` does not change are finite, and each function is the sum of one of them and of a difference
`h^* z - z`. -/
def HasFiniteFixedFunctions (h : U ⟶ U) (w : h ≫ f = f) (x : DiscretePoint V.proj) : Prop :=
  ∃ (q : DiscretePoint (chartBaseChange x f).hom)
    (e : Edge (DiscretePoint.identity x).pt ((pullback.fst (chartMap V x.pt)
      (Hom.points (pathReplacement.proj f))).app _ q.pt))
    (a : Edge q.pt (q.map (chartBaseChangeMap x h w).left (Over.w _)).pt), IsStronglyInitial q.pt ∧
    ∃ (θ : q.R →ₐ[k] q.R) (φ : x.R →ₐ[k] AlgHom.equalizer θ (AlgHom.id k q.R)),
      DiscretePoint.hom (x := q) (y := q.map (chartBaseChangeMap x h w).left (Over.w _)) a =
        CommAlgCat.ofHom θ ∧
      DiscretePoint.hom (x := DiscretePoint.identity x) (y := q.map _ rfl) e =
        CommAlgCat.ofHom ((AlgHom.equalizer θ (AlgHom.id k q.R)).val.comp φ) ∧
      φ.Finite ∧ ∀ y : q.R, ∃ z z', θ z = z ∧ y = z + (θ z' - z')

end SatakeTheory.MainEquivalence

end
