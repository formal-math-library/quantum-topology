import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Parameters
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.PointEvaluation
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.EigenClass

/-!
# Integrals over the curve

A family of local systems has values at the points of the curve.  A sheaf on the product of the
curve with a base, for example a product of such values, may have an integral over the curve, a
universal sheaf on the base.  The fibre at a point `x` of the curve maps to the integral.

Over the product of all local systems `τ` with a family `σ` take the integral of the sheaf
`V (τ y) ⊗ V' (σ y)` over the points `y`, where `V` and `V'` are sheaves on the stack of values.  A
*label* at `x` is a sheaf of values of `τ` at `x`, with coefficients in the values of `σ` at `x`.

## Main definitions

* `SatakeTheory.MainEquivalence.familyValue`: the values of a family of local systems.
* `SatakeTheory.MainEquivalence.insertPoint`: the fibre at a point, in the integral.
* `SatakeTheory.MainEquivalence.pointLabels`: labels at a point.
* `SatakeTheory.MainEquivalence.insertLabel`: a label at `x`, in the integral.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B B' T : Prestack k}

/-- The values of a family of local systems at the points of the curve. -/
abbrev familyValue (τ : T ⟶ localSystems X B) : prod T (schemeDeRham X) ⟶ B :=
  prod.map τ (𝟙 _) ≫ Tori.universalMap X B

variable (T) in
/-- The point `x` of the curve, over a base. -/
abbrev constantPoint (x : point k ⟶ schemeDeRham X) : T ⟶ prod T (schemeDeRham X) :=
  prod.lift (𝟙 T) (toPoint T ≫ x)

variable (x : point k ⟶ schemeDeRham X)

theorem constantPoint_map {T' : Prestack k} (f : T ⟶ T') :
    constantPoint T x ≫ prod.map f (𝟙 _) = f ≫ constantPoint T' x := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, Category.assoc, prod.lift_fst, ← Category.assoc,
      prod.lift_fst, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, prod.map_snd, Category.assoc, prod.lift_snd, ← Category.assoc,
      prod.lift_snd, Category.comp_id, ← Category.assoc]
    congr 1
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Hom.points_proj f).symm)

/-- At `x` the values of a family are its values at `x`. -/
theorem constantPoint_familyValue (τ : T ⟶ localSystems X B) :
    constantPoint T x ≫ familyValue τ = τ ≫ evaluationAt x B := by
  rw [← Category.assoc, constantPoint_map, Category.assoc]
  congr 1

variable [CharZero k] {F : sheafColours (prod T (schemeDeRham X))} {C : sheafColours T}

/-- **The fibre at `x` in the integral** over the curve. -/
def insertPoint (η : F ⟶ (colourPullback (prod.fst _ _)).obj C) :
    (colourPullback (constantPoint T x)).obj F ⟶ C :=
  (colourPullback (constantPoint T x)).map η ≫ eqToHom
    ((colourPullback_obj_of_comp (prod.lift_fst _ _) C).symm.trans (colourPullback_id_obj C))

/-- The fibre at `x` of the values of a family. -/
theorem colourPullback_familyValue_obj (τ : T ⟶ localSystems X B) (V : sheafColours B) :
    (colourPullback (constantPoint T x)).obj ((colourPullback (familyValue τ)).obj V) =
      (colourPullback (τ ≫ evaluationAt x B)).obj V :=
  (colourPullback_obj_of_comp (constantPoint_familyValue x τ) V).symm

/-- The values at `x` of two families, in the integral of the products of their values. -/
def insertValues {τ : T ⟶ localSystems X B} {τ' : T ⟶ localSystems X B'} {V : sheafColours B}
    {V' : sheafColours B'} (η : (colourPullback (familyValue τ)).obj V ⊗
      (colourPullback (familyValue τ')).obj V' ⟶ (colourPullback (prod.fst _ _)).obj C) :
    (colourPullback (τ ≫ evaluationAt x B)).obj V ⊗
      (colourPullback (τ' ≫ evaluationAt x B')).obj V' ⟶ C :=
  (eqToHom (colourPullback_familyValue_obj x τ V).symm ⊗ₘ
    eqToHom (colourPullback_familyValue_obj x τ' V').symm) ≫
      μ (colourPullback (constantPoint T x)) _ _ ≫ insertPoint x η

/-- Sheaves, from the monoidal homotopy category to the triangulated one. -/
def ofSheafColours (Y : Prestack k) : sheafColours Y ⥤ StableHomotopy (isStableCategory_qcoh Y) :=
  have := quasicategory_qcoh Y
  have := InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  have : (toSheafColours Y).IsEquivalence := this
  (toSheafColours Y).inv

section Labels

variable {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒱 ⥤ sheafColours B) {S : Prestack k}
  (σ : S ⟶ localSystems X B)

/-- **Labels at `x`**: values at `x` of local systems, with coefficients in the values of the family
`σ` at `x`. -/
abbrev pointLabels : 𝒱 × (V ⋙ colourPullback (σ ≫ evaluationAt x B)).essImage.FullSubcategory ⥤
    sheafColours (prod (localSystems X B) S) :=
  (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)).prod
    (ObjectProperty.ι _ ⋙ colourPullback (prod.snd _ _)) ⋙ MonoidalCategory.tensor _

instance [V.Monoidal] : (V ⋙ colourPullback (σ ≫ evaluationAt x B)).essImage.IsMonoidal where
  prop_unit := ⟨𝟙_ _, ⟨(Functor.Monoidal.εIso _).symm⟩⟩
  prop_tensor X Y := by
    rintro ⟨U, ⟨e⟩⟩ ⟨U', ⟨e'⟩⟩
    exact ⟨U ⊗ U', ⟨(Functor.Monoidal.μIso _ U U').symm ≪≫ (e ⊗ᵢ e')⟩⟩

/-- The label of two sheaves. -/
abbrev pointLabel (W W' : 𝒱) :
    𝒱 × (V ⋙ colourPullback (σ ≫ evaluationAt x B)).essImage.FullSubcategory :=
  (W, ⟨_, Functor.obj_mem_essImage _ W'⟩)

variable {V σ} {W W' : 𝒱} {C : sheafColours (prod (localSystems X B) S)}

/-- **A label at `x` in the integral** over the curve. -/
def insertLabel (η : (colourPullback (familyValue (prod.fst _ _))).obj (V.obj W) ⊗
    (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (V.obj W') ⟶
      (colourPullback (prod.fst _ _)).obj C) :
    (pointLabels x V σ).obj (pointLabel x V σ W W') ⟶ C :=
  _ ◁ eqToHom (colourPullback_obj_of_comp (Category.assoc _ _ _).symm (V.obj W')).symm ≫
    insertValues x η

end Labels

end SatakeTheory.MainEquivalence

end
