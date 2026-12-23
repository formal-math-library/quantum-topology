import Canon.Lemmas.CategoryTheory.FiberedCategory.BaseChange
import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.CommonLabels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledSpreads

/-!
# Colours read as tuples of sheaves

Let the objects over colours with labels be read as tuples of sheaves on the space of tuples of
points with these labels, covariantly in the labels, such that a sheaf is a colour whose reading it
is.  Then the maps from an object to the colour of a sheaf are the operations from its reading to
the sheaf.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SheafReading`: the readings.
* `SatakeTheory.CoarseFunctor.SheafReading.existsUnique_hom`: the maps to the colour of a sheaf.
-/

universe v u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

/-- The Hecke colour with one cluster and its own labels. -/
@[simps]
def CommonLabels.whole (n : ℕ) : CommonLabels.{u + 1} (Fin (n + 1)) where
  colours := wholeObj n
  cluster _ _ _ := trivial
  mark _ i := i

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k)) (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

/-- The tuples of sheaves on the space of tuples of points with given labels. -/
abbrev sheafTuples (n : ℕ) :=
  homotopyIndex (qcohMonoidal hm (spreadPrestack X W (Labels.{u} n))).proj

/-- Pullback of tuples of sheaves along a map of labels. -/
def sheafTuples.relabel {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    OperatorMap (sheafTuples hm X W m) (sheafTuples hm X W n) :=
  ofSymMon (C := qcohMonoidal hm (spreadPrestack X W (Labels.{u} m)))
    (D := qcohMonoidal hm (spreadPrestack X W (Labels.{u} n)))
    (isSymMonFunctor_pullback hm (spreadDiagonal X W fun i => ⟨φ i.down⟩))

variable {𝒳 : Type*} [Category* 𝒳] (P : 𝒳 ⥤ FactorisationOperad.{u + 1}) {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] (O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1})

variable {P} in
/-- The functor of a map of labels. -/
abbrev relabelObjects {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    BaseChange (CommonLabels.forget (Fin (m + 1))) P ⥤
      BaseChange (CommonLabels.forget (Fin (n + 1))) P :=
  BaseChange.lift _ P (BaseChange.toBase _ _ ⋙ CommonLabels.relabel φ)
    (BaseChange.toTotal (CommonLabels.forget _) P) fun f => f.isHomLift

/-- The objects of `𝒳` with `n + 1` labels are read as tuples of sheaves on the space of tuples of
points with these labels. -/
structure SheafReading where
  exists_lift {S T : FactorisationOperad.{u + 1}} (f : S ⟶ T) {a : 𝒳} (_ : P.obj a = S) :
    ∃ (b : 𝒳) (φ : a ⟶ b), P.IsStronglyCocartesian f φ
  /-- The reading. -/
  read (n : ℕ) : BaseChange (CommonLabels.forget (Fin (n + 1))) P ⥤ 𝒞 n
  read_comp (n : ℕ) : read n ⋙ O n = BaseChange.toBase _ _ ⋙ CommonLabels.forget _ ⋙
    FactorisationOperad.toFinPtd
  isUniversalArrow_read {n : ℕ} {x y : BaseChange (CommonLabels.forget (Fin (n + 1))) P} (f : x ⟶ y)
    (_ : P.IsStronglyCocartesian ((CommonLabels.forget _).map f.base) f.total) :
    IsUniversalArrow (O n) ((read n).map f)
  /-- The pullback of tuples along a map of labels. -/
  pull {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) : OperatorMap (O m) (O n)
  relabel_read {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    relabelObjects φ ⋙ read n = read m ⋙ (pull φ).functor
  isOperatorCategory (n : ℕ) : IsOperatorCategory (O n)
  /-- Tuples of sheaves. -/
  sheaf (n : ℕ) : OperatorMap (sheafTuples hm X W n) (O n)
  sheaf_pull {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) : (sheaf m).functor ⋙ (pull φ).functor =
    (sheafTuples.relabel hm X W φ).functor ⋙ (sheaf n).functor
  bijective_sheaf {n : ℕ} {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} :
    Function.Bijective fun f : A ⟶ B => (colourFunctor (isOperatorCategory_homotopyIndex _)
      (isOperatorCategory n) (sheaf n)).map f
  /-- The colour of a sheaf. -/
  colour (n : ℕ) : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)) ⥤ 𝒳
  isHomLift_colour {n : ℕ} {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} (f : A ⟶ B) :
    P.IsHomLift (𝟙 (wholeObj.{u} n)) ((colour n).map f)
  colour_read (n : ℕ) : BaseChange.lift (CommonLabels.forget _) P
      ((Functor.const _).obj (CommonLabels.whole n)) (colour n) isHomLift_colour ⋙ read n =
    Functor.Fiber.fiberInclusion ⋙ (sheaf n).functor
  existsUnique {n : ℕ} {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
    {φ : (colour n).obj A ⟶ (colour n).obj B} (_ : P.IsHomLift (𝟙 (wholeObj.{u} n)) φ) :
    ∃! f, (colour n).map f = φ
  exists_iso {n : ℕ} {T : 𝒳} (_ : P.obj T = wholeObj.{u} n) :
    ∃ A, ∃ i : T ≅ (colour n).obj A, P.IsHomLift (𝟙 (wholeObj.{u} n)) i.hom

namespace SheafReading

variable {hm X W P O} (R : SheafReading hm X W P O) {n : ℕ}

/-- The colour of a sheaf with its labels. -/
abbrev point (n : ℕ) : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)) ⥤
    BaseChange (CommonLabels.forget (Fin (n + 1))) P :=
  BaseChange.lift _ P ((Functor.const _).obj (CommonLabels.whole n)) (R.colour n) R.isHomLift_colour

/-- Its reading is the sheaf. -/
theorem read_point (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
    (R.read n).obj ((R.point n).obj A) = (R.sheaf n).functor.obj A.1 :=
  Functor.congr_obj (R.colour_read n) A

/-- Its reading on maps. -/
theorem read_map_point {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} (f : A ⟶ B) :
    (R.read n).map ((R.point n).map f) = eqToHom (R.read_point A) ≫
      (R.sheaf n).functor.map f.1 ≫ eqToHom (R.read_point B).symm :=
  Functor.congr_hom (R.colour_read n) f

variable {x y : BaseChange (CommonLabels.forget (Fin (n + 1))) P}

/-- Readings of maps keep the positions. -/
theorem isHomLift_read (f : x ⟶ y) :
    (O n).IsHomLift (FactorisationOperad.toFinPtd.map f.base.1) ((R.read n).map f) :=
  IsHomLift.of_fac' _ _ _ (Functor.congr_obj (R.read_comp n) x)
    (Functor.congr_obj (R.read_comp n) y) (Functor.congr_hom (R.read_comp n) f)

/-- Readings of cocartesian maps are cocartesian. -/
theorem isStronglyCocartesian_read {f : x ⟶ y} (hf : P.IsStronglyCocartesian f.base.1 f.total) :
    (O n).IsStronglyCocartesian (FactorisationOperad.toFinPtd.map f.base.1) ((R.read n).map f) :=
  (R.isUniversalArrow_read f hf).isStronglyCocartesian (R.isHomLift_read f)

variable {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}

/-- There is a cocartesian map to the colour of a sheaf. -/
theorem exists_isStronglyCocartesian (f : x.base ⟶ CommonLabels.whole n) :
    ∃ (A : _) (φ : x ⟶ (R.point n).obj A), φ.base = f ∧ P.IsStronglyCocartesian f.1 φ.total := by
  obtain ⟨b, φ, hφ⟩ := R.exists_lift f.1 x.obj_total
  have := hφ.toIsHomLift
  have hb : P.obj b = (CommonLabels.whole n).colours := IsHomLift.codomain_eq P f.1 φ
  obtain ⟨A, i, hi⟩ := R.exists_iso hb
  have h := hφ.comp_right_id
    (Functor.IsStronglyCocartesian.of_isIso P (𝟙 (wholeObj.{u} n)) i.hom)
  exact ⟨A, ⟨f, φ ≫ i.hom, h.toIsHomLift⟩, rfl, h⟩

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- Lifts do not see identifications of their ends. -/
private theorem isHomLift_conj {𝒮 𝒯 : Type*} [Category* 𝒮] [Category* 𝒯] {p : 𝒯 ⥤ 𝒮} {S T : 𝒮}
    {f : S ⟶ T} {a b c d : 𝒯} (h : b = a) (h' : c = d) {g : a ⟶ c} (hg : p.IsHomLift f g) :
    p.IsHomLift f (eqToHom h ≫ g ≫ eqToHom h') :=
  inferInstance

/-- The operations between two sheaves over the identity are the maps. -/
theorem existsUnique_map {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
    {g : (R.read n).obj ((R.point n).obj A) ⟶ (R.read n).obj ((R.point n).obj B)}
    (hg : (O n).IsHomLift (𝟙 (FinPtd.of 1)) g) :
    ∃! a : A ⟶ B, (R.read n).map ((R.point n).map a) = g := by
  obtain ⟨a, ha, hu⟩ := R.bijective_sheaf.existsUnique (⟨eqToHom (R.read_point A).symm ≫ g ≫
    eqToHom (R.read_point B), isHomLift_conj _ _ hg⟩ :
      (colourFunctor (isOperatorCategory_homotopyIndex _) (R.isOperatorCategory n)
        (R.sheaf n)).obj A ⟶ (colourFunctor _ _ (R.sheaf n)).obj B)
  have key (a : A ⟶ B) : (R.read n).map ((R.point n).map a) = g ↔ (R.sheaf n).functor.map a.1 =
      eqToHom (R.read_point A).symm ≫ g ≫ eqToHom (R.read_point B) := by
    rw [read_map_point]
    exact ⟨fun h => h ▸ (by simp), fun h => h ▸ (by simp)⟩
  exact ⟨a, (key a).2 (congrArg Subtype.val ha), fun a' h => hu a' (Subtype.ext ((key a').1 h))⟩

/-- **The maps to the colour of a sheaf** are the operations to the sheaf. -/
theorem existsUnique_hom (f : x.base ⟶ CommonLabels.whole n)
    {g : (R.read n).obj x ⟶ (R.read n).obj ((R.point n).obj A)}
    (hg : (O n).IsHomLift (FactorisationOperad.toFinPtd.map f.1) g) :
    ∃! φ : x ⟶ (R.point n).obj A, φ.base = f ∧ (R.read n).map φ = g := by
  obtain ⟨A', U, rfl, hU⟩ := R.exists_isStronglyCocartesian f
  obtain ⟨χ, ⟨hχ, e⟩, huχ⟩ := (R.isStronglyCocartesian_read hU).existsUnique_comp
    (Category.comp_id (FactorisationOperad.toFinPtd.map U.base.1)) hg
  obtain ⟨a, rfl, ha⟩ := R.existsUnique_map hχ
  refine ⟨U ≫ (R.point n).map a, ⟨Category.comp_id _, ((R.read n).map_comp _ _).trans e⟩, ?_⟩
  rintro φ ⟨hb, hφ⟩
  have hh := φ.isHomLift
  rw [hb] at hh
  obtain ⟨c, ⟨hc, ec⟩, -⟩ := hU.existsUnique_comp (Category.comp_id U.base.1) hh
  obtain ⟨a', rfl, -⟩ := R.existsUnique hc
  have e' : φ = U ≫ (R.point n).map a' :=
    BaseChange.Hom.ext (hb.trans (Category.comp_id _).symm) ec.symm
  subst e'
  rw [ha a' (huχ _
    ⟨R.isHomLift_read ((R.point n).map a'), ((R.read n).map_comp _ _).symm.trans hφ⟩)]

/-- **A map to the colour of a sheaf is cocartesian** if its reading is. -/
theorem isStronglyCocartesian_of_read {φ : x ⟶ (R.point n).obj A}
    (h : IsUniversalArrow (O n) ((R.read n).map φ)) :
    P.IsStronglyCocartesian φ.base.1 φ.total := by
  obtain ⟨A', U, hb, hU⟩ := R.exists_isStronglyCocartesian φ.base
  obtain ⟨c, ⟨hc, ec⟩, -⟩ := hU.existsUnique_comp (Category.comp_id φ.base.1) φ.isHomLift
  obtain ⟨a, rfl, -⟩ := R.existsUnique hc
  have e : U ≫ (R.point n).map a = φ :=
    BaseChange.Hom.ext ((Category.comp_id _).trans hb) ec
  have hU' := R.isStronglyCocartesian_read (f := U) (hb ▸ hU)
  have h' := h.isStronglyCocartesian (R.isHomLift_read φ)
  have ha := hU'.of_comp_of_eq (Category.comp_id _) (R.isHomLift_read ((R.point n).map a))
    (hb ▸ h') (((R.read n).map_comp _ _).symm.trans (congrArg (R.read n).map e))
  have ha₀ : (O n).IsStronglyCocartesian (𝟙 (FinPtd.of 1)) ((R.read n).map ((R.point n).map a)) :=
    ha
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso (O n) (𝟙 (FinPtd.of 1))
    ((R.read n).map ((R.point n).map a))
  obtain ⟨a', ha', -⟩ := R.existsUnique_map (g := inv ((R.read n).map ((R.point n).map a)))
    (IsHomLift.lift_id_inv_isIso (O n) _ _)
  have key {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} {u : B ⟶ B}
      (hu : (R.read n).map ((R.point n).map u) = 𝟙 _) : u = 𝟙 B :=
    (R.existsUnique_map (R.isHomLift_read ((R.point n).map (𝟙 B)))).unique
      (hu.trans (by simp)) rfl
  have : IsIso a := ⟨a', key (by simp [ha']), key (by simp [ha'])⟩
  have h₁ : P.IsHomLift (𝟙 (wholeObj.{u} n)) ((R.colour n).map a) := hc
  exact ec ▸ hU.comp_right_id (.of_isIso P (𝟙 (wholeObj.{u} n)) ((R.colour n).map a))

end SheafReading

end SatakeTheory.CoarseFunctor

end
