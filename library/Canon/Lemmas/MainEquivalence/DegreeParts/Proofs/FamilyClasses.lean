import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourClasses
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SymmetricParts
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictedUnits
import Canon.Lemmas.MainEquivalence.LinearFunctions.FunctionClasses

/-!
# Classes of functions on families of prestacks

Let `f : Y' ⟶ Y` be a map of prestacks.  Arrows `f^* c ⟶ O` for sheaves `c` on `Y`, up to
isomorphisms of `c`, are the classes of functions for the monoidal functor `f^*`.  They multiply,
and pull back in commuting squares.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.

## Main definitions

* `MainEquivalence.sheafUnitIso`: the structure sheaf as the unit of the tensor product.
* `MainEquivalence.familyClass w`: the class of an arrow `w : f^* c ⟶ O`.
* `MainEquivalence.pullFamilyClass`: pullbacks of classes in a commuting square.

## Main results

* `MainEquivalence.familyClass_eq_iff`: equality of classes.
* `MainEquivalence.pullFamilyClass_familyClass`: the class of a pullback.
* `MainEquivalence.pullFamilyClass_pullFamilyClass`: pullbacks compose.
-/

universe v v' w w' u

open CategoryTheory Opposite MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y' Y Y₀' Y₀ : Prestack k}

/-- The structure sheaf as the unit of the tensor product. -/
def sheafUnitIso (Y : Prestack k) :
    (toSheafColours Y).obj (Tori.unitSheaf Y) ≅ 𝟙_ (sheafColours Y) :=
  have := quasicategory_dgAlgebra k
  (RankOne.colourUnit (isCoCartesianFamily_moduleFamilyProj k) Y).symm

/-- Trivialisations of an object in a triangle of monoidal functors. -/
theorem map_trivialisation {P A B : Type v} [Category.{v'} P] [Category.{v'} A] [Category.{v'} B]
    [MonoidalCategory P] [MonoidalCategory A] [MonoidalCategory B] {F : P ⥤ A} [F.Monoidal]
    {F' : P ⥤ B} [F'.Monoidal] {G : A ⥤ B} [G.Monoidal] (κ : F' ≅ F ⋙ G)
    [NatTrans.IsMonoidal κ.hom] {U : P} (hκ : ∃ h, κ.hom.app U = eqToHom h) (u : U ⟶ 𝟙_ P) {a : A}
    {b : B} (p : a = F.obj U) (q : b = F'.obj U) (r : G.obj a = b) :
    G.map (eqToHom p ≫ F.map u ≫ η F) ≫ η G = eqToHom r ≫ eqToHom q ≫ F'.map u ≫ η F' := by
  subst p q
  obtain ⟨h, hκ⟩ := hκ
  have hn := κ.hom.naturality u
  have hu : κ.hom.app (𝟙_ _) ≫ G.map (η F) ≫ η G = η F' := by
    have hu := NatTrans.IsMonoidal.unit (τ := κ.hom)
    rw [← cancel_epi (ε F'), reassoc_of% hu]
    simp [← Functor.map_comp_assoc]
  rw [← hu, reassoc_of% hn, hκ]
  simp

/-- The structure sheaf is trivialised by pullback from the point. -/
theorem sheafUnitIso_hom (Y : Prestack k) : ∃ h, (sheafUnitIso Y).hom = eqToHom h ≫
    (colourPullback (toPoint Y)).map (have := quasicategory_dgAlgebra k
      RankOne.colourUnitPoint (isCoCartesianFamily_moduleFamilyProj k)).hom ≫
      η (colourPullback (toPoint Y)) := by
  have := quasicategory_dgAlgebra k
  refine ⟨((congrArg (toSheafColours Y).obj (sheafPullback_unitSheaf (toPoint Y)).symm).trans
    (colourPullback_toSheafColours_obj (toPoint Y) _).symm), ?_⟩
  rw [sheafUnitIso, RankOne.colourUnit]
  simp
  rfl

/-- Pullbacks of the trivialisation of the structure sheaf. -/
theorem sheafUnitIso_pullback (t : Y₀ ⟶ Y) :
    (colourPullback t).map (sheafUnitIso Y).hom ≫ η (colourPullback t) =
      eqToHom ((colourPullback_toSheafColours_obj t _).trans (congrArg (toSheafColours Y₀).obj
        (sheafPullback_unitSheaf t))) ≫ (sheafUnitIso Y₀).hom := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨h, e⟩ := sheafUnitIso_hom Y
  obtain ⟨h₀, e₀⟩ := sheafUnitIso_hom Y₀
  rw [e, e₀]
  exact map_trivialisation
    (RankOne.pullbackColourMapOfEq hm (toPoint_ext (t ≫ toPoint Y) (toPoint Y₀)))
    (RankOne.exists_pullbackColourMapOfEq_app hm _ _) _ h h₀ _

/-- The class of a family of functions. -/
def familyClass {f : Y' ⟶ Y} {c : qcohHo.obj (op Y)}
    (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y') : FunctionClass (colourPullback f) :=
  functionClass (colourPullback f) (X := (toSheafColours Y).obj c)
    (eqToHom (colourPullback_toSheafColours_obj f c) ≫ (toSheafColours Y').map w ≫
      (sheafUnitIso Y').hom)

/-- The function of a family along a map of sheaves. -/
theorem map_comp_family {f : Y' ⟶ Y} {c c' : qcohHo.obj (op Y)} (x : c ⟶ c')
    (w : (sheafPullback f).obj c' ⟶ Tori.unitSheaf Y') :
    (colourPullback f).map ((toSheafColours Y).map x) ≫
        eqToHom (colourPullback_toSheafColours_obj f c') ≫ (toSheafColours Y').map w ≫
          (sheafUnitIso Y').hom =
      eqToHom (colourPullback_toSheafColours_obj f c) ≫
        (toSheafColours Y').map ((sheafPullback f).map x ≫ w) ≫ (sheafUnitIso Y').hom := by
  rw [colourPullback_toSheafColours_map, Functor.map_comp]
  simp

/-- Families of functions have one class exactly when they are isomorphic. -/
theorem familyClass_eq_iff {f : Y' ⟶ Y} {c c' : qcohHo.obj (op Y)}
    {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'}
    {w' : (sheafPullback f).obj c' ⟶ Tori.unitSheaf Y'} :
    familyClass w = familyClass w' ↔ ∃ θ : c ≅ c', (sheafPullback f).map θ.hom ≫ w' = w := by
  have : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  have : (toSheafColours Y').IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  refine functionClass_eq_iff.trans ⟨fun ⟨i, hi⟩ => ⟨(toSheafColours Y).preimageIso i, ?_⟩,
    fun ⟨θ, hθ⟩ => ⟨(toSheafColours Y).mapIso θ, (map_comp_family θ.hom w').trans (by rw [hθ])⟩⟩
  refine (toSheafColours Y').map_injective ((cancel_mono (sheafUnitIso Y').hom).1
    ((cancel_epi (eqToHom (colourPullback_toSheafColours_obj f c))).1 ?_))
  exact (map_comp_family _ w').symm.trans ((congrArg (fun x => (colourPullback f).map x ≫ _)
    ((toSheafColours Y).map_preimage i.hom)).trans hi)

/-- Pullback of classes of functions. -/
def pullFamilyClass {f : Y' ⟶ Y} {t' : Y₀' ⟶ Y'} {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y}
    (sq : t' ≫ f = f₀ ≫ t) :
    FunctionClass (colourPullback f) →* FunctionClass (colourPullback f₀) :=
  have := (exists_colourPullback_square sq).choose_spec.1
  FunctionClass.map (exists_colourPullback_square sq).choose

/-- The class of the image of a trivialised arrow in a square of functors. -/
theorem functionClass_squareFunction_eq {𝓧 𝓧₀ 𝓨 𝓨₀ : Type w} [Category.{w'} 𝓧] [Category.{w'} 𝓧₀]
    [Category.{w'} 𝓨] [Category.{w'} 𝓨₀] {P : 𝓧 ⥤ 𝓨} {P₀ : 𝓧₀ ⥤ 𝓨₀} {R : 𝓧 ⥤ 𝓧₀} {T : 𝓨 ⥤ 𝓨₀}
    (eP : P ⋙ T = R ⋙ P₀) {A A₀ B B₀ : Type v} [Category.{v'} A] [Category.{v'} A₀]
    [Category.{v'} B] [Category.{v'} B₀] [MonoidalCategory B] [MonoidalCategory B₀] {F : A ⥤ B}
    {F₀ : A₀ ⥤ B₀} {S : A ⥤ A₀} {G : B ⥤ B₀} [G.Monoidal] (e : F ⋙ G ≅ S ⋙ F₀) {K : 𝓨 ⥤ B}
    {K₀ : 𝓨₀ ⥤ B₀} (h : ∀ M, G.obj (K.obj M) = K₀.obj (T.obj M))
    (h' : ∀ {M N} (x : M ⟶ N), G.map (K.map x) =
      eqToHom (h M) ≫ K₀.map (T.map x) ≫ eqToHom (h N).symm)
    {U : 𝓨} {U₀ : 𝓨₀} (hU : T.obj U = U₀) {u : K.obj U ⟶ 𝟙_ B} {u₀ : K₀.obj U₀ ⟶ 𝟙_ B₀}
    (hu : G.map u ≫ η G = eqToHom ((h U).trans (congrArg K₀.obj hU)) ≫ u₀) {c : 𝓧} (w : P.obj c ⟶ U)
    {b : A} (he : ∃ q, e.hom.app b = eqToHom q) (e₁ : F.obj b = K.obj (P.obj c)) {b₀ : A₀}
    (e₂ : S.obj b = b₀) (e₄ : F₀.obj b₀ = K₀.obj (P₀.obj (R.obj c))) :
    functionClass F₀ (squareFunction e (eqToHom e₁ ≫ K.map w ≫ u)) =
      functionClass F₀ (eqToHom e₄ ≫ K₀.map (squareArrow eP hU w) ≫ u₀) := by
  subst e₂ hU
  obtain ⟨q, hq⟩ := exists_inv_app_eq_eqToHom e he
  refine congrArg (functionClass F₀) ?_
  simp [squareFunction, squareArrow_eq, hq, h', hu, eqToHom_map]

/-- **The class of a pullback** of a family of functions. -/
theorem pullFamilyClass_familyClass {f : Y' ⟶ Y} {t' : Y₀' ⟶ Y'} {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y}
    (sq : t' ≫ f = f₀ ≫ t) {c : qcohHo.obj (op Y)}
    (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y') :
    pullFamilyClass sq (familyClass w) = familyClass (pullFunctions sq w) := by
  rw [pullFunctions_eq]
  exact functionClass_squareFunction_eq (sheafPullback_square sq)
    (exists_colourPullback_square sq).choose (colourPullback_toSheafColours_obj t')
    (colourPullback_toSheafColours_map t') (sheafPullback_unitSheaf t') (sheafUnitIso_pullback t') w
    ⟨_, (exists_colourPullback_square sq).choose_spec.2 _⟩ (colourPullback_toSheafColours_obj f c)
    (colourPullback_toSheafColours_obj t c) (colourPullback_toSheafColours_obj f₀ _)

/-- All classes are classes of families of functions. -/
theorem exists_familyClass_eq {f : Y' ⟶ Y} (a : FunctionClass (colourPullback f)) :
    ∃ (c : qcohHo.obj (op Y)) (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'),
      familyClass w = a := by
  have : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  have : (toSheafColours Y').IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  obtain ⟨⟨A, a⟩, rfl⟩ := Quotient.exists_rep a
  let i := (toSheafColours Y).objObjPreimageIso A
  obtain ⟨w, hw⟩ := (toSheafColours Y').map_surjective
    (eqToHom (colourPullback_toSheafColours_obj f _).symm ≫ (colourPullback f).map i.hom ≫ a ≫
      (sheafUnitIso Y').inv)
  refine ⟨_, w, functionClass_eq_iff.2 ⟨i, ?_⟩⟩
  rw [hw]
  simp

/-- The class of the sheaf of a pullback. -/
theorem object_pullFamilyClass {f : Y' ⟶ Y} {t' : Y₀' ⟶ Y'} {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y}
    (sq : t' ≫ f = f₀ ≫ t) (a : FunctionClass (colourPullback f)) :
    FunctionClass.object _ (pullFamilyClass sq a) =
      pullbackClass t (FunctionClass.object _ a : SheafClasses Y) := by
  obtain ⟨⟨A, a⟩, rfl⟩ := Quotient.exists_rep a
  exact toSkeleton_colourPullback t A

/-- Pullback along a composite is a composite of monoidal functors. -/
theorem exists_colourPullback_of_comp {t₁ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y} {t₂ : Y₀' ⟶ Y}
    (h : t₁ ≫ t = t₂) : ∃ ν : colourPullback t ⋙ colourPullback t₁ ≅ colourPullback t₂,
      NatTrans.IsMonoidal ν.hom ∧ ∀ C, ∃ p, ν.hom.app C = eqToHom p := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact ⟨(RankOne.pullbackColourMapOfEq hm h).symm,
    inferInstanceAs (NatTrans.IsMonoidal (RankOne.pullbackColourMapOfEq hm h).inv),
    fun C => exists_inv_app_eq_eqToHom _ (RankOne.exists_pullbackColourMapOfEq_app hm h C)⟩

/-- **Pullbacks of classes of functions** compose. -/
theorem pullFamilyClass_pullFamilyClass {Y₁' Y₁ : Prestack k} {f : Y' ⟶ Y} {t' : Y₀' ⟶ Y'}
    {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y} {t₁' : Y₁' ⟶ Y₀'} {f₁ : Y₁' ⟶ Y₁} {t₁ : Y₁ ⟶ Y₀}
    (sq : t' ≫ f = f₀ ≫ t) (sq₁ : t₁' ≫ f₀ = f₁ ≫ t₁) {t₂' : Y₁' ⟶ Y'} {t₂ : Y₁ ⟶ Y}
    (h : t₁ ≫ t = t₂) (h' : t₁' ≫ t' = t₂') (sq₂ : t₂' ≫ f = f₁ ≫ t₂)
    (a : FunctionClass (colourPullback f)) :
    pullFamilyClass sq₁ (pullFamilyClass sq a) = pullFamilyClass sq₂ a := by
  have hq {A A' B B' : Prestack k} {φ : A ⟶ B} {ψ : B ⟶ B'} {φ' : A ⟶ A'} {ψ' : A' ⟶ B'}
      (w : φ ≫ ψ = φ' ≫ ψ') (C : sheafColours B') :
      ∃ p, (exists_colourPullback_square w).choose.hom.app C = eqToHom p :=
    ⟨_, (exists_colourPullback_square w).choose_spec.2 C⟩
  obtain ⟨⟨A, a⟩, rfl⟩ := Quotient.exists_rep a
  obtain ⟨κ, -, hκ⟩ := exists_colourPullback_of_comp h
  obtain ⟨ν, hν, hν'⟩ := exists_colourPullback_of_comp h'
  exact functionClass_squareFunction_squareFunction _ _ _ κ ν a (hq sq A) (hq sq₁ _) (hq sq₂ A)
    (hκ A) (hν' _)

end MainEquivalence

end
