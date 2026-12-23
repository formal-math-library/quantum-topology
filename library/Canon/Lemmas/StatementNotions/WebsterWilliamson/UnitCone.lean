import Canon.Lemmas.MicrolocalSheaf.Derived.BaseChange
import Canon.Lemmas.MicrolocalSheaf.Derived.FibreProjection
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Cones of units

For a map `q : Z ⟶ Y` and an object `F` of the bounded below derived category of sheaves on `Y`,
the cone of the unit `F ⟶ Rq_* q^* F` measures the reduced cohomology of the fibres of `q`. It is
compatible with base change: the base change morphism turns the inverse image of the unit of `q`
into the unit of the map pulled back.

## Main definitions

* `IsConeOf f C`: the object `C` is a cone of `f`.

## Main results

* `map_unit_comp_baseChange`: base change and units.
* `IsUnitCone.baseChange`: cones of units and base change.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology Pretriangulated TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Triangle

variable {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The object `C` completes the morphism `f` to a distinguished triangle. -/
def IsConeOf {A B : T} (f : A ⟶ B) (C : T) : Prop :=
  ∃ (a : B ⟶ C) (b : C ⟶ A⟦(1 : ℤ)⟧), Triangle.mk f a b ∈ distTriang T

theorem exists_isConeOf {A B : T} (f : A ⟶ B) : ∃ C, IsConeOf f C := by
  obtain ⟨C, a, b, h⟩ := distinguished_cocone_triangle f
  exact ⟨C, a, b, h⟩

/-- Morphisms that agree up to isomorphisms have isomorphic cones. -/
theorem IsConeOf.nonempty_iso {A B A' B' C C' : T} {f : A ⟶ B} {f' : A' ⟶ B'} (h : IsConeOf f C)
    (h' : IsConeOf f' C') (eA : A ≅ A') (eB : B ≅ B') (w : f ≫ eB.hom = eA.hom ≫ f') :
    Nonempty (C ≅ C') := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨a', b', h'⟩ := h'
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ h h' eA eB w)⟩

/-- Being a cone does not change under isomorphisms. -/
theorem IsConeOf.of_iso {A B A' B' C C' : T} {f : A ⟶ B} {f' : A' ⟶ B'} (h : IsConeOf f C)
    (eA : A ≅ A') (eB : B ≅ B') (w : f ≫ eB.hom = eA.hom ≫ f') (eC : C ≅ C') :
    IsConeOf f' C' := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨eB.inv ≫ a ≫ eC.hom, eC.inv ≫ b ≫ (shiftFunctor T (1 : ℤ)).map eA.hom,
    isomorphic_distinguished _ h _ ?_⟩
  have h₁ : f' ≫ eB.inv = eA.inv ≫ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, w]
  have h₂ : (eB.inv ≫ a ≫ eC.hom) ≫ eC.inv = eB.inv ≫ a := by simp
  have h₃ : (eC.inv ≫ b ≫ (shiftFunctor T (1 : ℤ)).map eA.hom) ≫
      (shiftFunctor T (1 : ℤ)).map eA.inv = eC.inv ≫ b := by
    simp [← Functor.map_comp]
  exact Triangle.isoMk _ _ eA.symm eB.symm eC.symm h₁ h₂ h₃

theorem IsConeOf.isZero_iff {A B C : T} {f : A ⟶ B} (h : IsConeOf f C) : IsZero C ↔ IsIso f := by
  obtain ⟨a, b, h⟩ := h
  exact Triangle.isZero₃_iff_isIso₁ _ h

/-- A triangulated functor preserves cones. -/
theorem IsConeOf.map {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : T ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] {A B C : T} {f : A ⟶ B} (h : IsConeOf f C) :
    IsConeOf (F.map f) (F.obj C) := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨_, _, F.map_distinguished _ h⟩

/-- If `f ≫ g` is invertible, a cone of `f` is a cone of `g` up to a shift. -/
theorem IsConeOf.of_isIso_comp [IsTriangulated T] {A B B' C : T} {f : A ⟶ B} {g : B ⟶ B'}
    (h : IsConeOf g C) [IsIso (f ≫ g)] : IsConeOf f (C⟦(-1 : ℤ)⟧) := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨C', a', b', h'⟩ := distinguished_cocone_triangle f
  obtain ⟨Z, c, d, hZ⟩ := distinguished_cocone_triangle (f ≫ g)
  have o := Triangulated.someOctahedron rfl h' h hZ
  have hz : IsZero Z := (Triangle.isZero₃_iff_isIso₁ _ hZ).2 ‹_›
  have : IsIso (b ≫ (shiftFunctor T (1 : ℤ)).map a') := (Triangle.isZero₂_iff_isIso₃ _ o.mem).1 hz
  have e : C' ≅ C⟦(-1 : ℤ)⟧ := ((shiftEquiv T (1 : ℤ)).unitIso.app C') ≪≫
    (shiftFunctor T (-1 : ℤ)).mapIso (asIso (b ≫ (shiftFunctor T (1 : ℤ)).map a')).symm
  exact IsConeOf.of_iso ⟨a', b', h'⟩ (Iso.refl _) (Iso.refl _) (by simp) e

end Triangle

variable {R : Type u} [Ring R] {Z Y Z' Y' : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

section BaseChange

variable (R) {q : Z ⟶ Y} {g : Y' ⟶ Y} {q' : Z' ⟶ Y'} {g' : Z' ⟶ Z} (w : q' ≫ g = g' ≫ q)

/-- Base change is the mate of the square of direct images. -/
theorem mateEquiv_symm_directImageSquareIso :
    (mateEquiv (directImageAdjunction R g') (directImageAdjunction R g)).symm
      (TwoSquare.mk _ _ _ _ (directImageSquareIso R w).hom) =
        TwoSquare.mk _ _ _ _ (baseChange R w) := by
  ext G
  simp [baseChange, baseChangeUnit, Adjunction.homEquiv_counit]

/-- The inverse images along the two sides of a square agree, conjugate to the direct images. -/
def conjugateSquareIso :
    inverseImagePlus R g ⋙ inverseImagePlus R q' ≅ inverseImagePlus R q ⋙ inverseImagePlus R g' :=
  (conjugateIsoEquiv ((directImageAdjunction R q).comp (directImageAdjunction R g'))
    ((directImageAdjunction R g).comp (directImageAdjunction R q'))).symm (directImageSquareIso R w)

/-- **Base change and units.** Base change turns the inverse image of the unit of `q` into the unit
of `q'`. -/
theorem map_unit_comp_baseChange (F : DPlus R Y) :
    (inverseImagePlus R g).map ((directImageAdjunction R q).unit.app F) ≫
        (baseChange R w).app ((inverseImagePlus R q).obj F) =
      (directImageAdjunction R q').unit.app ((inverseImagePlus R g).obj F) ≫
        (directImagePlus R q').map ((conjugateSquareIso R w).hom.app F) := by
  have h := unit_mateEquiv_symm (directImageAdjunction R q) (directImageAdjunction R q')
    (TwoSquare.mk _ _ _ _ (baseChange R w)) F
  rw [← mateEquiv_symm_directImageSquareIso, iterated_mateEquiv_conjugateEquiv_symm,
    mateEquiv_symm_directImageSquareIso] at h
  exact h

/-- The inverse images of an object along the two sides of a square agree. -/
def squareIso (M : DPlus R Y) :
    (inverseImagePlus R q').obj ((inverseImagePlus R g).obj M) ≅
      (inverseImagePlus R g').obj ((inverseImagePlus R q).obj M) :=
  (conjugateSquareIso R w).app M

/-- Base change for an inverse image. -/
def baseChangeIso (M : DPlus R Y) [IsIso ((baseChange R w).app ((inverseImagePlus R q).obj M))] :
    (inverseImagePlus R g).obj ((directImagePlus R q).obj ((inverseImagePlus R q).obj M)) ≅
      (directImagePlus R q').obj ((inverseImagePlus R q').obj ((inverseImagePlus R g).obj M)) :=
  asIso ((baseChange R w).app ((inverseImagePlus R q).obj M)) ≪≫
    (directImagePlus R q').mapIso (squareIso R w M).symm

/-- Base change and transposes of morphisms. -/
theorem map_homEquiv_comp_baseChangeIso {N M : DPlus R Y}
    [IsIso ((baseChange R w).app ((inverseImagePlus R q).obj M))]
    (e : (inverseImagePlus R q).obj N ⟶ (inverseImagePlus R q).obj M) :
    (inverseImagePlus R g).map ((directImageAdjunction R q).homEquiv N _ e) ≫
        (baseChangeIso R w M).hom =
      (directImageAdjunction R q').homEquiv _ _ ((squareIso R w N).hom ≫
        (inverseImagePlus R g').map e ≫ (squareIso R w M).inv) := by
  have h₁ := (baseChange R w).naturality e
  have h₂ := map_unit_comp_baseChange R w N
  dsimp at h₁ h₂
  simp only [baseChangeIso, Adjunction.homEquiv_unit, Functor.map_comp, Iso.trans_hom, asIso_hom,
    Category.assoc, reassoc_of% h₁, reassoc_of% h₂]
  rfl

/-- Base change turns the inverse image of a unit into a unit. -/
theorem map_unit_comp_baseChangeIso (M : DPlus R Y)
    [IsIso ((baseChange R w).app ((inverseImagePlus R q).obj M))] :
    (inverseImagePlus R g).map ((directImageAdjunction R q).unit.app M) ≫
        (baseChangeIso R w M).hom =
      (directImageAdjunction R q').unit.app ((inverseImagePlus R g).obj M) := by
  have h : (squareIso R w M).hom ≫ (inverseImagePlus R g').map (𝟙 _) ≫ (squareIso R w M).inv =
      𝟙 _ := by simp
  rw [← Adjunction.homEquiv_id]
  exact (map_homEquiv_comp_baseChangeIso R w (𝟙 ((inverseImagePlus R q).obj M))).trans
    ((congrArg _ h).trans (Adjunction.homEquiv_id _ _))

variable {R}

/-- **Base change** for a closed map `q` and a closed map `q'` whose fibres are compact and are
mapped bijectively onto those of `q`. -/
theorem isIso_baseChange_app_of_isClosedMap [T2Space Z] [T2Space Z'] (hq : IsClosedMap q)
    (hq' : IsClosedMap q') (hK : ∀ y', IsCompact (q' ⁻¹' {y'}))
    (hinj : ∀ y', Set.InjOn g' (q' ⁻¹' {y'}))
    (hsurj : ∀ y', Set.SurjOn g' (q' ⁻¹' {y'}) (q ⁻¹' {g y'})) (G : DPlus R Z) :
    IsIso ((baseChange R w).app G) := by
  refine isIso_baseChange_app w G isClosed_univ (fun n z hz ↦ (hz (Set.mem_univ z)).elim)
    (hq.comp isClosed_univ.isClosedMap_subtype_val)
    (hq'.comp (isClosed_univ.preimage g'.hom.continuous).isClosedMap_subtype_val) ?_ ?_ ?_
  · simpa using hK
  · simpa using hinj
  · simpa using hsurj

end BaseChange

/-- The object `C` is a cone of the unit of `q` at `F`. -/
abbrev IsUnitCone (q : Z ⟶ Y) (F C : DPlus R Y) : Prop :=
  IsConeOf ((directImageAdjunction R q).unit.app F) C

/-- A cone of a unit at an isomorphic object. -/
theorem IsUnitCone.of_iso {q : Z ⟶ Y} {F F' C C' : DPlus R Y} (h : IsUnitCone q F C) (e : F ≅ F')
    (eC : C ≅ C') : IsUnitCone q F' C' :=
  IsConeOf.of_iso h e ((inverseImagePlus R q ⋙ directImagePlus R q).mapIso e)
    ((directImageAdjunction R q).unit.naturality e.hom).symm eC

/-- The inverse image of a cone of a unit is a cone of the unit of the map pulled back, if base
change is invertible. -/
theorem IsUnitCone.baseChange {q : Z ⟶ Y} {g : Y' ⟶ Y} {q' : Z' ⟶ Y'} {g' : Z' ⟶ Z}
    {F C : DPlus R Y} (h : IsUnitCone q F C) (w : q' ≫ g = g' ≫ q)
    (hw : IsIso ((TopCat.Sheaf.Microlocal.baseChange R w).app ((inverseImagePlus R q).obj F))) :
    IsUnitCone q' ((inverseImagePlus R g).obj F) ((inverseImagePlus R g).obj C) :=
  IsConeOf.of_iso (IsConeOf.map (inverseImagePlus R g) h) (Iso.refl _) (baseChangeIso R w F)
    ((map_unit_comp_baseChangeIso R w F).trans (Category.id_comp _).symm) (Iso.refl _)

end StatementNotions.WebsterWilliamson
