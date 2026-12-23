import Canon.Lemmas.Supplements.HigherCat.HomotopyClasses
import Canon.Lemmas.Supplements.TheorySpaces.ReflectionSquare
import Canon.Lemmas.FurtherNotions.ReflectionComparison

/-!
# Restriction of equivariant maps along Borel homotopy classes

Equivariant maps compose with the Borel homotopy classes of maps of the source, up to homotopy. If
the right leg of a span `B ← C → P` is an equivalence, the span gives a class `P → B`, and the
homotopy pullback of the span is that of any map in the class of the restriction
`Map_{ℤ/2}(B, Y) → Map_{ℤ/2}(P, Y)`.

## Main definitions

* `Supplements.TheorySpaces.restrictClass Y u`: composition with the Borel class `u`.
* `Supplements.TheorySpaces.spanClass`: the class of a span whose right leg is an equivalence.

## Main statements

* `Supplements.TheorySpaces.exists_isWeakEquivalence_positivityPullback`: the pullback of a span
  is the homotopy pullback of the restriction along its class.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismProgram FurtherNotions.TheorySpaces

noncomputable section

namespace Supplements.TheorySpaces

section Classes

variable (Y : GSpectrum.{0} ℤˣ)

/-- The space of equivariant maps to `Y`, up to homotopy, as a functor of the source. -/
def mapsInto : GSpectrum.{0} ℤˣ ⥤ HoSSet.{0}ᵒᵖ where
  obj X := op ⟨equivariantMaps X Y⟩
  map f := (HoSSet.functor.map (equivariantMaps.map f (𝟙 Y))).op
  map_id X := congrArg Quiver.Hom.op
    ((congrArg HoSSet.functor.map (equivariantMaps.map_id X Y)).trans (HoSSet.functor.map_id _))
  map_comp f g := congrArg Quiver.Hom.op ((congrArg HoSSet.functor.map
    (equivariantMaps.map_comp_id Y g f)).trans (HoSSet.functor.map_comp _ _))

/-- Restriction along an equivalence is an equivalence. -/
theorem isInvertedBy_mapsInto : (GSpectrum.borelWeakEquivalences ℤˣ).IsInvertedBy (mapsInto Y) :=
  fun X X' f hf => by
    have := HoSSet.isIso_functor_map (isWeakEquivalence_equivariantMaps_map f (𝟙 Y) hf
      (MorphismProperty.id_mem _ _))
    exact inferInstanceAs (IsIso (HoSSet.functor.map (equivariantMaps.map f (𝟙 Y))).op)

/-- The space of equivariant maps to `Y` as a functor on the Borel homotopy category. -/
def hoMapsInto : GSpectrum.BorelHomotopyCategory.{0} ℤˣ ⥤ HoSSet.{0}ᵒᵖ :=
  Localization.Construction.lift (mapsInto Y) (isInvertedBy_mapsInto Y)

variable {X X' X'' : GSpectrum.{0} ℤˣ}

/-- Composition of the equivariant maps `X → Y` with a Borel homotopy class `X' → X`, up to
homotopy. -/
def restrictClass (u : GSpectrum.BorelHomotopyClasses X' X) :
    HomotopyClass (equivariantMaps X Y) (equivariantMaps X' Y) :=
  ((hoMapsInto Y).map u).unop

/-- On the class of a map it is the restriction along the map. -/
theorem restrictClass_map (f : X' ⟶ X) :
    restrictClass Y ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f) =
      HomotopyClass.mk (equivariantMaps.map f (𝟙 Y)) := by
  have h : (hoMapsInto Y).map ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f) = (mapsInto Y).map f :=
    (Category.id_comp _).trans rfl
  exact congrArg Quiver.Hom.unop h

/-- Restriction along a composite is the composite of the restrictions. -/
theorem restrictClass_comp (u : GSpectrum.BorelHomotopyClasses X'' X')
    (v : GSpectrum.BorelHomotopyClasses X' X) :
    restrictClass Y (u ≫ v) = HoSSet.comp (restrictClass Y v) (restrictClass Y u) :=
  congrArg Quiver.Hom.unop ((hoMapsInto Y).map_comp u v)

/-- Composition with a map of the targets commutes with restriction along a Borel class. -/
theorem restrictClass_comp_mk {Y Y' : GSpectrum.{0} ℤˣ} (h : Y ⟶ Y')
    (u : GSpectrum.BorelHomotopyClasses X' X) :
    HoSSet.comp (restrictClass Y u) (HomotopyClass.mk (equivariantMaps.map (𝟙 X') h)) =
      HoSSet.comp (HomotopyClass.mk (equivariantMaps.map (𝟙 X) h)) (restrictClass Y' u) := by
  let τ : GSpectrum.toBorelHomotopyCategory ℤˣ ⋙ hoMapsInto Y' ⟶
      GSpectrum.toBorelHomotopyCategory ℤˣ ⋙ hoMapsInto Y :=
    { app := fun X => (HoSSet.functor.map (equivariantMaps.map (𝟙 X) h)).op
      naturality := fun X X' f => congrArg Quiver.Hom.op
        ((congrArg (HoSSet.comp (HomotopyClass.mk (equivariantMaps.map (𝟙 X') h)))
          (restrictClass_map Y' f)).trans
            ((congrArg HomotopyClass.mk (equivariantMaps.map_comm f h)).trans
              (congrArg (HoSSet.comp · (HomotopyClass.mk (equivariantMaps.map (𝟙 X) h)))
                (restrictClass_map Y f).symm))) }
  have k := (Localization.Construction.natTransExtension τ).naturality u
  rw [Localization.Construction.natTransExtension_app,
    Localization.Construction.natTransExtension_app,
    Localization.Construction.NatTransExtension.app_eq,
    Localization.Construction.NatTransExtension.app_eq] at k
  exact (congrArg Quiver.Hom.unop k).symm

end Classes

variable (D : PositivitySpan (GSpectrum.trivial ℤˣ)) {P : SequentialSpectrum.{0}}
  (w : P ⟶ D.positive) (A : SequentialSpectrum.{0})

/-- The class `P → D.bulk` of a span whose right leg is an equivalence. -/
def spanClass (hD : GSpectrum.borelWeakEquivalences ℤˣ D.proj) :
    GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj P) D.bulk :=
  (GSpectrum.toBorelHomotopyCategory ℤˣ).map ((GSpectrum.trivial ℤˣ).map w) ≫
    (Localization.Construction.wIso D.proj hD).inv ≫
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map D.incl

/-- A square `b ≫ i = s ≫ p` with `p` split by `q` gives `s` as a composite. -/
theorem comp_eq_comp_of_square {C : Type*} [Category C] {K X Y Z V : C} {b : K ⟶ X} {i : X ⟶ Z}
    {s : K ⟶ Y} {p : Y ⟶ Z} {q : Z ⟶ Y} (h : b ≫ i = s ≫ p) (e : p ≫ q = 𝟙 Y) (r : Y ⟶ V) :
    s ≫ r = b ≫ (i ≫ q) ≫ r := by
  rw [Category.assoc, reassoc_of% h, reassoc_of% e]

/-- The Hermitian theory of a theory on the bulk is its restriction along the class of the span,
read as a family. -/
theorem mk_toHermitian (hD : GSpectrum.borelWeakEquivalences ℤˣ D.proj) :
    HomotopyClass.mk (bulkHermitian.toHermitian D w A) =
      HoSSet.comp (HomotopyClass.mk (bulkHermitian.toBulk D A))
        (HoSSet.comp (restrictClass (barStarTwist A) (spanClass D w hD))
          (HomotopyClass.mk (hermitianFamily P A))) := by
  let Y := familyTarget A
  let e := Localization.Construction.wIso D.proj hD
  have h₁ : restrictClass Y (spanClass D w hD) = HoSSet.comp (HoSSet.comp
      (HomotopyClass.mk (equivariantMaps.map D.incl (𝟙 Y))) (restrictClass Y e.inv))
        (HomotopyClass.mk (equivariantMaps.map ((GSpectrum.trivial ℤˣ).map w) (𝟙 Y))) :=
    (restrictClass_comp Y _ _).trans (congrArg₂ HoSSet.comp ((restrictClass_comp Y _ _).trans
      (congrArg (HoSSet.comp · _) (restrictClass_map Y D.incl))) (restrictClass_map Y _))
  have h₂ : HoSSet.comp (HomotopyClass.mk (equivariantMaps.map D.proj (𝟙 Y)))
      (restrictClass Y e.inv) = HomotopyClass.mk (𝟙 _) :=
    (congrArg (HoSSet.comp · _) (restrictClass_map Y D.proj).symm).trans
      ((restrictClass_comp Y e.inv e.hom).symm.trans ((congrArg (restrictClass Y)
        e.inv_hom_id).trans (congrArg Quiver.Hom.unop ((hoMapsInto Y).map_id _))))
  have h₃ : HoSSet.comp (HomotopyClass.mk (bulkHermitian.toBulk D A ≫
      equivariantMaps.map (𝟙 _) (familyEval A)))
        (HomotopyClass.mk (equivariantMaps.map D.incl (𝟙 Y))) =
      HoSSet.comp (HomotopyClass.mk (hoPullback.snd (equivariantMaps.map D.incl (familyEval A))
        (equivariantMaps.map D.proj (𝟙 Y))))
          (HomotopyClass.mk (equivariantMaps.map D.proj (𝟙 Y))) :=
    (congrArg HomotopyClass.mk ((Category.assoc _ _ _).trans
      (congrArg (bulkHermitian.toBulk D A ≫ ·) ((equivariantMaps.map_comp _ _ _ _).symm.trans
        (congrArg₂ equivariantMaps.map (Category.comp_id _) (Category.comp_id _)))))).trans
          (mk_hoPullback_fst_comp _ _)
  rw [hermitianFamily, restrictClass_comp_mk, h₁]
  have h₄ := comp_eq_comp_of_square (C := HoSSet.{0}) (K := ⟨bulkHermitian D A⟩)
    (X := ⟨equivariantMaps D.bulk Y⟩)
    (Y := ⟨equivariantMaps ((GSpectrum.trivial ℤˣ).obj D.positive) Y⟩)
    (Z := ⟨equivariantMaps D.boundary Y⟩)
    (V := ⟨equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) Y⟩) h₃ h₂
    (HomotopyClass.mk (equivariantMaps.map ((GSpectrum.trivial ℤˣ).map w) (𝟙 Y)))
  exact h₄.trans (Category.assoc (obj := HoSSet.{0}) (W := ⟨bulkHermitian D A⟩)
    (X := ⟨equivariantMaps D.bulk (barStarTwist A)⟩) (Y := ⟨equivariantMaps D.bulk Y⟩)
    (Z := ⟨equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) Y⟩)
    (HomotopyClass.mk (bulkHermitian.toBulk D A))
    (HomotopyClass.mk (equivariantMaps.map (𝟙 D.bulk) (familyEval A))) _)

/-- **The pullback of a span is the homotopy pullback of the restriction to Hermitian theories**: of
any map in the class of the restriction along the span, with the Hermitian theories read as
families. -/
theorem exists_isWeakEquivalence_positivityPullback (hD : GSpectrum.borelWeakEquivalences ℤˣ D.proj)
    (hw : SequentialSpectrum.weakEquivalences w)
    {f : equivariantMaps D.bulk (barStarTwist A) ⟶
      equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (barStarTwist A)}
    (hf : HomotopyClass.mk f = restrictClass (barStarTwist A) (spanClass D w hD)) :
    ∃ φ : positivityPullback D A ⟶
        hoPullback (f ≫ hermitianFamily P A) (positiveMaps.toFamily P A), IsWeakEquivalence φ ∧
      HomotopyClass.mk (φ ≫ hoPullback.fst _ _) = HomotopyClass.mk (hoPullback.fst _ _) ∧
      HomotopyClass.mk (φ ≫ hoPullback.snd _ _) =
        HomotopyClass.mk (hoPullback.snd _ _ ≫ positiveMaps.restrict w A) := by
  have h : HomotopyClass.mk (bulkHermitian.toHermitian D w A) =
      HomotopyClass.mk (bulkHermitian.toBulk D A ≫ f ≫ hermitianFamily P A) := by
    rw [mk_toHermitian D w A hD, ← hf]
    rfl
  obtain ⟨φ, hφ, h₁, h₂⟩ := samePullback_of_mk_eq h (positiveMaps.toFamily P A)
  let ψ := hoPullback.map (f := bulkHermitian.toBulk D A ≫ f ≫ hermitianFamily P A)
    (g := positiveMaps.toFamily P A) (f' := f ≫ hermitianFamily P A)
    (g' := positiveMaps.toFamily P A) (bulkHermitian.toBulk D A) (𝟙 _) (𝟙 _)
    (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hψ : IsWeakEquivalence ψ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_toBulk D A hD) (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _
  refine ⟨toHermitianSquare D w A ≫ φ ≫ ψ,
    (isWeakEquivalence_toHermitianSquare D w A hw).comp (hφ.comp hψ), ?_, ?_⟩
  · rw [← toHermitianSquare_toBulk D w A, Category.assoc, Category.assoc, hoPullback.map_fst,
      ← Category.assoc φ]
    exact HomotopyClass.mk_comp_congr_right _ (HomotopyClass.mk_comp_congr_left h₁ _)
  · rw [← toHermitianSquare_snd D w A, Category.assoc, Category.assoc, hoPullback.map_snd,
      Category.comp_id]
    exact HomotopyClass.mk_comp_congr_right _ h₂

end Supplements.TheorySpaces
