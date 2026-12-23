import Canon.Lemmas.WeightDuality.CochainSections
import Canon.Lemmas.WeightDuality.DerivedValues

/-!
# Complexes of maps to injective objects

For a complex `I` that is bounded below and consists of injective objects, the complexes of
presheaves and of sheaves of the maps from `K` to `I` keep quasi-isomorphisms in `K`, which need not
be bounded.

## Main results

* `WeightDuality.quasiIso_mapsComplexMap_of_injective`: presheaves.
* `WeightDuality.quasiIso_map_of_injective`: sheaves.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex WebsterWilliamson

noncomputable section

namespace WeightDuality

variable {C : Type 1} [Category.{0} C] {A : Type*} [Category* A] [Abelian A] {O : Type} [CommRing O]
  [Linear O A] [LocallySmall.{0} A] {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]
  {K K' : CochainComplex A ℤ} (f : K ⟶ K') [QuasiIso f] {I : CochainComplex A ℤ} (n : ℤ)
  [I.IsStrictlyGE n] (hI : ∀ i, Injective (I.X i))

include n hI

variable (O E) in
/-- The complex of presheaves of the maps to a complex of injective objects that is bounded below
keeps quasi-isomorphisms. -/
theorem quasiIso_mapsComplexMap_of_injective : QuasiIso (mapsComplexMap O E f (𝟙 I)) :=
  have := CochainComplex.isKInjective_of_injective I n
  quasiIso_of_cochains _ (fun X ↦ ((complexFamily E).obj X.unop).map f) (fun _ X ↦ mapsCochain X)
    (fun _ X ↦ mapsCochain X) (fun _ _ X x ↦ mapsCochain_d X x) (fun _ _ X x ↦ mapsCochain_d X x)
      fun _ X x ↦ (mapsCochain_mapsComplexMap f (𝟙 I) X x).trans (cochainMap_id_right O _ _)

/-- The same for complexes `H K I` of sheaves, if their sections are the maps from `K` to `I`. -/
theorem quasiIso_map_of_injective {B V : Type*} [Category* B] [Category* V] [Abelian B] [Abelian V]
    {ι : B ⥤ V} [ι.Faithful] [ι.Additive] [PreservesFiniteLimits ι] [PreservesFiniteColimits ι]
    {R : V ⥤ Cᵒᵖ ⥤ ModuleCat.{0} O} [R.Additive] [R.Full] [R.Faithful]
    {L : (Cᵒᵖ ⥤ ModuleCat.{0} O) ⥤ V} [L.Additive] [PreservesFiniteLimits L] (adj : L ⊣ R)
    {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    (e : (H ⋙ ι.mapHomologicalComplex _) ⋙ R.mapHomologicalComplex _ ≅ mapsFunctor O E) :
    QuasiIso (H.map (Prod.mkHom f.op (𝟙 I))) :=
  quasiIso_of_reflectiveComplexes adj e (quasiIso_mapsComplexMap_of_injective O E f n hI)

end WeightDuality
