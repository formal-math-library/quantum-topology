import Canon.Lemmas.ClassicalLanglands.DModule.TransferCharts
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.UniversalArrow
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.EmbeddingUnit
import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Corepresented

/-!
# The fundamental class among quasi-coherent D-modules

Let `g : X ⟶ Y` be a closed immersion of codimension `c` of smooth schemes of pure dimension.  The
fundamental class is a map from the functions on `Y` to the direct image of those on `X`, shifted by
`c`, through which all maps from the functions on `Y` to shifted direct images of quasi-coherent
D-modules factor uniquely.

## Main definitions and results

* `SatakeTheory.closedImage`: direct images of quasi-coherent D-modules.
* `SatakeTheory.exists_fundamentalArrow`: the fundamental class.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory
open LanglandsSatake LanglandsStatement

attribute [local instance 10000] CategoryTheory.instHasWeakSheafifyOfHasSheafify

namespace SatakeTheory

/-- Composition with a map is bijective if composition with its image under a functor is, where the
functor is bijective on the maps involved. -/
theorem bijective_comp_iff_of_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A T N : C}
    {A' T' N' : D} (a : F.obj A ≅ A') (t : F.obj T ≅ T') (n : F.obj N ≅ N')
    (hA : Function.Bijective (F.map : (A ⟶ N) → _))
    (hT : Function.Bijective (F.map : (T ⟶ N) → _)) (τ : A ⟶ T) :
    (Function.Bijective fun φ : T ⟶ N => τ ≫ φ) ↔
      Function.Bijective fun φ : T' ⟶ N' => (a.inv ≫ F.map τ ≫ t.hom) ≫ φ := by
  let α := (Equiv.ofBijective _ hT).trans (t.homCongr n)
  let β := (Equiv.ofBijective _ hA).trans (a.homCongr n)
  rw [← Function.Bijective.of_comp_iff' β.bijective, ← Function.Bijective.of_comp_iff _ α.bijective]
  refine iff_of_eq (congrArg Function.Bijective (funext fun φ => ?_))
  simp [α, β]

/-- A map that composes bijectively comes from such a map along a functor that is bijective on the
maps involved. -/
theorem exists_comp_bijective_of_map {C D ι κ : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A T : C} {N : ι → κ → C} {A' T' : D} {N' : ι → κ → D} (a : F.obj A ≅ A') (b : F.obj T ≅ T')
    (e : ∀ M n, F.obj (N M n) ≅ N' M n) (hF : Function.Surjective (F.map : (A ⟶ T) → _))
    (hA : ∀ M n, Function.Bijective (F.map : (A ⟶ N M n) → _))
    (hT : ∀ M n, Function.Bijective (F.map : (T ⟶ N M n) → _)) {t : A' ⟶ T'}
    (ht : ∀ M n, Function.Bijective fun φ : T' ⟶ N' M n => t ≫ φ) :
    ∃ τ : A ⟶ T, ∀ M n, Function.Bijective fun φ : T ⟶ N M n => τ ≫ φ := by
  obtain ⟨τ, hτ⟩ := hF (a.hom ≫ t ≫ b.inv)
  exact ⟨τ, fun M n => (bijective_comp_iff_of_map F a b (e M n) (hA M n) (hT M n) τ).2
    (by simpa [hτ] using ht M n)⟩

/-- Maps that compose bijectively with the images of maps do so for isomorphic objects. -/
theorem bijective_comp_map_of_iso {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {A A' K : C} {B B' : D} (a : A ≅ A') (b : B ≅ B') {r : B ⟶ P.obj A}
    (hP : Function.Bijective (P.map : (A' ⟶ K) → _))
    (h : Function.Bijective fun f : A ⟶ K => r ≫ P.map f) :
    Function.Bijective fun φ : P.obj A' ⟶ P.obj K => (b.inv ≫ r ≫ P.map a.hom) ≫ φ := by
  rw [← Function.Bijective.of_comp_iff _ hP,
    ← Function.Bijective.of_comp_iff _ (a.homCongr (Iso.refl K)).bijective,
    ← Function.Bijective.of_comp_iff' (b.homCongr (Iso.refl (P.obj K))).symm.bijective]
  convert h using 2 with f
  simp

/-- The image of an object in one degree, shifted. -/
def mapSingleShiftIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (j : A ⥤ B) [j.Additive]
    [PreservesFiniteLimits j] [PreservesFiniteColimits j] {M : A} {N : B} (e : j.obj M ≅ N)
    {m n q : ℤ} (h : n = m + q) :
    (j.mapDerivedCategory ⋙ shiftFunctor _ (-q)).obj ((singleFunctor _ m).obj M) ≅
      (singleFunctor _ n).obj N :=
  (shiftFunctor _ _).mapIso ((j.mapDerivedCategorySingleFunctor m).app _ ≪≫
    (singleFunctor _ m).mapIso e) ≪≫ ((singleFunctors _).shiftIso (-q) n m (by omega)).app _

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]

/-- The direct image of quasi-coherent D-modules along a closed immersion. -/
def closedImage : DModule X ⥤ DModule Y :=
  (isQuasicoherentDModule Y).lift ((isQuasicoherentDModule X).ι ⋙ pushforwardDModule g)
    fun M => isQuasicoherentDModule_pushforwardModules (hasTransferCharts g) M.property

/-- It is the direct image of D-modules. -/
def closedImageIso : closedImage g ⋙ (isQuasicoherentDModule Y).ι ≅
    (isQuasicoherentDModule X).ι ⋙ pushforwardDModule g :=
  (isQuasicoherentDModule Y).liftCompιIso _ _

omit [CharZero k] in
/-- If all parts of a smooth scheme but one are empty, its functions are those of the part. -/
theorem nonempty_structureModuleOfDim_iso {d : ℕ} (hd : dimensionLocus X d = ⊤) :
    Nonempty (structureModuleOfDim X d ≅ structureModule X) := by
  have h : dimensionProjection X d = 𝟙 (structureModule X) := by
    refine (Finset.sum_singleton _ _).symm.trans (sum_dimensionProjection X (s := {d})
      fun m hm => eq_bot_iff.2 fun x hx => ?_)
    exact (hm (Finset.mem_singleton.2 (dimensionLocus_unique hx (hd.ge trivial)))).elim
  exact ⟨⟨sectionsSupportedInι (structureModule X) (dimensionLocus X d),
    structureModuleRetraction X d, sectionsSupportedInι_retraction_self d,
    (structureModuleRetraction_sectionsSupportedInι d).trans h⟩⟩

omit [CharZero k] in
/-- If all parts but one are empty, no other occurs. -/
theorem eq_of_dimensionLocus_eq_top {i : OccurringDimension X} (hi : dimensionLocus X i = ⊤)
    (j : OccurringDimension X) : j = i := by
  refine Subtype.ext (by_contra fun hj => j.2 (eq_bot_iff.2 fun x hx => ?_))
  exact (hj (dimensionLocus_unique hx (hi.ge trivial))).elim

/-- If all parts but one are empty, the functions corepresent de Rham cohomology. -/
theorem nonempty_deRhamSummand_iso [QuasiCompact X.hom]
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    {i : OccurringDimension X} (hi : dimensionLocus X i = ⊤) :
    Nonempty (deRhamSummand X i ≅ (singleFunctor _ ((i : ℕ) : ℤ)).obj (structureModule X)) :=
  ⟨(nonempty_deRhamSummandIso X i).some ≪≫
    ((singleFunctors _).shiftIso (-((i : ℕ) : ℤ)) (i : ℕ) 0 (by omega)).app _ ≪≫
      (singleFunctor _ ((i : ℕ) : ℤ)).mapIso (nonempty_structureModuleOfDim_iso hi).some⟩

instance : (closedImage g).Additive where
  map_add := ObjectProperty.hom_ext _ ((pushforwardDModule g).map_add)

variable [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsAlgClosed k]

/-- The fundamental class of a closed immersion composes bijectively. -/
theorem exists_comp_bijective_structureModule [PreservesFiniteLimits (pushforwardDModule g)]
    [PreservesFiniteColimits (pushforwardDModule g)]
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    {i : OccurringDimension X} {q : OccurringDimension Y} (hX : dimensionLocus X i = ⊤)
    (hY : dimensionLocus Y q = ⊤) :
    ∃ t : (singleFunctor _ ((q : ℕ) : ℤ)).obj (structureModule Y) ⟶
        (pushforwardDModule g).mapDerivedCategory.obj
          ((singleFunctor _ ((i : ℕ) : ℤ)).obj (structureModule X)),
      ∀ K, TStructure.t.bounded K → Function.Bijective
        fun φ : (pushforwardDModule g).mapDerivedCategory.obj
            ((singleFunctor _ ((i : ℕ) : ℤ)).obj (structureModule X)) ⟶
          (pushforwardDModule g).mapDerivedCategory.obj K => t ≫ φ := by
  obtain ⟨G, hG⟩ := exists_deRhamSummands_comp_bijective g
  obtain ⟨a⟩ := nonempty_deRhamSummand_iso hX
  obtain ⟨b⟩ := nonempty_deRhamSummand_iso hY
  exact ⟨_, fun K hK => bijective_comp_map_of_iso _ a b
    (CupTransfer.bijective_mapDerivedCategory_pushforward (g := g) _ _ hK)
    (bijective_component (pushforwardDModule g).mapDerivedCategory G TStructure.t.minus hG i q
      (fun j hj => (hj (eq_of_dimensionLocus_eq_top hX j)).elim)
      (fun j hj => (hj (eq_of_dimensionLocus_eq_top hY j)).elim) hK.2)⟩

variable [IsSeparated Y.hom] [HasDerivedCategory.{w'} (DModule Y)] {c d : ℕ}

/-- The fundamental class among quasi-coherent D-modules, where there are points. -/
theorem exists_fundamentalArrow_of_ne_bot [PreservesFiniteLimits (pushforwardDModule g)]
    [PreservesFiniteColimits (pushforwardDModule g)]
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    {i : OccurringDimension X} {q : OccurringDimension Y} (hX : dimensionLocus X i = ⊤)
    (hY : dimensionLocus Y q = ⊤) (hq : (q : ℕ) = i + c) :
    ∃ τ : (singleFunctor _ 0).obj (DModule.structureSheaf Y) ⟶
        (singleFunctor _ (-(c : ℤ))).obj ((closedImage g).obj (DModule.structureSheaf X)),
      ∀ (M : DModule X) (n : ℤ), Function.Bijective
        fun φ : (singleFunctor _ (-(c : ℤ))).obj
            ((closedImage g).obj (DModule.structureSheaf X)) ⟶
          (singleFunctor _ n).obj ((closedImage g).obj M) => τ ≫ φ := by
  obtain ⟨t, ht⟩ := exists_comp_bijective_structureModule g hX hY
  have hF (M N : DModule Y) (m n : ℤ) : Function.Bijective
      (((isQuasicoherentDModule Y).ι.mapDerivedCategory ⋙ shiftFunctor _ (-((q : ℕ) : ℤ))).map :
        ((singleFunctor _ m).obj M ⟶ (singleFunctor _ n).obj N) → _) :=
    ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ _)).map_bijective _ _).comp
      (bijective_map_dModule (bounded_singleFunctor_obj m M) (bounded_singleFunctor_obj n N))
  exact exists_comp_bijective_of_map _
    (mapSingleShiftIso (A := DModule Y) (isQuasicoherentDModule Y).ι
      (M := DModule.structureSheaf Y) (Iso.refl (structureModule Y)) (m := 0) (n := (q : ℕ))
      (q := (q : ℕ)) (by omega))
    (mapSingleShiftIso (A := DModule Y) (isQuasicoherentDModule Y).ι ((closedImageIso g).app _)
      (m := -c) (n := (i : ℕ)) (q := (q : ℕ)) (by omega) ≪≫
        ((pushforwardDModule g).mapDerivedCategorySingleFunctor (i : ℕ)).symm.app _)
    (fun M n => mapSingleShiftIso (A := DModule Y) (isQuasicoherentDModule Y).ι
      ((closedImageIso g).app M) rfl ≪≫
        ((pushforwardDModule g).mapDerivedCategorySingleFunctor _).symm.app _)
    (hF _ _ _ _).2 (fun _ _ => hF _ _ _ _) (fun _ _ => hF _ _ _ _)
    fun _ _ => ht _ (bounded_singleFunctor_obj _ _)

/-- **The fundamental class among quasi-coherent D-modules.** -/
theorem exists_fundamentalArrow (hX : dimensionLocus X d = ⊤)
    (hY : dimensionLocus Y (d + c) = ⊤) :
    ∃ τ : (singleFunctor _ 0).obj (DModule.structureSheaf Y) ⟶
        (singleFunctor _ (-(c : ℤ))).obj ((closedImage g).obj (DModule.structureSheaf X)),
      ∀ (M : DModule X) (n : ℤ), Function.Bijective
        fun φ : (singleFunctor _ (-(c : ℤ))).obj
            ((closedImage g).obj (DModule.structureSheaf X)) ⟶
          (singleFunctor _ n).obj ((closedImage g).obj M) => τ ≫ φ := by
  by_cases hb : dimensionLocus X d = ⊥
  · refine ⟨0, fun M n => ?_⟩
    have hM : IsZero M := IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule X).ι _
      (isZero_of_sections_eq_zero fun x => (hb.le (hX.ge (trivial : x ∈ ⊤))).elim)
    have hz : IsZero ((singleFunctor (DModule Y) n).obj ((closedImage g).obj M)) :=
      (singleFunctor (DModule Y) n).map_isZero ((closedImage g).map_isZero hM)
    exact ⟨fun _ _ _ => hz.eq_of_tgt _ _, fun _ => ⟨0, hz.eq_of_tgt _ _⟩⟩
  obtain ⟨i, rfl⟩ : ∃ i : OccurringDimension X, (i : ℕ) = d := ⟨⟨d, hb⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : OccurringDimension Y, (q : ℕ) = i + c :=
    ⟨⟨i + c, fun h => i.2 (eq_bot_iff.2 fun x _ =>
      (h.le (hY.ge (trivial : g.left x ∈ ⊤))).elim)⟩, rfl⟩
  rw [← hq] at hY
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g
  exact exists_fundamentalArrow_of_ne_bot g hX hY hq

end SatakeTheory

end
