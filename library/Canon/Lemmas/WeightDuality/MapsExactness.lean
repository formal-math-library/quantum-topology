import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.MapsComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorExact
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Exactness of the complexes of maps

The complexes of presheaves of maps to a complex of injective objects form short exact sequences.
So do complexes of sheaves, if the complexes of presheaves do.

## Main results

* `WeightDuality.shortExact_mapsFunctor`: the short exact sequences of complexes of presheaves.
* `WeightDuality.shortExact_of_reflectiveComplexes`: the passage to sheaves.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex WebsterWilliamson

noncomputable section

namespace WeightDuality

section Cochains

variable {A : Type*} [Category* A] [Abelian A] (R : Type*) [CommRing R] [Linear R A]
  {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact) {I : CochainComplex A ℤ} (n : ℤ)

include hS

theorem injective_cochainMap : Function.Injective (cochainMap R S.g (𝟙 I) n) := by
  have := hS.epi_g
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ Cochain.ext _ _ fun p q h ↦ ?_
  rw [← cancel_epi (S.g.f p), Cochain.zero_v, comp_zero, ← Category.comp_id (z.v p q h)]
  exact (cochainMap_v R S.g (𝟙 I) z p q h).symm.trans congr(($hz).v p q h)

theorem exact_cochainMap :
    Function.Exact (cochainMap R S.g (𝟙 I) n) (cochainMap R S.f (𝟙 I) n) := fun z ↦ by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hS' p := hS.map_of_exact (HomologicalComplex.eval A (.up ℤ) p)
    have (p : ℤ) : Epi (S.map (HomologicalComplex.eval A (.up ℤ) p)).g := (hS' p).epi_g
    have hz' (p q : ℤ) (h : p + n = q) : S.f.f p ≫ z.v p q h = 0 := by
      rw [← Category.comp_id (z.v p q h)]
      exact (cochainMap_v R S.f (𝟙 I) z p q h).symm.trans congr(($hz).v p q h)
    exact ⟨.mk fun p q h ↦ (hS' p).exact.desc _ (hz' p q h), Cochain.ext _ _ fun p q h ↦
      (cochainMap_v R S.g (𝟙 I) _ p q h).trans ((congrArg (S.g.f p ≫ ·) (Category.comp_id _)).trans
        ((hS' p).exact.g_desc _ _))⟩
  · rintro ⟨z, rfl⟩
    rw [← cochainMap_comp, S.zero]
    ext p q h
    simp [cochainMap_v]

theorem surjective_cochainMap (hI : ∀ n, Injective (I.X n)) :
    Function.Surjective (cochainMap R S.f (𝟙 I) n) := fun z ↦ by
  have := hS.mono_f
  exact ⟨.mk fun p q h ↦ Injective.factorThru (z.v p q h) (S.f.f p), Cochain.ext _ _ fun p q h ↦
    (cochainMap_v R S.f (𝟙 I) _ p q h).trans ((congrArg (S.f.f p ≫ ·) (Category.comp_id _)).trans
      (Injective.comp_factorThru _ _))⟩

end Cochains

section Presheaves

theorem shortExact_of_evaluation {J A : Type*} [Category* J] [Category* A] [Abelian A]
    {T : ShortComplex (J ⥤ A)} (h : ∀ j, (T.map ((evaluation J A).obj j)).ShortExact) :
    T.ShortExact :=
  .mk' (exact_of_evaluation fun j ↦ (h j).exact)
    (@NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun j ↦ (h j).mono_f)
      (@NatTrans.epi_of_epi_app _ _ _ _ _ _ _ fun j ↦ (h j).epi_g)

variable {C : Type*} [Category* C] {A : Type*} [Category* A] [Abelian A] (R : Type*) [CommRing R]
  [Linear R A] [LocallySmall.{0} A] (E : C ⥤ A ⥤ A) [∀ X, (E.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]

/-- The complexes of presheaves of maps to a complex of injective objects form short exact
sequences. -/
theorem shortExact_mapsFunctor {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact)
    {I : CochainComplex A ℤ} (hI : ∀ n, Injective (I.X n)) :
    ∃ w, (ShortComplex.mk ((mapsFunctor R E).map (Prod.mkHom S.g.op (𝟙 I)))
      ((mapsFunctor R E).map (Prod.mkHom S.f.op (𝟙 I))) w).ShortExact := by
  have hS' (X : Cᵒᵖ) : (S.map ((complexFamily E).obj X.unop)).ShortExact :=
    hS.map_of_exact ((E.obj X.unop).mapHomologicalComplex _)
  let φ {K K' : CochainComplex A ℤ} (a : K ⟶ K') (n X) :=
    (((mapsComplexMap R E a (𝟙 I)).f n).app X).hom
  have hφ {K K' : CochainComplex A ℤ} (a : K ⟶ K') (n X) :
      cochainMap R (((complexFamily E).obj X.unop).map a) (𝟙 I) n ∘ₗ (mapsCochain X).toLinearMap =
        (mapsCochain X).toLinearMap ∘ₗ φ a n X :=
    LinearMap.ext fun z ↦ (mapsCochain_mapsComplexMap a (𝟙 I) X z).symm
  have h (n : ℤ) (X : Cᵒᵖ) : Function.Exact (φ S.g n X) (φ S.f n X) :=
    (Function.Exact.iff_of_ladder_linearEquiv (hφ S.g n X) (hφ S.f n X)).1
      (exact_cochainMap R (hS' X) n)
  have h₁ (n : ℤ) (X : Cᵒᵖ) : Function.Injective (φ S.g n X) := fun x y hxy ↦
    (mapsCochain X).injective (injective_cochainMap R (hS' X) n ((LinearMap.congr_fun
      (hφ S.g n X) x).trans ((congrArg _ hxy).trans (LinearMap.congr_fun (hφ S.g n X) y).symm)))
  have h₂ (n : ℤ) (X : Cᵒᵖ) : Function.Surjective (φ S.f n X) := fun y ↦
    let ⟨z, hz⟩ := surjective_cochainMap R (hS' X) n hI (mapsCochain X y)
    ⟨(mapsCochain X).symm z, (mapsCochain X).injective ((LinearMap.congr_fun
      (hφ S.f n X) _).symm.trans ((congrArg _ ((mapsCochain X).apply_symm_apply z)).trans hz))⟩
  exact ⟨HomologicalComplex.hom_ext _ _ fun n ↦ NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext
    (LinearMap.ext (h n X).apply_apply_eq_zero)),
      HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
        shortExact_of_evaluation fun X ↦ .mk'
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (h n X))
            ((ModuleCat.mono_iff_injective _).2 (h₁ n X))
              ((ModuleCat.epi_iff_surjective _).2 (h₂ n X))⟩

end Presheaves

section Sheaves

variable {B V P : Type*} [Category* B] [Category* V] [Category* P] [Abelian B] [Abelian V]
  [Abelian P] {ι : B ⥤ V} [ι.Faithful] [ι.Additive] [PreservesFiniteLimits ι]
  [PreservesFiniteColimits ι] {R : V ⥤ P} [R.Additive] [R.Full] [R.Faithful] {L : P ⥤ V}
  [L.Additive] [PreservesFiniteLimits L] (adj : L ⊣ R)

include adj

/-- The functor to a reflective subcategory reflects short exact sequences, if the reflection is
exact. -/
theorem shortExact_of_reflective {T : ShortComplex B} (h : (T.map (ι ⋙ R)).ShortExact) :
    T.ShortExact := by
  have := adj.leftAdjoint_preservesColimits
  let e : (ι ⋙ R) ⋙ L ≅ ι := Functor.isoWhiskerLeft ι (asIso adj.counit)
  have h' : (T.map ι).ShortExact :=
    ShortComplex.shortExact_of_iso (T.mapNatIso e) (h.map_of_exact L)
  exact .mk' ((ShortComplex.exact_map_iff_of_faithful T ι).1 h'.exact)
    (ι.mono_of_mono_map h'.mono_f) (ι.epi_of_epi_map h'.epi_g)

/-- The same for complexes, as values of functors. -/
theorem shortExact_of_reflectiveComplexes {D : Type*} [Category* D] {H : D ⥤ CochainComplex B ℤ}
    {M : D ⥤ CochainComplex P ℤ}
    (e : (H ⋙ ι.mapHomologicalComplex _) ⋙ R.mapHomologicalComplex _ ≅ M) {X Y Z : D} {f : X ⟶ Y}
    {g : Y ⟶ Z} (h : ∃ w, (ShortComplex.mk (M.map f) (M.map g) w).ShortExact) :
    ∃ w, (ShortComplex.mk (H.map f) (H.map g) w).ShortExact := by
  obtain ⟨w, h⟩ := h
  let G := (H ⋙ ι.mapHomologicalComplex _) ⋙ R.mapHomologicalComplex _
  have h₁ : G.map f ≫ G.map g = 0 := (cancel_mono (e.hom.app Z)).1 (by
    rw [Category.assoc, e.hom.naturality, e.hom.naturality_assoc, w, comp_zero, zero_comp])
  have w' : H.map f ≫ H.map g = 0 := (ι.mapHomologicalComplex _).map_injective
    ((R.mapHomologicalComplex _).map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_zero, Functor.map_zero]
      exact h₁))
  refine ⟨w', HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    shortExact_of_reflective (ι := ι) adj ?_⟩
  let i : (ShortComplex.mk (H.map f) (H.map g) w').map
        (ι.mapHomologicalComplex _ ⋙ R.mapHomologicalComplex _) ≅
      ShortComplex.mk (M.map f) (M.map g) w :=
    ShortComplex.isoMk (e.app X) (e.app Y) (e.app Z) (e.hom.naturality f).symm
      (e.hom.naturality g).symm
  exact (ShortComplex.shortExact_of_iso i.symm h).map_of_exact (HomologicalComplex.eval _ _ n)

end Sheaves

/-- The complexes `H K I` of sheaves form short exact sequences, if the complexes of presheaves are
complexes of maps and `I` consists of injective objects. -/
theorem shortExact_of_mapsFunctor {C A B V : Type*} [Category* C] [Category* A] [Category* B]
    [Category* V] [Abelian A] [Abelian B] [Abelian V] {O : Type*} [CommRing O] [Linear O A]
    [LocallySmall.{0} A] {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive]
    [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)] {ι : B ⥤ V}
    [ι.Faithful] [ι.Additive] [PreservesFiniteLimits ι] [PreservesFiniteColimits ι]
    {R : V ⥤ Cᵒᵖ ⥤ ModuleCat.{0} O} [R.Additive] [R.Full] [R.Faithful] {L : _ ⥤ V} [L.Additive]
    [PreservesFiniteLimits L] (adj : L ⊣ R)
    {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    (e : (H ⋙ ι.mapHomologicalComplex _) ⋙ R.mapHomologicalComplex _ ≅ mapsFunctor O E)
    {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact) {I : CochainComplex A ℤ}
    (hI : ∀ n, Injective (I.X n)) : ∃ w, (ShortComplex.mk (H.map (Prod.mkHom S.g.op (𝟙 I)))
      (H.map (Prod.mkHom S.f.op (𝟙 I))) w).ShortExact :=
  shortExact_of_reflectiveComplexes adj e (shortExact_mapsFunctor O E hS hI)

end WeightDuality
