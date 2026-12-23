import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.SheafHomology

/-!
# Complexes of presheaves of maps and fully faithful functors

Let `T` be a fully faithful functor that commutes with functors `E X` and `E' X` that depend on an
object `X` of a category. The complexes of the maps from `E X K` to `L` are those of the maps from
`E' X (T K)` to `T L`.

## Main definitions

* `WebsterWilliamson.mapsFunctorIso`: the isomorphism of these functors of two complexes.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex

noncomputable section

namespace WebsterWilliamson

variable {C : Type*} [Category* C] {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (R : Type*) [CommRing R] [Linear R A] [Linear R B] {T : A ⥤ B} [T.Full] [T.Faithful] [T.Additive]
  [T.Linear R] {E : C ⥤ A ⥤ A} {E' : C ⥤ B ⥤ B}
  (e : E ⋙ (Functor.whiskeringRight _ _ _).obj T ≅ E' ⋙ (Functor.whiskeringLeft _ _ _).obj T)

section

variable {X Y : C} {V V' W W' : A}

/-- The maps from `E X V` to `W` are the maps from `E' X (T V)` to `T W`. -/
def familyMapEquiv (X : C) (V W : A) :
    ((E.obj X).obj V ⟶ W) ≃ₗ[R] ((E'.obj X).obj (T.obj V) ⟶ T.obj W) :=
  (LinearEquiv.ofBijective (T.mapLinearMap R) ⟨T.map_injective, T.map_surjective⟩).trans
    (Linear.homCongr R ((e.app X).app V) (Iso.refl _))

theorem familyMapEquiv_apply (f : (E.obj X).obj V ⟶ W) :
    familyMapEquiv R e X V W f = (e.inv.app X).app V ≫ T.map f :=
  Category.comp_id _

theorem familyMapEquiv_comp (f : (E.obj X).obj V ⟶ W) (b : W ⟶ W') :
    familyMapEquiv R e X V W' (f ≫ b) = familyMapEquiv R e X V W f ≫ T.map b := by
  rw [familyMapEquiv_apply, familyMapEquiv_apply, T.map_comp, Category.assoc]

theorem familyMapEquiv_map_comp (a : V' ⟶ V) (f : (E.obj X).obj V ⟶ W) :
    familyMapEquiv R e X V' W ((E.obj X).map a ≫ f) =
      (E'.obj X).map (T.map a) ≫ familyMapEquiv R e X V W f := by
  rw [familyMapEquiv_apply, familyMapEquiv_apply, T.map_comp]
  exact ((e.inv.app X).naturality_assoc a (T.map f)).symm

theorem familyMapEquiv_app_comp (u : X ⟶ Y) (f : (E.obj Y).obj V ⟶ W) :
    familyMapEquiv R e X V W ((E.map u).app V ≫ f) =
      (E'.map u).app (T.obj V) ≫ familyMapEquiv R e Y V W f := by
  rw [familyMapEquiv_apply, familyMapEquiv_apply, T.map_comp]
  have h : (E'.map u).app (T.obj V) ≫ (e.inv.app Y).app V =
    (e.inv.app X).app V ≫ T.map ((E.map u).app V) := congr_app (e.inv.naturality u) V
  exact ((reassoc_of% h) (T.map f)).symm

end

variable [∀ X, (E.obj X).Additive] [∀ X, (E'.obj X).Additive] {K K' L L' : CochainComplex A ℤ}
  {X Y : C} {n m : ℤ}

/-- The cochains from `E X K` to `L` are the cochains from `E' X (T K)` to `T L`. -/
def familyCochainEquiv (X : C) : Cochain (((complexFamily E).obj X).obj K) L n ≃ₗ[R]
    Cochain (((complexFamily E').obj X).obj ((T.mapHomologicalComplex _).obj K))
      ((T.mapHomologicalComplex _).obj L) n :=
  LinearEquiv.piCongrRight fun t ↦ familyMapEquiv R e X (K.X t.p) (L.X t.q)

theorem familyCochainEquiv_cochainMap (a : K' ⟶ K) (b : L ⟶ L')
    (z : Cochain (((complexFamily E).obj X).obj K) L n) :
    familyCochainEquiv R e X (cochainMap R (((complexFamily E).obj X).map a) b n z) =
      cochainMap R (((complexFamily E').obj X).map ((T.mapHomologicalComplex _).map a))
        ((T.mapHomologicalComplex _).map b) n (familyCochainEquiv R e X z) := by
  ext p q h : 1
  refine Eq.trans ?_ (cochainMap_v R _ _ _ p q h).symm
  exact (congrArg (familyMapEquiv R e X (K'.X p) (L'.X q)) (cochainMap_v R _ _ _ p q h)).trans
    ((familyMapEquiv_map_comp R e (a.f p) _).trans
      (congrArg (_ ≫ ·) (familyMapEquiv_comp R e (z.v p q h) (b.f q))))

theorem familyCochainEquiv_restrict (f : X ⟶ Y)
    (z : Cochain (((complexFamily E).obj Y).obj K) L n) :
    familyCochainEquiv R e X (cochainMap R (((complexFamily E).map f).app K) (𝟙 L) n z) =
      cochainMap R (((complexFamily E').map f).app ((T.mapHomologicalComplex _).obj K)) (𝟙 _) n
        (familyCochainEquiv R e Y z) := by
  ext p q h : 1
  refine Eq.trans ?_ (cochainMap_v R _ _ _ p q h).symm
  exact (congrArg (familyMapEquiv R e X (K.X p) (L.X q)) (cochainMap_v R _ _ _ p q h)).trans
    ((familyMapEquiv_app_comp R e f _).trans (congrArg (_ ≫ ·)
      ((familyMapEquiv_comp R e (z.v p q h) (𝟙 _)).trans (congrArg (_ ≫ ·) (T.map_id _)))))

theorem familyCochainEquiv_δ (z : Cochain (((complexFamily E).obj X).obj K) L n) :
    familyCochainEquiv R e X (δ n m z) = δ n m (familyCochainEquiv R e X z) := by
  by_cases h : n + 1 = m
  · ext p q hpq : 1
    rw [δ_v n m h _ p q hpq _ _ rfl rfl]
    let e' := familyMapEquiv R e X (K.X p) (L.X q)
    refine (congrArg e' (δ_v n m h z p q hpq _ _ rfl rfl)).trans ((e'.map_add _ _).trans
      (congrArg₂ (· + ·) (familyMapEquiv_comp R e _ _) ?_))
    rcases Int.units_eq_one_or m.negOnePow with h | h
    · rw [h, one_smul, one_smul]
      exact familyMapEquiv_map_comp R e _ _
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
      exact (e'.map_neg _).trans (congrArg Neg.neg (familyMapEquiv_map_comp R e _ _))
  · rw [δ_shape n m h, δ_shape n m h, map_zero]

variable [LocallySmall.{0} A] [LocallySmall.{0} B]

/-- The sections of the complexes of maps for `E` and for `E'`. -/
def familySection (X : Cᵒᵖ) : ((mapsComplex R E K L).X n).obj X ≃ₗ[R]
    ((mapsComplex R E' ((T.mapHomologicalComplex _).obj K)
      ((T.mapHomologicalComplex _).obj L)).X n).obj X :=
  ((mapsCochain X).trans (familyCochainEquiv R e X.unop)).trans (mapsCochain X).symm

theorem mapsCochain_familySection (X : Cᵒᵖ) (x : ((mapsComplex R E K L).X n).obj X) :
    mapsCochain X (familySection R e X x) = familyCochainEquiv R e X.unop (mapsCochain X x) :=
  (mapsCochain X).apply_symm_apply _

theorem familySection_map {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : ((mapsComplex R E K L).X n).obj X) :
    familySection R e Y (((mapsComplex R E K L).X n).map f x) =
      ((mapsComplex R E' ((T.mapHomologicalComplex _).obj K)
        ((T.mapHomologicalComplex _).obj L)).X n).map f (familySection R e X x) := by
  refine (mapsCochain Y).injective ((mapsCochain_familySection R e Y _).trans
    (Eq.trans ?_ (mapsCochain_map f _).symm))
  rw [mapsCochain_map, familyCochainEquiv_restrict, mapsCochain_familySection]

theorem familySection_d (X : Cᵒᵖ) (x : ((mapsComplex R E K L).X n).obj X) :
    ((mapsComplex R E' ((T.mapHomologicalComplex _).obj K)
      ((T.mapHomologicalComplex _).obj L)).d n m).app X (familySection R e X x) =
        familySection R e X (((mapsComplex R E K L).d n m).app X x) := by
  refine (mapsCochain X).injective ((mapsCochain_d X _).trans
    (Eq.trans ?_ (mapsCochain_familySection R e X _).symm))
  rw [mapsCochain_familySection, mapsCochain_d, familyCochainEquiv_δ]

theorem familySection_mapsComplexMap (a : K' ⟶ K) (b : L ⟶ L') (X : Cᵒᵖ)
    (x : ((mapsComplex R E K L).X n).obj X) :
    familySection R e X (((mapsComplexMap R E a b).f n).app X x) =
      ((mapsComplexMap R E' ((T.mapHomologicalComplex _).map a)
        ((T.mapHomologicalComplex _).map b)).f n).app X (familySection R e X x) := by
  refine (mapsCochain X).injective ((mapsCochain_familySection R e X _).trans
    (Eq.trans ?_ (mapsCochain_mapsComplexMap _ _ X _).symm))
  rw [mapsCochain_mapsComplexMap, familyCochainEquiv_cochainMap, mapsCochain_familySection]

/-- The complexes of the maps from `E X K` to `L` are those of the maps from `E' X (T K)` to
`T L`. -/
def mapsFunctorIso : mapsFunctor R E ≅ (T.mapHomologicalComplex (.up ℤ)).op.prod
    (T.mapHomologicalComplex _) ⋙ mapsFunctor R E' :=
  presheafComplexIso (fun _ _ X ↦ familySection R e X)
    (fun _ _ _ _ f x ↦ familySection_map R e f x) (fun _ _ _ X x ↦ familySection_d R e X x)
      fun f _ X x ↦ familySection_mapsComplexMap R e f.1.unop f.2 X x

end WebsterWilliamson
