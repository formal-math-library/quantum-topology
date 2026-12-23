import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Local
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Restriction

/-!
# Sheaves of maps and maps of the target

A map `L ⟶ L'` induces a map from the sheaves of the maps to `L` to those of the maps to `L'`.
Distinguished triangles give exact sequences.

## Main results

* `WebsterWilliamson.bijective_map_mapsSheaf`: maps that are locally bijective on maps.
* `WebsterWilliamson.exact_map_mapsSheaf`, `WebsterWilliamson.isHomological_mapsSheaf`: the exact
  sequences.
-/

open CategoryTheory Limits Opposite Pretriangulated

namespace WebsterWilliamson

/-- Two signs in a distinguished triangle cancel. -/
theorem distinguished_of_smul {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (ε : ℤˣ) {X Y Z : D}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (H : Triangle.mk (ε • f) (ε • g) h ∈ distTriang D) : Triangle.mk f g h ∈ distTriang D := by
  have hε {A B : D} (a : A ⟶ B) : ε • ε • a = a := by
    rw [smul_smul, Int.units_mul_self, one_smul]
  exact isomorphic_distinguished _ H _ (Triangle.isoMk _ _ (.refl X)
    (⟨ε • 𝟙 Y, ε • 𝟙 Y, by simp [hε], by simp [hε]⟩ : Y ≅ Y) (.refl Z)
    (show f ≫ (ε • 𝟙 Y) = 𝟙 X ≫ (ε • f) by simp)
    (show g ≫ 𝟙 Z = (ε • 𝟙 Y) ≫ (ε • g) by simp [hε])
    (show h ≫ (𝟙 X)⟦(1 : ℤ)⟧' = 𝟙 Z ≫ h by simp))

variable {R : Type} [CommRing R] {D : Type*} [Category* D] [Preadditive D] [Linear R D]
  [LocallySmall.{0} D] {L L' : D}

theorem map_app_mapsToEquiv (e : L ⟶ L') {K : D} (x : K ⟶ L) :
    ((mapsTo R).map e).app (op K) (mapsToEquiv R x) = mapsToEquiv R (x ≫ e) :=
  congrArg (fun y ↦ mapsToEquiv R (y ≫ e)) ((mapsToEquiv R).symm_apply_apply x)

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C]

theorem isIso_of_bijective_app {J : GrothendieckTopology C} {P Q : Sheaf J (ModuleCat.{0} R)}
    {f : P ⟶ Q} (h : ∀ X, Function.Bijective (f.hom.app (op X))) : IsIso f := by
  have (X : Cᵒᵖ) : IsIso (f.hom.app X) := (ConcreteCategory.isIso_iff_bijective _).2 (h X.unop)
  have : IsIso ((sheafToPresheaf J _).map f) := NatIso.isIso_of_isIso_app f.hom
  exact isIso_of_reflects_iso f (sheafToPresheaf J _)

variable (R) (F : C ⥤ D ⥤ D) (J : GrothendieckTopology C)

theorem bijective_map_mapsSheaf (e : L ⟶ L') {K : D} {X : C} {S : Sieve X} (hS : S ∈ J X)
    (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g → Function.Bijective fun x : (F.obj Y).obj K ⟶ L ↦ x ≫ e) :
    Function.Bijective ((((mapsSheaf J R F).map e).app (op K)).hom.app (op X)) :=
  bijective_sheafify_app (((mapsPresheaf R F).map e).app (op K)) hS fun _ g hg ↦
    (mapsToEquiv R).bijective.comp ((h g hg).comp (mapsToEquiv R).symm.bijective)

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- The sheaves of the maps to the objects of a distinguished triangle form an exact sequence. -/
theorem exact_map_mapsSheaf {T : Triangle D} (hT : T ∈ distTriang D) (K : D) :
    ∃ w, (ShortComplex.mk (((mapsSheaf J R F).map T.mor₁).app (op K))
      (((mapsSheaf J R F).map T.mor₂).app (op K)) w).Exact := by
  have w : ((mapsPresheaf R F).map T.mor₁).app (op K) ≫
      ((mapsPresheaf R F).map T.mor₂).app (op K) = 0 :=
    NatTrans.ext (funext fun X ↦ mapsTo_ext R fun x ↦ by
      refine (congrArg (((mapsTo R).map T.mor₂).app (op ((F.obj X.unop).obj K)))
        (map_app_mapsToEquiv T.mor₁ x)).trans ?_
      rw [map_app_mapsToEquiv, Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero, map_zero]
      rfl)
  have : (ShortComplex.mk _ _ w).Exact := by
    refine exact_of_evaluation fun X ↦ (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ?_
    obtain ⟨x, rfl⟩ := (mapsToEquiv R).surjective x
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hT x
      ((mapsToEquiv R).map_eq_zero_iff.1 ((map_app_mapsToEquiv T.mor₂ x).symm.trans hx))
    exact ⟨mapsToEquiv R y, (map_app_mapsToEquiv T.mor₁ y).trans (congrArg _ hy.symm)⟩
  exact ⟨_, this.map (presheafToSheaf J (ModuleCat.{0} R))⟩

/-- The sheaves of the maps to the shifts of objects are a homological functor of the target. -/
theorem isHomological_mapsSheaf (K : D) (j : ℤ) :
    ((shiftFunctor D j ⋙ mapsSheaf J R F).flip.obj (op K)).IsHomological where
  map_zero L L' := by
    have h : ((mapsPresheaf R F).map ((shiftFunctor D j).map (0 : L ⟶ L'))).app (op K) = 0 :=
      NatTrans.ext (funext fun X ↦ mapsTo_ext R fun x ↦ by
        refine (map_app_mapsToEquiv _ x).trans ?_
        rw [Functor.map_zero, comp_zero, map_zero]
        rfl)
    exact (congrArg (presheafToSheaf J _).map h).trans ((presheafToSheaf J _).map_zero _ _)
  exact T hT := by
    obtain ⟨_, h⟩ := exact_map_mapsSheaf R F J
      (distinguished_of_smul _ (Triangle.shift_distinguished T hT j)) K
    exact h

/-- The sheaves `Ext^j(K, L)` are a homological functor of `L`. -/
theorem isHomological_extSheaf {J : GrothendieckTopology C}
    [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]
    [LocallySmall.{0} (DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R)))]
    (K : DerivedCategory.Plus (Sheaf J (ModuleCat.{0} R))) (j : ℤ) :
    ((extSheaf J R j).obj (op K)).IsHomological :=
  isHomological_mapsSheaf _ _ _ K j

end WebsterWilliamson
