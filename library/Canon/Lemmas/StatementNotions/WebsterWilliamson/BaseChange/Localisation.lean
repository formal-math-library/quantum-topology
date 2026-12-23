import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Localisation

/-!
# Localisation triangles after an extension of scalars

A localisation of a linear triangulated category extends to the idempotent completion of its
extension of scalars: its triangles are natural, so they pass to direct summands.

## Main results

* `WebsterWilliamson.ScalarExtension.isZero_of_comp`: a functor is zero, if it is so on the original
  category.
* `WebsterWilliamson.ScalarExtension.exists_isLocalisation`
-/

open CategoryTheory Limits Idempotents Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

/-- The triangles of a localisation are natural. -/
theorem StatementNotions.WebsterWilliamson.IsLocalisation.exists_natTrans {D : Type*} [Category* D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] {A C : D ⥤ D} [C.CommShift ℤ] [C.IsTriangulated] {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C}
    (h : IsLocalisation τ η) : ∃ δ : C ⟶ A ⋙ shiftFunctor D (1 : ℤ),
      ∀ X, Triangle.mk (τ.app X) (η.app X) (δ.app X) ∈ distTriang D := by
  choose δ hδ using h.1
  refine ⟨{ app := δ, naturality := fun X Y f ↦ ?_ }, hδ⟩
  obtain ⟨c, h₁, h₂⟩ := complete_distinguished_triangle_morphism _ _ (hδ X) (hδ Y) (A.map f) f
    (τ.naturality f).symm
  have := h.isIso_map_right X
  obtain rfl : c = C.map f := h.desc_unique (η.app X) (h₁.trans (η.naturality f))
  exact h₂.symm

namespace WebsterWilliamson.ScalarExtension

section

variable {R A C D : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C] [Category* D] [Preadditive D]

section

variable [Linear A D]

/-- A map of linear functors on an extension of scalars. It only has to be natural for the maps of
the original category. -/
def natTrans {F G : ScalarExtension R A C ⥤ D} [F.Additive] [F.Linear A] [G.Additive] [G.Linear A]
    (σ : of R A C ⋙ F ⟶ of R A C ⋙ G) : F ⟶ G where
  app X := σ.app X.obj
  naturality _ _ f := by
    induction f using hom_induction with
    | add f g hf hg =>
      rw [F.map_add, G.map_add, Preadditive.add_comp, hf, hg, Preadditive.comp_add]
    | homMk a f =>
      rw [← mul_one a, ← smul_homMk, F.map_smul, G.map_smul, Linear.smul_comp, Linear.comp_smul]
      exact congrArg _ (σ.naturality f)

variable {F G : Karoubi (ScalarExtension R A C) ⥤ D} [F.Additive] [F.Linear A] [G.Additive]
  [G.Linear A] (σ : (of R A C ⋙ toKaroubi _) ⋙ F ⟶ (of R A C ⋙ toKaroubi _) ⋙ G)

/-- A map of linear functors on the idempotent completion of an extension of scalars. It only has to
be natural for the maps of the original category. -/
def karoubiNatTrans : F ⟶ G :=
  whiskeringLeftObjToKaroubiFullyFaithful.preimage
    (natTrans (F := toKaroubi _ ⋙ F) (G := toKaroubi _ ⋙ G) σ)

theorem karoubiNatTrans_app (X : C) :
    (karoubiNatTrans σ).app ((of R A C ⋙ toKaroubi _).obj X) = σ.app X :=
  congr(($((whiskeringLeftObjToKaroubiFullyFaithful (D := D)).map_preimage
    (natTrans (F := toKaroubi _ ⋙ F) (G := toKaroubi _ ⋙ G) σ))).app X)

end

variable [Linear R D]

/-- A functor between idempotent completions of extensions of scalars is zero, if its restriction to
the original category is. -/
theorem isZero_of_comp {F : C ⥤ D} {F' : Karoubi (ScalarExtension R A C) ⥤
    Karoubi (ScalarExtension R A D)} [F'.PreservesZeroMorphisms]
    (e : (of R A C ⋙ toKaroubi _) ⋙ F' ≅ F ⋙ of R A D ⋙ toKaroubi _) (h : ∀ X, IsZero (F.obj X))
    (P : Karoubi (ScalarExtension R A C)) : IsZero (F'.obj P) := by
  obtain ⟨X, ⟨r⟩⟩ := exists_retract P
  exact .of_mono (r.map F').i (((of R A D ⋙ toKaroubi _).map_isZero (h X)).of_iso (e.app X))

end

/-- A localisation of a linear triangulated category extends to the idempotent completion of its
extension of scalars. -/
theorem exists_isLocalisation {R K D : Type*} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    [FaithfulSMul R K] [Algebra.IsAlgebraic R K] [Category* D] [Preadditive D] [Linear R D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Linear R] [Pretriangulated D] {A C : D ⥤ D} [C.CommShift ℤ]
    [C.IsTriangulated] {τ : A ⟶ 𝟭 D} {η : 𝟭 D ⟶ C} (h : IsLocalisation τ η)
    {A' C' : Karoubi (ScalarExtension R K D) ⥤ Karoubi (ScalarExtension R K D)} [A'.Additive]
    [A'.Linear K] [C'.Additive] [C'.Linear K]
    (a : (of R K D ⋙ toKaroubi _) ⋙ A' ≅ A ⋙ of R K D ⋙ toKaroubi _)
    (c : (of R K D ⋙ toKaroubi _) ⋙ C' ≅ C ⋙ of R K D ⋙ toKaroubi _) :
    ∃ (τ' : A' ⟶ 𝟭 _) (η' : 𝟭 _ ⟶ C'), IsLocalisation τ' η' := by
  let L := of R K D ⋙ toKaroubi _
  obtain ⟨δ, hδ⟩ := h.exists_natTrans
  let τ' : A' ⟶ 𝟭 _ := karoubiNatTrans (a.hom ≫ Functor.whiskerRight τ L)
  let η' : 𝟭 _ ⟶ C' := karoubiNatTrans (Functor.whiskerRight η L ≫ c.inv)
  let δ' : C' ⟶ A' ⋙ shiftFunctor _ (1 : ℤ) := karoubiNatTrans <|
    c.hom ≫ Functor.whiskerRight δ L ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft A (L.commShiftIso (1 : ℤ)).hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight a.inv _ ≫ (Functor.associator _ _ _).hom
  refine ⟨τ', η', fun P ↦ ⟨δ'.app P, ?_⟩, ?_, ?_⟩
  · obtain ⟨X, ⟨r⟩⟩ := exists_retract P
    refine ⟨_, hδ X, ⟨(r.map (Triangle.functorMk τ' η' δ')).trans (.ofIso ?_)⟩⟩
    refine Triangle.isoMk _ _ (a.app X) (Iso.refl _) (c.app X) ?_ ?_ ?_
    · exact (Category.comp_id _).trans (karoubiNatTrans_app _ X)
    · refine .trans ?_ (Category.id_comp _).symm
      refine (congrArg (· ≫ _) (karoubiNatTrans_app _ X)).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg _ (c.inv_hom_id_app X)).trans (Category.comp_id _)
    · have h (W X Y Z V : Karoubi (ScalarExtension R K D)) (f : W ⟶ X) (g : X ⟶ Y) (k : Y ⟶ Z)
        (s : V ≅ Z) : (f ≫ g ≫ 𝟙 _ ≫ k ≫ 𝟙 _ ≫ s.inv ≫ 𝟙 _) ≫ s.hom = f ≫ g ≫ k := by simp
      refine (congrArg (· ≫ _) (karoubiNatTrans_app _ X)).trans ?_
      exact h _ _ _ _ _ _ _ _ ((shiftFunctor _ (1 : ℤ)).mapIso (a.app X))
  · exact isZero_of_comp (F := C ⋙ A) (F' := C' ⋙ A') (Functor.isoWhiskerRight c A' ≪≫
      Functor.isoWhiskerLeft C a) h.2.1
  · exact isZero_of_comp (F := A ⋙ C) (F' := A' ⋙ C') (Functor.isoWhiskerRight a C' ≪≫
      Functor.isoWhiskerLeft A c) h.2.2

end WebsterWilliamson.ScalarExtension
