import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.DerivedSingle

/-!
# Exact families on derived categories and products with objects in one degree

A functor of two complexes that is given by total complexes is, with an object in one degree as
second complex, the shifted product of the terms with the object.  If the product with the object is
exact this describes a monoidal structure on the derived category, naturally in both variables.

## Main results

* `SatakeTheory.nonempty_complexFamily_iso`: complexes.
* `SatakeTheory.nonempty_derivedFamily_iso`: derived categories.
-/

universe w

open CategoryTheory Limits HomologicalComplex
open ComplexShape (up)

noncomputable section

namespace SatakeTheory

section

variable {J J' A A' B B' : Type*} [Category* J] [Category* J'] [Category* A] [Category* A']
  [Category* B] [Category* B'] [Preadditive A] [Preadditive A'] [Preadditive B] [Preadditive B']

/-- Families of functors on complexes that correspond under functors of all categories. -/
def complexFamilyComp {E : J ⥤ A ⥤ B} {E' : J' ⥤ A' ⥤ B'} [∀ j, (E.obj j).Additive]
    [∀ j, (E'.obj j).Additive] {a : J ⥤ J'} {b : A ⥤ A'} {c : B ⥤ B'} [b.Additive] [c.Additive]
    (i : Functor.uncurry.obj E ⋙ c ≅ a.prod b ⋙ Functor.uncurry.obj E') :
    complexFamily E ⋙ c.mapHomologicalComplex (up ℤ) ≅
      a.prod (b.mapHomologicalComplex (up ℤ)) ⋙ complexFamily E' :=
  NatIso.ofComponents (fun K => Hom.isoOfComponents (fun n => i.app (K.1, K.2.X n)) fun n m _ => by
      have h := i.hom.naturality ((𝟙 K.1, K.2.d n m) : (K.1, K.2.X n) ⟶ (K.1, K.2.X m))
      have h' : c.map ((E.obj K.1).map (K.2.d n m)) ≫ i.hom.app (K.1, K.2.X m) =
          i.hom.app (K.1, K.2.X n) ≫ (E'.obj (a.obj K.1)).map (b.map (K.2.d n m)) := by
        simpa using h
      exact h'.symm) fun {K L} φ => HomologicalComplex.hom_ext _ _ fun n =>
    i.hom.naturality ((φ.1, φ.2.f n) : (K.1, K.2.X n) ⟶ (L.1, L.2.X n))

end

section

variable {J A A' K : Type*} [Category* J] [Category* A] [Category* A'] [Category* K]
  [Preadditive A] [Preadditive A'] [HasZeroObject A'] {a : A ⥤ A'} [a.Additive]
  [(a.mapHomologicalComplex (up ℤ)).Full] [(a.mapHomologicalComplex (up ℤ)).Faithful]
  {κ : J ⥤ A} {E : J ⥤ A ⥤ A} [∀ j, (E.obj j).Additive] {T : A' ⥤ A' ⥤ A'} [T.Additive]
  [∀ X, (T.obj X).Additive] [∀ N, (T.flip.obj N).Additive]
  [∀ L : HomologicalComplex₂ A' (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  (e : Functor.uncurry.obj E ⋙ a ≅ (κ ⋙ a).prod a ⋙ Functor.uncurry.obj T.flip)
  {f : K ⥤ CochainComplex A ℤ} {ι : K ⥤ CochainComplex A' ℤ}
  (c : f ⋙ a.mapHomologicalComplex (up ℤ) ≅ ι) {m : K × K ⥤ K} (i : m ⋙ ι ≅ ι.prod ι ⋙ totalPairs T)
  {s : J ⥤ K} {d : ℤ} (δ : s ⋙ ι ≅ κ ⋙ a ⋙ single A' (up ℤ) d)

variable (T d) in
/-- The products of complexes with one object are, up to shifts, their total products with the
object in one degree. -/
theorem nonempty_singleTotal_iso : Nonempty (complexFamily T.flip ⋙ shiftFunctor _ (-d) ≅
    CategoryTheory.Prod.swap _ _ ⋙ (𝟭 _).prod (single A' (up ℤ) d) ⋙ totalPairs T) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = -d' := ⟨-d, (neg_neg d).symm⟩
  rw [neg_neg]
  exact ⟨singleRightIso T d⟩

include e c i δ in
/-- **Total products with objects in one degree** in a subcategory. -/
theorem nonempty_complexFamily_iso : Nonempty ((𝟭 J).prod f ⋙ complexFamily E ⋙
    shiftFunctor _ (-d) ≅ CategoryTheory.Prod.swap J K ⋙ (𝟭 K).prod s ⋙ m ⋙ f) := by
  obtain ⟨t⟩ := nonempty_singleTotal_iso T d
  let a' := a.mapHomologicalComplex (up ℤ)
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful a').whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft ((𝟭 J).prod f ⋙ complexFamily E) (a'.commShiftIso (-d)) ≪≫
        Functor.isoWhiskerLeft ((𝟭 J).prod f)
          (Functor.isoWhiskerRight (complexFamilyComp e) (shiftFunctor _ (-d))) ≪≫
        Functor.isoWhiskerRight (NatIso.prod (Iso.refl (κ ⋙ a)) c)
          (complexFamily T.flip ⋙ shiftFunctor _ (-d)) ≪≫
        Functor.isoWhiskerLeft ((κ ⋙ a).prod ι) t ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J K)
          (Functor.isoWhiskerRight (NatIso.prod (Iso.refl ι) δ.symm) (totalPairs T)) ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J K ⋙ (𝟭 K).prod s) i.symm ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J K ⋙ (𝟭 K).prod s ⋙ m) c.symm)⟩

end

section

variable {J A K B 𝒱 : Type*} [Category* J] [Category* A] [Category* K] [Category* B] [Category* 𝒱]
  [Abelian A] [HasDerivedCategory.{w} A] {κ : J ⥤ A} (E : J ⥤ A ⥤ A) [∀ j, (E.obj j).Additive]
  [∀ j, PreservesFiniteLimits (E.obj j)] [∀ j, PreservesFiniteColimits (E.obj j)]
  {f : K ⥤ CochainComplex A ℤ} {W : MorphismProperty K} [W.ContainsIdentities]
  [(f ⋙ DerivedCategory.Q).IsLocalization W] {m : K × K ⥤ K} {s : J ⥤ K}
  {d : ℤ} (e : (𝟭 J).prod f ⋙ complexFamily E ⋙ shiftFunctor _ (-d) ≅
    CategoryTheory.Prod.swap J K ⋙ (𝟭 K).prod s ⋙ m ⋙ f)
  (δ : s ⋙ f ≅ κ ⋙ single A (up ℤ) d) {F : DerivedCategory A ⥤ B} {V : B ⥤ 𝒱} {T : 𝒱 × 𝒱 ⥤ 𝒱}
  {N : K ⥤ B} (n : f ⋙ DerivedCategory.Q ⋙ F ≅ N) (i : m ⋙ N ⋙ V ≅ (N ⋙ V).prod (N ⋙ V) ⋙ T)

open DerivedCategory (Q singleFunctor singleFunctorIsoCompQ) in
include W e δ n i in
/-- **Exact families on derived categories that are products with objects in one degree.** -/
theorem nonempty_derivedFamily_iso : Nonempty (Functor.uncurry.obj
    (LanglandsSatake.derivedBifunctor E) ⋙ shiftFunctor _ (-d) ⋙ F ⋙ V ≅
      CategoryTheory.Prod.swap J _ ⋙ (F ⋙ V).prod (κ ⋙ singleFunctor A d ⋙ F ⋙ V) ⋙ T) :=
  let u : s ⋙ N ⋙ V ≅ κ ⋙ singleFunctor A d ⋙ F ⋙ V :=
    Functor.isoWhiskerLeft s (Functor.isoWhiskerRight n.symm V) ≪≫
      Functor.isoWhiskerRight δ (Q ⋙ F ⋙ V) ≪≫ Functor.isoWhiskerLeft κ
        (Functor.isoWhiskerRight (singleFunctorIsoCompQ A d).symm (F ⋙ V))
  ⟨(Localization.fullyFaithfulWhiskeringLeft ((𝟭 J).prod (f ⋙ Q))
    ((MorphismProperty.isomorphisms J).prod W) _).preimageIso
      (Functor.isoWhiskerLeft ((𝟭 J).prod f) (Functor.isoWhiskerRight (complexFamilyFactors E)
          (shiftFunctor _ (-d) ⋙ F ⋙ V)) ≪≫
        Functor.isoWhiskerLeft ((𝟭 J).prod f ⋙ complexFamily E)
          (Functor.isoWhiskerRight (Q.commShiftIso (-d)).symm (F ⋙ V)) ≪≫
        Functor.isoWhiskerRight e (Q ⋙ F ⋙ V) ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J K ⋙ (𝟭 K).prod s ⋙ m)
          (Functor.isoWhiskerRight n V) ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J K ⋙ (𝟭 K).prod s) i ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J K) (Functor.isoWhiskerRight
          (NatIso.prod (Functor.isoWhiskerRight n.symm V) u) T))⟩

end

end SatakeTheory

end
