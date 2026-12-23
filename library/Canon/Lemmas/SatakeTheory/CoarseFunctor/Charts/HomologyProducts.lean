import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.FamilyProducts

/-!
# The cohomology of products with objects in one degree

If a monoidal structure on a derived category is given by exact functors for objects in one degree,
the cohomology of such products consists of the values of these functors.  For modules the elements
of the two factors have products, naturally in both.

## Main results

* `SatakeTheory.nonempty_homology_product_iso`: cohomology.
* `SatakeTheory.exists_homology_products`: products of elements.
* `SatakeTheory.productsMapIso`: images of families of products.
-/

universe w w' u

open CategoryTheory Limits
open DerivedCategory (Q singleFunctor homologyFunctor)
open LanglandsSatake (derivedBifunctor derivedBifunctorHomologyIso)

noncomputable section

namespace SatakeTheory

section

variable {J 𝒜 A M B 𝒱 : Type*} [Category* J] [Category* 𝒜] [Category* A] [Category* M] [Category* B]
  [Category* 𝒱] [Abelian A] [HasDerivedCategory.{w} A] [Abelian M] [HasDerivedCategory.{w'} M]
  {S : A ⥤ M} [S.IsEquivalence] [S.Additive] {E : DerivedCategory A ⥤ B} [E.IsEquivalence]
  {C : DerivedCategory M ⥤ B} [C.IsEquivalence] (θ : S.mapDerivedCategory ⋙ C ≅ E)
  {V : B ⥤ 𝒱} [V.Full] [V.Faithful] {T : 𝒱 × 𝒱 ⥤ 𝒱} {κ : J ⥤ M} {G : J ⥤ A ⥤ A}
  [∀ j, (G.obj j).Additive] [∀ j, PreservesFiniteLimits (G.obj j)]
  [∀ j, PreservesFiniteColimits (G.obj j)]
  {d : ℤ} (t : Functor.uncurry.obj (derivedBifunctor G) ⋙ shiftFunctor _ (-d) ⋙ E ⋙ V ≅
    CategoryTheory.Prod.swap J _ ⋙
      (E ⋙ V).prod (κ ⋙ S.inv ⋙ singleFunctor A d ⋙ E ⋙ V) ⋙ T)

include θ in
/-- Cohomology of the objects that correspond under an exact equivalence. -/
theorem nonempty_inv_homology_iso (i : ℤ) :
    Nonempty (E.inv ⋙ homologyFunctor A i ⋙ S ≅ C.inv ⋙ homologyFunctor M i) :=
  ⟨Functor.isoWhiskerLeft E.inv ((S.mapDerivedHomologyIso i).symm ≪≫
      Functor.isoWhiskerLeft S.mapDerivedCategory (Functor.isoWhiskerRight
        C.asEquivalence.unitIso (homologyFunctor M i)) ≪≫
      Functor.isoWhiskerRight θ (C.inv ⋙ homologyFunctor M i)) ≪≫
    Functor.isoWhiskerRight E.asEquivalence.counitIso (C.inv ⋙ homologyFunctor M i)⟩

variable (κ S) in
/-- The objects in one degree that correspond under an exact equivalence. -/
def singleEquivalenceIso (m : ℤ) :
    κ ⋙ S.inv ⋙ singleFunctor A m ⋙ E ≅ κ ⋙ singleFunctor M m ⋙ C :=
  Functor.isoWhiskerLeft (κ ⋙ S.inv) (Functor.isoWhiskerLeft (singleFunctor A m) θ.symm ≪≫
      Functor.isoWhiskerRight (S.mapDerivedCategorySingleFunctor m) C) ≪≫
    Functor.isoWhiskerLeft κ (Functor.isoWhiskerRight S.asEquivalence.counitIso
      (singleFunctor M m ⋙ C))

variable {a : 𝒜 ⥤ B} {b : J ⥤ B} (β : b ≅ κ ⋙ singleFunctor M d ⋙ C) {P : J × 𝒜 ⥤ B}
  (p : P ⋙ V ≅ CategoryTheory.Prod.swap J 𝒜 ⋙ (a ⋙ V).prod (b ⋙ V) ⋙ T)

include θ t β p in
/-- **Cohomology of products with objects in one degree.** -/
theorem nonempty_homology_product_iso {i j : ℤ} (hj : j + d = i) :
    Nonempty (P ⋙ C.inv ⋙ homologyFunctor M i ≅
      (𝟭 J).prod (a ⋙ C.inv ⋙ homologyFunctor M j ⋙ S.inv) ⋙ Functor.uncurry.obj G ⋙ S) := by
  obtain ⟨h⟩ := nonempty_inv_homology_iso θ i
  obtain ⟨h'⟩ := nonempty_inv_homology_iso θ j
  let β' : b ⋙ V ≅ κ ⋙ S.inv ⋙ singleFunctor A d ⋙ E ⋙ V :=
    Functor.isoWhiskerRight (β ≪≫ (singleEquivalenceIso S θ κ d).symm) V
  let α : a ⋙ V ≅ (a ⋙ E.inv) ⋙ E ⋙ V :=
    Functor.isoWhiskerLeft a (Functor.isoWhiskerRight E.asEquivalence.counitIso.symm V)
  let q : P ≅ (𝟭 J).prod (a ⋙ E.inv) ⋙ Functor.uncurry.obj (derivedBifunctor G) ⋙
      shiftFunctor _ (-d) ⋙ E :=
    ((Functor.FullyFaithful.ofFullyFaithful V).whiskeringRight _).preimageIso (p ≪≫
      Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J 𝒜)
        (Functor.isoWhiskerRight (NatIso.prod α β') T) ≪≫
      Functor.isoWhiskerLeft ((𝟭 J).prod (a ⋙ E.inv)) t.symm)
  let r : a ⋙ E.inv ⋙ homologyFunctor A j ≅ a ⋙ C.inv ⋙ homologyFunctor M j ⋙ S.inv :=
    Functor.isoWhiskerLeft (a ⋙ E.inv ⋙ homologyFunctor A j) S.asEquivalence.unitIso ≪≫
      Functor.isoWhiskerLeft a (Functor.isoWhiskerRight h' S.inv)
  let U := (𝟭 J).prod (a ⋙ E.inv) ⋙ Functor.uncurry.obj (derivedBifunctor G)
  exact ⟨Functor.isoWhiskerLeft P h.symm ≪≫ Functor.isoWhiskerRight q _ ≪≫
    Functor.isoWhiskerLeft (U ⋙ shiftFunctor _ (-d))
      (Functor.isoWhiskerRight E.asEquivalence.unitIso.symm (homologyFunctor A i ⋙ S)) ≪≫
    Functor.isoWhiskerLeft U
      (Functor.isoWhiskerRight ((homologyFunctor A 0).shiftIso (-d) i j (by omega)) S) ≪≫
    Functor.isoWhiskerLeft ((𝟭 J).prod (a ⋙ E.inv))
      (Functor.isoWhiskerRight (derivedBifunctorHomologyIso G j) S) ≪≫
    Functor.isoWhiskerRight (NatIso.prod (Iso.refl (𝟭 J)) r) (Functor.uncurry.obj G ⋙ S)⟩

end

section

variable {J 𝒜 B : Type*} [Category* J] [Category* 𝒜] [Category* B] {D : Type u} [Ring D]

/-- Natural products of the values of a functor of two variables, in families. -/
theorem exists_products_of_iso {I : ModuleCat.{u} D ⥤ B} {S : B ⥤ ModuleCat.{u} D}
    (ε : I ⋙ S ≅ 𝟭 _) {T : B × B ⥤ B} {p : ∀ M N : B, S.obj M →+ S.obj N →+ S.obj (T.obj (M, N))}
    (hp : ∀ {M M' N N' : B} (f : M ⟶ M') (g : N ⟶ N') x y,
      S.map (T.map ((f, g) : (M, N) ⟶ (M', N'))) (p M N x y) = p M' N' (S.map f x) (S.map g y))
    {κ : J ⥤ ModuleCat.{u} D} {h : 𝒜 ⥤ ModuleCat.{u} D} {P : J × 𝒜 ⥤ ModuleCat.{u} D}
    (q : P ≅ (𝟭 J).prod (h ⋙ I) ⋙
      Functor.uncurry.obj ((κ ⋙ I) ⋙ (Functor.curry.obj T).flip) ⋙ S) :
    ∃ τ : ∀ (j : J) (F : 𝒜), h.obj F →+ κ.obj j →+ P.obj (j, F),
      (∀ {j j' : J} (f : j ⟶ j') {F F' : 𝒜} (g : F ⟶ F') (x : h.obj F) (y : κ.obj j),
        P.map ((f, g) : (j, F) ⟶ (j', F')) (τ j F x y) = τ j' F' (h.map g x) (κ.map f y)) ∧
      ∀ j F, ∃ t : S.obj (T.obj (I.obj (h.obj F), I.obj (κ.obj j))) ≅ P.obj (j, F), ∀ x y,
        τ j F x y = t.hom (p _ _ (ε.inv.app (h.obj F) x) (ε.inv.app (κ.obj j) y)) := by
  let s (M : ModuleCat.{u} D) : M →+ S.obj (I.obj M) := (ε.inv.app M).hom.toAddMonoidHom
  refine ⟨fun j F => (((p (I.obj (h.obj F)) (I.obj (κ.obj j))).comp (s _)).compl₂ (s _)).compr₂
    (q.inv.app (j, F)).hom.toAddMonoidHom, fun {j j'} f {F F'} g x y => ?_,
      fun j F => ⟨(q.app (j, F)).symm, fun _ _ => rfl⟩⟩
  have h₁ := congrArg (fun φ => φ (p (I.obj (h.obj F)) (I.obj (κ.obj j))
    (ε.inv.app (h.obj F) x) (ε.inv.app (κ.obj j) y)))
    (q.inv.naturality ((f, g) : (j, F) ⟶ (j', F')))
  have h₀ : (Functor.uncurry.obj ((κ ⋙ I) ⋙ (Functor.curry.obj T).flip)).map
      ((f, I.map (h.map g)) : (j, I.obj (h.obj F)) ⟶ (j', I.obj (h.obj F'))) =
      T.map ((I.map (h.map g), I.map (κ.map f)) :
        (I.obj (h.obj F), I.obj (κ.obj j)) ⟶ (I.obj (h.obj F'), I.obj (κ.obj j'))) :=
    (T.map_comp _ _).symm.trans (congrArg T.map
      (CategoryTheory.Prod.hom_ext (Category.id_comp _) (Category.comp_id _)))
  have h₂ := hp (I.map (h.map g)) (I.map (κ.map f)) (ε.inv.app (h.obj F) x)
    (ε.inv.app (κ.obj j) y)
  have h₃ := congrArg (fun φ => φ x) (ε.inv.naturality (h.map g))
  have h₄ := congrArg (fun φ => φ y) (ε.inv.naturality (κ.map f))
  refine h₁.symm.trans (congrArg (q.inv.app (j', F')) (Eq.trans ?_
    (h₂.trans (congrArg₂ (fun z w => p _ _ z w) h₃.symm h₄.symm))))
  exact congrArg (fun φ => S.map φ (p (I.obj (h.obj F)) (I.obj (κ.obj j))
    (ε.inv.app (h.obj F) x) (ε.inv.app (κ.obj j) y))) h₀

end

section

variable {J 𝒜 A B 𝒱 : Type*} [Category* J] [Category* 𝒜] [Category* A] [Category* B] [Category* 𝒱]
  [Abelian A] [HasDerivedCategory.{w} A] {D : Type u} [Ring D]
  [HasDerivedCategory.{w'} (ModuleCat.{u} D)] {S : A ⥤ ModuleCat.{u} D} [S.IsEquivalence]
  [S.Additive] {E : DerivedCategory A ⥤ B} [E.IsEquivalence]
  {C : DerivedCategory (ModuleCat.{u} D) ⥤ B} [C.IsEquivalence] (θ : S.mapDerivedCategory ⋙ C ≅ E)
  {V : B ⥤ 𝒱} [V.Full] [V.Faithful] {T : 𝒱 × 𝒱 ⥤ 𝒱} {κ : J ⥤ ModuleCat.{u} D} {G : J ⥤ A ⥤ A}
  [∀ j, (G.obj j).Additive] [∀ j, PreservesFiniteLimits (G.obj j)]
  [∀ j, PreservesFiniteColimits (G.obj j)]
  {d : ℤ} (t : Functor.uncurry.obj (derivedBifunctor G) ⋙ shiftFunctor _ (-d) ⋙ E ⋙ V ≅
    CategoryTheory.Prod.swap J _ ⋙
      (E ⋙ V).prod ((κ ⋙ S.inv) ⋙ singleFunctor A d ⋙ E ⋙ V) ⋙ T)
  {a : 𝒜 ⥤ B} {b : J ⥤ B} (β : b ≅ κ ⋙ singleFunctor _ d ⋙ C) {P : J × 𝒜 ⥤ B}
  (p : P ⋙ V ≅ CategoryTheory.Prod.swap J 𝒜 ⋙ (a ⋙ V).prod (b ⋙ V) ⋙ T)
  {m : A × A ⥤ A} (hG : G = (κ ⋙ S.inv) ⋙ (Functor.curry.obj m).flip)
  {π : ∀ M N : A, S.obj M →+ S.obj N →+ S.obj (m.obj (M, N))}
  (hπ : ∀ {M M' N N' : A} (f : M ⟶ M') (g : N ⟶ N') x y,
    S.map (m.map ((f, g) : (M, N) ⟶ (M', N'))) (π M N x y) = π M' N' (S.map f x) (S.map g y))

include θ t β p hG hπ in
/-- **Products on the cohomology** of products with objects in one degree. -/
theorem exists_homology_products {i i' : ℤ} (hi : i' + d = i) :
    ∃ τ : ∀ (j : J) (F : 𝒜), (a ⋙ C.inv ⋙ homologyFunctor _ i').obj F →+ κ.obj j →+
        (P ⋙ C.inv ⋙ homologyFunctor _ i).obj (j, F),
      (∀ {j j' : J} (f : j ⟶ j') {F F' : 𝒜} (g : F ⟶ F') x (y : κ.obj j),
        (P ⋙ C.inv ⋙ homologyFunctor _ i).map ((f, g) : (j, F) ⟶ (j', F')) (τ j F x y) =
          τ j' F' ((a ⋙ C.inv ⋙ homologyFunctor _ i').map g x) (κ.map f y)) ∧
      ∀ j F, ∃ t : S.obj (m.obj (S.inv.obj ((a ⋙ C.inv ⋙ homologyFunctor _ i').obj F),
          S.inv.obj (κ.obj j))) ≅ (P ⋙ C.inv ⋙ homologyFunctor _ i).obj (j, F), ∀ x y,
        τ j F x y = t.hom (π _ _ (S.asEquivalence.counitIso.inv.app _ x)
          (S.asEquivalence.counitIso.inv.app _ y)) := by
  subst hG
  obtain ⟨q⟩ := nonempty_homology_product_iso θ t β p hi
  exact exists_products_of_iso (I := S.inv) (S := S) S.asEquivalence.counitIso hπ q

end

section

variable {J 𝒜 B B' 𝒱 𝒱' : Type*} [Category* J] [Category* 𝒜] [Category* B] [Category* B']
  [Category* 𝒱] [Category* 𝒱'] {a : 𝒜 ⥤ B} {b : J ⥤ B} {P : J × 𝒜 ⥤ B} {V : B ⥤ 𝒱}
  {V' : B' ⥤ 𝒱'} {H : B ⥤ B'} {Φ : 𝒱 ⥤ 𝒱'} {T : 𝒱 × 𝒱 ⥤ 𝒱} {T' : 𝒱' × 𝒱' ⥤ 𝒱'}

/-- Images of families of products under a functor that is compatible with products. -/
def productsMapIso (e : H ⋙ V' ≅ V ⋙ Φ) (μ : T ⋙ Φ ≅ Φ.prod Φ ⋙ T')
    (p : P ⋙ V ≅ CategoryTheory.Prod.swap J 𝒜 ⋙ (a ⋙ V).prod (b ⋙ V) ⋙ T) :
    (P ⋙ H) ⋙ V' ≅ CategoryTheory.Prod.swap J 𝒜 ⋙ ((a ⋙ H) ⋙ V').prod ((b ⋙ H) ⋙ V') ⋙ T' :=
  Functor.isoWhiskerLeft P e ≪≫ Functor.isoWhiskerRight p Φ ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J 𝒜 ⋙ (a ⋙ V).prod (b ⋙ V)) μ ≪≫
    Functor.isoWhiskerLeft (CategoryTheory.Prod.swap J 𝒜) (Functor.isoWhiskerRight
      (NatIso.prod (Functor.isoWhiskerLeft a e.symm) (Functor.isoWhiskerLeft b e.symm)) T')

end

end SatakeTheory

end
