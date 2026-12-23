import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ConvolutionMembers
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows

/-!
# The fibre at the origin of the family of a pair is a member of the product

At the origin the family of a pair is the lift of the first object on graphs times the second.
Its lowest direct image to pairs is the twisted product of the members, so where the classes of
the product are universal the direct image of that to the windows is the member of the product.

## Main results

* `LanglandsSatake.nonempty_member_iso_of_pairFibre`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry MonoidalCategory
  DerivedCategory ClassicalLanglands.ProperComparison LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Values

variable {A A' B C D D' D'' : Type*} [Category A] [Category A'] [Category B] [Category C]
  [Category D] [Category D'] [Category D'']

/-- The value of a composite of three functors, read off the equation. -/
theorem obj_eq_of_eq_comp (F : A ⥤ B) (G : B ⥤ C) (G' : C ⥤ D) {K : A ⥤ D}
    (hK : K = F ⋙ G ⋙ G') (M : A) : K.obj M = G'.obj (G.obj (F.obj M)) := by
  subst hK
  rfl

/-- The value of a functor of two variables followed by a functor, read off the equation. -/
theorem obj_obj_eq_of_eq_comp (F : A ⥤ A') (E : A' ⥤ B ⥤ D) (G : D ⥤ D') {K : A ⥤ B ⥤ D'}
    (hK : K = F ⋙ E ⋙ (Functor.whiskeringRight _ _ _).obj G) (M : A) (N : B) :
    (K.obj M).obj N = G.obj ((E.obj (F.obj M)).obj N) := by
  subst hK
  rfl

end Values

section Steps

variable {k : Type u} [Field k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The value of a composite of functors whose last steps are direct images, at an object isomorphic
to the value of the first ones. -/
theorem nonempty_iso_of_steps {P : HolonomicPreservation.{u + 1} k} {S T T' : SmoothVariety k}
    {A A' B : Type*} [Category A] [Category A'] [Category B] (L : A ⥤ A')
    (E : A' ⥤ B ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj)) (π : S ⟶ T) (p : T ⟶ T')
    (d : ℤ) {R : SheafOfModules.{u} (differentialOperatorSheaf S.obj) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (hR : R = singleFunctor _ 0 ⋙ directImage π.hom ⋙ homologyFunctor _ d)
    {Q : A ⥤ B ⥤ SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (hQ : Q = L ⋙ E ⋙ (Functor.whiskeringRight _ _ _).obj R)
    {K : A ⥤ B ⥤ DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T'.obj))}
    (hK : K = Q ⋙ (Functor.whiskeringRight _ _ _).obj (singleFunctor _ 0 ⋙ directImage p.hom))
    (a : A) (b : B) {Z : Hol.{u + 1} S}
    (e : Z.obj ≅ (singleFunctor _ 0).obj ((E.obj (L.obj a)).obj b))
    {W : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T'.obj))}
    (e' : ((P.holPush p).obj (pushHomology (P := P) π Z d)).obj ≅ W) :
    Nonempty ((K.obj a).obj b ≅ W) := by
  subst hR hQ hK
  exact ⟨(directImage p.hom).mapIso ((singleFunctor _ 0).mapIso ((homologyFunctor _ d).mapIso
    ((directImage π.hom).mapIso e.symm))) ≪≫ e'⟩

omit [CharZero k] in
/-- Modules that are isomorphic when placed in degree zero are isomorphic. -/
theorem nonempty_iso_of_singleFunctor {Y Y' : Over (Spec (CommRingCat.of k))} (h : Y' = Y)
    {M N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hN : HEq N' N)
    {Z : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    {Z' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y'))} (hZ : HEq Z' Z)
    (e : (singleFunctor _ 0).obj M ⟶ Z) [IsIso e] (e' : Z' ≅ (singleFunctor _ 0).obj N') :
    Nonempty (N ≅ M) := by
  subst h
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hZ
  exact ⟨((singleFunctorCompHomologyFunctorIso _ 0).app N').symm ≪≫
    (homologyFunctor _ 0).mapIso ((asIso e ≪≫ e').symm) ≪≫
      (singleFunctorCompHomologyFunctorIso _ 0).app _⟩

end Steps

attribute [local instance] smooth_ambientPair smooth_graph_prod_lattice
  MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (ρ : MatrixRealisation k H)
  (B : HopfAlgebra.BorelTorus k H Λ) [MonoidalCategory (ρ.SatakeCategory B)]
  (ψ : ∀ (A C : ρ.SatakeCategory B) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ C).obj c))) (liftPair ρ B A C a b c) n)

include hG in
/-- **The direct image to the windows of the fibre at the origin is the member of the product.** -/
theorem nonempty_member_iso_of_pairFibre {a b : ℕ} (A C : ρ.SatakeCategory B)
    (huniv : IsUniversalFromZero ψ A C a b) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ (P : HolonomicPreservation.{u + 1} k)
      (E : Hol.{u + 1} (prodVariety (graphVariety ρ a b) (ambientVariety ρ a)))
      (_ : E.obj ≅ (singleFunctor _ 0).obj (((LanglandsSatake.externalProduct (graphAmbient ρ a b)
        (ρ.latticeAmbient a k)).obj (windowObj ρ B A a b)).obj (StableSystem.obj C.obj a)))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
      (_ : ((P.holPush (pairSnd ρ b b)).obj (pushHomology (P := P)
        (ObjectProperty.homMk (graphPair ρ a b) :
          prodVariety (graphVariety ρ a b) (ambientVariety ρ a) ⟶ ambientPair ρ b b) E
        (-(jetsDimension k H (2 * a) : ℤ)))).obj ≅ (singleFunctor _ 0).obj N₀),
      Nonempty (N₀ ≅ StableSystem.obj (A ⊗ C).obj b) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  intro P E eE N₀ eN
  obtain ⟨e, he, -⟩ := exists_maps_of_isUniversalFromZero hG ψ a b
  have := he A C huniv
  obtain ⟨c⟩ := nonempty_iso_of_steps (graphLift ρ a b)
    (LanglandsSatake.externalProduct (graphAmbient ρ a b) (ρ.latticeAmbient a k))
    (ObjectProperty.homMk (graphPair ρ a b) :
      prodVariety (graphVariety ρ a b) (ambientVariety ρ a) ⟶ ambientPair ρ b b) (pairSnd ρ b b)
    (-(jetsDimension k H (2 * a) : ℤ)) (R := pairDescent ρ a b) rfl (Q := twistedProduct ρ a b) rfl
    (K := convolution ρ a b) rfl (StableSystem.obj A.obj b) (StableSystem.obj C.obj a) eE eN
  exact nonempty_iso_of_singleFunctor (Y := ρ.latticeAmbient b k) (Y' := (ambientVariety ρ b).obj)
    rfl HEq.rfl HEq.rfl (e A C) c

end SatakePackage.LanglandsSatake

end
