import Canon.LanglandsSatake.Convolution
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ConvolutionSatake

/-!
# Convolution of Satake modules is a Satake module in degree zero

For Satake modules `A` and `B` of levels `b ≥ a` whose twisted exterior product has charts, the
convolution `A ⋆ B` is an object of the Satake category of level `b` placed in degree zero.

## Main results

* `LanglandsSatake.exists_convolution_iso_single`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- A functor of two variables which is a product pushed along `π` in degree `n` and pushed again
has as value the pushed cohomology of that product. -/
theorem nonempty_iso_of_eq_pushHomology {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [I : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {A A' B : Type*} [Category A] [Category A'] [Category B] {Q : HolonomicPreservation.{u + 1} k}
    {S T U : SmoothVariety k} {π : S ⟶ T} {p : T ⟶ U} {n : ℤ} {F : A ⥤ A'}
    {G : A' ⥤ B ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    (F₀ : A ⥤ B ⥤ DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf U.obj)))
    (hF : F₀ = (F ⋙ G ⋙ (Functor.whiskeringRight _ _ _).obj
        (singleFunctor _ 0 ⋙ directImage π.hom ⋙ homologyFunctor _ n)) ⋙
      (Functor.whiskeringRight _ _ _).obj (singleFunctor _ 0 ⋙ directImage p.hom))
    (a : A) (b : B)
    {h : holonomicComplexes S.obj ((singleFunctor _ 0).obj ((G.obj (F.obj a)).obj b))}
    {C : SheafOfModules.{u} (differentialOperatorSheaf U.obj)}
    (e : ((Q.holPush p).obj (pushHomology (P := Q) π
        ⟨(singleFunctor _ 0).obj ((G.obj (F.obj a)).obj b), h⟩ n)).obj ≅
      (singleFunctor _ 0).obj C)
    {V : Over (Spec (CommRingCat.of k))} (hV : U.obj = V)
    {i : HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf V))}
    (hi : I V = i)
    {F₁ : A ⥤ B ⥤ DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf V))}
    (hF₁ : HEq F₀ F₁) {D : SheafOfModules.{u} (differentialOperatorSheaf V)} (hD : HEq C D) :
    Nonempty ((F₁.obj a).obj b ≅ (singleFunctor _ 0).obj D) := by
  subst hF hV hi
  cases hF₁
  cases hD
  exact ⟨e⟩

include hG in
/-- **Convolution is exact.** With charts, the convolution of two Satake modules is a Satake
module in degree zero. -/
theorem exists_convolution_iso_single {a b : ℕ} (hab : a ≤ b) (A : ρ.SatakeModule P b)
    (B : ρ.SatakeModule P a) {J : SmoothVariety k}
    (hc : letI : ∀ Y : Over (Spec (CommRingCat.of k)),
          HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
        fun _ => HasDerivedCategory.standard _
      HasTwistedCharts (X := ambientPair ρ b a) (T := ambientPair ρ b b) (pairVarietyHom ρ a b) J
        (jetsDimension k H (2 * a))
        (((externalProduct _ _).obj ((graphLift ρ a b).obj A.obj)).obj B.obj)
        (((externalProduct _ _).obj A.obj).obj B.obj) (IsTwistedPoint ρ)) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    ∃ C : ρ.SatakeModule P b, Nonempty
      (((convolution ρ a b).obj A.obj).obj B.obj ≅ (singleFunctor _ 0).obj C.obj) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  obtain ⟨C, hC, ⟨e⟩⟩ := exists_isSatakeModule_push_twistedProduct ρ hG P I A.property B.property
    hc hab (-(jetsDimension k H (2 * a) : ℤ))
  refine ⟨⟨C, hC⟩, ?_⟩
  apply nonempty_iso_of_eq_pushHomology (T := ambientPair ρ b b) (U := ambientVariety ρ b)
    (π := pairVarietyHom ρ a b) (p := pairSnd ρ b b) (convolution ρ a b) rfl A.obj B.obj e
  all_goals rfl

end SatakePackage.LanglandsSatake

end
