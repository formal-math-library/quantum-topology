import Canon.Lemmas.LanglandsStatement.Satake.ConvolutionMembers
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.TwistedProduct
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateStrata

/-!
# The members of a product as direct images of twisted products

When the product of the Satake category has the convolutions as its members, the member of
`A ⊗ B` at a level `a + N` is, for large `a` and `N`, the direct image along the second projection
of the twisted product of the members of `A` and `B`, a holonomic module in degree zero.

## Main results

* `SatakeTheory.exists_push_twistedProduct_iso_member`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X} [MonoidalCategory (ρ.SatakeCategory P)]

omit [IsAlgClosed k] [CharZero k] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- An isomorphism onto a value of `K = T ⋙ G ⋙ G'`, a functor of two variables. -/
theorem nonempty_iso_of_eq_comp₂ {A B D D' D'' : Type*} [Category A] [Category B] [Category D]
    [Category D'] [Category D''] (T : A ⥤ B ⥤ D) (G : D ⥤ D') (G' : D' ⥤ D'') {K : A ⥤ B ⥤ D''}
    (hK : K = T ⋙ (Functor.whiskeringRight _ _ _).obj (G ⋙ G')) {M : A} {N : B} {Z : D''}
    (e : Z ⟶ (K.obj M).obj N) [IsIso e] : Nonempty (G'.obj (G.obj ((T.obj M).obj N)) ≅ Z) := by
  subst hK
  exact ⟨(asIso e).symm⟩

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A module that is the convolution is the direct image of the twisted product. -/
theorem isDirectImage_of_isIso {a b : ℕ}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient b k)))]
    {A C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (e : (singleFunctor _ 0).obj C ⟶ ((convolution ρ a b).obj A).obj B) [IsIso e] :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
    IsDirectImage (X := pairAmbient ρ b) (Y := ρ.latticeAmbient b k) prod.snd
      (((twistedProduct ρ a b).obj A).obj B) C :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
  ⟨nonempty_iso_of_eq_comp₂ (twistedProduct ρ a b) (singleFunctor _ 0) (directImage prod.snd)
    (K := convolution ρ a b) rfl e⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
include hG in
/-- **The member of a product is the direct image of the twisted product.** -/
theorem exists_push_twistedProduct_iso_member (hM : ρ.HasConvolutionMembers P)
    (A B : ρ.SatakeCategory P) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ∃ n₀, ∀ a N, n₀ ≤ a → n₀ ≤ N →
      IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj
        (StableSystem.obj A.obj (a + N))).obj (StableSystem.obj B.obj a)) ∧
      IsDirectImage (X := pairAmbient ρ (a + N)) (Y := ρ.latticeAmbient (a + N) k) prod.snd
        (((twistedProduct ρ a (a + N)).obj
          (StableSystem.obj A.obj (a + N))).obj (StableSystem.obj B.obj a))
        (StableSystem.obj (A ⊗ B).obj (a + N)) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨e, he⟩ := hM
  obtain ⟨n₁, h₁⟩ := he A B
  obtain ⟨nA, hnA⟩ := A.property
  obtain ⟨nB, hnB⟩ := B.property
  refine ⟨n₁ + nA + nB, fun a N ha hN => ⟨?_, ?_⟩⟩
  · have : Algebra.Smooth k H := hG.1
    have := smooth_graphAmbient ρ a (a + N)
    have := (graphPairs ρ a (a + N)).property.1
    have := (ambientPair ρ (a + N) (a + N)).property.1
    rw [twistedProduct_obj_obj_eq ρ]
    exact ((Q.holPush (pairVarietyHom ρ a (a + N))).obj ⟨_, holonomicComplexes_single _ <|
      isHolonomicDModule_externalProduct (graphPairs ρ a (a + N)).property.1
        (isHolonomicDModule_graphLift ρ (a := a) (hnA (a + N) (by omega)).1)
        (hnB a (by omega)).1⟩).property.2 (-(jetsDimension k H (2 * a) : ℤ))
  · have := h₁ a (a + N) (by omega) (by omega)
    exact isDirectImage_of_isIso (e A B a (a + N))

end SatakePackage.SatakeTheory

end
