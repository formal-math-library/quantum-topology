import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ConvolutionPairing
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.Proofs.SystemMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopMultiplication
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves

/-!
# The products of the Satake category are universal

A system of products on chains of loops of the crystals of the Satake category consists of universal
arrows: the crystal of a product is the direct image of the product of the crystals.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_mul`
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsSpectral
  HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open ClassicalLanglands (pushforwardDModule)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  additiveColours additive_colourPullback additiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [MonoidalCategory (ρ.SatakeCategory P)]
  (hLM : ∀ U V, HasUniversalProduct L U V) [∀ U V : ρ.SatakeCategory P, Module.Finite k (U ⟶ V)]
  (M : LoopMultiplication (PullbackComp.sheaves k) (satakeCrystal L ⋙ toSheafColours _))

include hH hE hLE hLM in
/-- **The products of the Satake category** on chains of loops are universal. -/
theorem exists_isUniversalArrowTo_mul (U V : ρ.SatakeCategory P) :
    ∃ n, ∀ a b c, a + n ≤ b ∧ b + n ≤ c →
      (colourPullback (deRhamMap (bundlePair k H (0 : Fin 3) 2))).IsUniversalArrowTo
        (M.mul a b c U V) := by
  have := quasicategory_dgAlgebra k
  have : (satakeCrystal L).Additive := L.additive_toCrystals
    (fun n => hLE ▸ additive_levelCrystal ρ P (fun Z => (hE Z).isEquivalence) n) _ _ _ _
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).Additive :=
    LanglandsTheory.Hecke.additive_sheafToColours (isCoCartesianFamily_moduleFamilyProj k) _
  have : (toSheafColours (loopPrestack k H (Fin 2)).deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  obtain ⟨κ, hκ⟩ := exists_satakeArrow hH hE hLE (hLM U V)
  obtain ⟨n, hn⟩ := M.eq_zero U V
  refine ⟨n, fun a b c hab => ?_⟩
  let S := satakeCrystal L ⋙ toSheafColours (loopPrestack k H (Fin 2)).deRham
  obtain ⟨g, hg⟩ := (hκ _).2 (M.mul a b c U V)
  obtain ⟨g', rfl⟩ := (toSheafColours _).map_surjective g
  obtain ⟨φ, rfl⟩ := surjective_satakeCrystal_map hH hE hLE (U ⊗ V) g'
  have h (e : U ⊗ V ⟶ U ⊗ V) (he : φ ≫ e = 0) : e = 0 := by
    refine hn a b c hab e ?_
    have h₀ : S.map ((φ ≫ e : U ⊗ V ⟶ U ⊗ V)) = 0 := by rw [he, S.map_zero]
    refine (congrArg (· ≫ (colourPullback _).map (S.map e)) hg.symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (κ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      (congrArg (colourPullback _).map ((S.map_comp φ e).symm.trans h₀)))).trans ?_
    rw [Functor.map_zero, comp_zero]
  have h₁ : Function.Injective (Linear.leftComp k (U ⊗ V) φ) :=
    (injective_iff_map_eq_zero _).2 h
  obtain ⟨e, he : φ ≫ e = 𝟙 _⟩ := LinearMap.injective_iff_surjective.1 h₁ (𝟙 _)
  have he' : e ≫ φ = 𝟙 _ := sub_eq_zero.1 (h _ (by
    rw [Preadditive.comp_sub, ← Category.assoc, he, Category.id_comp, Category.comp_id, sub_self]))
  have : IsIso φ := ⟨e, he, he'⟩
  rw [← hg]
  exact (Functor.IsUniversalArrowTo.postcomp_iff (S.map φ) κ).2 hκ

end SatakeTheory.MainEquivalence
