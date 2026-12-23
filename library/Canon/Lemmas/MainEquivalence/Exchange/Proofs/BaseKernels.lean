import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExchangedCrystals
import Canon.Lemmas.MainEquivalence.Kernels.BasePoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels

/-!
# Satake kernels at the base point

The kernel of an object of the Satake category on pairs of a point of the affine Grassmannian and
the base point is its crystal with the two bundles exchanged.  This is the crystal of another
object, if the Satake category is semisimple.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pairWithBaseToExchange`: pairs with the base point are exchanged.
* `SatakeTheory.MainEquivalence.exists_satakeKernel_iso`: the kernels at the base point.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSpectral LanglandsStatement
  LanglandsSatake HopfAlgebra InfinityCat.Operators
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- The pair of a point of the affine Grassmannian and the base point is the chain of the point with
its two bundles exchanged. -/
def pairWithBaseToExchange (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    (pairWithBase k H).comp (lastPair k H) ⟶ (framedToLoops k H 1).comp (exchange k H) where
  app (P : FramedChain k H 1) :=
    (⟨DiscChange.id P.base, 1, Fin.forall_fin_two.2 ⟨by
      change (P.loop 0)⁻¹ * 1 * P.loop 0 ∈ _
      rw [mul_one, inv_mul_cancel]
      exact one_mem _, by
      change 1⁻¹ * 1 * (DiscChange.id P.base).loops H 1 ∈ _
      rw [map_one, mul_one, inv_mul_cancel]
      exact one_mem _⟩⟩ : LoopChain.Hom
        (⟨P.base, (Fin.cons 1 ![P.loop 0, 1] : Fin 3 → _) ∘ ![1, 2]⟩ : LoopChain k H (Fin 2))
        ⟨P.base, (Fin.cons 1 P.loop : Fin 2 → _) ∘ ![1, 0]⟩)
  naturality (P Q : FramedChain k H 1) (f : FramedChain.Hom P Q) := LoopChain.Hom.ext
    (by
      change (DiscChange.ofUnit f.base 1).comp (DiscChange.id Q.base) =
        (DiscChange.id P.base).comp (DiscChange.ofUnit f.base 1)
      rw [← DiscChange.ofUnit_id_one, ← DiscChange.ofUnit_id_one, ← DiscChange.ofUnit_comp_one,
        ← DiscChange.ofUnit_comp_one, Category.comp_id, Category.id_comp])
    (by
      change 1 * (DiscChange.id Q.base).loops H 1 = 1 * (DiscChange.ofUnit f.base 1).loops H 1
      rw [map_one, map_one])
  isHomLift' (P : FramedChain k H 1) := IsHomLift.of_fac' _ _ _ rfl rfl
    ((Category.id_comp (𝟙 P.base ≫ 𝟙 P.base)).trans (Category.comp_id (𝟙 P.base))).symm

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) (hρ : IsSelfDual ρ)
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙ (SSet.hoFunctor.map
        (Prestack.underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))

include hH hE hLE hρ hloc hpull

/-- **Crystals of the Satake category on the affine Grassmannian** are kernels of the Satake
category at the base point. -/
theorem exists_satakeKernel_iso [IsSemisimpleCategory (ρ.SatakeCategory P)]
    (V : ρ.SatakeCategory P) :
    ∃ V' : ρ.SatakeCategory P, (IsZero V' → IsZero V) ∧ Nonempty
      ((colourPullback (deRhamMap (pairWithBase k H))).obj (satakeKernel L V') ≅
        (colourPullback (deRhamMap (framedToLoops k H 1))).obj
          ((toSheafColours _).obj ((satakeCrystal L).obj V))) := by
  have hC := isStableCategory_qcoh (loopPrestack k H (Fin 2)).deRham
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hC)
    (F := underlyingPullback (deRhamMap (exchange k H)))
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  have : (pairCrystal L).Additive := L.additive_toCrystals (fun n =>
    hLE ▸ additive_levelCrystal ρ P (fun Y => (hE Y).isEquivalence) n) _ _ _ _
  let σ := StableHomotopy.map hC hC (underlyingPullback (deRhamMap (exchange k H)))
  have hσ : σ ⋙ σ = 𝟭 _ := (LanglandsTheory.hoPullback_comp _ _).trans
    (LanglandsTheory.hoPullback_eq_id (congrArg BasedFunctor.toFunctor exchange_comp_exchange))
  obtain ⟨V', ⟨e⟩⟩ := exists_iso_of_isSemisimpleCategory (S := pairCrystal L)
    (T := pairCrystal L ⋙ σ) (fun V _ => by
      obtain ⟨V', -, ⟨e⟩⟩ := exists_exchange_iso hH hE hLE hρ hloc hpull V
      exact ⟨V', ⟨σ.mapIso e.symm ≪≫ eqToIso (Functor.congr_obj hσ _)⟩⟩) V
  refine ⟨V', fun h => ?_, ?_⟩
  · have h₀ : IsZero ((pairCrystal L).obj V) :=
      (σ.map_isZero ((pairCrystal L).map_isZero h)).of_iso e.symm
    exact isZero_of_hasFramedBound hH hE hLE hρ ((hasFramedBound_pairCrystal hH hE hLE hρ V).of_iso
      (h₀.iso ((shiftFunctor _ (1 : ℤ)).map_isZero h₀))).of_shift
  · obtain ⟨i⟩ := nonempty_colourPullback_iso (pairWithBaseToExchange k H)
    have i := i.app ((toSheafColours _).obj ((satakeCrystal L).obj V'))
    rw [colourPullback_deRhamMap_comp_obj, colourPullback_deRhamMap_comp_obj] at i
    exact ⟨i ≪≫ (colourPullback _).mapIso ((underlyingToColoursIso
      (isSymmetricMonoidalFunctor_pullback _)).app _ ≪≫ (toSheafColours _).mapIso e)⟩

end SatakeTheory.MainEquivalence

end
