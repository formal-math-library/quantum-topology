import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Colimits
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedKernels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Isomorphisms
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose

/-!
# Convolution functors on the affine Grassmannian

Crystals on the affine Grassmannian have direct images to a point, and convolution with an object of
the Satake category exists.  Paired with a fixed crystal it is an additive functor of this object.

## Main results

* `SatakeTheory.MainEquivalence.isUniversallyLeftAdjointable_toFinal`: direct images to a point.
* `SatakeTheory.MainEquivalence.exists_isConvolution`: convolution functors exist.
* `SatakeTheory.MainEquivalence.exists_additive_pairing`: their pairings are additive functors.
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor toFinal)
open DerivedGeometry.Prestack (QCoh IsUniversallyLeftAdjointable)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open ClassicalLanglands (pushforwardDModule)
open SSet (hoFunctor)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k]


variable {H : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- Crystals on the affine Grassmannian have direct images to a point. -/
theorem isUniversallyLeftAdjointable_toFinal :
    IsUniversallyLeftAdjointable (deRhamMap (framedChains k H 1).toFinal) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let Y : ClassicalPrestack k := ofFunctor (coyoneda.obj (op (CommAlgCat.of k k)))
  let J : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Y.toBasedCategory :=
    ClassicalPrestack.toFunctor
      (fun R : CommAlgCat.{u} k => CommAlgCat.ofHom (Algebra.ofId k R)) fun _ =>
        CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have h₁ : J.comp Y.toFinal = .id _ := rfl
  have h₂ : Y.toFinal.comp J = .id _ := ClassicalPrestack.ext_of_valueAt fun _ =>
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have : IsIso (deRhamMap J) := ⟨deRhamMap Y.toFinal, (deRhamMap_comp' _ _).symm.trans
    (congrArg deRhamMap h₁), (deRhamMap_comp' _ _).symm.trans (congrArg deRhamMap h₂)⟩
  have h := isUniversallyLeftAdjointable_framedToPoint hH ((framedChains k H 1).toFinal.comp J)
  exact h.of_square (Prestack.isPointwiseEquivalence_id _)
    (Prestack.isPointwiseEquivalence_of_isIso (deRhamMap J))
    ((Category.id_comp _).trans (deRhamMap_comp' _ _))

variable {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)

/-- Forgetting one of two points. -/
theorem isUniversallyLeftAdjointable_framedRestrict_rev (i : Fin 2) :
    IsUniversallyLeftAdjointable (deRhamMap (framedRestrict k H ![i.rev])) :=
  isUniversallyLeftAdjointable_framedRestrict hH (finSuccEquiv' i).symm (funext fun j => by
    obtain rfl := Subsingleton.elim j 0
    fin_cases i <;> rfl) 0

/-- **Convolution functors exist.** -/
theorem exists_isConvolution (V : ρ.SatakeCategory P) (i : Fin 2) : ∃ Φ, IsConvolution L V i Φ :=
  exists_hasKernel _ (isUniversallyLeftAdjointable_framedRestrict_rev hH i) _

variable [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y)) {L} (hLE : L.crystal = levelCrystal ρ P E)

include hE hLE in
/-- The pairing of a convolution is an additive functor of the object of the Satake category. -/
theorem exists_additive_pairing {W W' : sheafColours (framedChains k H 1).deRham}
    {F : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (ClassicalPrestack.base k).deRham}
    (hF : HasKernel (𝟙 _) (deRhamMap (toFinal _)) W' F) :
    ∃ G : ρ.SatakeCategory P ⥤ StableHomotopy
        (Prestack.isStableCategory_qcoh (ClassicalPrestack.base k).deRham), G.Additive ∧
      ∀ V Φ, IsConvolution L V 1 Φ → Nonempty ((toSheafColours _).obj (G.obj V) ≅
        F.obj (Φ.obj W)) := by
  have (Z : ClassicalPrestack k) : SSet.Quasicategory (QCoh Z.deRham : SSet.{u + 1}) :=
    Prestack.quasicategory_qcoh Z.deRham
  let (Z : ClassicalPrestack k) : Preadditive (Crystals Z) := additiveCrystals Z
  have : (satakeCrystal L).Additive := L.additive_toCrystals
    (fun n => hLE ▸ additive_levelCrystal ρ P (fun Z => (hE Z).isEquivalence) n) _ _ _ _
  have := additive_crystalPullback (lastPair k H)
  have h₁ := isUniversallyLeftAdjointable_framedRestrict_rev hH 1
  obtain ⟨Ψ, hΨ⟩ := exists_hasKernel (𝟙 _) h₁
    ((colourPullback (deRhamMap (framedRestrict k H ![1]))).obj W)
  obtain ⟨F₁, hF₁, ⟨i₁⟩⟩ := hΨ.exists_preservesSmallColimits h₁
  obtain ⟨F₂, hF₂, ⟨i₂⟩⟩ := hF.exists_preservesSmallColimits
    (isUniversallyLeftAdjointable_toFinal hH)
  have key {Y Z : ClassicalPrestack k} (F : (QCoh Y.deRham : SSet.{u + 1}) ⟶ QCoh Z.deRham)
      (hF : SSet.PreservesSmallColimits.{u} F) :
      ∃ G : Crystals Y ⥤ Crystals Z, G.Additive ∧ G = (hoFunctor.map F).toFunctor := by
    let (Z : ClassicalPrestack k) : Preadditive (hoFunctor.obj (QCoh Z.deRham : SSet.{u + 1})) :=
      additiveCrystals Z
    have h : (hoFunctor.map F).toFunctor.Additive := InfinityCat.additive_hoFunctor_map.{u}
      (Prestack.isStableCategory_qcoh _) (Prestack.isStableCategory_qcoh _)
        (Prestack.isCocomplete_qcoh _) hF
    exact ⟨_, h, rfl⟩
  obtain ⟨T₁, _, h₁⟩ := key F₁ hF₁
  obtain ⟨T₂, _, h₂⟩ := key F₂ hF₂
  refine ⟨satakeCrystal L ⋙ crystalPullback (lastPair k H) ⋙ T₁ ⋙ T₂, ?_, fun V Φ hΦ => ?_⟩
  · exact inferInstanceAs (satakeCrystal L ⋙ crystalPullback (lastPair k H) ⋙ T₁ ⋙ T₂).Additive
  subst h₁ h₂
  obtain ⟨j⟩ := HasKernel.nonempty_obj_iso (A := W) hΦ hΨ
  let c := (SatakeTheory.toSheafColoursIso (deRhamMap (lastPair k H))).app ((satakeCrystal L).obj V)
  exact ⟨(i₂.app _).symm ≪≫ F.mapIso ((i₁.app _).symm ≪≫ Ψ.mapIso c ≪≫ j.symm)⟩

end SatakeTheory.MainEquivalence

end
