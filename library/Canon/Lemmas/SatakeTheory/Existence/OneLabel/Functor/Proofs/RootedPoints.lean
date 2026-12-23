import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitCrystal

/-!
# Half-twisted crystals at points with an isomorphism from the canonical root

A family of chains with roots and an isomorphism from the chosen roots is the family of its chains
with the chosen roots.  So the half-twisted crystal of a crystal on loops is, on points with an
isomorphism from the canonical root, the pullback of this crystal.

## Main definitions and results

* `SatakeTheory.chainsOf`: the chains of a family.
* `SatakeTheory.nonempty_chainsOf_hom`: their chosen roots.
* `SatakeTheory.nonempty_rootedCrystals_elements_iso`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPointsLift elementsProj elementsPrestack)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel

namespace SatakeTheory

section Roots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {ρ : FactorisationOperation.{u + 1}}
  (hG : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}, (A ⟶ B) → IsInputPart ρ B.operation →
    G A → G B) {Z : ClassicalPrestack k}
  (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory) (hK : ∀ z, G (K.obj z).1.chain)

/-- The chains of a family of chains with roots. -/
@[reducible] def chainsOf : Z.toBasedCategory ⥤ᵇ (chainsWith hG).toBasedCategory :=
  restrictPointsLift (X := chainsOver k H X ρ) (hP := fun {_ b} φ => hG φ.1 (.inl b.2))
    (K.comp (forgetRoots (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) chainBase_exists_lift chainBase_existsUnique_factor
        ρ)) hK

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  (hκ : κ ⋙ RootedChainPoint.toChain k H X = G.ι)

/-- The isomorphisms from the chosen roots to those of a family. -/
@[reducible] def familyRoots : Z.obj ⥤ Type u :=
  canonicalRoots hH (eqToIso hκ) (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) hK

/-- **Chains with roots and an isomorphism from the chosen roots** are those with the chosen
roots. -/
theorem nonempty_chainsOf_hom :
    Nonempty ((elementsProj Z (familyRoots hL K hK hH hκ)).comp
        ((chainsOf hL hG K hK).comp (addRoots hL hG hκ)) ⟶
      (elementsProj Z (familyRoots hL K hK hH hκ)).comp K) := by
  have hβ (e : (elementsPrestack Z (familyRoots hL K hK hH hκ)).obj) :
      (RootedChainPoint.toChain k H X).map e.2.1 = eqToHom (congrArg (fun F =>
        F.obj ((chainWith hG).obj ((chainsOf hL hG K hK).obj e.1))) hκ) :=
    e.2.2.trans (eqToHom_app _ _)
  exact ⟨{ app e := ⟨e.2.1, isHomLift_id_of_map_eq (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _)
             (hβ e) ((addRoots hL hG hκ).obj ((chainsOf hL hG K hK).obj e.1)).2 (K.obj e.1).2⟩
           naturality e e' φ := Functor.Fiber.hom_ext (by
             have h := e.2.comp_map (factorsUniquely_toChain hH) φ.1
             rw [show e.2.map (factorsUniquely_toChain hH) φ.1 = e'.2 from φ.2] at h
             exact h)
           isHomLift' e := IsHomLift.of_fac' _ _ _
             (((elementsProj Z (familyRoots hL K hK hH hκ)).comp
               ((chainsOf hL hG K hK).comp (addRoots hL hG hκ))).w_obj e)
             (((elementsProj Z (familyRoots hL K hK hH hκ)).comp K).w_obj e)
             ((congrArg (chainBase k H X ⋙ CategoryTheory.Prod.snd _ _).map (hβ e)).trans
               ((eqToHom_map _ _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
                 (eqToHom_trans _ _)).symm)) }⟩

end Roots

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) {Z : ClassicalPrestack k}
  (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)
  (hK : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain)

/-- The isomorphisms from the canonical roots to those of a family. -/
@[reducible] def spinorFamilyRoots : Z.obj ⥤ Type u :=
  familyRoots hL K hK hH (κ := spinorRoot hH 𝒜 F) rfl

/-- The loops of a family of chains with a chart with spinors. -/
@[reducible] def loopsOf : Z.toBasedCategory ⥤ᵇ (loopPrestack k H I).toBasedCategory :=
  (chainsOf hL (hasSpinorChart_of_hom hH hρ) K hK).comp (spinorLoops hH 𝒜 F hρ c)

/-- **The half-twisted crystal of a crystal on loops**, at points with an isomorphism from the
canonical root, is the pullback of the crystal. -/
theorem nonempty_rootedCrystals_elements_iso :
    Nonempty (rootedCrystals hH 𝒜 F hρ hL c ⋙
        crystalPullback ((elementsProj Z (spinorFamilyRoots hH 𝒜 F hL K hK)).comp K) ≅
      crystalPullback ((elementsProj Z (spinorFamilyRoots hH 𝒜 F hL K hK)).comp
        (loopsOf hH 𝒜 F hρ hL c K hK))) := by
  obtain ⟨β⟩ := nonempty_chainsOf_hom hL (hasSpinorChart_of_hom hH hρ) K hK hH
    (κ := spinorRoot hH 𝒜 F) rfl
  let Φ := elementsProj Z (spinorFamilyRoots hH 𝒜 F hL K hK)
  let C := chainsOf hL (hasSpinorChart_of_hom hH hρ) K hK
  obtain ⟨e⟩ : Nonempty (crystalPullback (Φ.comp (C.comp (spinorRoots hH 𝒜 F hρ hL))) ≅
      crystalPullback (Φ.comp K)) :=
    have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
    (areNaturallyEquivalent_underlyingPullback_deRhamMap β).nonempty_iso_hoFunctor
  have h {Y : ClassicalPrestack k} (G : (chainsWith (hasSpinorChart_of_hom (𝒜 := 𝒜) (F := F) hH
      hρ)).toBasedCategory ⥤ᵇ Y.toBasedCategory) : crystalPullback (Φ.comp (C.comp G)) =
        crystalPullback G ⋙ crystalPullback (Φ.comp C) :=
    (congrArg crystalPullback (BasedFunctor.comp_assoc Φ C G).symm).trans (crystalPullback_comp _ G)
  exact ⟨Functor.isoWhiskerLeft (rootedCrystals hH 𝒜 F hρ hL c) (e.symm ≪≫ eqToIso (h _)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (rootedCrystalsIso hH 𝒜 F hρ hL c) _ ≪≫ eqToIso (h _).symm⟩

/-- **Crystals on loops that vanish off a level** give half-twisted crystals that do so on families
on which the isomorphisms from the canonical root are a double cover. -/
theorem zeroOver_pullback_rootedCrystals {β : Z.baseCenter}
    (hβ : IsDoubleCover β (spinorFamilyRoots hH 𝒜 F hL K hK)) (σ : MatrixRealisation k H) {i j : I}
    {n : ℕ} {N : Crystals (loopPrestack k H I)}
    (hN : supportedAt σ (BasedFunctor.id (loopPrestack k H I).toBasedCategory) i j n N) :
    ZeroOver (avoiding Z {z | LoopChain.hasLevel σ n i j ((loopsOf hH 𝒜 F hρ hL c K hK).obj z)})
      ((crystalPullback K).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj N)) := by
  let S : Set (loopPrestack k H I).obj := {P | LoopChain.hasLevel σ n i j P}
  have hS {a b : (loopPrestack k H I).obj} (f : a ⟶ b) (h : a ∈ S) : b ∈ S :=
    ofLevel_of_hom (ℓ := BasedFunctor.id (loopPrestack k H I).toBasedCategory) f h
  let Φ := elementsProj Z (spinorFamilyRoots hH 𝒜 F hL K hK)
  obtain ⟨e⟩ := nonempty_rootedCrystals_elements_iso hH 𝒜 F hρ hL c K hK
  have h := (ZeroOver.pullback (Φ.comp (loopsOf hH 𝒜 F hρ hL c K hK)) hS
    (mem_zeroCrystals_iff.1 hN)).of_iso (e.app N).symm
  exact ZeroOver.of_coversLocus (Φ := Φ) ⟨fun _ _ => trivial, fun a _ ha p =>
    have ⟨z, m, ⟨s⟩, hm⟩ := hβ.exists_smooth a p ha
    ⟨⟨z, s⟩, m, hm⟩⟩ (fun _ h => h)
      (h.of_iso (eqToIso (Functor.congr_obj (crystalPullback_comp Φ K) _)))

end SatakeTheory

end
