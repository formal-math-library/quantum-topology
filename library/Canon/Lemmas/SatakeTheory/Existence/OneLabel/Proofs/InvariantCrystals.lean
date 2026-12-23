import Canon.Lemmas.LanglandsSatake.Exact.InvariantChart
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.Existence.Proofs.InvariantCrystals

/-!
# Crystals on the quotients of the lattice ambients by jets

The jets of changes of coordinate and arcs of every order from `2 * N` on act on the lattice ambient
of level `N`.  Pullback to the ambient is an equivalence between the crystals on the quotient whose
pullback is the crystal of an invariant D-module in one degree and these crystals.

## Main definitions and results

* `SatakeTheory.OneLabel.invariantCrystals`: the crystals of invariant D-modules.
* `SatakeTheory.OneLabel.isEquivalenceOnto_windowAtlas`: the equivalence.
-/

universe w u

open CategoryTheory Limits SSet AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsTheory LanglandsTheory.CrystalPoint LanglandsStatement
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)

noncomputable section

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (N : ℕ)
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})) (d : ℤ)

/-- The crystals of invariant D-modules in one degree. -/
@[reducible] def invariantCrystals : ObjectProperty (Crystals (windowPoints ρ N)) :=
  (invariantModules ρ N).map
    (DerivedCategory.singleFunctor (DModule (ambientSmooth ρ N).obj) d ⋙ E (ambientSmooth ρ N))

variable [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H] {E}
  (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))

include hE hloc hpull

/-- **Crystals of invariant D-modules descend to the quotient by jets.** -/
theorem isEquivalenceOnto_windowAtlas {m : ℕ} (hm : 2 * N ≤ m) :
    IsEquivalenceOnto (crystalPullback (windowAtlas ρ hm))
      (ObjectProperty.inverseImage (invariantCrystals ρ N E d) (crystalPullback (windowAtlas ρ hm)))
      (invariantCrystals ρ N E d) := by
  choose K g hs hd hε hg using exists_universalJets k H m
  let Y (a : ℕ) : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨ambientFamily ρ N (K a), smoothSeparatedFiniteType_ambientFamily ρ N (K a)⟩
  let p (a : ℕ) : Y a ⟶ ambientSmooth ρ N := ObjectProperty.homMk (ρ.ambientProjection N (K a))
  let γ := DiscJet.truncate hm (g 1 0)
  let act : Y 1 ⟶ ambientSmooth ρ N := ObjectProperty.homMk (ρ.discJetAction N γ)
  have hp (a : ℕ) : Smooth (p a).hom.left := ρ.smooth_projection N (K a)
  have hact : Smooth act.hom.left := ρ.smooth_familyAction N _ _
  have : Smooth ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (K 1))))).obj
    (ρ.latticeAmbient N (K 1))).hom := ρ.smooth_latticeAmbient_of_smooth N (K 1)
  have e (a : ℕ) : transferDModule (ρ.ambientProjection N (K a)) = transferDModule (p a).hom := rfl
  exact isEquivalenceOnto_of_invariant hE hloc hpull (A := jetsOnWindows ρ N hm)
    (W := ambientSmooth ρ N) (Iso.refl _) (Y := Y) (fun a => jetPowersIso (hg a) (Iso.refl _)) p act
    (fun a _ x γ => jetPowersIso_projection (hg a) _ x γ)
    (fun _ x γ => jetPowersIso_discJetAction (hg 1) _ x γ hm (fun _ => rfl) 0)
    (P := invariantModules ρ N)
    (fun L hL => (LanglandsSatake.nonempty_transferPullback_iso_of_isInvariantAlong
      (ρ.discJetAction N γ) (ρ.ambientProjection N (K 1)) L.property
        (hL (K 1) (hε 1).some γ)).map fun j => ObjectProperty.isoMk _ j.symm)
    (fun a M M' _ _ => e a ▸ bijective_map_transferDModule_projection ρ N (K a) (hε a).some M M') d

end SatakeTheory.OneLabel

end
