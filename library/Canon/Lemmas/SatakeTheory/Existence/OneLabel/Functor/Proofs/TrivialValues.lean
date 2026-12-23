import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TrivialCoaisle

/-!
# Half-twisted sheaves at the trivial chains

The crystal of the half-twisted sheaf of a crystal on loops, pulled back to the trivial chains, has
no homology in the degrees above those of the crystal at the arcs.  For the objects of the Satake
category these are the positive degrees.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.homologyVanishes_trivialCrystalHo_loopSheaf`: crystals on loops.
* `SatakeTheory.homologyVanishes_trivialCrystalHo_satake`: objects of the Satake category.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat
  LanglandsTheory LanglandsTheory.Hecke SSet LanglandsSpectral
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (ofFunctor)
open DerivedGeometry.Prestack (valueTuple)
open LanglandsTheory.CrystalPoint (dgPoint schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.LocalHecke (colourIdentity)
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, s = r)
  (hr : (Y.colour r).isHecke = true) [Subsingleton (Y.colour r).Label]

/-- **The half-twisted sheaf at the trivial chains** has no homology in the degrees above those of
the crystal on loops at the arcs. -/
theorem homologyVanishes_trivialCrystalHo_loopSheaf (σ : MatrixRealisation k H)
    {N : Crystals (loopPrestack k H (Fin 2))} {m : ℤ}
    (hN : ∀ w : CrystalPoint (loopPrestack k H (Fin 2)), LoopChain.hasLevel σ 0 0 1 w.pt →
      ∀ n, m < n → ∀ b, ((valueTuple _ N.as.as (dgPoint w)).obj b).toDGModule.HomologyVanishes n)
    {z : CrystalPoint (ofFunctor (colourTuples X (Y.colour r)))} [IsNoetherianRing z.alg] {n : ℤ}
    (hn : m < n) : ∀ b, ((valueTuple _ ((trivialCrystalHo hL hH Y r).obj
      ((loopSheaf hH 𝒜 F hL hY hr).obj N)).as.as (dgPoint z)).obj
        b).toDGModule.HomologyVanishes n := by
  have hs := subsingleton_heckeInputs_colourIdentity (Y := Y) (a := r)
  have := nonempty_rootSet_colourIdentity hr
  have := LocalHecke.subsingleton_rootSet hs
  let K := trivialFibre hL hH (colourIdentity Y r)
  obtain ⟨e⟩ := nonempty_loopSheaf_colourCrystal_iso hH 𝒜 F hL hY hr
  exact (forall_homologyVanishes_iff_of_hoObj_iso ((crystalPullback K).mapIso (e.app N)) (dgPoint z)
    n).2 (homologyVanishes_rootedCrystals_idle hH 𝒜 F (hasOneLabel_colourIdentity hr) hL
      (endNodes hr) σ (i := 0) (j := 1) (K := K) (fun _ _ _ => cutsExtend_trivialChain _ _ _ _)
        (trivialIdleRoots hH hL _) hN (z := z) hn)

variable {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  [∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Z.obj)]
  {E : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Z.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Z.obj).deRham : SSet.{u + 1})}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
  (hLE : L.crystal = levelCrystal ρ P E) (hE : ∀ Z, IsCrystalComparison Z (E Z))

include hLE hE

/-- **The half-twisted sheaf of an object of the Satake category** has no homology in positive
degrees at the trivial chains. -/
theorem homologyVanishes_trivialCrystalHo_satake (A : ρ.SatakeCategory P)
    {z : CrystalPoint (ofFunctor (colourTuples X (Y.colour r)))} [IsNoetherianRing z.alg] {n : ℤ}
    (hn : 0 < n) : ∀ b, ((valueTuple _ ((trivialCrystalHo hL hH Y r).obj
      ((loopSheaf hH 𝒜 F hL hY hr).obj ((L.toCrystals (BasedFunctor.id
        (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj A))).as.as (dgPoint z)).obj
          b).toDGModule.HomologyVanishes n :=
  homologyVanishes_trivialCrystalHo_loopSheaf hH 𝒜 F hL hY hr ρ (fun _ hw _ hn =>
    homologyVanishes_satakeCrystal L hLE hE (ℓ := BasedFunctor.id
      (loopPrestack k H (Fin 2)).toBasedCategory) (i := 0) (j := 1) hw A hn) hn

end SatakeTheory
