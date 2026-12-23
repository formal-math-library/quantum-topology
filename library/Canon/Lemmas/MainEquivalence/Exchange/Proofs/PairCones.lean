import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.LatticeWindow
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PairMaps
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PairMembers
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.SimpleCones

/-!
# Cones of maps from the crystals of simple objects

A map, not zero, from the crystal of a simple object of the Satake category to a crystal on chains
of two bundles with the bound zero on the affine Grassmannian has a cone with the bound zero.

## Main results

* `SatakeTheory.MainEquivalence.hasFramedBound_of_distTriang`
-/

noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  preadditiveCrystals

/-- Chains without loops of a level have none of the levels below. -/
theorem offLevel_anti {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {ρ : MatrixRealisation k H} {N n : ℕ} (h : N ≤ n) : offLevel ρ n ⊆ offLevel ρ N :=
  fun _ ha b f hb hb' => ha b f hb (monotone_nat_of_le_succ
    (f := fun m => ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ m 0 1)
    (fun _ => ofLevel_le_succ _ _ _ _ _) h _ hb')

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

include hH hE hLE hρ

/-- The cone of a map from a crystal with a simple member at a level keeps the bound zero, if it
vanishes off this level. -/
private theorem hasFramedBound_of_simple {V : ρ.SatakeCategory P} {n : ℕ}
    (hV : StableSystem.start V.obj ≤ n)
    (hS : ∀ m, n ≤ m → ρ.IsSatakeModule P m (StableSystem.obj V.obj m))
    [Simple (satakeModule ⟨_, hS n le_rfl⟩)]
    {T : Triangle (PairCrystals k H)} (hT : T ∈ distTriang _) (e : T.obj₁ ≅ (pairCrystal L).obj V)
    (h : T.mor₁ ≠ 0) (h₂ : ZeroOver (offLevel ρ n) T.obj₂) (h₀ : HasFramedBound 0 T.obj₂) :
    HasFramedBound 0 T.obj₃ := by
  have W := isCrystalWindow_framedLines hH hE hρ P n
  have h₁ : ZeroOver (offLevel ρ n) T.obj₁ := (zeroOver_pairCrystal hV hS).of_iso e.symm
  have h₃ : ZeroOver (offLevel ρ n) T.obj₃ :=
    zeroOver_of_distTriang (O := fun a => a ∈ offLevel ρ n) mem_avoiding_of_hom hT h₁ h₂
  have hp {M : PairCrystals k H} (hM : ZeroOver (offLevel ρ n) M) :
      ZeroOver ((framedToLoops k H 1).obj ⁻¹' offLevel ρ n)
        ((hoPullback (framedToLoops k H 1)).obj M) :=
    zeroOver_pullback_iff.2 fun y hy => hM y hy.1
  obtain ⟨e₁⟩ := nonempty_pairCrystal_iso hV hS hLE
  have hM := (withCohomology_singleFunctor_iff W.of_mono _).1
    (withCohomology_satakeModule hLE hE ⟨_, hS n le_rfl⟩)
  exact hasChartBound_pullback_of_simple (hE _) (q := framedToLoops k H 1) W (T := T) hT (hp h₁) rfl
    (hp h₃) e (bijective_pairCrystal_map hH hE hLE hρ V h₀).1 hM e₁ h h₀

/-- **The cone of a map from the crystal of a simple object** keeps the bound zero. -/
theorem hasFramedBound_of_distTriang {V : ρ.SatakeCategory P} [Simple V] {N : ℕ}
    {T : Triangle (PairCrystals k H)} (hT : T ∈ distTriang _) (e : T.obj₁ ≅ (pairCrystal L).obj V)
    (h : T.mor₁ ≠ 0) (h₂ : ZeroOver (offLevel ρ N) T.obj₂) (h₀ : HasFramedBound 0 T.obj₂) :
    HasFramedBound 0 T.obj₃ := by
  obtain ⟨ν, hν, c, hc⟩ := ρ.exists_isIntersectionCohomologySystem_of_simple hH P V
  obtain ⟨b, hb⟩ := V.property
  let n := N + c + b + StableSystem.start V.obj
  have hS (m : ℕ) (hm : n ≤ m) : ρ.IsSatakeModule P m (StableSystem.obj V.obj m) := hb m (by omega)
  have hV : StableSystem.start V.obj ≤ n := by omega
  have : Simple (satakeModule ⟨_, hS n le_rfl⟩) :=
    (MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hH P ρ hν (hc n (by omega))).2
  exact hasFramedBound_of_simple hH hE hLE hρ hV hS hT e h
    (fun y hy => h₂ y (offLevel_anti (n := n) (by omega) hy)) h₀

end SatakeTheory.MainEquivalence
