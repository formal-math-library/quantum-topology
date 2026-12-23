import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportClasses
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingTransport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CoveredSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChartMaps
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.IdleMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.JointSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Units on chains

A crystal on the chains over an operation is the unit when it vanishes off the chains whose bundles
agree and is the structure sheaf at the trivial chains.  Products of units at all inputs are units.
Maps out of a unit are seen at any chart of the tuples of points, pulled back to the trivial chains.

## Main definitions and results

* `SatakeTheory.IsChainUnit`: units on chains.
* `SatakeTheory.IsChainUnit.of_prod`: products.
* `SatakeTheory.IsChainUnit.subsingleton_hom`: maps out of a unit vanish when they do at a chart.
* `SatakeTheory.IsChainUnit.nonempty_chartCrystal_iso`: a unit at a chart.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SSet DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  InfinityCat.Operators
open DerivedGeometry.Prestack hiding dmodPullback
open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap deRhamMap dmodPullback
  restrictPointsι classicalPointAt)
open LanglandsTheory.Kashiwara (avoiding zeroCrystals)
open LanglandsStatement.FactorisationOperation (colour)
open SatakeTheory.OneLabel (Crystals crystalPullback ZeroOver zeroColours mem_zeroCrystals_iff)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

section Products

variable {k : Type u} [Field k] [CharZero k] {T : ClassicalPrestack k} {O : Set T.obj}

/-- **A product of sheaves from other prestacks is supported** where all factors are. -/
theorem mem_zeroCrystals_of_sheafClass_eq_prod {ι : Type*} [Fintype ι] {P : ι → ClassicalPrestack k}
    (G : ∀ i, T.toBasedCategory ⥤ᵇ (P i).toBasedCategory) {S : ∀ i, Set (P i).obj}
    (hS : ∀ i {a b : (P i).obj}, (a ⟶ b) → a ∈ S i → b ∈ S i)
    (hcut : ∀ i, Kashiwara.CutOut (P i) (S i) (avoiding (P i) (S i)))
    {D : ∀ i, (QCoh (P i).deRham : SSet.{u + 1}) _⦋0⦌}
    (hD : ∀ i, ZeroOver (avoiding (P i) (S i)) (hoObj (D i)))
    {E : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌}
    (hE : sheafClass E = ∏ i, sheafClass ((dmodPullback (G i)).app _ (D i))) :
    E ∈ zeroCrystals T (avoiding T {a | ∀ i, (G i).obj a ∈ S i}) := by
  classical
  let O (i : ι) : Set T.obj := {a | (G i).obj a ∈ avoiding (P i) (S i)}
  have hW (i) : Kashiwara.CutOut T {a | (G i).obj a ∈ S i} (O i) := (hcut i).preimage (G i)
  refine mem_zeroCrystals_avoiding hW E (fun i _ _ g ha => hS i ((G i).map g) ha) fun i =>
    (mem_zeroCrystals_iff (M := hoObj E)).2 (zeroOver_of_sheafClass_eq_mul (O := O i)
      (fun g ha => OneLabel.mem_avoiding_of_hom ((G i).map g) ha)
        (hE.trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm) fun y hy n =>
          (OneLabel.homologyVanishes_crystalPullback_iff (G i) (hoObj (D i)) y n).2 (hD i _ (by
            rwa [classicalPointAt_dgPointsMap]) n))

end Products


attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {ρ σ : FactorisationOperation.{u + 1}}

/-- **A crystal on the chains over an operation is the unit** when it vanishes off those whose
bundles agree and is the structure sheaf at the trivial ones. -/
structure IsChainUnit (E : (QCoh (localFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌) : Prop where
  zeroOver : ZeroOver (avoiding _ (agreeing hL Set.univ)) (hoObj E)
  pullbackClass_eq : pullbackClass (deRhamMap (trivialFibre hL hH ρ)) (sheafClass E) = 1

variable {hL hH}

/-- The class at the trivial chains of a transported crystal. -/
theorem pullbackClass_trivialFibre (o : ρ ⟶ σ) (c : SheafClasses (localFibre hL σ).deRham) :
    pullbackClass (deRhamMap (trivialFibre hL hH ρ))
        (pullbackClass (deRhamMap (localTransport hL o)) c) =
      pullbackClass (deRhamMap (ofFunctorMap (restrictTuples X o)))
        (pullbackClass (deRhamMap (trivialFibre hL hH σ)) c) := by
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, ← Hecke.deRhamMap_comp,
    ← Hecke.deRhamMap_comp]
  exact ((NatOver.transport _ o).factor (natOver_trivialFibre hL hH o)
    (Category.comp_id o)).pullbackClass_eq c

/-- **Products of units at all inputs are units.** -/
theorem IsChainUnit.of_prod {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {s : Fin Z.index.card}
    {n : ℕ} {i : Fin n → Fin Y.index.card}
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some s ↔ a ∈ Set.range i)
    {D : ∀ j, (QCoh (localFibre hL (colourIdentity Y (i j))).deRham : SSet.{u + 1}) _⦋0⦌}
    (hD : ∀ j, IsChainUnit hL hH (D j))
    {E : (QCoh (localFibre hL ⟨Y, Z, f, s⟩).deRham : SSet.{u + 1}) _⦋0⦌}
    (hE : sheafClass E = ∏ j, sheafClass ((dmodPullback (localTransport hL
      (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))).app _ (D j))) : IsChainUnit hL hH E where
  zeroOver y hy := (mem_zeroCrystals_iff (M := hoObj E)).1 (mem_zeroCrystals_of_sheafClass_eq_prod
    (fun j => localTransport hL (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))
    (fun j _ _ g => mem_agreeing_of_hom hL g) (fun j => cutOut_agreeing hL Set.univ)
    (fun j => (hD j).zeroOver) hE) y fun b g hb hbS => hy b g hb (mem_agreeing_of_inputs hL (by
      intro r hr
      obtain ⟨j, rfl⟩ := (h r).1 hr
      exact hbS j))
  pullbackClass_eq := by
    rw [hE, map_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    exact ((congrArg _ (pullbackClass_sheafClass _ _).symm).trans
      (pullbackClass_trivialFibre _ _)).trans ((congrArg _ (hD j).pullbackClass_eq).trans
        (map_one _))

variable {E F : (QCoh (localFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌} {A : Type u} [CommRing A]
  [Algebra k A] {x : (colourTuples X (colour ρ)).obj (CommAlgCat.of k A)}

variable (hL) in
/-- The inclusion of the chains whose bundles all agree. -/
@[reducible]
def idleFibreι : (idleFibre hL ρ).toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory :=
  restrictPointsι (localFibre hL ρ) (agreeing hL Set.univ) fun φ => mem_agreeing_of_hom hL φ

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Maps from crystals supported on the chains whose bundles all agree are maps there. -/
theorem bijective_map_idleFibreι (hE : ZeroOver (avoiding _ (agreeing hL Set.univ)) (hoObj E)) :
    Function.Bijective ((hoPullback (idleFibreι hL (ρ := ρ))).map : (hoObj E ⟶ hoObj F) → _) := by
  have h : CoversLocus (idleFibreι hL (ρ := ρ)) (agreeing hL Set.univ) :=
    coversLocus_restrictPointsι (L := agreeing hL Set.univ) fun φ => mem_agreeing_of_hom hL φ
  exact h.bijective_hoPullback_map
    (fun _ _ _ => ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩)
    (cutOut_agreeing hL Set.univ) ((mem_zeroCrystals_iff (M := hoObj E)).2 hE)

/-- The crystal at a chart of the trivial chains. -/
@[reducible] def chartCrystal (hH : HopfAlgebra.IsReductive k H)
    (x : (colourTuples X (colour ρ)).obj (CommAlgCat.of k A))
    (F : (QCoh (localFibre hL ρ).deRham : SSet.{u + 1}) _⦋0⦌) :
    (QCoh (schemeDeRham (specOver (CommAlgCat.of k A))) : SSet.{u + 1}) _⦋0⦌ :=
  (dmodPullback (specToFunctor x)).app _ ((dmodPullback (trivialFibre hL hH ρ)).app _ F)

/-- It is seen on the chains whose bundles all agree. -/
theorem chartCrystal_eq : chartCrystal hH x F =
    (dmodPullback ((specToFunctor x).comp (trivialIdle hL ρ hH))).app _
      ((dmodPullback (idleFibreι hL)).app _ F) := by
  have h : ((specToFunctor x).comp (trivialIdle hL ρ hH)).comp (idleFibreι hL) =
    (specToFunctor x).comp (trivialFibre hL hH ρ) := rfl
  have h' := congrArg dmodPullback h
  rw [dmodPullback_comp_eq, dmodPullback_comp_eq _ (trivialFibre hL hH ρ)] at h'
  exact (congrArg (fun g => g.app _ F) h').symm

/-- **Maps from the unit** to a crystal are seen at a chart of the trivial chains. -/
theorem IsChainUnit.subsingleton_hom (hE : IsChainUnit hL hH E) (hx : IsTupleChart (colour ρ) x)
    (hF : HasContractibleMaps (chartCrystal hH x E) (chartCrystal hH x F)) :
    Subsingleton (hoObj E ⟶ hoObj F) := by
  have := quasicategory_qcoh (idleFibre hL ρ).deRham
  rw [chartCrystal_eq, chartCrystal_eq] at hF
  have : Subsingleton ((hoPullback (idleFibreι hL)).obj (hoObj E) ⟶
      (hoPullback (idleFibreι hL)).obj (hoObj F)) := InfinityCat.subsingleton_hom_of_arrowsFill_one
    (arrowsFill_of_trivialFibrations (trivialFibrations_toUnit_mapSpace_idle hx hF) 1)
  exact (bijective_map_idleFibreι hE.zeroOver).1.subsingleton

/-- The unit at a chart of the trivial chains. -/
theorem IsChainUnit.nonempty_chartCrystal_iso (hE : IsChainUnit hL hH E) :
    Nonempty (hoObj (chartCrystal hH x E) ≅ hoObj (structureSheaf _)) := by
  obtain ⟨i⟩ := sheafClass_eq_iff.1 ((pullbackClass_sheafClass _ _).symm.trans
    (hE.pullbackClass_eq.trans (sheafClass_structureSheaf _).symm))
  exact ⟨pullbackStructureIso _ i⟩

end SatakeTheory

end
