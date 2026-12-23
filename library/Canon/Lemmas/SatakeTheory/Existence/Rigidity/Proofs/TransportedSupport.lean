import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TransportedUnits
import Canon.Lemmas.SatakeTheory.Existence.Values.Units.Proofs.PureTransfer

/-!
# Supports of transported crystals

A left adjoint of pullback keeps supports: the crystal that it gives is a retract of its supported
part.  So transports of units on chains vanish off the chains whose bundles all agree.

## Main results

* `SatakeTheory.mem_zeroCrystals_obj_of_adjunction`: left adjoints of pullback.
* `SatakeTheory.zeroOver_sheafTransport`: transports of units.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra SSet DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke InfinityCat
open LanglandsTheory.Kashiwara (CutOut avoiding zeroCrystals)
open SatakeTheory.OneLabel (ZeroOver mem_zeroCrystals_iff)
open SatakeTheory.LocalHecke
open scoped Simplicial

namespace SatakeTheory

/-- **Left adjoints of pullback keep supports.** -/
theorem mem_zeroCrystals_obj_of_adjunction {k : Type u} [Field k] [CharZero k]
    {D P Q : ClassicalPrestack k} {ι : D.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {τ : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} {L : HoCrystals P ⥤ HoCrystals Q}
    (adj : L ⊣ hoPullback τ) {S O : Set Q.obj} (hcut : CutOut Q S O)
    (hS : ∀ b, IsReduced (D.p.obj b) → τ.obj (ι.obj b) ∈ S) {E : HoCrystals P}
    (hE : ∀ N, Function.Bijective ((hoPullback ι).map : (E ⟶ N) → _)) :
    (L.obj E).as.as ∈ zeroCrystals Q O := by
  obtain ⟨N, ν, hN, hν⟩ := exists_supportedCrystal hcut (L.obj E)
  have hi := isIso_hoPullback_map_of_mem hcut (ι.comp τ) hS hν
  rw [← hoPullback_comp] at hi
  have hi' : IsIso ((hoPullback ι).map ((hoPullback τ).map ν)) := hi
  obtain ⟨g, hg⟩ := (hE ((hoPullback τ).obj N)).2
    ((hoPullback ι).map (adj.unit.app E) ≫ inv ((hoPullback ι).map ((hoPullback τ).map ν)))
  have hg' : g ≫ (hoPullback τ).map ν = adj.unit.app E := (hE _).1 (by
    rw [Functor.map_comp, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
  have h : (adj.homEquiv E N).symm g ≫ ν = 𝟙 _ := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply, hg', adj.homEquiv_id])
  exact Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
    Prestack.forall_valueTuple_of_retract (F := (L.obj E).as.as) (F' := N.as.as) ⟨_, ν, h⟩ y
      (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg)
        (homologyVanishes_of_mem_zeroCrystals hN hy n)

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hH : HopfAlgebra.IsReductive k H}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **Transports of units** vanish off the chains whose bundles all agree. -/
theorem zeroOver_sheafTransport (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {Y W : FactorisationOperad.{u + 1}} (f : Y ⟶ W) {s : Fin W.index.card}
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y)}
    (hA : ∀ r, IsChainUnit hL hH ((colourCrystal hL hH Y r).app _ A.as.as)) :
    ZeroOver (avoiding _ (agreeing hL Set.univ))
      ((colourCrystalHo hL hH W s).obj ((sheafTransport hq f).obj A)) := by
  obtain ⟨n, i, h, x', pr, b, t, hi, ht, L, adj, ⟨φ⟩⟩ := exists_crystalTransport hL hH hq f s
  have hE : IsChainUnit hL hH (b.app _ A.as.as) :=
    .of_prod h (fun j => hA (i j)) (sheafClass_eq_prod ht A.as.as)
  refine ZeroOver.of_iso (mem_zeroCrystals_iff.1 (mem_zeroCrystals_obj_of_adjunction
    (ι := idleFibreι hL) (τ := localTransport hL (toOutputIdentity s f)) (L := L) adj
      (cutOut_agreeing hL Set.univ) (fun b _ => transport_mem_agreeing hL _ b.property)
        fun N => bijective_map_idleFibreι hE.zeroOver)) (φ.app A).symm

end SatakeTheory

end
