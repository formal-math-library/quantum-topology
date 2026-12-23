import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CompactMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.KernelBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.BoundedFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Generators

/-!
# Maps to the values of kernels

Let kernels on a stack `W` over the gerbe of square roots over the stack of bundles come from
crystals with one bound at smooth charts, as in `KernelBound`.  Then the maps from high suspensions
of a compact half-twisted crystal to the values of these kernels at another one are zero, with one
bound for all of them.

## Main results

* `SatakeTheory.CoarseFunctor.hasBoundedMaps_of_kernels`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsTheory
open DerivedGeometry.Prestack (QCoh sheafPullback sheafClass pullbackClass)
open LanglandsSpectral (sliceMap sliceTotal)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {W Y : ClassicalPrestack k} (hY : HasIsomorphismAlgebras Y)
  {F G : W.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  (hZ : ∀ s t : (squareRootGerbe L).obj, Algebra.FiniteType k ((squareRootGerbe L).p.obj s) →
    Algebra.FiniteType k ((squareRootGerbe L).p.obj t) → Nonempty (AffineStages (sliceTotal
      ((elementsProj W (F.toFunctor ⋙ coyoneda.obj (op s))).comp G) t)))
  {D : ObjectProperty (squareRootGerbe L).obj}
  (hD : ∀ {s s' : (squareRootGerbe L).obj}, (s ⟶ s') → D s → D s')
  (hcov : ∀ s : (squareRootGerbe L).obj, ∃ (s' : (squareRootGerbe L).obj) (m : s ⟶ s'),
    ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom) ∧
        D s')
  {J : Type*} {K : J → (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
  {S : J → (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} {a : ℤ} (hS : ∀ v, HasChartBound Y a (S v))
  (hT : ∀ s, D s → ∃ T : (sliceTotal F s).toBasedCategory ⥤ᵇ Y.toBasedCategory,
    IsPointEquivalence (prodLift (sliceMap F s) T) ∧
      ∀ v, pullbackClass (deRhamMap (elementsProj W _)) (sheafClass (K v)) =
        pullbackClass (deRhamMap T) (sheafClass (S v)))

include hG hY hZ hD hcov hS hT in
/-- **Maps to the values of kernels with one bound are uniformly bounded** on compact half-twisted
crystals. -/
theorem hasBoundedMaps_of_kernels (hL : IsDetLine L)
    {Φ : J → ((halfTwisted L : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1}))}
    (hΦ : ∀ v, SSet.PreservesSmallColimits.{u} (Φ v))
    (hη : ∀ v (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌), ∃ P,
      ∃ η : hoObj P ⟶ (sheafPullback (deRhamMap G)).obj (hoObj ((Φ v).app _ A).1),
        (sheafPullback (deRhamMap G)).IsUniversalArrowTo η ∧
          sheafClass P = sheafClass (K v) * pullbackClass (deRhamMap F) (sheafClass A.1))
    {A B : StableHomotopy (isStableCategory_halfTwisted L)} (hA : factorsFiniteSums.{u} _ A)
    (hB : factorsFiniteSums.{u} _ B) :
    HasBoundedMaps (fun v => StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwisted L) (Φ v)) A B := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, hp⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    locallySmall_hoFunctor hp.2.1
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_halfTwisted L)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  choose c hc using fun v => StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L) (hΦ v)
  obtain ⟨ι, w, M, E, hw, hlift, hM, hE, hcomp, hdet⟩ := exists_halfTwisted_generators hG L hL
  refine hasBoundedMaps_of_generators hcomp hcomp hdet hdet (fun i j => ?_) hA hB
  obtain ⟨B, e, he, ⟨r⟩⟩ := hE i
  obtain ⟨B', e', he', ⟨r'⟩⟩ := hE j
  obtain ⟨c, hc⟩ := exists_forall_chartsVanish_kernels hG hY hZ hD hcov hS hT (hM j) he' r'
    (hlift i)
  obtain ⟨b, hb⟩ := exists_forall_chartsVanish_halfTwisted_hom_eq_zero (hM i) he r c
  have key v (N : StableHomotopy (isStableCategory_halfTwisted L))
      (h : N.as.as = (Φ v).app _ (E j).as.as) : ∀ n, b < n → ∀ f : (E i)⟦n⟧ ⟶ N, f = 0 :=
    hb N (hc _ ⟨v, h ▸ hη v (E j).as.as⟩)
  exact ⟨b, fun n hn v => key v _ rfl n hn⟩

end SatakeTheory.CoarseFunctor

end
