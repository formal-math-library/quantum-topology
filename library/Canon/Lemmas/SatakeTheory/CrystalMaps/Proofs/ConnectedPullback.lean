import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.CompactFunctions
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantPullback
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ContractedPullback
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.OrthogonalMapSpaces
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.TowerPoints
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.SchemeDetermined

/-!
# Pullback of crystals along a connected factor

Let `B` be an algebra over an algebraically closed field of characteristic zero that contracts to a
smooth one and has connected spectrum, and let `𝒩` be a class of sheaves on a prestack `W` that is
closed under sums and loops.  Then pullback to the product of `W` with the de Rham prestack of
`Spec B` is a homotopy equivalence on the spaces of maps from the left orthogonal of `𝒩` to `𝒩`.

## Main results

* `SatakeTheory.bijective_sheafPullback_of_smooth`: morphisms, for a smooth algebra.
* `SatakeTheory.isHomotopyEquivalence_underlyingPullback_prodFst`: the statement.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory

/-- The de Rham prestack of a non-zero algebra of finite type has a point. -/
theorem nonempty_point_affineDeRham {k : Type u} [Field k] [IsAlgClosed k] (B : CommAlgCat.{u} k)
    [Nontrivial B] [Algebra.FiniteType k B] : Nonempty (point k ⟶ (affineDeRham k).obj (op B)) := by
  obtain ⟨e⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := B)
  let s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (algSpec (CommRingCat.of k)).obj (op B) :=
    Over.homMk (Spec.map (CommRingCat.ofHom e.toRingHom)) ((Spec.map_comp _ _).symm.trans
      ((congrArg Spec.map (CommRingCat.hom_ext e.comp_algebraMap)).trans (Spec.map_id _)))
  exact ⟨LanglandsStatement.BasePoint.baseSection k ≫
    (Scheme.schemePoints (CommRingCat.of k) ⋙ functorDeRham k).map s⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Morphisms are constant along a smooth connected factor.** -/
theorem bijective_sheafPullback_of_smooth {W : Prestack k} {𝒩 : Set ((QCoh W : SSet.{u + 1}) _⦋0⦌)}
    (hsum : ∀ (J : Type u) (N : J → (QCoh W : SSet.{u + 1}) _⦋0⦌)
      (N' : (QCoh W : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) → (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
        Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
    {M N : (QCoh W : SSet.{u + 1}) _⦋0⦌} (hM : M ∈ leftOrthogonal _ 𝒩) (hN : N ∈ 𝒩)
    (B : CommAlgCat.{u} k) [Algebra.Smooth k B] [ConnectedSpace (PrimeSpectrum B)] :
    Function.Bijective ((sheafPullback (prod.fst W ((affineDeRham k).obj (op B)))).map :
      ((hoObj M : qcohHo.obj (op W)) ⟶ hoObj N) → _) := by
  let X := (algSpec (CommRingCat.of k)).obj (op B)
  have : Smooth X.hom :=
    HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 (inferInstance : Algebra.Smooth k B))
  have : IsAffineHom X.hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have : ConnectedSpace X.left := inferInstanceAs (ConnectedSpace (PrimeSpectrum B))
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsIntegral X.left :=
    Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk (Scheme.isDomain_stalk_of_smooth X.hom)
  have : Nontrivial B := PrimeSpectrum.nonempty_iff_nontrivial.1 inferInstance
  obtain ⟨x⟩ := nonempty_point_affineDeRham B
  have := quasicategory_dgAlgebra k
  obtain ⟨G, ⟨a⟩, hG⟩ := exists_pushforward_of_smooth X (isCoCartesianFamily_moduleFamilyProj k)
  exact bijective_sheafPullback_prodFst a hG (fun A hA =>
    bijective_sheafPullback_toPoint_of_isDeterminedAt
      (Tori.isDeterminedAt_schemeDeRham (X := X) x) hA) hsum hloop hM hN

/-- **Maps from connective to coconnective sheaves are constant along a connected factor** that
contracts to a smooth one. -/
theorem isHomotopyEquivalence_underlyingPullback_prodFst (W : Prestack k) (B : CommAlgCat.{u} k)
    (hB : ContractsToSmooth k B) (hB' : ConnectedSpace (PrimeSpectrum B))
    {𝒩 : Set ((QCoh W : SSet.{u + 1}) _⦋0⦌)}
    (hsum : ∀ (J : Type u) (N : J → (QCoh W : SSet.{u + 1}) _⦋0⦌)
      (N' : (QCoh W : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) → (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
        Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
    {M N : (QCoh W : SSet.{u + 1}) _⦋0⦌} (hM : M ∈ leftOrthogonal _ 𝒩) (hN : N ∈ 𝒩) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (underlyingPullback
      (prod.fst W (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B))))) M N) := by
  obtain ⟨B', _, _, j, r, h, hs, hj, h₁, h₀⟩ := hB
  have : ConnectedSpace (PrimeSpectrum B') :=
    Function.Surjective.connectedSpace (f := PrimeSpectrum.comap j.toRingHom)
      (fun x => ⟨PrimeSpectrum.comap r.toRingHom x, by
        rw [← PrimeSpectrum.comap_comp_apply]
        exact congrArg (fun f : B' →ₐ[k] B' => PrimeSpectrum.comap f.toRingHom x) hj⟩)
      (PrimeSpectrum.continuous_comap _)
  let p := prod.fst W (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B)))
  have hC := isStableCategory_qcoh W
  have hD := isStableCategory_qcoh (prod W (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B))))
  have := hC.quasicategory
  have := hD.quasicategory
  have hp := preservesSmallColimits_underlyingPullback_field p
  exact isHomotopyEquivalence_mapSpaceMap_of_leftOrthogonal hC hD (isSuspension_map
    (fun d v hv => (preservesSmallColimits_iff _).1 hp (Λ[2, 0] : SSet.{u + 1})
      (fun n => inferInstance) d v hv)
    fun v hv => isZeroVertex_app_of_preservesSmallColimits hp hD.exists_zero hv) hloop hM
    (fun N hN => bijective_sheafPullback_of_contraction W (CommAlgCat.ofHom j) (CommAlgCat.ofHom r)
      (CommAlgCat.ofHom h) (CommAlgCat.hom_ext h₁) (CommAlgCat.hom_ext h₀)
      (bijective_sheafPullback_of_smooth hsum hloop hM hN (CommAlgCat.of k B'))) hN

end SatakeTheory

end
