import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SquareRoot.AssociatedDualPullback

/-!
# Pairings of the associated bundles of a torsor

An invariant form of representations pairs the sections of the associated bundles of a torsor to
functions on the base, compatibly with restriction and with maps of torsors, and perfectly where
there are spanning sections.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.bundlePairing`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.bundlePairing_bundleComparison`.
* `AlgebraicGeometry.SchemeTorsor.eq_zero_of_bundlePairing_eq_zero`,
  `AlgebraicGeometry.SchemeTorsor.exists_bundlePairing_eq`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace TensorProduct
  Opposite AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open SatakeTheory.RankOne.ClassicalLanglands

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

open SatakeTheory.RankOne _root_.AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
  {V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))

/-- The pairing of sections of the associated bundles of an invariant form. -/
def bundlePairing (U : Y.left.Opens) :
    Γ(P.associatedBundle V', U) →ₗ[Γ(Y.left, U)]
      Γ(P.associatedBundle V, U) →ₗ[Γ(Y.left, U)] Γ(Y.left, U) :=
  SquareRoot.sectionPairing Y.hom P.proj.left P.schemeAct P.schemeAct_proj B hB
    P.isTorsorAction.existsUnique_toTotal U

/-- The pairing commutes with restriction. -/
theorem bundlePairing_map {U W : Y.left.Opens} (h : W ≤ U) (s' : Γ(P.associatedBundle V', U))
    (s : Γ(P.associatedBundle V, U)) :
    Y.left.presheaf.map (homOfLE h).op (P.bundlePairing B hB U s' s) =
      P.bundlePairing B hB W ((P.associatedBundle V').presheaf.map (homOfLE h).op s')
        ((P.associatedBundle V).presheaf.map (homOfLE h).op s) :=
  SquareRoot.res_sectionPairing Y.hom P.proj.left P.schemeAct P.schemeAct_proj B hB
    P.isTorsorAction.existsUnique_toTotal h s' s

/-- The pairing commutes with maps of torsors. -/
theorem bundlePairing_bundleComparison
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
    {f : Y' ⟶ Y} (m : MapOver f Q P) (U : Y.left.Opens) (s' : Γ(P.associatedBundle V', U))
    (s : Γ(P.associatedBundle V, U)) :
    f.left.app U (P.bundlePairing B hB U s' s) =
      Q.bundlePairing B hB (f.left ⁻¹ᵁ U) ((bundleComparison m V').app U s')
        ((bundleComparison m V).app U s) :=
  SquareRoot.sectionPairing_equivariantPullback Y.hom Y'.hom P.proj.left Q.proj.left P.schemeAct
    P.schemeAct_proj Q.schemeAct Q.schemeAct_proj f.left (Over.w f) m.hom.left
    (congrArg CommaMorphism.left m.isPullback.w) (schemeAct_comp_mapOver m)
    P.isTorsorAction.existsUnique_toTotal Q.isTorsorAction.existsUnique_toTotal B hB U s' s

variable {P} {U : Y.left.Opens} {e : Fin (Module.finrank k V) → Γ(P.associatedBundle V, U)}

/-- A section orthogonal to a spanning family is zero. -/
theorem eq_zero_of_bundlePairing_eq_zero (hperf : Function.Bijective B) (he : P.IsSpanning V e)
    {s' : Γ(P.associatedBundle V', U)} (h : ∀ i, P.bundlePairing B hB U s' (e i) = 0) : s' = 0 := by
  refine (SquareRoot.bijective_sectionPairing Y.hom P.proj.left P.schemeAct P.schemeAct_proj B hB
    P.isTorsorAction.existsUnique_toTotal he hperf).1 ?_
  obtain ⟨b, hb⟩ := SquareRoot.exists_basis_of_frame Y.hom P.proj.left P.schemeAct
    P.schemeAct_proj P.isTorsorAction.existsUnique_toTotal he
  refine (b.ext fun i => ?_).trans (map_zero _).symm
  exact ((congrArg _ (congrFun hb i)).trans (h i)).trans (LinearMap.zero_apply _).symm

/-- Values on a spanning family are those of a section. -/
theorem exists_bundlePairing_eq (hperf : Function.Bijective B) (he : P.IsSpanning V e)
    (v : Fin (Module.finrank k V) → Γ(Y.left, U)) :
    ∃ s' : Γ(P.associatedBundle V', U), ∀ i, P.bundlePairing B hB U s' (e i) = v i := by
  obtain ⟨b, hb⟩ := SquareRoot.exists_basis_of_frame Y.hom P.proj.left P.schemeAct
    P.schemeAct_proj P.isTorsorAction.existsUnique_toTotal he
  obtain ⟨s', hs'⟩ := (SquareRoot.bijective_sectionPairing Y.hom P.proj.left P.schemeAct
    P.schemeAct_proj B hB P.isTorsorAction.existsUnique_toTotal he hperf).2
      (b.constr Γ(Y.left, U) v)
  exact ⟨s', fun i => (LinearMap.congr_fun hs' (e i)).trans
    ((congrArg _ (congrFun hb i).symm).trans (b.constr_basis _ v i))⟩

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor

end
