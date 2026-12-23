import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.Tannaka.Corestriction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Contravariant.Weights
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Involution
import Canon.Lemmas.Hopf.DualRepComodule
import Canon.Lemmas.LinearAlgebra.CharpolyDual
import Canon.Lemmas.SatakeTheory.Existence.Duals.DualFunctor

/-!
# Duals read through a Chevalley involution

A connected reductive group over an algebraically closed field of characteristic zero has an
involution that inverts a maximal torus.  The dual of a representation, read through it, has the
character of the representation.  So this is a contravariant functor that keeps tensor products,
braidings and the irreducible representations.

## Main results

* `SatakeTheory.corestrictBraided`: representations read through a map of groups keep braidings.
* `SatakeTheory.exists_chevalleyDual`: the involution.
-/

universe u

open CategoryTheory MonoidalCategory Opposite HopfAlgebra FDComod

noncomputable section

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The right dual of a representation: linear forms act on it as their composites with the
antipode do on the representation. -/
theorem exists_exactPairing_dual (M : FDComod k H) :
    ∃ (D : FDComod k H) (_ : ExactPairing M D) (e : D.carrier ≃ₗ[k] Module.Dual k M),
      ∀ (ψ : H →ₗ[k] k) x m, e (act ψ D x) m = e x (act (ψ ∘ₗ antipode k) M m) := by
  let b := Module.finBasis k M
  have hc : IsComatrix (k := k) (coeff M b) := isComatrix_coeff M b
  let D := ofMatrix (fun i j => antipode k (coeff M b j i)) hc.transpose_antipode
  let p : ExactPairing (ofMatrix (coeff M b) hc) D :=
    exactPairingOfMatrix _ _ hc hc.transpose_antipode hc.sum_mul_antipode hc.sum_antipode_mul
  refine ⟨D, exactPairingCongrLeft (isoOfMatrix M b),
    (Pi.basisFun k (Fin (Module.finrank k M))).toDualEquiv ≪≫ₗ b.equivFun.dualMap,
    fun ψ x m => (toDual_act_transpose_antipode hc ψ x (b.equivFun m)).trans ?_⟩
  exact congrArg ((Pi.basisFun k (Fin (Module.finrank k M))).toDual x)
    (LinearMap.congr_fun (act_comm (ψ ∘ₗ antipode k) (isoOfMatrix M b).hom) m).symm

/-- Corestriction along a map of Hopf algebras keeps the braiding. -/
instance corestrictBraided {K : Type u} [CommRing K] [HopfAlgebra k K] (f : H →ₐc[k] K) :
    (corestrict f.toCoalgHom).Braided where
  braided _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

variable (k H) in
/-- **The dual of an irreducible representation, read through a Chevalley involution, is the
representation.** -/
theorem exists_chevalleyDual (hH : IsReductive k H) : ∃ ω : H →ₐc[k] H, (∀ a, ω (ω a) = a) ∧
    ∀ [RightRigidCategory (FDComod k H)] (V : FDComod k H) [Simple V],
      Nonempty ((opRightDualFunctor _ ⋙ corestrict ω.toCoalgHom).obj (op V) ≅ V) := by
  obtain ⟨X, hX, hfree, hfin, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition hφ fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax hξ
  have := Fintype.ofFinite ι
  obtain ⟨b, -⟩ := RootPairing.exists_base_isPos_of_closed (P := R) (S := ∅) (by simp) (by simp)
  obtain ⟨T, -⟩ := F.exists_triangularFrame b (fun i => F.rootVec i) (fun i l => F.lie_torus l i)
    fun i => F.rootVec_ne_zero i
  obtain ⟨ω, hω, hωt, -⟩ := T.exists_chevalleyInvolution hH (c := fun _ => 1) fun _ => one_ne_zero
  refine ⟨ω, hω, fun {_} V _ => ?_⟩
  obtain ⟨D, p, e, he⟩ := exists_exactPairing_dual V
  let N := corestrictObj ω.toCoalgHom D
  have hN (l : X →+ k) : N.lieAction (torusLie φ l) =
      e.symm.conj (V.lieAction (torusLie φ l)).dualMap := by
    refine LinearMap.ext fun x => e.injective (LinearMap.ext fun v => ?_)
    have h : (PointDerivation.toForm k H (torusLie φ l) ∘ₗ ω.toCoalgHom.toLinearMap) ∘ₗ
        antipode k = PointDerivation.toForm k H (torusLie φ l) := LinearMap.ext fun a =>
      (PointDerivation.toForm_map ω (torusLie φ l) (antipode k a)).symm.trans <| by
        rw [hωt, map_neg, LinearMap.neg_apply, PointDerivation.toForm_antipode, neg_neg]
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      lieAction_apply, lieAction_apply, act_corestrictObj, he, h]
    rfl
  obtain ⟨g, hg⟩ := T.exists_equiv_of_charpoly_eq (M := V) (N := N) fun l => by
    rw [hN, LinearEquiv.charpoly_conj, LinearMap.charpoly_dualMap]
  exact ⟨(corestrict ω.toCoalgHom).mapIso (rightDualIso (dualPairing (op V)) p) ≪≫
    (isoOfLinearEquiv g (mem_homSubmodule_of_forall_lieAction hg)).symm⟩

end SatakeTheory
