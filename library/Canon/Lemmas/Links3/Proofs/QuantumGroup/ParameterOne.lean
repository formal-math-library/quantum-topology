import Canon.Lemmas.Links3.Proofs.QuantumGroup.PositiveHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.ParameterOne
import Canon.Published3.QuantumGroup.ParameterOne

/-!
# The half of a quantum group at parameter one

The classical limit `Canon.FormalQuantumGroup.Classical` of the proofs is the enveloping algebra of
the Lie algebra of the Cartan datum. The half of the quantum group at parameter one maps to it, and
it acts on the half as on the Verma module of weight zero. Both maps are the official ones.
-/

noncomputable section

namespace Published3.Links.ParameterOne

open _root_.QuantumGroup.ReductiveDatum.lieAlgebra Canon.RootDatum Published3.QuantumGroup
open Canon.FormalQuantumGroup (Classical)
open UniversalEnvelopingAlgebra (ι)

variable {I : Type*} [DecidableEq I] (D : Canon.CartanDatum I) (k : Type*) [Field k]

/-- The classical limit is the enveloping algebra of the Lie algebra of the Cartan datum. -/
def enveloping : Classical D.a k ≃ₐ[k]
    UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k (RootDatum.cartanDatum D).cartan) :=
  Classical.envelopingEquiv D k

theorem enveloping_H (i : I) :
    enveloping D k (Classical.H D.a k i) = ι k (serreH k (RootDatum.cartanDatum D).cartan i) :=
  Classical.envelopingEquiv_H D k i

theorem enveloping_E (i : I) :
    enveloping D k (Classical.E D.a k i) = ι k (serreE k (RootDatum.cartanDatum D).cartan i) :=
  Classical.envelopingEquiv_E D k i

theorem enveloping_F (i : I) :
    enveloping D k (Classical.F D.a k i) = ι k (serreF k (RootDatum.cartanDatum D).cartan i) :=
  Classical.envelopingEquiv_F D k i

/-- **The map to the enveloping algebra.** The map of the half at parameter one to the classical
limit is the official map to the enveloping algebra. -/
theorem enveloping_negClassical (y : TriangularModel.Pos (k := k) D (1 : kˣ)) :
    enveloping D k (TriangularModel.Pos.negClassical D k y) =
      PositiveHalf.toEnvelopingF k (RootDatum.cartanDatum D) (positiveHalfEquiv D 1 y) := by
  have h : (enveloping D k).toAlgHom.comp (TriangularModel.Pos.negClassical D k) =
      (PositiveHalf.toEnvelopingF k (RootDatum.cartanDatum D)).comp
        (positiveHalfEquiv D (1 : kˣ)).toAlgHom :=
    TriangularModel.Pos.hom_ext fun i => by
      change enveloping D k (TriangularModel.Pos.negClassical D k (TriangularModel.theta D 1 i)) =
        PositiveHalf.toEnvelopingF k (RootDatum.cartanDatum D)
          (positiveHalfEquiv D 1 (TriangularModel.theta D 1 i))
      rw [TriangularModel.Pos.negClassical_theta, enveloping_F, positiveHalfEquiv_theta]
      exact (PositiveHalf.lift_theta k 1 (RootDatum.cartanDatum D)
        (fun i => ι k (serreF k (RootDatum.cartanDatum D).cartan i))
        (fun _ _ => PositiveHalf.qSerre_one_serreF) i).symm
  exact DFunLike.congr_fun h y

/-- **The Verma module of weight zero.** The action of the classical limit on the half at parameter
one is the official action of the enveloping algebra for the highest weight zero. -/
theorem positiveHalfEquiv_vermaZero (x : Classical D.a k)
    (y : TriangularModel.Pos (k := k) D (1 : kˣ)) :
    positiveHalfEquiv D 1 (TriangularModel.Pos.vermaZero D k x y) =
      PositiveHalf.vermaAction k (RootDatum.cartanDatum D) 0 (enveloping D k x)
        (positiveHalfEquiv D 1 y) := by
  let C := RootDatum.cartanDatum D
  let e := positiveHalfEquiv D (1 : kˣ)
  let ρ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
      Module.End k (PositiveHalf k 1 C) :=
    (e.toLinearEquiv.conjAlgEquiv k).toAlgHom.comp
      ((TriangularModel.Pos.vermaZero D k).comp (enveloping D k).symm.toAlgHom)
  have hρ (x y) : ρ (enveloping D k x) (e y) = e (TriangularModel.Pos.vermaZero D k x y) := by
    simp [ρ, e]
  have hv := TriangularModel.Pos.vermaZero_gen (D := D) (k := k)
  have h : ρ = PositiveHalf.vermaAction k C 0 :=
    (PositiveHalf.existsUnique_vermaAction (C := C) (0 : I → k)).unique
      ⟨fun i x => by
        obtain ⟨y, rfl⟩ := e.surjective x
        rw [← enveloping_F, hρ, (hv i).2.2, LinearMap.mulLeft_apply, map_mul]
        exact congrArg (· * e y) (positiveHalfEquiv_theta D 1 i),
      fun i => ⟨by
        rw [← enveloping_E, ← map_one e, hρ, (hv i).2.1, TriangularModel.Pos.raiseOp_one, map_zero],
      by
        rw [← enveloping_H, ← map_one e, hρ, (hv i).1, TriangularModel.Pos.cartanOp_one, map_zero,
          Pi.zero_apply, zero_smul]⟩⟩
      (PositiveHalf.existsUnique_vermaAction (C := C) (0 : I → k)).exists.choose_spec
  rw [← h, hρ]

end Published3.Links.ParameterOne
