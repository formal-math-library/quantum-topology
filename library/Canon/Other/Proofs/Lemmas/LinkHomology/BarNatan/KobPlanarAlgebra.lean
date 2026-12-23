import Canon.Other.Proofs.Knot.Tangle.PlanarAlgebra
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Homotopy
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.OneFactor
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Substitution
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.NestedFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RadialFilling
import Canon.Other.Proofs.LinkHomology.BarNatan.KobAction

/-!
# Complexes over Cob³/l form a planar algebra

The operations of planar arc diagrams on complexes respect isomorphism and homotopy equivalence,
the radial diagram acts as the identity, and substitution of diagrams is composition of operations.
-/

namespace Canon.BarNatan

open CategoryTheory

variable {R : Type} [CommRing R]

instance {k : ℕ} (K : Kob R k) : Finite (Σ r, (K.obj.X r).ι) :=
  K.property

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l)

theorem kobOp_congr_iso {K L : ∀ i, Kob R (k i)} (h : ∀ i, IsIsomorphic (K i) (L i)) :
    IsIsomorphic (D.kobOp K) (D.kobOp L) :=
  ⟨ObjectProperty.isoMk _ ((D.cobFunctor R).tensorMapIso fun i =>
    (ObjectProperty.ι _).mapIso (h i).some)⟩

/-- The operations send homotopy equivalent complexes to homotopy equivalent ones. -/
theorem kobOp_congr_homotopy {K L : ∀ i, Kob R (k i)}
    (h : ∀ i, (K i).IsHomotopyEquivalent (L i)) :
    (D.kobOp K).IsHomotopyEquivalent (D.kobOp L) :=
  ⟨(D.cobFunctor R).tensorHomotopyEquiv fun i => (h i).some⟩

/-- The radial diagram acts on complexes as the identity. -/
theorem kobOp_radial {n : ℕ} (K : Kob R n) :
    IsIsomorphic ((ArcCode.radial n).kobOp fun _ => K) K :=
  ⟨ObjectProperty.isoMk _ (Functor.tensorComplexIsoOfNatIso (ArcCode.radialFunctorIso R) ≪≫
    Functor.tensorComplexEvalIso fun _ : Fin 1 => K.obj)⟩

/-- Substitution of diagrams is composition of the operations on complexes. -/
theorem kobOp_comp {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
    (E : ∀ i, ArcCode (k' i) (k i)) (K : ∀ i j, Kob R (k' i j)) :
    IsIsomorphic ((D.comp E).kobOp fun p =>
      K (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
      (D.kobOp fun i => (E i).kobOp (K i)) :=
  ⟨ObjectProperty.isoMk _ (Functor.tensorComplexSubstitution (F := D.cobFunctor R)
    (G := fun i => (E i).cobFunctor R) (fun i j => (K i j).obj) (D.compFunctorIso E R))⟩

theorem isHomotopyEquivalent_of_isIsomorphic {n : ℕ} {K L : Kob R n} (h : IsIsomorphic K L) :
    K.IsHomotopyEquivalent L :=
  ⟨HomotopyEquiv.ofIso ((ObjectProperty.ι _).mapIso h.some)⟩

variable (R)

/-- Complexes up to isomorphism form a planar algebra. -/
theorem isPlanarAlgebra_kob_isIsomorphic :
    IsPlanarAlgebra (P := Kob R) (fun _ => IsIsomorphic) (fun D K => D.kobOp K) where
  equivalence _ := (isIsomorphicSetoid _).iseqv
  congr D _ _ := kobOp_congr_iso D.toArcCode
  radial _ D K h := by rw [PlanarArcDiagram.kobOp, h]; exact kobOp_radial K
  comp C D E K h := by
    rw [PlanarArcDiagram.kobOp, h.1]
    exact kobOp_comp D.toArcCode (fun i => (E i).toArcCode) K

/-- Complexes up to homotopy equivalence form a planar algebra. -/
theorem isPlanarAlgebra_kob_isHomotopyEquivalent :
    IsPlanarAlgebra (P := Kob R) (fun _ => FiniteLengthComplex.IsHomotopyEquivalent)
      (fun D K => D.kobOp K) where
  equivalence _ :=
    ⟨fun _ => ⟨HomotopyEquiv.refl _⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩
  congr D _ _ := kobOp_congr_homotopy D.toArcCode
  radial _ D K h := by
    rw [PlanarArcDiagram.kobOp, h]
    exact isHomotopyEquivalent_of_isIsomorphic (kobOp_radial K)
  comp C D E K h := by
    rw [PlanarArcDiagram.kobOp, h.1]
    exact isHomotopyEquivalent_of_isIsomorphic
      (kobOp_comp D.toArcCode (fun i => (E i).toArcCode) K)

end Canon.BarNatan
