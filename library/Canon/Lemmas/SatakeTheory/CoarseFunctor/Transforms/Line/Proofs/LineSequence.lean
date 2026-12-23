import Canon.Lemmas.Algebra.Homology.DerivedCategory.PresentedAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.BaseModule

/-!
# Direct images along a line

The right adjoint of the inverse image of complexes of modules over the operators, from the product
with a line to the base, is given by the derivation along the line.

## Main results

* `SatakeTheory.Transforms.exists_lineSequence`: the exact sequence.
-/

noncomputable section

universe u

open CategoryTheory Polynomial DerivedGeometry DerivedCategory SatakeTheory.CoarseFunctor.Joint
open MulOpposite (op)
open SatakeTheory.CoarseFunctor.Spencer (compCoordinates)

namespace DerivedGeometry.CoordinateSystem

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

/-- On functions of the base the operators of the base are what they were. -/
theorem constantOperators_apply_C (P : differentialOperators k R) (a : R) :
    (c.constantOperators P).1 (C a) = C (P.1 a) := by
  have hmul {P Q : differentialOperators k R}
      (hP : ∀ a, (c.constantOperators P).1 (C a) = C (P.1 a))
      (hQ : ∀ a, (c.constantOperators Q).1 (C a) = C (Q.1 a)) (a : R) :
      (c.constantOperators (P * Q)).1 (C a) = C ((P * Q).1 a) := by
    rw [map_mul]
    exact (congrArg (c.constantOperators P).1 (hQ a)).trans (hP (Q.1 a))
  have hm (α : Fin n →₀ ℕ) (a : R) :
      (c.constantOperators (c.differentialFrame.opMonomial α)).1 (C a) =
        C ((c.differentialFrame.opMonomial α).1 a) := by
    induction α using Finsupp.induction generalizing a with
    | zero => rw [DifferentialFrame.opMonomial_zero, map_one]; rfl
    | single_add i e α _ _ ih =>
      rw [DifferentialFrame.opMonomial_add]
      refine hmul (fun a => ?_) ih a
      rw [DifferentialFrame.opMonomial, DifferentialFrame.monomialHom_single]
      clear * - hmul
      induction e generalizing a with
      | zero => rw [pow_zero, map_one]; rfl
      | succ e ih' =>
        rw [pow_succ]
        refine hmul ih' (fun a => ?_) a
        exact (congrArg (fun P : differentialOperators k R[X] => P.1 (C a))
          (c.constantOperators_derivOperator i)).trans (c.line_deriv_castSucc_C i a)
  induction P using c.differentialFrame.operator_induction generalizing a with
  | add P P' hP hP' =>
    rw [map_add]
    exact (congrArg₂ (· + ·) (hP a) (hP' a)).trans (map_add C _ _).symm
  | mono r α =>
    refine hmul (fun a => ?_) (hm α) a
    exact (congrArg (fun P : differentialOperators k R[X] => P.1 (C a))
      (c.constantOperators_mulOperator r)).trans (map_mul C r a).symm

end DerivedGeometry.CoordinateSystem

namespace SatakeTheory.Transforms

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {n : ℕ} (c : CoordinateSystem k R (Fin n))

/-- **The exact sequence of the direct image along a line.** -/
theorem exists_lineSequence {N : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R[X]))}
    {γ : (derivedPullback (IsScalarTower.toAlgHom k R R[X])).obj N ⟶ K}
    (hγ : ∀ U, Function.Bijective fun v : U ⟶ N => (derivedPullback _).map v ≫ γ) (i : ℤ) :
    ∃ (w : c.baseModule.obj ((homologyFunctor _ i).obj K) ⟶ (homologyFunctor _ (i + 1)).obj N)
      (u : (homologyFunctor _ (i + 1)).obj N ⟶
        c.baseModule.obj ((homologyFunctor _ (i + 1)).obj K)),
      Function.Exact (c.lineDerivation.app ((homologyFunctor _ i).obj K)) w ∧
      Function.Exact w u ∧
      Function.Exact u (c.lineDerivation.app ((homologyFunctor _ (i + 1)).obj K)) ∧
      ∀ (g : N ⟶ N) (f : K ⟶ K), (derivedPullback _).map g ≫ γ = γ ≫ f →
        w ≫ (homologyFunctor _ (i + 1)).map g =
          c.baseModule.map ((homologyFunctor _ i).map f) ≫ w ∧
        (homologyFunctor _ (i + 1)).map g ≫ u =
          u ≫ c.baseModule.map ((homologyFunctor _ (i + 1)).map f) := by
  let p := IsScalarTower.toAlgHom k R R[X]
  have : Algebra.Smooth R R[X] := {}
  have : Algebra.Smooth k R[X] := .comp k R R[X]
  have : (derivedPullback p).IsTriangulated :=
    (exists_exact_isInverseImageAlong p).choose_spec.choose_spec.1
  obtain ⟨G, _, _, _, e, he, hG⟩ := exists_derivedInverseImage (k := k) R R[X]
  obtain ⟨j⟩ := hG.isInverseImageAlong.nonempty_iso (isInverseImageAlong_derivedPullback p)
  let σ : CoordinateSystem k R[X] (Fin n ⊕ Unit) :=
    (compCoordinates c (.polynomial R)).reindex (.sumCongr (.refl _) finOneEquiv)
  have hσ : CoordinateSystem.lastDeriv σ = c.line.derivOperator (Fin.last n) :=
    Subtype.ext (congrArg (fun d : Derivation k R[X] R[X] => (d : R[X] →ₗ[k] R[X]))
      ((CoordinateSystem.deriv_reindex _ _ _).trans ((congrArg (compCoordinates c _).deriv
        (finSumFinEquiv_symm_apply_natAdd 0).symm).trans
          (CoordinateSystem.deriv_reindex _ _ _).symm)))
  have h := c.shortExact_projectionSequence σ fun i => rfl
  have key := exists_exact_homology_of_presentation (F := derivedPullback p) h
    (ι := c.constantOperators) (fun r => hσ ▸ c.commute_derivOperator_last r)
    (t := fun r => _root_.DifferentialFrame.transferAction (differentialOperators k R[X])
      (transferOperators k R R[X]) (op r)) (fun r => ?_) (e := (j.app _).symm ≪≫ e) (fun r => ?_)
    hγ i
  · rw [hσ] at key
    exact key
  · refine ModuleCat.hom_ext (LinearMap.ext fun (Q : differentialOperators k R[X]) =>
      Subtype.ext (LinearMap.ext fun a => ?_))
    exact congrArg Q.1 (c.constantOperators_apply_C r a)
  · exact (j.inv.naturality_assoc _ _).trans ((congrArg (j.inv.app _ ≫ ·) (he r)).trans
      (Category.assoc _ _ _).symm)

end SatakeTheory.Transforms

end
