/-
The natural module of quantum `sl₂` as a tilting module of two parts of the library.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.TiltingCategory
import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalObject
import Canon.Published3.RestrictedSl2.NaturalModule

/-!
# The natural tilting module of quantum `sl₂`

The proofs regard the column vectors of length two as a tilting module of Lusztig's quantum group
of `sl₂` at a value of the parameter.  The equivalence of the categories of tilting modules takes
the official natural module to this one, and it is the identity on the vectors.

## Main results

* `Published3.Links.NaturalTiltingObject.naturalSpecialisation_otherEquiv`: the actions agree.
* `Published3.Links.NaturalTiltingObject.exists_iso`: the tilting modules agree.
-/

noncomputable section

open CategoryTheory QuantumGroup Canon.LusztigSpecialisation

namespace Published3.Links.NaturalTiltingObject

section Action

variable {k : Type*} [Field k] [CharZero k] (ζ : kˣ)

/-- The divided powers of `E` on the column vectors of the proofs. -/
theorem naturalSpecialisation_dividedE (r : ℕ) :
    Canon.naturalSpecialisation ζ (ofForm (Canon.CartanDatum.typeA 1) ζ
      (Canon.lusztigForm.dividedE (Canon.CartanDatum.typeA 1) 0 r)) = WeightData.nat2E k r := by
  rw [Canon.naturalSpecialisation_ofForm,
    Canon.naturalFormMatrix_eq (Canon.naturalRepresentation_dividedE r)]
  rcases r with _ | _ | r <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [WeightData.nat2E]

/-- The divided powers of `F` on the column vectors of the proofs. -/
theorem naturalSpecialisation_dividedF (r : ℕ) :
    Canon.naturalSpecialisation ζ (ofForm (Canon.CartanDatum.typeA 1) ζ
      (Canon.lusztigForm.dividedF (Canon.CartanDatum.typeA 1) 0 r)) = WeightData.nat2F k r := by
  rw [Canon.naturalSpecialisation_ofForm,
    Canon.naturalFormMatrix_eq (Canon.naturalRepresentation_dividedF r)]
  rcases r with _ | _ | r <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [WeightData.nat2F]

/-- **The actions agree.**  An element acts on the column vectors of the proofs by its official
matrix. -/
theorem naturalSpecialisation_otherEquiv [Algebra ℚ k]
    (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k ζ) :
    Canon.naturalSpecialisation ζ (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) =
      RestrictedSl2.naturalMatrix k ζ u := by
  refine DFunLike.congr_fun (f := (Canon.naturalSpecialisation ζ).comp
    (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ).toAlgHom)
    (g := RestrictedSl2.naturalMatrix k ζ)
    (RestrictedUq.algHom_ext _ k ζ (fun i r => ?_) (fun i r => ?_) fun μ => ?_) u
  · obtain rfl := Subsingleton.elim i 0
    exact (congrArg (Canon.naturalSpecialisation ζ)
      (RestrictedUq.otherEquiv_E (CartanDatum.typeA 1) k ζ 0 r)).trans
        ((naturalSpecialisation_dividedE ζ r).trans (RestrictedSl2.naturalMatrix_E k ζ 0 r).symm)
  · obtain rfl := Subsingleton.elim i 0
    exact (congrArg (Canon.naturalSpecialisation ζ)
      (RestrictedUq.otherEquiv_F (CartanDatum.typeA 1) k ζ 0 r)).trans
        ((naturalSpecialisation_dividedF ζ r).trans (RestrictedSl2.naturalMatrix_F k ζ 0 r).symm)
  · refine (congrArg (Canon.naturalSpecialisation ζ)
      (RestrictedUq.otherEquiv_K (CartanDatum.typeA 1) k ζ μ)).trans
        ((Canon.NaturalModule.natural_K ζ μ).trans
          (Eq.trans ?_ (RestrictedSl2.naturalMatrix_K k ζ μ).symm))
    ext a b
    fin_cases a <;> fin_cases b <;> simp

end Action

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

attribute [local instance] Canon.NaturalModule.naturalModule Canon.NaturalModule.naturalScalarTower

/-- **The natural tilting modules agree.**  The equivalence of the two categories of tilting modules
takes the official natural module to the natural module of the proofs, by an isomorphism that is
the identity on the column vectors of length two. -/
theorem exists_iso : ∃ e : (TensorCat.restrictSubcategory
      (P := Tilting.isTilting (CartanDatum.typeA 1) ζ)
      (Q := tiltingModules (CartanDatum.typeA 1).toOther ζ)
      (RestrictedUq.otherFunctor (CartanDatum.typeA 1) ζ)
      (Tilting.isTilting_iff_otherFunctor (CartanDatum.typeA 1) ζ)).obj
        (RestrictedSl2.naturalTilting ζ) ≅ Canon.NaturalModule.naturalTiltingObject ζ,
    ∀ v : Fin 2 → k, e.hom.hom.hom.hom.hom v = v := by
  let D := Canon.CartanDatum.typeA 1
  let e : (RestrictedUq.otherFunctor (CartanDatum.typeA 1) ζ).obj (RestrictedSl2.naturalModule ζ) ≅
      Canon.FinDimModule.of k (Canon.LusztigSpecialisation D ζ) (Fin 2 → k) :=
    Canon.FinDimModule.isoMk (LinearEquiv.toFGModuleCatIso (LinearEquiv.refl k (Fin 2 → k)))
      fun u => LinearMap.ext fun v => by
        obtain ⟨u, rfl⟩ := (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ).surjective u
        have h : (Canon.FinDimModule.of k (Canon.LusztigSpecialisation D ζ) (Fin 2 → k)).action
            (RestrictedUq.otherEquiv (CartanDatum.typeA 1) k ζ u) v =
              (RestrictedSl2.naturalMatrix k ζ u).mulVec v :=
          congrArg (fun N => N.mulVec v) (naturalSpecialisation_otherEquiv ζ u)
        exact (DFunLike.congr_fun (RestrictedUq.otherFunctor_obj_action (CartanDatum.typeA 1) ζ
          (RestrictedSl2.naturalModule ζ) u) v).trans h.symm
  exact ⟨ObjectProperty.isoMk _ e, fun v => rfl⟩

end Published3.Links.NaturalTiltingObject
