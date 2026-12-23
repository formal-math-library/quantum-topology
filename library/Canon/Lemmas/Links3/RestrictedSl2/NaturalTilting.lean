/-
The natural module of quantum `sl₂` is the Weyl module of highest weight one, a tilting module.
-/
import Canon.Lemmas.Links3.RestrictedSl2.NaturalInvariant
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.TiltingIso

/-!
# The natural module of quantum `sl₂` as a tilting module

The coordinates `Tilting.WeylModule.naturalCoord` of the Weyl module of highest weight one identify
it with the column vectors of length two on which quantum `sl₂` acts by
`Published3.RestrictedSl2.naturalAction` (`isRepHom_naturalCoord`).  Hence the latter is a tilting
module (`isTilting_naturalAction`).
-/

noncomputable section

namespace Published3.RestrictedSl2

open QuantumGroup CategoryTheory

/-- The coordinates of the Weyl module of highest weight one are an isomorphism with the column
vectors of length two. -/
theorem isRepHom_naturalCoord (B : Type*) [CommRing B] (ζ : Bˣ) (x : Fin 1 → ℤ)
    (hx : x default = 1) :
    Hopf.IsRepHom (Tilting.WeylModule.action (CartanDatum.typeA 1) B ζ x) (naturalAction B ζ)
      (Tilting.WeylModule.naturalCoord (CartanDatum.typeA 1) B ζ x hx).toLinearMap := by
  refine isRepHom_of_generators (fun r w => ?_) (fun r w => ?_) (fun w => ?_)
  · rw [naturalAction_apply, naturalMatrix_E]
    exact Tilting.WeylModule.naturalCoord_E_smul (CartanDatum.typeA 1) B ζ x hx 0 r w
  · rw [naturalAction_apply, naturalMatrix_F]
    exact Tilting.WeylModule.naturalCoord_F_smul (CartanDatum.typeA 1) B ζ x hx 0 r w
  · rw [naturalAction_apply, naturalMatrix_K]
    ext j
    have h := Tilting.WeylModule.naturalCoord_K_root_smul (CartanDatum.typeA 1) B ζ x hx 0 w j
    have hd : (CartanDatum.typeA 1).d default = 1 := rfl
    have hr : (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0 0 = 1 :=
      Finsupp.single_eq_same
    rw [Matrix.mulVec_diagonal, hr, mul_one]
    rw [hd, pow_one] at h
    exact h

variable {k : Type*} [Field k] (ζ : kˣ)

/-- The isomorphism between the Weyl module of highest weight one and the column vectors of length
two. -/
def weylIso : Tilting.rankOneWeyl (CartanDatum.typeA 1) ζ 1 ≅ ⟨Fin 2 → k, naturalAction k ζ⟩ :=
  Hopf.FDRep.isoOfLinearEquiv
    (Tilting.WeylModule.naturalCoord (CartanDatum.typeA 1) k ζ _ Nat.cast_one)
    (isRepHom_naturalCoord k ζ _ Nat.cast_one)

/-- The column vectors of length two, with the action of quantum `sl₂` at `ζ`, are a tilting
module. -/
theorem isTilting_naturalAction [Algebra ℚ k] :
    Tilting.isTilting (CartanDatum.typeA 1) ζ ⟨Fin 2 → k, naturalAction k ζ⟩ :=
  Tilting.isTilting_of_iso (CartanDatum.typeA 1) ζ (weylIso ζ)
    ⟨Tilting.isTypeOne_weylModule_of_unique (CartanDatum.typeA 1) k ζ _ 1 rfl,
      Tilting.isTilting_natural (CartanDatum.typeA 1) k ζ _ Nat.cast_one⟩

end Published3.RestrictedSl2
