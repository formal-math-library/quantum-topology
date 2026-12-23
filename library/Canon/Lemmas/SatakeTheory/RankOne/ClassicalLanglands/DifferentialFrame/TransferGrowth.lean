import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Graded
import Canon.Lemmas.ClassicalLanglands.Holonomic.WeylAction
import Canon.Lemmas.ClassicalLanglands.Koszul.Coordinates
import Canon.Lemmas.RingTheory.AffineDimension.Basic

/-!
# Growth of a module tensored with a transfer module

Let `Φ` and `Φ'` be frames of ranks `n` and `d`, let `T` be a left module over the operators of
`Φ` and a module over the functions of `Φ'`, generated over these functions by the monomials of
`Φ` applied to one element `e`, on which the functions of `Φ` act through a map `φ` to those of
`Φ'` and on which each derivation of `Φ'` acts from the right as a combination of derivations of
`Φ`. The transfer module of a map between affine schemes with coordinates is of this kind, in the
coordinates of source and target. If a module `M` over `Φ'` has
growth `d`, then `T ⊗ M` with the coordinates and derivations of `Φ'` has fibre growth over `Φ`:
no properness and no finiteness of the map is needed.

## Main results

* `DifferentialFrame.transferDerivation`: the derivations acting on `T ⊗ M`.
-/

noncomputable section

open Module TensorProduct

namespace SatakeTheory.RankOne.DifferentialFrame

variable {D R' D' : Type*} [Ring D] [CommRing R'] [Ring D'] {d : ℕ} (Φ' : DifferentialFrame R' D' d)
  {T M : Type*} [AddCommGroup T] [Module D T] [Module R' T] [SMulCommClass R' D T] [AddCommGroup M]
  [Module D' M] [Module R' M] (hM : ∀ (r : R') (m : M), Φ'.coeff r • m = r • m)

section Derivation

variable (i : Fin d) (θ : T →ₗ[D] T) (hθ : ∀ (r : R') t, θ (r • t) = r • θ t - Φ'.der i r • t)

/-- A derivation of `Φ'` on `T ⊗ M`: `t ⊗ m ↦ t ⊗ ∂ m - θ t ⊗ m`, where `θ` is the right action
of the derivation on `T`. -/
def transferDerivationAddHom : T ⊗[R'] M →+ T ⊗[R'] M :=
  liftAddHom
    (AddMonoidHom.mk'
      (fun t => AddMonoidHom.mk' (fun m => t ⊗ₜ[R'] (Φ'.op i • m) - θ t ⊗ₜ[R'] m)
        fun a b => by simp only [smul_add, tmul_add]; abel)
      fun s t => AddMonoidHom.ext fun m => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_tmul]; abel)
    fun r t m => by
      have e : Φ'.op i • r • m = r • Φ'.op i • m + Φ'.der i r • m := by
        rw [← hM r, smul_smul, Φ'.op_coeff, add_smul, mul_smul, hM, hM]
      simp only [AddMonoidHom.mk'_apply, e, hθ, tmul_add, sub_tmul, smul_tmul]
      abel

/-- The derivation commutes with the operators acting on `T`. -/
def transferDerivation : T ⊗[R'] M →ₗ[D] T ⊗[R'] M where
  __ := transferDerivationAddHom Φ' hM i θ hθ
  map_smul' P z := by
    change transferDerivationAddHom Φ' hM i θ hθ (P • z) =
      P • transferDerivationAddHom Φ' hM i θ hθ z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t m =>
      simp [transferDerivationAddHom, liftAddHom_tmul, smul_tmul', map_smul, smul_sub]
    | add a b ha hb => simp [smul_add, ha, hb]

@[simp]
theorem transferDerivation_tmul (t : T) (m : M) :
    transferDerivation Φ' hM i θ hθ (t ⊗ₜ[R'] m) = t ⊗ₜ[R'] (Φ'.op i • m) - θ t ⊗ₜ[R'] m :=
  rfl

end Derivation

end SatakeTheory.RankOne.DifferentialFrame
