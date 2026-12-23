import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.LanglandsStatement.LocalSystems.FirstOrderPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.FirstOrder

/-!
# The derivation of a connection on a torsor

Let a torsor with connection on `X` be described over `j : Spec S → X` by a comodule algebra `A`.
A vector field `d` on `Spec S` gives two infinitesimally close points of `X` with values in
`A[ε]`, and the transport of the tautological point between them is a point `a ↦ a + E a ε`. So
the connection gives a derivation `E` of `A` that extends `d` and commutes with the coaction, and
`E` is natural in `(S, A)` and linear in `d`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TrivSqZeroExt WithConv
open scoped TensorProduct MonObj

namespace SatakeTheory.RankOne.DualNumber

open _root_.DualNumber

variable {k A A' : Type*} [CommRing k] [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A']

/-- The map `a + b ε ↦ f a + f b h ε`. -/
def mapAlgHom (f : A →ₐ[k] A') (h : A') : DualNumber A →ₐ[k] DualNumber A' :=
  DualNumber.lift ⟨((inlAlgHom k A' A').comp f, inr h), inr_mul_inr _ _ _,
    fun _ => Commute.all _ _⟩

/-- The constant part of the image. -/
@[simp]
theorem fst_mapAlgHom (f : A →ₐ[k] A') (h : A') (z : DualNumber A) :
    TrivSqZeroExt.fst (mapAlgHom f h z) = f (TrivSqZeroExt.fst z) := by
  simp [mapAlgHom, lift_apply_apply, inlAlgHom]

/-- The `ε`-part of the image. -/
@[simp]
theorem snd_mapAlgHom (f : A →ₐ[k] A') (h : A') (z : DualNumber A) :
    TrivSqZeroExt.snd (mapAlgHom f h z) = f (TrivSqZeroExt.snd z) * h := by
  simp [mapAlgHom, lift_apply_apply, inlAlgHom, mul_comm]

end SatakeTheory.RankOne.DualNumber
