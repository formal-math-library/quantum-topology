import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.SatakeTheory.VacuumChart.TwistedFamily
import Canon.Lemmas.AffineGroup.Torsor.Action
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Exponentials of vertical derivations at a point

A vertical derivation of a torsor that acts at a point through a tangent vector of the group has an
exponential that moves the point by the exponential of the tangent vector.

## Main results

* `SatakeTheory.CoarseFunctor.comp_expHom`: one exponential.
* `SatakeTheory.CoarseFunctor.act_comp_expWord`: products.
-/

noncomputable section

open TensorProduct RightComodule WithConv
open HopfAlgebra (AffineTorsor)
open Module.End (locExp truncExp)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing B]
  [Algebra k B] [CommRing R] [Algebra k R] {T : AffineTorsor k H B}

omit [CharZero k] in
/-- Iterates of a vertical derivation that acts at a point through a linear form. -/
theorem apply_pow_of_convAction (x : T →ₐ[k] R) {ξ : WithConv (H →ₗ[k] k)} {η : Module.End k T}
    (h : η ∈ verticalDerivations T) {e : R}
    (hη : ∀ a, x (η a) = e * x (T.coaction.convAction ξ a)) (n : ℕ) (a : T) :
    x ((η ^ n) a) = e ^ n * x (T.coaction.convAction (ξ ^ n) a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, ← h.isEquivariant.convAction_apply, hη, pow_succ' ξ,
      map_mul, Module.End.mul_apply, pow_succ, mul_assoc]

/-- **The exponential of a vertical derivation moves a point by the exponential of a tangent
vector.** -/
theorem comp_expHom (x : T →ₐ[k] R) {u : H →ₐ[k] Polynomial k} {ξ : WithConv (H →ₗ[k] k)}
    (hu : ∀ f n, (u f).coeff n = (n.factorial : k)⁻¹ * (ξ ^ n).ofConv f)
    (η : nilpotentDerivations T) {e : R}
    (hη : ∀ a, x (η.1 a) = e * x (T.coaction.convAction ξ a)) :
    x.comp (expHom η).toAlgHom =
      T.isAlgebraCoaction.act x (toConv ((Polynomial.aeval e).comp u)) := by
  have key (z : T ⊗[k] H) : ∃ N, ∀ M, N ≤ M →
      Algebra.TensorProduct.lift x ((Polynomial.aeval e).comp u) (fun _ _ ↦ .all _ _) z =
        ∑ n ∈ Finset.range M, (n.factorial : k)⁻¹ •
          (e ^ n * x (TensorProduct.rid k T ((ξ ^ n).ofConv.lTensor T z))) := by
    induction z with
    | zero => exact ⟨0, fun _ _ ↦ by simp⟩
    | add z z' hz hz' =>
      obtain ⟨N, hN⟩ := hz
      obtain ⟨N', hN'⟩ := hz'
      refine ⟨max N N', fun M hM ↦ ?_⟩
      simp only [map_add, hN M ((le_max_left _ _).trans hM), hN' M ((le_max_right _ _).trans hM),
        mul_add, smul_add, Finset.sum_add_distrib]
    | tmul a f =>
      refine ⟨(u f).natDegree + 1, fun M hM ↦ ?_⟩
      rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Polynomial.aeval_eq_sum_range'
        (Nat.lt_of_succ_le hM), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hu, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      simp only [Algebra.smul_def, map_mul]
      ring
  refine AlgHom.ext fun a ↦ ?_
  obtain ⟨N, hN⟩ := key (T.coaction.coact a)
  obtain ⟨M, hM⟩ := η.2.2 a
  rw [RightComodule.IsAlgebraCoaction.act_apply, hN _ (le_max_left N M)]
  refine (congrArg x ((Module.End.locExp_apply_eq_truncExp η.2.2 hM (le_max_right N M)).trans
    (Module.End.truncExp_apply _ _ _))).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, apply_pow_of_convAction x η.2.1 hη]
  rfl

/-- A product of exponentials is undone by the product of the inverse points. -/
theorem act_comp_expWord {J : Type*} (x : T →ₐ[k] R) (L : List J) {b : J → B}
    {η : J → nilpotentDerivations T} {γ : J → HopfAlgebra.Points k H R}
    (h : ∀ j, x.comp (expHom (scale (b j) (η j))).toAlgHom = T.isAlgebraCoaction.act x (γ j)) :
    T.isAlgebraCoaction.act (x.comp (expWord (L.map fun j ↦ (b j, η j))).toAlgHom)
      ((L.map fun j ↦ (γ j)⁻¹).prod : HopfAlgebra.Points k H R) = x := by
  induction L with
  | nil => exact T.isAlgebraCoaction.act_one x
  | cons j L ih =>
    refine Eq.trans ?_ ih
    have h1 := T.isAlgebraCoaction.act_comp_of_isEquivariant T.isAlgebraCoaction
      (expWord (L.map fun j ↦ (b j, η j))).isEquivariant x (γ j)
    rw [← h j] at h1
    have h2 : x.comp (expWord ((j :: L).map fun j ↦ (b j, η j))).toAlgHom =
      (x.comp (expHom (scale (b j) (η j))).toAlgHom).comp
        (expWord (L.map fun j ↦ (b j, η j))).toAlgHom := rfl
    rw [h2, h1, T.isAlgebraCoaction.act_act, List.map_cons, List.prod_cons, ← Units.val_mul,
      mul_inv_cancel_left]

end SatakeTheory.CoarseFunctor
