import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Mathlib.Tactic.LinearCombination

/-!
# Points that are trivial to first order

An element `e` with square zero and a tangent vector `v` at the unit of a group give the point
`1 + e v`.

## Main definitions and results

* `HopfAlgebra.firstOrderPoint`: the point.
* `HopfAlgebra.firstOrderPoint_add`, `HopfAlgebra.firstOrderPoint_smul`,
  `HopfAlgebra.firstOrderPoint_tangentAdjoint`: its rules.
-/

noncomputable section

open Coalgebra

namespace HopfAlgebra

variable {k H R S S' : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] (f : R →ₐ[k] S) {e : S} (he : e * e = 0)
  (v w : tangentSpace k H R)

/-- The point `1 + e v`. -/
def firstOrderPoint : Points k H S :=
  pointsMap k H (DualNumber.lift ⟨(f, e), he, fun _ ↦ Commute.all _ _⟩) (tangentPoint v)

theorem toAlgHom_firstOrderPoint (x : H) : (firstOrderPoint f he v).toAlgHom x =
    algebraMap k S (counit x) + f ((v : H →ₗ[k] R) x) * e := by
  refine (DualNumber.lift_apply_apply _ (tangentAlgHom v x)).trans ?_
  rw [fst_tangentAlgHom, snd_tangentAlgHom, AlgHom.commutes]

variable {f he v} in
/-- A point with the values of `1 + e v` is that point. -/
theorem eq_firstOrderPoint {g : Points k H S}
    (h : ∀ x, g.toAlgHom x = algebraMap k S (counit x) + f ((v : H →ₗ[k] R) x) * e) :
    g = firstOrderPoint f he v :=
  Points.toAlgHom_injective (AlgHom.ext fun x ↦
    (h x).trans (toAlgHom_firstOrderPoint f he v x).symm)

theorem firstOrderPoint_congr {f' : R →ₐ[k] S} (hf : f = f') {e' : S} (h : e = e')
    (he' : e' * e' = 0) : firstOrderPoint f he v = firstOrderPoint f' he' v := by
  subst hf h
  rfl

theorem firstOrderPoint_add :
    firstOrderPoint f he (v + w) = firstOrderPoint f he v * firstOrderPoint f he w := by
  rw [firstOrderPoint, tangentPoint_add, map_mul]
  rfl

theorem firstOrderPoint_smul (r : R) : firstOrderPoint f he (r • v) =
    firstOrderPoint f (e := f r * e) (by rw [mul_mul_mul_comm, he, mul_zero]) v :=
  eq_firstOrderPoint fun x ↦ by
    rw [toAlgHom_firstOrderPoint, Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
    ring

theorem pointsMap_firstOrderPoint (φ : S →ₐ[k] S') : pointsMap k H φ (firstOrderPoint f he v) =
    firstOrderPoint (φ.comp f) (e := φ e) (by rw [← map_mul, he, map_zero]) v :=
  eq_firstOrderPoint fun x ↦ by
    refine (congrArg φ (toAlgHom_firstOrderPoint f he v x)).trans ?_
    rw [map_add, map_mul, AlgHom.commutes]
    rfl

theorem firstOrderPoint_eq_one (h : e = 0) : firstOrderPoint f he v = 1 :=
  (eq_firstOrderPoint fun x ↦ by rw [h, mul_zero, add_zero, Points.toAlgHom_one_apply]).symm

theorem firstOrderPoint_tangentAdjoint (g : Points k H R) :
    firstOrderPoint f he (tangentAdjoint g v) =
      pointsMap k H f g * firstOrderPoint f he v * (pointsMap k H f g)⁻¹ := by
  have h : pointsMap k H (DualNumber.lift ⟨(f, e), he, fun _ ↦ Commute.all _ _⟩)
      (pointsMap k H (inlAlgHom k R) g) = pointsMap k H f g :=
    congrArg (fun φ ↦ pointsMap k H φ g) (DualNumber.lift_comp_inlHom _)
  rw [firstOrderPoint, tangentPoint_tangentAdjoint, map_mul, map_mul, map_inv, h]
  rfl

theorem firstOrderPoint_tangentBaseChange {Q : Type*} [CommRing Q] [Algebra k Q] (φ : Q →ₐ[k] R)
    (v : tangentSpace k H Q) :
    firstOrderPoint f he (tangentBaseChange φ v) = firstOrderPoint (f.comp φ) he v :=
  eq_firstOrderPoint fun x ↦ toAlgHom_firstOrderPoint f he _ x

variable {f he} in
/-- A point that is trivial up to multiples of `e` is one of a tangent vector. -/
theorem exists_firstOrderPoint_eq (h : ∀ r, f r * e = 0 → r = 0) {g : Points k H S}
    (hg : ∀ x, ∃ r, g.toAlgHom x = algebraMap k S (counit x) + f r * e) :
    ∃ v, firstOrderPoint f he v = g := by
  choose v hv using hg
  have h' {r r' : R} (hr : f r * e = f r' * e) : r = r' :=
    sub_eq_zero.1 (h _ (by rw [map_sub, sub_mul, hr, sub_self]))
  refine ⟨⟨⟨⟨v, fun x y ↦ h' ?_⟩, fun c x ↦ h' ?_⟩, fun x y ↦ h' ?_⟩, (eq_firstOrderPoint hv).symm⟩
  · have h1 := hv (x + y)
    rw [map_add, hv x, hv y, map_add, map_add] at h1
    rw [map_add]
    linear_combination -h1
  · have h1 := hv (c • x)
    rw [map_smul, hv x, map_smul, smul_add, smul_eq_mul, map_mul, ← Algebra.smul_def] at h1
    rw [RingHom.id_apply, map_smul, smul_mul_assoc]
    linear_combination -h1
  · have h1 := hv (x * y)
    rw [map_mul, hv x, hv y, Bialgebra.counit_mul, map_mul] at h1
    show f (v (x * y)) * e = f (_ * v y + v x * _) * e
    rw [map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
    linear_combination -h1 + f (v x) * f (v y) * he

end HopfAlgebra

end
