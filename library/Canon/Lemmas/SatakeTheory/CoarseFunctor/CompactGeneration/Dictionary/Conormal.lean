/-
Functions that vanish to second order at a point, and vector fields that vanish there.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.WeightsExact
import Mathlib.RingTheory.Smooth.Basic

/-!
# The conormal space of a point and vector fields

At a rational point of a smooth algebra vector fields detect the functions that vanish to second
order.  A vector field that vanishes at the point acts on functions there with the negatives of
the roots that it has on vector fields.

## Main results

* `SatakeTheory.CoarseFunctor.Point.mem_ker_sq_of_forall_derivation`
* `SatakeTheory.CoarseFunctor.Point.apply_applyRoots_neg`
-/

namespace SatakeTheory.CoarseFunctor.Point

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- A function that vanishes at a rational point of a smooth algebra together with its derivatives
lies in the square of the ideal of the point. -/
theorem mem_ker_sq_of_forall_derivation [Algebra.FormallySmooth k R] (z : R →ₐ[k] k) {r : R}
    (hr : z r = 0) (h : ∀ D : Derivation k R R, z (D r) = 0) : r ∈ RingHom.ker z ^ 2 := by
  by_contra hr2
  let m2 : Submodule k R := (RingHom.ker z ^ 2).restrictScalars k
  have hnot : r ∉ m2 ⊔ Submodule.span k {(1 : R)} := fun hmem ↦ by
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
    have hs0 : z s = 0 := Ideal.pow_le_self two_ne_zero hs
    obtain rfl : c = 0 := by simpa [hs0, hr] using congrArg z hst
    rw [zero_smul, add_zero] at hst
    exact hr2 (hst ▸ hs)
  obtain ⟨l, hlr, hl⟩ := Submodule.exists_le_ker_of_notMem hnot
  have hl1 : l 1 = 0 := hl (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  let : Algebra R k := z.toRingHom.toAlgebra
  have hz : ∀ x : R, algebraMap R k x = z x := fun _ ↦ rfl
  have : IsScalarTower k R k := IsScalarTower.of_algebraMap_eq fun c ↦ by rw [hz, z.commutes]
  have hmem : ∀ x : R, x - algebraMap k R (z x) ∈ RingHom.ker z := fun x ↦ by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  have hmul : ∀ x y, l (x * y) = x • l y + y • l x := fun x y ↦ by
    have h0 : l ((x - algebraMap k R (z x)) * (y - algebraMap k R (z y))) = 0 :=
      hl (Submodule.mem_sup_left (show _ ∈ RingHom.ker z ^ 2 by
        rw [pow_two]
        exact Ideal.mul_mem_mul (hmem x) (hmem y)))
    rw [show (x - algebraMap k R (z x)) * (y - algebraMap k R (z y)) =
        x * y - z y • x - z x • y + (z x * z y) • 1 by
      simp only [Algebra.smul_def, map_mul]
      ring] at h0
    simp only [map_add, map_sub, map_smul, hl1, smul_zero, add_zero] at h0
    rw [Algebra.smul_def x, Algebra.smul_def y, hz, hz]
    simp only [smul_eq_mul] at h0
    linear_combination h0
  let v : Derivation k R k := Derivation.mk' l hmul
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (Algebra.linearMap R k)
    v.liftKaehlerDifferential fun c ↦ ⟨algebraMap k R c, z.commutes c⟩
  have hv := LinearMap.congr_fun hg (KaehlerDifferential.D k R r)
  rw [LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D] at hv
  exact hlr (hv.symm.trans (h (g.compDer (KaehlerDifferential.D k R))))

/-- The roots of a vector field that vanishes at a point, on functions, are at the point the
negatives of its roots on vector fields. -/
theorem apply_applyRoots_neg (z : R →ₐ[k] k) {x : Derivation k R R} (hx : ∀ r, z (x r) = 0)
    (l : List ℤ) (D : Derivation k R R) (r : R) :
    z (D (applyRoots (lieHom R x) (l.map Neg.neg) r)) =
      (-1) ^ l.length * z (applyRoots (lieHom (Derivation k R R) x) l D r) := by
  induction l generalizing r with
  | nil => simp [applyRoots]
  | cons a l ih =>
    have hD : applyRoots (lieHom (Derivation k R R) x) l (lieHom _ x D - a • D) =
        ⁅x, applyRoots (lieHom (Derivation k R R) x) l D⁆ -
          a • applyRoots (lieHom (Derivation k R R) x) l D :=
      (map_applyRoots (T := lieHom (Derivation k R R) x)
        (f := lieHom (Derivation k R R) x - a • AddMonoidHom.id _) (fun D ↦ by simp) l D).symm
    rw [List.map_cons, applyRoots, ih, List.length_cons, applyRoots, hD]
    generalize applyRoots (lieHom (Derivation k R R) x) l D = E
    have hr : lieHom R x r = x r := rfl
    simp only [hr, map_sub, map_add, neg_smul, sub_neg_eq_add, map_zsmul, hx, zero_sub,
      Derivation.sub_apply, Derivation.smul_apply, Derivation.commutator_apply, pow_succ]
    ring

end SatakeTheory.CoarseFunctor.Point
