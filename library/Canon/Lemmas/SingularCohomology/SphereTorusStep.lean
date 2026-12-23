/-
The cohomology ring of a product with a sphere.
-/
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# The cohomology ring of a product with a sphere

If `x` is a sphere class of degree `d` of `S`, then every element of the cohomology ring of
`Y × S` is `p* a + p* b * q* x` for exactly one pair `a`, `b`, and `x * x = 0` if `d` is positive.

## Main results

* `AlgebraicTopology.IsSphereClass.exists_ring_eq`: existence.
* `AlgebraicTopology.IsSphereClass.ring_eq_zero_iff`: uniqueness.
* `AlgebraicTopology.IsSphereClass.of_mul_of_self`: the square vanishes.
-/

universe u w

open DirectSum

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {S : Type u} [TopologicalSpace S] {d : ℕ}
  {x : singularCohomologyB R S R d} {e : S}

/-- The product with a homogeneous element of degree `d`, in degree `m + d`. -/
theorem mul_of_apply_add {X : Type u} [TopologicalSpace X] (z : singularCohomologyB R X R d)
    (b : ⨁ n, singularCohomologyB R X R n) (m : ℕ) :
    (b * DirectSum.of (fun n => singularCohomologyB R X R n) d z) (m + d) =
      cupProductB (LinearMap.mul R R) (b m) z := by
  induction b using DirectSum.induction_on with
  | zero => simp
  | of k c =>
    rw [DirectSum.of_mul_of]
    rcases eq_or_ne k m with rfl | h
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ h.symm]
      simp
  | add a c ha hc => simp [add_mul, ha, hc]

/-- The component of a pullback. -/
theorem singularCohomologyRingMap_apply {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (b : ⨁ n, singularCohomologyB R Y R n) (m : ℕ) :
    singularCohomologyRingMap R f b m =
      singularCohomologyB.map R R m f (b m) := by
  induction b using DirectSum.induction_on with
  | zero =>
    rw [DirectSum.zero_apply, map_zero]
    exact DFunLike.congr_fun (map_zero (singularCohomologyRingMap R f)) m
  | of k c =>
    refine (DFunLike.congr_fun (singularCohomologyRingMap_of R f k c) m).trans ?_
    rcases eq_or_ne k m with rfl | h
    · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h.symm, DirectSum.of_eq_of_ne _ _ _ h.symm, map_zero]
  | add a c ha hc =>
    refine (DFunLike.congr_fun (map_add (singularCohomologyRingMap R f) a c) m).trans ?_
    rw [DirectSum.add_apply, DirectSum.add_apply, map_add]
    exact congrArg₂ (· + ·) ha hc

namespace IsSphereClass

/-- Every element of the cohomology ring of a product with a sphere is a combination. -/
theorem exists_ring_eq (hx : IsSphereClass R d x e) (Y : Type u) [TopologicalSpace Y]
    (γ : ⨁ n, singularCohomologyB R (Y × S) R n) :
    ∃ a b : ⨁ n, singularCohomologyB R Y R n,
      singularCohomologyRingMap R (prodProjFst Y S) a +
        singularCohomologyRingMap R (prodProjFst Y S) b *
          singularCohomologyRingMap R (prodProjSnd Y S)
            (DirectSum.of (fun n => singularCohomologyB R S R n) d x) = γ := by
  induction γ using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | of k c =>
    rcases lt_or_ge k d with hk | hk
    · obtain ⟨a, rfl⟩ := hx.low Y k hk c
      refine ⟨DirectSum.of (fun n => singularCohomologyB R Y R n) k a, 0, ?_⟩
      rw [map_zero, zero_mul, add_zero]
      exact singularCohomologyRingMap_of R _ k a
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      obtain ⟨α, β, rfl⟩ := hx.exists_eq Y m c
      refine ⟨DirectSum.of (fun n => singularCohomologyB R Y R n) (m + d) α,
        DirectSum.of (fun n => singularCohomologyB R Y R n) m β, ?_⟩
      rw [singularCohomologyRingMap_of, singularCohomologyRingMap_of,
        singularCohomologyRingMap_of]
      refine Eq.trans ?_ (map_add _ _ _).symm
      exact congrArg (_ + ·) (DirectSum.of_mul_of _ _)
  | add γ₁ γ₂ h₁ h₂ =>
    obtain ⟨a₁, b₁, rfl⟩ := h₁
    obtain ⟨a₂, b₂, rfl⟩ := h₂
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    rw [map_add, map_add, add_mul, add_add_add_comm]

/-- The two coefficients of a combination are unique. -/
theorem ring_eq_zero (hx : IsSphereClass R d x e) (Y : Type u) [TopologicalSpace Y]
    {a b : ⨁ n, singularCohomologyB R Y R n}
    (h : singularCohomologyRingMap R (prodProjFst Y S) a +
        singularCohomologyRingMap R (prodProjFst Y S) b *
          singularCohomologyRingMap R (prodProjSnd Y S)
            (DirectSum.of (fun n => singularCohomologyB R S R n) d x) = 0) :
    a = 0 ∧ b = 0 := by
  have hs := congrArg (singularCohomologyRingMap R (prodSection Y e)) h
  rw [map_add, map_mul, map_zero, singularCohomologyRingMap_map, singularCohomologyRingMap_map,
    singularCohomologyRingMap_map] at hs
  have hz : singularCohomologyRingMap R ((prodProjSnd Y S).comp (prodSection Y e))
      (DirectSum.of (fun n => singularCohomologyB R S R n) d x) = 0 := by
    refine (singularCohomologyRingMap_of R _ d x).trans ?_
    have he : (prodProjSnd Y S).comp (prodSection Y e) = ContinuousMap.const Y e := rfl
    rw [he, hx.map_point Y, map_zero]
  have hid : singularCohomologyRingMap R ((prodProjFst Y S).comp (prodSection Y e)) a = a := by
    have he : (prodProjFst Y S).comp (prodSection Y e) = ContinuousMap.id Y := rfl
    rw [he, singularCohomologyRingMap_id]
    rfl
  rw [hz, mul_zero, add_zero, hid] at hs
  refine ⟨hs, ?_⟩
  rw [hs, map_zero, zero_add] at h
  refine DFinsupp.ext fun m => hx.unique Y m 0 _ ?_
  rw [map_zero, zero_add]
  have := DFunLike.congr_fun h (m + d)
  refine Eq.trans ?_ this
  rw [singularCohomologyRingMap_of, mul_of_apply_add, singularCohomologyRingMap_apply]

/-- The class of a sphere of positive dimension squares to zero. -/
theorem of_mul_of_self (hx : IsSphereClass R d x e) (hd : d ≠ 0) :
    DirectSum.of (fun n => singularCohomologyB R S R n) d x *
      DirectSum.of (fun n => singularCohomologyB R S R n) d x = 0 := by
  have := hx.subsingleton (j := d + d) (by omega) (by omega)
  rw [DirectSum.of_mul_of, Subsingleton.elim (GradedMonoid.GMul.mul x x) 0, map_zero]

end IsSphereClass

end AlgebraicTopology
