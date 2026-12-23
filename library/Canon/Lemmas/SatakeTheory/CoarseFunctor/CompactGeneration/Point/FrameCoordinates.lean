import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.ClosedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.DeltaModule

/-!
# Right coordinates of differential operators

A ring with a differential frame is free as a right module over the functions, so it has right
coordinates, and a function in a high power of an ideal times an operator is a combination of
operators times functions in a given power.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Point.frameCoordinates`: right coordinates of a frame.
* `SatakeTheory.CoarseFunctor.Point.coeff_mul_mem_map_pow`: powers of ideals pass operators.
* `SatakeTheory.CoarseFunctor.Point.exists_finset_orderLT`: finitely many operators span those of
  bounded order on the right.
-/

universe u

noncomputable section

open DifferentialFrame MvPolynomial

namespace SatakeTheory.CoarseFunctor.Point

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- The coefficients to the right of the monomials of a frame, as right coordinates. -/
def frameCoordinates : RightCoordinates Φ.coeff (Fin n →₀ ℕ) where
  coord := AddMonoidHom.mk' (fun P => Φ.rightBasis.repr (Φ.toRight P)) fun P Q => by
    rw [toRight_add, map_add, Finsupp.coe_add]
  coord_mul P s α := by
    change Φ.rightBasis.repr (Φ.toRight (P * Φ.coeff s)) α = _
    rw [← smul_toRight, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rfl
  mem_map J P h := by
    obtain ⟨s, rfl⟩ := Φ.rightNormalForm_bijective.surjective P
    exact (rightNormalForm_mem_map Φ).2 fun α =>
      (congrArg (· α ∈ J) (repr_rightNormalForm Φ s)).mp (h α)

/-- The left ideal of a power of an ideal, times a function in the ideal. -/
theorem mul_coeff_mem_map_pow_succ {I : Ideal R} {n : ℕ} {b : R} (hb : b ∈ I) {x : D}
    (hx : x ∈ (I ^ n).map Φ.coeff) : x * Φ.coeff b ∈ (I ^ (n + 1)).map Φ.coeff := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, hs, rfl⟩
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ (pow_succ I n ▸ Ideal.mul_mem_mul hs hb)
  · rw [zero_mul]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [add_mul]
    exact add_mem hx hy
  · intro Q x _ hx
    rw [smul_eq_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ hx

/-- A function in a high power of an ideal, times an operator, lies in the left ideal of a given
power. -/
theorem coeff_mul_mem_map_pow (I : Ideal R) (d : ℕ) : ∀ {P : D}, P ∈ Φ.orderLT d → ∀ (n : ℕ),
    ∀ s ∈ I ^ (n + d), Φ.coeff s * P ∈ (I ^ (n + 1)).map Φ.coeff := by
  induction d with
  | zero =>
    intro P hP n s _
    rw [orderLT_zero, AddSubgroup.mem_bot] at hP
    rw [hP, mul_zero]
    exact zero_mem _
  | succ d ihd =>
    intro P hP n
    have step (n : ℕ) (h : ∀ a ∈ I ^ (n + d), Φ.coeff a * P ∈ (I ^ n).map Φ.coeff) :
        ∀ s ∈ I ^ (n + (d + 1)), Φ.coeff s * P ∈ (I ^ (n + 1)).map Φ.coeff := fun s hs => by
      rw [← add_assoc, pow_succ] at hs
      refine Submodule.mul_induction_on hs (fun a ha b hb => ?_) fun a b ha hb => ?_
      · have e : Φ.coeff (a * b) * P = Φ.coeff a * P * Φ.coeff b -
            Φ.coeff a * (P * Φ.coeff b - Φ.coeff b * P) := by
          rw [map_mul]
          noncomm_ring
        rw [e]
        exact sub_mem (mul_coeff_mem_map_pow_succ Φ hb (h a ha))
          (ihd (Φ.commutator_coeff_mem hP b) n a ha)
      · rw [map_add, add_mul]
        exact add_mem ha hb
    induction n with
    | zero => exact step 0 fun a _ => by rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]; trivial
    | succ n ihn => exact step (n + 1) fun a ha => ihn a (by rwa [← add_right_comm] at ha)

/-- The monomials of bounded degree span the operators of bounded order on the right. -/
theorem toRight_mem_span {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT d) :
    Φ.toRight P ∈ Submodule.span R (Φ.rightBasis '' {α | α.degree < d}) := by
  induction d generalizing P with
  | zero =>
    rw [orderLT_zero, AddSubgroup.mem_bot] at hP
    exact hP ▸ zero_mem _
  | succ d ih =>
    obtain ⟨s, hs, rfl⟩ := hP
    refine polyLT_induction (P := fun s => Φ.toRight (Φ.nf s) ∈
      Submodule.span R (Φ.rightBasis '' {α | α.degree < d + 1})) ?_ (fun p q hp hq => ?_)
      (fun α c hα => ?_) hs
    · rw [map_zero]
      exact zero_mem _
    · rw [map_add, toRight_add]
      exact add_mem hp hq
    · have h : Φ.opMonomial α ∈ Φ.orderLT (d + 1) := by
        rw [← one_mul (Φ.opMonomial α), ← map_one Φ.coeff, ← nf_monomial]
        exact Φ.nf_mem_orderLT (monomial_mem_polyLT 1 hα)
      have e : Φ.nf (monomial α c) = Φ.opMonomial α * Φ.coeff c +
        - (Φ.opMonomial α * Φ.coeff c - Φ.coeff c * Φ.opMonomial α) := by
        rw [nf_monomial]
        abel
      rw [e, toRight_add, ← smul_toRight, ← rightBasis_apply]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, rfl⟩)) ?_
      exact Submodule.span_mono (Set.image_mono fun β hβ => Nat.lt_succ_of_lt hβ)
        (ih (neg_mem (Φ.commutator_coeff_mem h c)))

/-- Finitely many operators span those of bounded order on the right. -/
theorem exists_finset_orderLT (d : ℕ) : ∃ G : Finset D, ∀ P ∈ Φ.orderLT d, ∃ a : D → R,
    P = ∑ g ∈ G, g * Φ.coeff (a g) := by
  classical
  refine ⟨((Finsupp.finite_of_degree_lt d).toFinset.image Φ.rightBasis).map
    Φ.toRight.symm.toEmbedding, fun P hP => ?_⟩
  have h := toRight_mem_span Φ hP
  rw [← (Finsupp.finite_of_degree_lt d).coe_toFinset, ← Finset.coe_image,
    Submodule.mem_span_finset] at h
  obtain ⟨a, -, ha⟩ := h
  refine ⟨fun g => a (Φ.toRight g), ?_⟩
  rw [Finset.sum_map]
  exact ha.symm

end SatakeTheory.CoarseFunctor.Point
