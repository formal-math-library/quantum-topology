/-
Symmetric orders that contain the integral scalars.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-!
# Symmetric orders that contain the integral scalars

An order in the endomorphisms of a vector space over a field `L` is often smaller than the ring of
all endomorphisms of a lattice.  If the order is a symmetric algebra and contains the scalars that
are integral over the base ring, it is large: it contains every endomorphism that has integral
traces against its members.

## Main results

* `StatementNotions.GenusOne.mem_range_of_isIntegral_trace`: the statement above.

## Implementation notes

A symmetric form kills sums of commutators, and `n • h - trace h • 1` is such a sum for every
endomorphism `h` of a space of dimension `n`.
-/

open Module

namespace StatementNotions.GenusOne

/-- In a matrix algebra the difference of `n • M` and the trace of `M` is a sum of commutators. -/
theorem card_smul_sub_trace_smul_one {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) :
    (Fintype.card ι : R) • M - M.trace • (1 : Matrix ι ι R) =
      ∑ i, ∑ j, (M * Matrix.single i j 1 * Matrix.single j i 1 -
        Matrix.single j i 1 * (M * Matrix.single i j 1)) := by
  simp_rw [Finset.sum_sub_distrib]
  congr 1
  · have h i j : M * Matrix.single i j 1 * Matrix.single j i 1 = M * Matrix.single i i 1 := by
      rw [mul_assoc, Matrix.single_mul_single_same, one_mul]
    simp_rw [h, Finset.sum_const, ← Finset.smul_sum, ← Finset.mul_sum, Matrix.sum_single_one,
      mul_one, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  · have h i j : Matrix.single j i 1 * (M * Matrix.single i j 1) = M i i • Matrix.single j j 1 := by
      rw [← mul_assoc, Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single,
        smul_eq_mul, mul_one]
    simp_rw [h, ← Finset.smul_sum, Matrix.sum_single_one, ← Finset.sum_smul]
    rfl

/-- The difference of `n • h` and the trace of `h` is a sum of commutators. -/
theorem finrank_smul_sub_trace_smul_one_mem {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (h : Module.End L V) :
    (finrank L V : L) • h - LinearMap.trace L V h • (1 : Module.End L V) ∈
      AddSubgroup.closure {z | ∃ x y : Module.End L V, z = x * y - y * x} := by
  let e := LinearMap.toMatrixAlgEquiv (finBasis L V)
  have := congrArg e.symm (card_smul_sub_trace_smul_one (e h))
  rw [map_sub, map_smul, map_smul, map_one, e.symm_apply_apply, Fintype.card_fin] at this
  rw [LinearMap.trace_eq_matrix_trace L (finBasis L V) h]
  change _ • h - (e h).trace • 1 ∈ _
  rw [this, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_sum]
  exact sum_mem fun j _ => AddSubgroup.subset_closure
    ⟨e.symm (e h * Matrix.single i j 1), e.symm (Matrix.single j i 1), by
      simp only [map_sub, map_mul]⟩

/-- **A symmetric order that contains the integral scalars is the full ring of endomorphisms.**
Let `E` be a symmetric algebra over `R` that acts on the vector space `V` over `L` and spans its
endomorphisms over the fractions of `R`. If all members of `L` that are integral over `R` act by
members of `E`, then every endomorphism `g` such that the traces of `g ρ(e)` are integral is the
action of a member of `E`. -/
theorem mem_range_of_isIntegral_trace {R L E V : Type*} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [FaithfulSMul R L] [Ring E] [Algebra R E] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] (hn : IsUnit (Module.finrank L V : R))
    (τ : E →ₗ[R] R) (hsymm : ∀ a b, τ (a * b) = τ (b * a))
    (hτ : ∀ f : E →ₗ[R] R, ∃! c : E, ∀ b, f b = τ (b * c))
    (ρ : E →+* Module.End L V) (hρ : Function.Injective ρ)
    (hsmul : ∀ (r : R) (e : E), ρ (r • e) = algebraMap R L r • ρ e)
    (hspan : ∀ g : Module.End L V, ∃ r : R, r ≠ 0 ∧ ∃ e, ρ e = algebraMap R L r • g)
    (hint : ∀ u : L, IsIntegral R u → ∃ e, ρ e = u • 1) {g : Module.End L V}
    (hg : ∀ e, IsIntegral R (LinearMap.trace L V (g * ρ e))) : ∃ e, ρ e = g := by
  have hinj := FaithfulSMul.algebraMap_injective R L
  have h0 {r : R} (hr : r ≠ 0) : algebraMap R L r ≠ 0 := (map_ne_zero_iff _ hinj).2 hr
  -- the form kills sums of commutators
  have hcomm (z : Module.End L V)
      (hz : z ∈ AddSubgroup.closure {z | ∃ x y : Module.End L V, z = x * y - y * x}) :
      ∃ r : R, r ≠ 0 ∧ ∃ c, τ c = 0 ∧ ρ c = algebraMap R L r • z := by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨x, y, rfl⟩ := hz
      obtain ⟨r, hr, a, ha⟩ := hspan x
      obtain ⟨s, hs, b, hb⟩ := hspan y
      refine ⟨r * s, mul_ne_zero hr hs, a * b - b * a, by rw [map_sub, hsymm, sub_self], ?_⟩
      rw [map_sub, map_mul, map_mul, ha, hb, smul_mul_smul_comm, smul_mul_smul_comm, map_mul,
        smul_sub, mul_comm (algebraMap R L s)]
    | zero => exact ⟨1, one_ne_zero, 0, map_zero _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr, a, ha, hax⟩ := hx
      obtain ⟨s, hs, b, hb, hby⟩ := hy
      refine ⟨r * s, mul_ne_zero hr hs, s • a + r • b, by simp [ha, hb], ?_⟩
      rw [map_add, hsmul, hsmul, hax, hby, smul_smul, smul_smul, map_mul, smul_add,
        mul_comm (algebraMap R L s)]
    | neg x _ hx =>
      obtain ⟨r, hr, a, ha, hax⟩ := hx
      exact ⟨r, hr, -a, by rw [map_neg, ha, neg_zero], by rw [map_neg, hax, smul_neg]⟩
  -- so it is a multiple of the trace
  have htrace {e t : E} (ht : ρ t = LinearMap.trace L V (ρ e) • 1) :
      (finrank L V : R) * τ e = τ t := by
    obtain ⟨r, hr, c, hc, hcz⟩ := hcomm _ (finrank_smul_sub_trace_smul_one_mem (ρ e))
    have : c = r • ((finrank L V : R) • e - t) := hρ <| by
      rw [hcz, hsmul, map_sub, hsmul, map_natCast, ht]
    rw [this, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, mul_eq_zero] at hc
    exact sub_eq_zero.1 (hc.resolve_left hr)
  obtain ⟨s, hs, c, hc⟩ := hspan g
  have hdvd (b : E) : ∃ t, τ (b * c) = s * t := by
    obtain ⟨t, ht⟩ := hint _ (hg b)
    obtain ⟨u, hu⟩ := hn
    have := htrace (e := c * b) (t := s • t) (by
      rw [hsmul, ht, map_mul ρ, hc, smul_mul_assoc, map_smul, smul_assoc])
    refine ⟨↑u⁻¹ * τ t, ?_⟩
    rw [hsymm, mul_left_comm, ← smul_eq_mul s, ← map_smul, ← this, ← hu, u.inv_mul_cancel_left]
  choose f hf using hdvd
  obtain ⟨c', hc', -⟩ := hτ
    { toFun := f
      map_add' := fun a b => mul_left_cancel₀ hs (by
        rw [← hf, mul_add, ← hf, ← hf, add_mul, map_add])
      map_smul' := fun r b => mul_left_cancel₀ hs (by
        rw [← hf, smul_mul_assoc, map_smul, hf, smul_eq_mul, smul_eq_mul, RingHom.id_apply,
          mul_left_comm]) }
  have : c = s • c' := (hτ (τ ∘ₗ LinearMap.mulRight R c)).unique (fun b => rfl) fun b => by
    rw [mul_smul_comm, map_smul, ← hc' b]
    exact hf b
  refine ⟨c', smul_right_injective _ (h0 hs) ?_⟩
  change algebraMap R L s • ρ c' = algebraMap R L s • g
  rw [← hsmul, ← this, hc]

end StatementNotions.GenusOne
