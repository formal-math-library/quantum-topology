import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.RealInfinityVectorSpace
import Mathlib.Topology.Homotopy.Contractible

/-!
# The infinite Stiefel manifold is contractible

An injective linear map of `ℝ^∞` moves frames to frames.  The segment from the identity to the shift
by `n + 1` places consists of injective maps, and a shifted frame of `n` vectors is joined by a
segment to the first `n` coordinate vectors.

## Main results

* `RealInfinity.continuous_linearMap`: linear maps out of `ℝ^∞` are continuous.
* `StiefelManifold.contractibleSpace`: the frames of `n` vectors of `ℝ^∞` are contractible.
-/

open Set Topology
open scoped unitInterval RealInfinity

noncomputable section

namespace RealInfinity

/-- Every linear map from `ℝ^∞` to a topological vector space is continuous. -/
theorem continuous_linearMap {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] (f : RealInfinity →ₗ[ℝ] W) : Continuous f :=
  continuous_iSup_dom.2 fun k => continuous_coinduced_dom.2
    (LinearMap.continuous_of_finiteDimensional (f ∘ₗ RealInfty.incl k))

/-- The shift of the coordinates of `ℝ^∞` by `n + 1` places. -/
def shiftBy (n : ℕ) : RealInfinity →ₗ[ℝ] RealInfinity :=
  Finsupp.lmapDomain ℝ ℝ (· + (n + 1))

/-- The first coordinates after the shift are zero. -/
theorem shiftBy_apply_of_le (n : ℕ) (x : RealInfinity) {i : ℕ} (h : i ≤ n) : shiftBy n x i = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := (· + (n + 1))) (x : ℕ →₀ ℝ) i fun ⟨j, hj⟩ => by
    simp only at hj
    omega

/-- The later coordinates after the shift. -/
theorem shiftBy_apply_add (n : ℕ) (x : RealInfinity) (i : ℕ) :
    shiftBy n x (i + (n + 1)) = x i :=
  Finsupp.mapDomain_apply (f := (· + (n + 1))) (add_left_injective _) (x : ℕ →₀ ℝ) i

/-- The points of the segment from the identity to the shift. -/
def towardsShift (n : ℕ) (t : ℝ) : RealInfinity →ₗ[ℝ] RealInfinity :=
  (1 - t) • LinearMap.id + t • shiftBy n

/-- The coordinates of a point of the segment. -/
theorem towardsShift_apply (n : ℕ) (t : ℝ) (x : RealInfinity) (i : ℕ) :
    towardsShift n t x i = (1 - t) * x i + t * shiftBy n x i := by
  rw [towardsShift, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, add_apply', smul_apply', smul_apply']

/-- The maps on the segment from the identity to the shift are injective. -/
theorem injective_towardsShift (n : ℕ) (t : ℝ) : Function.Injective (towardsShift n t) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ext' fun i => ?_
  have h (j : ℕ) : (1 - t) * x j + t * shiftBy n x j = 0 := by
    rw [← towardsShift_apply, hx, zero_apply']
  rw [zero_apply']
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hi : t * shiftBy n x i = 0 := by
      rcases le_or_gt i n with hin | hin
      · rw [shiftBy_apply_of_le n x hin, mul_zero]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hin)
        rw [shiftBy_apply_add, ih j (by omega), mul_zero]
    have h1 := h i
    rw [hi, add_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have h2 := h (i + (n + 1))
      rwa [shiftBy_apply_add, h1, zero_mul, zero_add, ← sub_eq_zero.1 h1, one_mul] at h2
    · exact h1

end RealInfinity

namespace StiefelManifold

open RealInfinity

variable {n : ℕ}

/-- The points of the segment from a shifted frame to the first coordinate vectors are frames. -/
theorem linearIndependent_fromShift (t : ℝ) {v : Fin n → RealInfinity}
    (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ fun i : Fin n => (1 - t) • shiftBy n (v i) + t • unitVector i := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [sub_zero, one_smul, zero_smul, add_zero]
    have h := injective_towardsShift n 1
    rw [towardsShift, sub_self, zero_smul, zero_add, one_smul] at h
    exact hv.map' _ (LinearMap.ker_eq_bot.2 h)
  · refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
    let p : RealInfinity →ₗ[ℝ] ℝ := Finsupp.lapply (j : ℕ)
    have hp : ∀ x, p x = x j := fun _ => rfl
    have he : ∀ i : Fin n, p (unitVector i) = if i = j then 1 else 0 := fun i =>
      (Finsupp.single_apply).trans (if_congr Fin.val_inj rfl rfl)
    have h := congrArg p hc
    simp only [map_sum, map_smul, map_add, he, hp (shiftBy n _),
      shiftBy_apply_of_le n _ j.is_lt.le, zero_add, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_zero] at h
    exact (mul_eq_zero.1 h).resolve_right ht

/-- The first coordinate vectors are a frame. -/
theorem linearIndependent_unitVector (n : ℕ) :
    LinearIndependent ℝ fun i : Fin n => unitVector i :=
  (Finsupp.basisSingleOne (R := ℝ) (ι := ℕ)).linearIndependent.comp _ Fin.val_injective

/-- **The infinite Stiefel manifold is contractible**: a frame moves to its shift, and from there to
the first coordinate vectors. -/
theorem contractibleSpace (n : ℕ) : ContractibleSpace (StiefelManifold ℝ RealInfinity n) := by
  let S := StiefelManifold ℝ RealInfinity n
  have hT : Continuous (shiftBy n) := continuous_linearMap _
  have hv (i : Fin n) : Continuous fun p : I × S => p.2.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : I × S => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have h₁ : Continuous fun p : I × S => (⟨fun i => towardsShift n p.1 (p.2.1 i),
      p.2.2.map' _ (LinearMap.ker_eq_bot.2 (injective_towardsShift n p.1))⟩ : S) :=
    (continuous_pi fun i => ((continuous_const.sub ht).smul (hv i)).add
      (ht.smul (hT.comp (hv i)))).subtype_mk _
  have h₂ : Continuous fun p : I × S => (⟨fun i => (1 - (p.1 : ℝ)) • shiftBy n (p.2.1 i) +
      (p.1 : ℝ) • unitVector i, linearIndependent_fromShift _ p.2.2⟩ : S) :=
    (continuous_pi fun i => ((continuous_const.sub ht).smul (hT.comp (hv i))).add
      (ht.smul continuous_const)).subtype_mk _
  let f : C(S, S) := ⟨_, h₁.comp (continuous_const (y := 1) |>.prodMk continuous_id)⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, linearIndependent_unitVector n⟩,
    ContinuousMap.Homotopic.trans (g := f) ⟨⟨⟨_, h₁⟩, fun v => ?_, fun v => rfl⟩⟩
      ⟨⟨⟨_, h₂⟩, fun v => ?_, fun v => ?_⟩⟩⟩ <;>
  refine Subtype.ext (funext fun i => ?_)
  · exact show towardsShift n (0 : ℝ) (v.1 i) = v.1 i by simp [towardsShift]
  · simp [f, towardsShift]
  · exact show (1 - (1 : ℝ)) • shiftBy n (v.1 i) + (1 : ℝ) • unitVector i = unitVector i by simp

end StiefelManifold

end
