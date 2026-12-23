import Canon.AlgebraicGeometry.Adic.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Inseparable

/-!
# The `p`-adic numbers as a nonarchimedean field, and a topology on them that is no ring topology

* `Padic.isNonarchimedeanField`: `ℚ_p` with the `p`-adic absolute value is a complete
  nonarchimedean field.
* `SquareTopPadic p`: the `ℚ_p`-algebra `ℚ_p` with the topology induced by the map `x ↦ x²`,
  whose open sets are the preimages of the open sets under squaring.  The scalar multiplication
  is continuous, the sets `a • ℤ_p` with `a ≠ 0` are open and form a basis of neighbourhoods of
  `0`, and yet this is not a topological ring: the points `1` and `-1` cannot be separated, while
  their translates `2` and `0` can.
-/

open Filter Topology Pointwise

universe u

noncomputable section

/-- A complete nontrivially normed field with an ultrametric norm is a nonarchimedean field. -/
theorem IsNonarchimedeanField.of_normed (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] : IsNonarchimedeanField K := by
  have hv : ∀ a : K, NormedField.toAbsoluteValue K a = ‖a‖ := fun _ => rfl
  refine ⟨⟨NormedField.toAbsoluteValue K, IsUltrametricDist.isNonarchimedean_norm, ?_,
    fun x => ?_, fun u hu => ?_⟩⟩
  · obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    exact ⟨x, ne_of_apply_ne norm (by rw [norm_zero]; exact (zero_lt_one.trans hx).ne'),
      by rw [hv]; exact hx.ne'⟩
  · convert Metric.nhds_basis_ball (x := x) using 1
    ext ε y
    simp only [hv, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
  · exact cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.2 fun ε hε => by simpa only [ge_iff_le, dist_eq_norm, hv] using hu ε hε)

/-- `ℚ_p` with the `p`-adic absolute value is a nonarchimedean field. -/
instance Padic.isNonarchimedeanField (p : ℕ) [Fact p.Prime] : IsNonarchimedeanField ℚ_[p] :=
  IsNonarchimedeanField.of_normed ℚ_[p]

/-- The set `a • ℤ_p` is the closed ball of radius `‖a‖` about `0`. -/
theorem Padic.smul_subring_eq_closedBall (p : ℕ) [Fact p.Prime] {a : ℚ_[p]} (ha : a ≠ 0) :
    a • (PadicInt.subring p : Set ℚ_[p]) = Metric.closedBall 0 ‖a‖ := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha, mem_closedBall_zero_iff, SetLike.mem_coe,
    PadicInt.mem_subring_iff, smul_eq_mul, norm_mul, norm_inv,
    inv_mul_le_one₀ (norm_pos_iff.2 ha)]

/-- The set `{0}` is not a neighbourhood of `0` in `ℚ_p`. -/
theorem Padic.singleton_zero_notMem_nhds (p : ℕ) [Fact p.Prime] :
    ({0} : Set ℚ_[p]) ∉ 𝓝 (0 : ℚ_[p]) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨x, hx0, hx⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  exact (norm_pos_iff.1 hx0) (hball (mem_ball_zero_iff.2 hx))

/-- The field `ℚ_p` as an algebra over itself, to carry the topology induced by `x ↦ x²`. -/
def SquareTopPadic (p : ℕ) [Fact p.Prime] : Type := ℚ_[p]

namespace SquareTopPadic

variable (p : ℕ) [Fact p.Prime]

/-- The ring structure of `SquareTopPadic p` is that of `ℚ_p`. -/
instance : CommRing (SquareTopPadic p) := inferInstanceAs (CommRing ℚ_[p])

/-- The type `SquareTopPadic p` is an algebra over `ℚ_p`, by multiplication. -/
instance : Algebra ℚ_[p] (SquareTopPadic p) := inferInstanceAs (Algebra ℚ_[p] ℚ_[p])

/-- The squaring map to `ℚ_p`. -/
def sq (x : SquareTopPadic p) : ℚ_[p] := (show ℚ_[p] from x) ^ 2

/-- The topology on `SquareTopPadic p` induced from the `p`-adic topology by the squaring map. -/
instance : TopologicalSpace (SquareTopPadic p) := TopologicalSpace.induced (sq p) inferInstance

/-- The squaring map induces the topology of `SquareTopPadic p`. -/
theorem isInducing_sq : IsInducing (sq p) := ⟨rfl⟩

/-- The subring `ℤ_p`. -/
def integers : Subring (SquareTopPadic p) := PadicInt.subring p

/-- The square of `a • x` is `a ^ 2` times the square of `x`. -/
theorem sq_smul (a : ℚ_[p]) (x : SquareTopPadic p) : sq p (a • x) = a ^ 2 * sq p x :=
  mul_pow a (show ℚ_[p] from x) 2

/-- The scalar multiplication of `ℚ_p` on `SquareTopPadic p` is continuous. -/
instance : ContinuousSMul ℚ_[p] (SquareTopPadic p) where
  continuous_smul := (isInducing_sq p).continuous_iff.2 <| by
    have h : (sq p ∘ fun q : ℚ_[p] × SquareTopPadic p => q.1 • q.2) =
        fun q : ℚ_[p] × SquareTopPadic p => q.1 ^ 2 * sq p q.2 := funext fun q => sq_smul p q.1 q.2
    rw [h]
    exact (continuous_fst.pow 2).mul ((isInducing_sq p).continuous.comp continuous_snd)

/-- For `a ≠ 0` the set `a • ℤ_p` is the preimage under the squaring map of the closed ball of
radius `‖a‖ ^ 2` about `0`. -/
theorem smul_integers_eq {a : ℚ_[p]} (ha : a ≠ 0) :
    a • (integers p : Set (SquareTopPadic p)) = sq p ⁻¹' Metric.closedBall 0 (‖a‖ ^ 2) := by
  refine (Padic.smul_subring_eq_closedBall p ha).trans ?_
  ext x
  change x ∈ Metric.closedBall (0 : ℚ_[p]) ‖a‖ ↔ (show ℚ_[p] from x) ^ 2 ∈ Metric.closedBall 0 _
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_pow,
    pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

/-- The sets `a • ℤ_p` with `a ≠ 0` are open. -/
theorem isOpen_smul_integers {a : ℚ_[p]} (ha : a ≠ 0) :
    IsOpen (a • (integers p : Set (SquareTopPadic p))) := by
  rw [smul_integers_eq p ha]
  exact (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p])
    (pow_ne_zero 2 (norm_ne_zero_iff.2 ha))).preimage (isInducing_sq p).continuous

/-- The sets `a • ℤ_p` with `a ≠ 0` form a basis of neighbourhoods of `0`. -/
theorem hasBasis_nhds_zero : (𝓝 (0 : SquareTopPadic p)).HasBasis (fun a : ℚ_[p] => a ≠ 0)
    fun a => a • (integers p : Set (SquareTopPadic p)) := by
  have h0 : sq p 0 = 0 := zero_pow two_ne_zero
  have hB : (𝓝 (0 : SquareTopPadic p)).HasBasis (fun ε : ℝ => 0 < ε)
      fun ε => sq p ⁻¹' Metric.closedBall 0 ε := by
    rw [(isInducing_sq p).nhds_eq_comap, h0]
    exact (Metric.nhds_basis_closedBall (x := (0 : ℚ_[p]))).comap _
  refine hB.to_hasBasis (fun ε hε => ?_) fun a ha =>
    ⟨‖a‖ ^ 2, pow_pos (norm_pos_iff.2 ha) 2, (smul_integers_eq p ha).ge⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℚ_[p]) ^ n, pow_ne_zero n hp, ?_⟩
  rw [smul_integers_eq p (pow_ne_zero n hp)]
  refine Set.preimage_mono (Metric.closedBall_subset_closedBall ?_)
  have h1 : ‖(p : ℚ_[p]) ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  calc ‖(p : ℚ_[p]) ^ n‖ ^ 2 ≤ ‖(p : ℚ_[p]) ^ n‖ ^ 1 :=
        pow_le_pow_of_le_one (norm_nonneg _) h1 one_le_two
    _ = ‖(p : ℚ_[p])‖ ^ n := by rw [pow_one, norm_pow]
    _ ≤ ε := hn.le

/-- The points `1` and `-1` have the same neighbourhoods. -/
theorem inseparable_one_neg_one : Inseparable (1 : SquareTopPadic p) (-1) :=
  (isInducing_sq p).inseparable_iff.1 <| by
    have h : sq p 1 = sq p (-1) := ((one_pow 2).trans (neg_one_sq (R := ℚ_[p])).symm : _)
    rw [h]

/-- The addition is not continuous: translating by `1` separates the inseparable points `1`
and `-1`. -/
theorem not_isTopologicalRing : ¬ IsTopologicalRing (SquareTopPadic p) := by
  intro h
  have hc : Continuous fun x : SquareTopPadic p => sq p (x + 1) :=
    (isInducing_sq p).continuous.comp (continuous_add_const 1)
  have h4 : sq p (1 + 1) = sq p (-1 + 1) := ((inseparable_one_neg_one p).map hc).eq
  have h4' : ((1 : ℚ_[p]) + 1) ^ 2 = (-1 + 1) ^ 2 := h4
  norm_num at h4'

end SquareTopPadic

end
