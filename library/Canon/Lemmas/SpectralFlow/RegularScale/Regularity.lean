/-
Gain of orders for the equation of a solvable operator on its scale.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Fredholm

/-!
# Regularity on the scale

A point of order `m` lies in order `m + n` when it is in the image of the `n`th power of the
inclusion.  As the operator between neighbouring orders is `1 + c R`, a point whose image gains
`n` orders gains them itself, which is the bootstrap of semilinear equations.

## Main results

* `SpectralFlow.SolvableOperator.inclusion_pow_embed`: the inclusion of several orders.
* `SpectralFlow.SolvableOperator.mem_range_inclusion_pow`: elliptic regularity on the scale.
* `SpectralFlow.SolvableOperator.exists_seq_cauchy_of_mem_range`: smooth approximation in all
  orders at once.
-/

open Module Filter Topology UniformSpace
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow.SolvableOperator

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- The inclusion of `n` orders on smooth sections. -/
theorem inclusion_pow_embed (m n : ℕ) (u : S) :
    (hT.inclusion ^ n) (hT.embed (m + n) u) = hT.embed m u := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, show m + (n + 1) = (m + 1) + n by omega, ih,
      inclusion_embed]

/-- **Elliptic regularity on the scale.**  A point whose image under the operator gains `n`
orders gains `n` orders itself. -/
theorem mem_range_inclusion_pow (n : ℕ) {x : Completion S}
    (hx : hT.baseMap x ∈ (hT.inclusion ^ n).range) : x ∈ (hT.inclusion ^ n).range := by
  induction n with
  | zero => exact ⟨x, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, hz⟩ := ih ⟨hT.inclusion y, by rw [← hy, pow_succ]; rfl⟩
    refine ⟨y - hT.shiftConst • z, ?_⟩
    have hxy : x = hT.baseMap x - hT.shiftConst • hT.inclusion x := by
      simp [baseMap_eq]
    have hcomm : hT.inclusion ((hT.inclusion ^ n) z) = (hT.inclusion ^ (n + 1)) z := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [map_sub, map_smul]
    change (hT.inclusion ^ (n + 1)) y - hT.shiftConst • (hT.inclusion ^ (n + 1)) z = x
    rw [← hcomm, show (hT.inclusion ^ n) z = x from hz]
    conv_rhs => rw [hxy]
    exact congrArg (· - hT.shiftConst • hT.inclusion x) hy

/-- A point that lies in every order is the limit of one sequence of smooth sections that is
Cauchy in every order. -/
theorem exists_seq_cauchy_of_mem_range {m : ℕ} {x : Completion S}
    (hx : ∀ n, x ∈ (hT.inclusion ^ n).range) :
    ∃ u : ℕ → S, (∀ k, CauchySeq fun i => hT.embed k (u i)) ∧
      Tendsto (fun i => hT.embed m (u i)) atTop (𝓝 x) := by
  choose y hy using hx
  have hinj : Function.Injective hT.inclusion := by
    refine (injective_iff_map_eq_zero hT.inclusion).mpr fun z hz => ?_
    refine Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun u => ?_
    obtain ⟨u, rfl⟩ := hT.shiftEquiv.symm.surjective u
    obtain ⟨w, -, hw⟩ := exists_seq_tendsto_coe z
    refine tendsto_nhds_unique (hw.inner (𝕜 := ℝ) tendsto_const_nhds) ?_
    have h := (((hT.inclusion.continuous.tendsto z).comp hw).inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := (u : Completion S))))
    rw [hz, inner_zero_left] at h
    refine h.congr fun i => ?_
    simp only [Function.comp_apply, inclusion_coe, Completion.inner_coe, inner_shiftEquiv_symm]
  have hpow : ∀ n, Function.Injective (hT.inclusion ^ n : Completion S →L[ℝ] Completion S) :=
    fun n => by
      induction n with
      | zero => exact fun a b hab => hab
      | succ n ih =>
        intro a b hab
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at hab
        exact ih (hinj hab)
  have hyy : ∀ p q, (hT.inclusion ^ q) (y (p + q)) = y p := fun p q => hpow p (by
    rw [show (hT.inclusion ^ p) (y p) = x from hy p, ← mul_apply_eq_comp, ← pow_add]
    exact hy (p + q))
  have hch : ∀ N : ℕ, ∃ u : S, ∀ p ≤ N,
      ‖hT.embed (m + p) u - y p‖ ≤ 1 / ((N : ℝ) + 1) := by
    intro N
    have hev : ∀ᶠ w in 𝓝 (y N), ∀ p ∈ Finset.range (N + 1),
        ‖(hT.inclusion ^ (N - p)) w - y p‖ < 1 / ((N : ℝ) + 1) := by
      refine (Finset.range (N + 1)).eventually_all.mpr fun p hp => ?_
      have hp' : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hval : (hT.inclusion ^ (N - p)) (y N) = y p := by
        conv_lhs => rw [show N = p + (N - p) by omega]
        exact (congrArg (fun k => (hT.inclusion ^ k) (y (p + (N - p)))) (by omega)).trans
          (hyy p (N - p))
      have ht := (((hT.inclusion ^ (N - p)).continuous.tendsto (y N)).sub_const (y p)).norm
      rw [hval, sub_self, norm_zero] at ht
      exact ht.eventually (Iio_mem_nhds (by positivity))
    obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.mp hev
    obtain ⟨u, hu⟩ := (hT.denseRange_embed (m + N)).exists_mem_open hUo ⟨_, hyU⟩
    refine ⟨u, fun p hp => ?_⟩
    have h := hU _ hu p (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))
    have h' := hT.inclusion_pow_embed (m + p) (N - p) u
    rw [show m + p + (N - p) = m + N by omega] at h'
    rw [h'] at h
    exact h.le
  choose u hu using hch
  have hlim : ∀ p, Tendsto (fun N => hT.embed (m + p) (u N)) atTop (𝓝 (y p)) := fun p => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
      (eventually_atTop.mpr ⟨p, fun N hN => hu N p hN⟩) tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, fun k => ?_, ?_⟩
  · have h := ((hT.inclusion ^ m).continuous.tendsto (y k)).comp (hlim k)
    have he : (fun N => hT.embed k (u N)) =
        (hT.inclusion ^ m) ∘ fun N => hT.embed (m + k) (u N) := funext fun N => by
      rw [Function.comp_apply, add_comm m k, inclusion_pow_embed]
    rw [he]
    exact h.cauchySeq
  · simpa only [show y 0 = x from hy 0, add_zero] using hlim 0

end SpectralFlow.SolvableOperator
