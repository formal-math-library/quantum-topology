/-
No homogeneous kernel of the linearised equations at a diagonal model knot solution.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Kernel.Operators

/-!
# No homogeneous kernel at the model

With `α₁ = a₁ + i a₂`, `α₂ = φ₁ - i φ₂`, `α₃ = a₃ - i φ₀` and `γ = φ₃ + i a₀`, the gauge-fixed
linearised equations at a model are `𝒟₁α₂ - 𝒟₂α₁ = 𝒟₃*γ`, its cyclic images and
`∑ 𝒟*α = 0`. Solutions of degree in `[-3/2, -1/2]` of order `√y` at the edge vanish: `γ` by the
Bochner formula, and then `α = 𝒟ξ` for a primitive `ξ` to which the same formula applies.

## Main results

* `KapustinWitten.KnotKernel.ModelData.eq_zero`.
-/

noncomputable section

open Set Filter Matrix
open scoped Topology

namespace KapustinWitten.KnotKernel.ModelData

variable {ι : Type*} [Fintype ι] (Mo : ModelData ι)

/-- The gauge-fixed linearised equations at the model. -/
def IsKernel (α : Fin 3 → Coord → ι → ℂ) (γ : Coord → ι → ℂ) : Prop :=
  ∀ z ∈ upper, ∀ i,
    Mo.op₁ (α 1) z i - (Mo.raise z *ᵥ α 0 z) i = Mo.op₃' γ z i ∧
    (Mo.raise z *ᵥ α 2 z) i - Mo.op₃ (α 1) z i = Mo.op₁' γ z i ∧
    Mo.op₃ (α 0) z i - Mo.op₁ (α 2) z i = (Mo.lower z *ᵥ γ z) i ∧
    Mo.op₁' (α 0) z i + (Mo.lower z *ᵥ α 1 z) i + Mo.op₃' (α 2) z i = 0

/-- The section in the holomorphic frame. -/
def twist (v : Coord → ι → ℂ) (i : ι) (z : Coord) : ℂ := (Real.exp (-Mo.p i z) : ℂ) * v z i

variable {d : ℝ} {α : Fin 3 → Coord → ι → ℂ} {γ : Coord → ι → ℂ}

/-- The Bochner formula for `γ`. -/
theorem laplacian_gauge (hα : ∀ a, IsHomogeneous d (α a)) (hγ : IsHomogeneous d γ)
    (heq : Mo.IsKernel α γ) {z : Coord} (hz : z ∈ upper) (i : ι) :
    (∑ a : Fin 3, pd (pd (fun u => γ u i) a.succ) a.succ z) -
        ((∑ a : Fin 3, pd (Mo.p i) a.succ z ^ 2 : ℝ) : ℂ) * γ z i -
        2 * Complex.I * (pd (Mo.p i) 2 z * pd (fun u => γ u i) 1 z -
          pd (Mo.p i) 1 z * pd (fun u => γ u i) 2 z) =
      -(Mo.lap i z : ℂ) * γ z i + (Mo.raise z *ᵥ (Mo.lower z *ᵥ γ z)) i := by
  have hp := Mo.contDiff i
  have hA := fun a => (hα a).contDiff i
  have hg := hγ.contDiff i
  have h1 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Coord → W},
      ContDiffOn ℝ 2 g upper → ∀ μ, HasDerivAt (fun t => g (Function.update z μ t)) (pd g μ z)
          (z μ) :=
    fun hg μ => hasDerivAt_pd hg two_ne_zero hz μ
  have h2 : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Coord → W},
      ContDiffOn ℝ 2 g upper → ∀ μ ν, HasDerivAt (fun t => pd g ν (Function.update z μ t))
        (pd (pd g ν) μ z) (z μ) :=
    fun hg μ ν => hasDerivAt_pd (contDiffOn_pd hg ν) one_ne_zero hz μ
  have hdb : ∀ μ, HasDerivAt (fun t => Mo.dbar i (Function.update z μ t))
      (pd (pd (Mo.p i) 1) μ z + Complex.I * pd (pd (Mo.p i) 2) μ z) (z μ) := fun μ =>
    (h2 hp μ 1).ofReal_comp.add ((h2 hp μ 2).ofReal_comp.const_mul Complex.I)
  have hdel : ∀ μ, HasDerivAt (fun t => Mo.del i (Function.update z μ t))
      (pd (pd (Mo.p i) 1) μ z - Complex.I * pd (pd (Mo.p i) 2) μ z) (z μ) := fun μ =>
    (h2 hp μ 1).ofReal_comp.sub ((h2 hp μ 2).ofReal_comp.const_mul Complex.I)
  have L₁ : HasDerivAt (fun t => Mo.op₁ (α 1) (Function.update z 3 t) i -
      (Mo.raise (Function.update z 3 t) *ᵥ α 0 (Function.update z 3 t)) i) _ (z 3) :=
    (((h2 (hA 1) 3 1).add ((h2 (hA 1) 3 2).const_mul Complex.I)).sub
        ((hdb 3).mul (h1 (hA 1) 3))).sub
      (Mo.hasDerivAt_raise_mulVec hz (α 0) (hα 0).contDiff 3 i)
  have R₁ : HasDerivAt (fun t => Mo.op₃' γ (Function.update z 3 t) i) _ (z 3) :=
    (h2 hg 3 3).neg.sub ((h2 hp 3 3).ofReal_comp.mul (h1 hg 3))
  have L₂ : ∀ μ, HasDerivAt (fun t => (Mo.raise (Function.update z μ t) *ᵥ
      α 2 (Function.update z μ t)) i - Mo.op₃ (α 1) (Function.update z μ t) i) _ (z μ) := fun μ =>
    (Mo.hasDerivAt_raise_mulVec hz (α 2) (hα 2).contDiff μ i).sub
      ((h2 (hA 1) μ 3).sub ((h2 hp μ 3).ofReal_comp.mul (h1 (hA 1) μ)))
  have R₂ : ∀ μ, HasDerivAt (fun t => Mo.op₁' γ (Function.update z μ t) i) _ (z μ) := fun μ =>
    ((h2 hg μ 1).sub ((h2 hg μ 2).const_mul Complex.I)).neg.sub ((hdel μ).mul (h1 hg μ))
  have E₁ := L₁.unique (R₁.congr_of_eventuallyEq
    ((eventually_line_upper hz 3).mono fun t ht => (heq _ ht i).1))
  have E₂ := fun μ => (L₂ μ).unique ((R₂ μ).congr_of_eventuallyEq
    ((eventually_line_upper hz μ).mono fun t ht => (heq _ ht i).2.1))
  have E₂₁ := E₂ 1
  have E₂₂ := E₂ 2
  have X : (Mo.raise z *ᵥ fun j => pd (fun u => α 0 u j) 3 z - pd (Mo.p j) 3 z * α 0 z j) i -
      ((Mo.raise z *ᵥ fun j => pd (fun u => α 2 u j) 1 z - pd (Mo.p j) 1 z * α 2 z j) i +
        Complex.I *
          (Mo.raise z *ᵥ fun j => pd (fun u => α 2 u j) 2 z - pd (Mo.p j) 2 z * α 2 z j) i) =
      (Mo.raise z *ᵥ (Mo.lower z *ᵥ γ z)) i := by
    rw [← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, ← Pi.add_apply, ← Matrix.mulVec_add,
      ← Pi.sub_apply, ← Matrix.mulVec_sub]
    congr 2
    funext j
    rw [← (heq z hz j).2.2.1]
    simp [op₁, op₃, dbar]
    ring
  obtain ⟨e₁, e₂, -, -⟩ := heq z hz i
  simp only [Pi.single_eq_same, ne_eq, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (1 : Fin 4) ≠ 2 by decide, not_false_eq_true,
    Pi.single_eq_of_ne, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, add_zero,
        zero_add,
    zero_mul, one_mul, Function.update_eq_self] at E₁ E₂₁ E₂₂
  simp only [pd_comm (hA 1) hz 3 1, pd_comm (hA 1) hz 3 2, pd_comm hp hz 3 1, pd_comm hp hz 3 2,
    pd_comm hg hz 2 1, pd_comm hp hz 2 1] at E₁ E₂₁ E₂₂
  simp only [op₁, op₃, op₁', op₃', dbar, del] at e₁ e₂ E₁ E₂₁ E₂₂
  simp only [lap, Fin.sum_univ_three, Fin.succ_zero_eq_one, show (Fin.succ 1 : Fin 4) = 2 from rfl,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  push_cast
  linear_combination E₁ + E₂₁ + Complex.I * E₂₂ - ((pd (Mo.p i) 3 z : ℝ) : ℂ) * e₁ -
    (((pd (Mo.p i) 1 z : ℝ) : ℂ) + Complex.I * ((pd (Mo.p i) 2 z : ℝ) : ℂ)) * e₂ + X +
    (pd (pd (fun u => γ u i) 2) 2 z - ((pd (Mo.p i) 2 z : ℝ) : ℂ) ^ 2 * γ z i +
      ((pd (pd (Mo.p i) 2) 2 z : ℝ) : ℂ) * γ z i - (Mo.raiseDeriv z *ᵥ α 2 z) i) * Complex.I_mul_I

/-- `γ` vanishes. -/
theorem gauge_eq_zero (hd : d ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) (hα : ∀ a, IsHomogeneous d (α a))
    (hγ : IsHomogeneous d γ) (heq : Mo.IsKernel α γ) : ∀ z ∈ upper, γ z = 0 := by
  have hsub : offAxis ⊆ upper := fun z hz => hz.1
  obtain ⟨δ, hδ, C, hC⟩ := hγ.edge
  choose B hB using fun i => exists_bound_axis (g := fun u => γ u i) (hγ.contDiff i).continuousOn
    fun z hz t => by simp [hγ.inv z hz t]
  have h0 := eq_zero_of_bochner (e := d) (by nlinarith [hd.1, hd.2]) (v := γ)
    (d := fun a z i => pd (fun u => γ u i) a.succ z)
    (s := fun a z i => pd (pd (fun u => γ u i) a.succ) a.succ z) (q := fun a i =>
        pd (Mo.p i) a.succ)
    (fun i => (hγ.contDiff i).continuousOn.mono hsub) (fun z hz => hγ.inv z hz.1)
    (fun c hc z hz => hγ.hom c hc z hz.1)
    (fun a i z hz => hasDerivAt_pd (hγ.contDiff i) two_ne_zero hz.1 _)
    (fun a i z hz => hasDerivAt_pd (contDiffOn_pd (hγ.contDiff i) _) one_ne_zero hz.1 _)
    (fun z hz => (Mo.potential_nonneg hz.1 (γ z)).1.trans_eq (Finset.sum_congr rfl fun i _ => by
      rw [← Mo.laplacian_gauge hα hγ heq hz.1 i]; rfl))
    ⟨δ, hδ, C, fun z hz => hC z hz.1⟩
    ⟨∑ i, |B i|, fun z _ h3 hr i => ((hB i z h3 hr.le).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i))⟩
  exact fun z hz => funext fun i => eq_zero_of_offAxis (hγ.contDiff i).continuousOn
    (fun w hw => congrFun (h0 w hw) i) hz

/-- The derivatives of a section in the holomorphic frame. -/
theorem hasDerivAt_twist {v : Coord → ι → ℂ} {i : ι} (hv : ContDiffOn ℝ 2 (fun u => v u i) upper)
    {z : Coord} (hz : z ∈ upper) (μ : Fin 4) :
    HasDerivAt (fun t => Mo.twist v i (Function.update z μ t))
      ((Real.exp (-Mo.p i z) : ℂ) * (pd (fun u => v u i) μ z - pd (Mo.p i) μ z * v z i)) (z μ) := by
  refine (((hasDerivAt_pd (Mo.contDiff i) two_ne_zero hz μ).neg.exp.ofReal_comp).mul
    (hasDerivAt_pd hv two_ne_zero hz μ)).congr_deriv ?_
  simp only [Pi.neg_apply, Function.update_eq_self]
  push_cast
  ring

/-- Smoothness, homogeneity and the order at the edge in the holomorphic frame. -/
theorem twist_spec {v : Coord → ι → ℂ} (hv : IsHomogeneous d v) (i : ι) :
    ContDiffOn ℝ 2 (Mo.twist v i) upper ∧
    (∀ z ∈ upper, ∀ t, Mo.twist v i (Function.update z 0 t) = Mo.twist v i z) ∧
    (∀ c : ℝ, 0 < c → ∀ z ∈ upper,
      Mo.twist v i (c • z) = c ^ (d + Mo.k i + Mo.m i) • Mo.twist v i z) ∧
    ∃ δ > 0, ∃ C, ∀ z ∈ upper, radSq z = 1 → z 3 < δ →
      ‖Mo.twist v i z‖ ≤ C * (√(z 3) * z 3 ^ Mo.k i) := by
  refine ⟨?_, fun z hz t => by simp [twist, Mo.inv i z hz t, hv.inv z hz t], fun c hc z hz =>
      ?_, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (Mo.contDiff i).neg.exp).mul (hv.contDiff i)
  · rw [twist, twist, Mo.hom i c hc z hz, hv.hom c hc z hz, add_assoc, Real.rpow_add hc,
      Real.rpow_def_of_pos hc (_ + _), neg_sub, Real.exp_sub, Real.exp_neg (Mo.p i z)]
    simp only [Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  · obtain ⟨δ₀, hδ₀, C₀, hC₀⟩ := hv.edge
    obtain ⟨δ₁, hδ₁, C₁, hC₁⟩ := Mo.edge
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, Real.exp C₁ * C₀, fun z (hz : 0 < z 3) hr hlt => ?_⟩
    have h1 := hC₀ z hz hr (hlt.trans_le (min_le_left _ _)) i
    have h2 := abs_le.1 (hC₁ i z hz hr (hlt.trans_le (min_le_right _ _)))
    rw [twist, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-Mo.p i z) * ‖v z i‖
        ≤ Real.exp C₁ * Real.exp (Mo.k i * Real.log (z 3)) * (C₀ * √(z 3)) := by
          rw [← Real.exp_add]
          exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h1 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
          rw [mul_comm (Mo.k i : ℝ), ← Real.rpow_def_of_pos hz, Real.rpow_intCast]
          ring

/-- The components of the first and last parts form closed pairs. -/
theorem isClosedPair (hd : d ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) (hα : ∀ a, IsHomogeneous d (α a))
    (heq : Mo.IsKernel α 0) (i : ι) :
    IsClosedPair (Mo.k i) (d + 1 + Mo.k i + Mo.m i) (Mo.twist (α 2) i) (Mo.twist (α 0) i) := by
  obtain ⟨c2, i2, m2, δ, hδ, C, hC⟩ := Mo.twist_spec (hα 2) i
  obtain ⟨c0, i0, m0, δ', hδ', C', hC'⟩ := Mo.twist_spec (hα 0) i
  refine ⟨c2.of_le one_le_two, c0.of_le one_le_two, fun z hz t => ⟨i2 z hz t, i0 z hz t⟩,
    fun c hc z hz => ?_, fun z hz => ?_, ⟨min δ δ', lt_min hδ hδ', max C C', fun z hz hr hlt => ?_⟩,
    fun hk => ?_⟩
  · rw [show d + 1 + Mo.k i + Mo.m i - 1 = d + Mo.k i + Mo.m i by ring]
    exact ⟨m2 c hc z hz, m0 c hc z hz⟩
  · have e : ∀ a μ, fderiv ℝ (Mo.twist (α a) i) z (Pi.single μ 1) =
        (Real.exp (-Mo.p i z) : ℂ) * (pd (fun u => α a u i) μ z - pd (Mo.p i) μ z * α a z i) :=
      fun a μ => (hasDerivAt_pd (Mo.twist_spec (hα a) i).1 two_ne_zero hz μ).unique
        (Mo.hasDerivAt_twist ((hα a).contDiff i) hz μ)
    have := (heq z hz i).2.2.1
    simp [op₃, op₁, dbar] at this
    rw [e, e, e]
    linear_combination (Real.exp (-Mo.p i z) : ℂ) * this
  · have hp := mul_pos (Real.sqrt_pos.2 (show 0 < z 3 from hz)) (zpow_pos hz (Mo.k i))
    exact ⟨(hC z hz hr (hlt.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le),
      (hC' z hz hr (hlt.trans_le (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)⟩
  · have h1 : (Mo.k i : ℝ) + Mo.m i ≤ -1 := by
      exact_mod_cast (show Mo.k i + Mo.m i ≤ -1 by have := (Mo.sign i).2.2 hk; omega)
    linarith [hd.2]

/-- The primitive in the holomorphic frame. -/
def potential (α : Fin 3 → Coord → ι → ℂ) (i : ι) (z : Coord) : ℂ :=
  primitive (Mo.k i) (Mo.twist (α 2) i) z

/-- The primitive also gives the middle part. -/
theorem holo_mulVec_potential (hd : d ∈ Icc (-3 / 2 : ℝ) (-1 / 2))
    (hα : ∀ a, IsHomogeneous d (α a)) (heq : Mo.IsKernel α 0) {z : Coord} (hz : z ∈ offAxis)
    (i : ι) : (Mo.holo z *ᵥ fun j => Mo.potential α j z) i = Mo.twist (α 1) i z := by
  obtain ⟨c1, i1, m1, δ, hδ, C, hC⟩ := Mo.twist_spec (hα 1) i
  set H : ℝ → ℂ := fun t => (Mo.holo z *ᵥ fun j => Mo.potential α j (atHeight z t)) i -
    Mo.twist (α 1) i (atHeight z t)
  have hoff : ∀ t : ℝ, 0 < t → atHeight z t ∈ offAxis := fun t ht =>
    ⟨by simpa using ht, by simpa using hz.2⟩
  have hH : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt H 0 t := fun t ht => by
    have hj := fun j => ((Mo.isClosedPair hd hα heq j).hasDerivAt_primitive (hoff t ht)).const_mul
      (Mo.holo z i j)
    have h1 := Mo.hasDerivAt_twist ((hα 1).contDiff i) (hoff t ht).1 3
    simp only [atHeight, Function.update_idem, Function.update_self] at hj h1
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hj j).sub h1).congr_deriv ?_
    have h := (heq _ (hoff t ht).1 i).2.1
    simp [op₁', op₃, atHeight, pd] at h
    have e : ∀ j, Mo.holo z i j * Mo.twist (α 2) j (Function.update z 3 t) =
        (Real.exp (-Mo.p i (Function.update z 3 t)) : ℂ) *
          (Mo.raise (Function.update z 3 t) i j * α 2 (Function.update z 3 t) j) := fun j => by
      simp [holo, twist, raiseMatrix, Real.exp_sub, Real.exp_neg]
      field_simp
    simp only [e, ← Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct] at h
    rw [show (∑ j, Mo.raise (Function.update z 3 t) i j * α 2 (Function.update z 3 t) j) = _ from
      sub_eq_zero.1 h]
    simp [pd]
  suffices hl : ∃ l : Filter ℝ, l.NeBot ∧ (∀ᶠ t in l, 0 < t) ∧ Tendsto H l (𝓝 0) by
    obtain ⟨l, hne, hpos, hl⟩ := hl
    have hc : ∀ᶠ t in l, H t = H (z 3) := hpos.mono fun t ht =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun s hs => (hH s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hH s hs).deriv) ht hz.1
    have := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hc.mono fun t => Eq.symm))
    simp only [H, atHeight, Function.update_eq_self] at this
    exact sub_eq_zero.1 this.symm
  have hsum : ∀ l : Filter ℝ, (∀ j, Mo.E i j ≠ 0 → endFilter (Mo.k j) = l) →
      Tendsto (fun t => Mo.twist (α 1) i (atHeight z t)) l (𝓝 0) → Tendsto H l (𝓝 0) :=
          fun l hl h1 => by
    have := (tendsto_finsetSum Finset.univ fun j _ => show Tendsto
        (fun t => Mo.holo z i j * Mo.potential α j (atHeight z t)) l (𝓝 0) by
      by_cases hE : Mo.E i j = 0
      · simpa [holo, hE] using tendsto_const_nhds
      · simpa [potential, hl j hE] using
          ((Mo.isClosedPair hd hα heq j).tendsto_primitive_atHeight hz).const_mul
              (Mo.holo z i j)).sub h1
    simpa [H, Matrix.mulVec, dotProduct] using this
  rcases lt_or_ge 0 (Mo.k i) with hk | hk
  · refine ⟨𝓝[>] 0, inferInstance, self_mem_nhdsWithin, hsum _ (fun j hE => ?_) ?_⟩
    · exact if_pos (by have := (Mo.support i j hE).1; omega)
    obtain ⟨δ', hδ', C', hC', hb⟩ := exists_bound_edge m1 ⟨δ, hδ, C, hC⟩
    have hr : 0 < √(radSq z) := Real.sqrt_pos.2 hz.2
    refine squeeze_zero_norm'
      (a := fun t => C' * √(radSq z) ^ (d + Mo.k i + Mo.m i) * √(t / √(radSq z))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (b := min δ' 1 * √(radSq z)) (by positivity))] with t (ht : 0 < t) hlt
      refine (hb z t hz.2 ht
        (hlt.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))).trans
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_) (by positivity))
      exact (zpow_le_zpow_right_of_le_one₀ (div_pos ht hr)
        (((div_lt_iff₀ hr).2 hlt).trans_le (min_le_right _ _)).le hk.le).trans_eq (zpow_zero _)
    · exact ((by fun_prop : Continuous fun t : ℝ =>
        C' * √(radSq z) ^ (d + Mo.k i + Mo.m i) * √(t / √(radSq z))).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
  · refine ⟨atTop, inferInstance, eventually_gt_atTop 0, hsum _ (fun j hE => ?_) ?_⟩
    · exact if_neg (by have := (Mo.support i j hE).1; omega)
    obtain ⟨B, -, hB⟩ := exists_bound_above c1.continuousOn i1 m1
    have hw : d + Mo.k i + Mo.m i < 0 := by
      have h1 : (Mo.k i : ℝ) + Mo.m i ≤ 0 := by
        exact_mod_cast (show Mo.k i + Mo.m i ≤ 0 by
          have := Mo.sign i; rcases hk.lt_or_eq with h | h
          · have := this.2.2 h; omega
          · have := this.1 h; omega)
      linarith [hd.2]
    refine squeeze_zero_norm' (a := fun t => B * t ^ (d + Mo.k i + Mo.m i)) ?_ (by
      simpa using (tendsto_rpow_neg_atTop (neg_pos.2 hw)).const_mul B)
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (√(radSq z))] with t ht hle
    exact hB z t ht ((Real.sqrt_le_left ht.le).1 hle)

/-- The primitive in the unitary frame vanishes. -/
theorem potential_eq_zero (hd : d ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) (hα : ∀ a, IsHomogeneous d (α a))
    (heq : Mo.IsKernel α 0) : ∀ z ∈ offAxis, ∀ i, Mo.potential α i z = 0 := by
  have hP := Mo.isClosedPair hd hα heq
  set ξ : Coord → ι → ℂ := fun z i => (Real.exp (Mo.p i z) : ℂ) * Mo.potential α i z
  set G₁ : Fin 3 → Coord → ι → ℂ := fun a z i =>
    ![primitiveFst (Mo.k i) (d + 1 + Mo.k i + Mo.m i) (Mo.twist (α 2) i) (Mo.twist (α 0) i) z,
      Complex.I * (primitiveFst (Mo.k i) (d + 1 + Mo.k i + Mo.m i) (Mo.twist (α 2) i)
        (Mo.twist (α 0) i) z - Mo.twist (α 0) i z), Mo.twist (α 2) i z] a
  set D : Fin 3 → Coord → ι → ℂ := fun a z i => (Real.exp (Mo.p i z) : ℂ) *
    (G₁ a z i + pd (Mo.p i) a.succ z * Mo.potential α i z)
  have hsub : offAxis ⊆ upper := fun z hz => hz.1
  have hG : ∀ (a : Fin 3) i, ∀ z ∈ offAxis, HasDerivAt
      (fun t => Mo.potential α i (Function.update z a.succ t)) (G₁ a z i) (z a.succ) :=
          fun a i z hz => by
    obtain ⟨⟨h1, h2⟩, -⟩ := (hP i).primitive_laplacian hz
    fin_cases a
    exacts [h1, h2, (hP i).hasDerivAt_primitive hz]
  have he : ∀ (a : Fin 3) i, ∀ z ∈ offAxis,
      HasDerivAt (fun t => ((Real.exp (Mo.p i (Function.update z a.succ t)) : ℝ) : ℂ))
        ((Real.exp (Mo.p i z) : ℂ) * pd (Mo.p i) a.succ z) (z a.succ) := fun a i z hz => by
    refine (hasDerivAt_pd (Mo.contDiff i) two_ne_zero hz.1 a.succ).exp.ofReal_comp.congr_deriv ?_
    simp [Complex.ofReal_exp]
  have hD : ∀ (a : Fin 3) i, ∀ z ∈ offAxis,
      HasDerivAt (fun t => ξ (Function.update z a.succ t) i) (D a z i) (z a.succ) :=
          fun a i z hz => by
    refine ((he a i z hz).mul (hG a i z hz)).congr_deriv ?_
    simp only [D, potential, Function.update_eq_self]
    ring
  have hS : ∀ i, ∀ z ∈ offAxis, ∃ S : Fin 3 → ℂ, (∀ a : Fin 3, HasDerivAt
      (fun t => D a (Function.update z a.succ t) i) (S a) (z a.succ)) ∧
      ∑ a, S a - ((∑ a : Fin 3, pd (Mo.p i) a.succ z ^ 2 : ℝ) : ℂ) * ξ z i -
        2 * Complex.I * (pd (Mo.p i) 2 z * D 0 z i - pd (Mo.p i) 1 z * D 1 z i) =
      (Mo.lap i z : ℂ) * ξ z i + (Mo.lower z *ᵥ (Mo.raise z *ᵥ ξ z)) i := by
    intro i z hz
    obtain ⟨-, S₁, S₂, hS₁, hS₂, hsum⟩ := (hP i).primitive_laplacian hz
    have hg : ∀ μ, fderiv ℝ (Mo.twist (α 0) i) z (Pi.single μ 1) =
        (Real.exp (-Mo.p i z) : ℂ) * (pd (fun u => α 0 u i) μ z - pd (Mo.p i) μ z * α 0 z i) :=
      fun μ => (hasDerivAt_pd (Mo.twist_spec (hα 0) i).1 two_ne_zero hz.1 μ).unique
        (Mo.hasDerivAt_twist ((hα 0).contDiff i) hz.1 μ)
    have hS₃ := Mo.hasDerivAt_twist ((hα 2).contDiff i) hz.1 3
    set S₃ := (Real.exp (-Mo.p i z) : ℂ) * (pd (fun u => α 2 u i) 3 z - pd (Mo.p i) 3 z * α 2 z i)
    have hGs : ∀ a : Fin 3, HasDerivAt (fun t => G₁ a (Function.update z a.succ t) i)
        (![S₁, S₂, S₃] a) (z a.succ) := fun a => by
      fin_cases a
      exacts [hS₁, hS₂, hS₃]
    refine ⟨fun a => (Real.exp (Mo.p i z) : ℂ) * pd (Mo.p i) a.succ z *
        (G₁ a z i + pd (Mo.p i) a.succ z * Mo.potential α i z) + (Real.exp (Mo.p i z) : ℂ) *
        (![S₁, S₂, S₃] a + (pd (pd (Mo.p i) a.succ) a.succ z * Mo.potential α i z +
          pd (Mo.p i) a.succ z * G₁ a z i)), fun a => ?_, ?_⟩
    · refine (((he a i z hz).mul ((hGs a).add ((hasDerivAt_pd (contDiffOn_pd (Mo.contDiff i) _)
        one_ne_zero hz.1 a.succ).ofReal_comp.mul (hG a i z hz)))).congr_deriv ?_)
      simp
    · have hM : Mo.raise z *ᵥ ξ z = α 1 z := by
        funext j
        have e : (Mo.raise z *ᵥ ξ z) j =
            (Real.exp (Mo.p j z) : ℂ) * (Mo.holo z *ᵥ fun l => Mo.potential α l z) j := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp [ξ, holo, raiseMatrix, Real.exp_sub]
          field_simp
        rw [e, Mo.holo_mulVec_potential hd hα heq hz j, twist, ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
      have h4 := (heq z hz.1 i).2.2.2
      rw [← hM] at h4
      have hexp : (Real.exp (Mo.p i z) : ℂ) * Real.exp (-Mo.p i z) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [hg, hg] at hsum
      simp only [op₁', op₃', del] at h4
      simp only [D, ξ, G₁, S₃, lap, twist, Fin.sum_univ_three, Fin.succ_zero_eq_one,
        show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h4 ⊢
      simp only [Complex.ofReal_add, Complex.ofReal_pow]
      linear_combination (Real.exp (Mo.p i z) : ℂ) * hsum - h4 +
        (2 * ((pd (Mo.p i) 1 z : ℝ) : ℂ) * (Real.exp (Mo.p i z) : ℂ) *
            primitiveFst (Mo.k i) (d + 1 + Mo.k i + Mo.m i) (Mo.twist (α 2) i)
                (Mo.twist (α 0) i) z -
          2 * ((pd (Mo.p i) 1 z : ℝ) : ℂ) * α 0 z i * (Real.exp (Mo.p i z) : ℂ) *
            (Real.exp (-Mo.p i z) : ℂ)) * Complex.I_mul_I +
        (((pd (Mo.p i) 1 z : ℝ) : ℂ) * α 0 z i -
          ((pd (Mo.p i) 2 z : ℝ) : ℂ) * Complex.I * α 0 z i +
          ((pd (Mo.p i) 3 z : ℝ) : ℂ) * α 2 z i + pd (fun u => α 2 u i) 3 z -
          Complex.I * pd (fun u => α 0 u i) 2 z + pd (fun u => α 0 u i) 1 z) * hexp
  have hcontξ : ∀ i, ContinuousOn (fun z => ξ z i) offAxis := fun i =>
    (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn ((Mo.contDiff i).continuousOn.mono hsub))).mul
      (hP i).continuousOn_primitive
  have hedge : ∀ i, ∃ δ > 0, ∃ C, ∀ z ∈ offAxis, radSq z = 1 → z 3 < δ → ‖ξ z i‖ ≤ C * √(z 3) := by
    intro i
    obtain ⟨δ₀, hδ₀, C₀, hC₀⟩ := (hP i).primitive_edge
    obtain ⟨δ₁, hδ₁, C₁, hC₁⟩ := Mo.edge
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, Real.exp C₁ * C₀, fun z hz hr hlt => ?_⟩
    have h1 := hC₀ z hz.1 hr (hlt.trans_le (min_le_left _ _))
    have h2 := abs_le.1 (hC₁ i z hz.1 hr (hlt.trans_le (min_le_right _ _)))
    simp only [ξ, potential, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (Mo.p i z) * _ ≤ Real.exp C₁ * Real.exp (-Mo.k i * Real.log (z 3)) *
          (C₀ * (√(z 3) * z 3 ^ Mo.k i)) := by
          rw [← Real.exp_add]
          exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h1 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by
          rw [mul_comm (-(Mo.k i : ℝ)), ← Real.rpow_def_of_pos hz.1, ← Int.cast_neg,
            Real.rpow_intCast, _root_.zpow_neg]
          field_simp [(zpow_pos hz.1 (Mo.k i)).ne']
  have haxis : ∀ i, ∃ C, ∀ z ∈ offAxis, z 3 = 1 → radSq z < 1 → ‖ξ z i‖ ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := (hP i).primitive_axis
      (fun hk => by
        have h1 : (1 : ℝ) ≤ Mo.k i + Mo.m i := by
          exact_mod_cast (show 1 ≤ Mo.k i + Mo.m i by have := (Mo.sign i).2.1 hk; omega)
        linarith [hd.1])
      (fun hk => by
        rw [hk, (Mo.sign i).1 hk, Int.cast_zero, add_zero, add_zero, abs_lt]
        constructor <;> linarith [hd.1, hd.2])
    obtain ⟨B, hB⟩ := exists_bound_axis (g := fun z => ((Real.exp (Mo.p i z) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (Mo.contDiff i).continuousOn))
      (fun z hz t => by simp [Mo.inv i z hz t])
    refine ⟨B * C, fun z hz h3 hr => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hB z h3 hr.le) (hC z h3 hz.2 hr) (norm_nonneg _)
      ((norm_nonneg _).trans (hB z h3 hr.le))
  choose δ hδ C hC using hedge
  choose B hB using haxis
  have hmin : ∃ δ' > 0, ∀ i, δ' ≤ δ i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, isEmptyElim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun i _ => hδ i,
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  obtain ⟨δ', hδ', hle⟩ := hmin
  have h0 := eq_zero_of_bochner (e := d + 1) (by nlinarith [hd.1, hd.2]) (v := ξ) (d := D)
    (s := fun a z i => deriv (fun t => D a (Function.update z a.succ t) i) (z a.succ))
    (q := fun a i => pd (Mo.p i) a.succ) hcontξ
    (fun z hz t => funext fun i => by
      simp [ξ, potential, Mo.inv i z hz.1 t, ((hP i).primitive_smul hz).2 t])
    (fun c hc z hz => funext fun i => by
      simp only [ξ, potential, Pi.smul_apply, ((hP i).primitive_smul hz).1 c hc,
          Mo.hom i c hc z hz.1,
        Complex.real_smul]
      rw [add_assoc (d + 1), Real.rpow_add hc (d + 1),
        Real.rpow_def_of_pos hc ((Mo.k i : ℝ) + Mo.m i), Real.exp_sub]
      have := Complex.ofReal_ne_zero.2 (Real.exp_pos (Real.log c * (Mo.k i + Mo.m i))).ne'
      generalize Real.exp (Real.log c * (Mo.k i + Mo.m i)) = E at this ⊢
      push_cast
      field_simp)
    hD (fun a i z hz => by
      obtain ⟨S, hS, -⟩ := hS i z hz; exact (hS a).differentiableAt.hasDerivAt)
    (fun z hz => (Mo.potential_nonneg hz.1 (ξ z)).2.trans_eq (Finset.sum_congr rfl fun i _ => by
      obtain ⟨S, hS, e⟩ := hS i z hz
      rw [← e]
      simp only [fun a => (hS a).deriv]
      rfl))
    ⟨δ', hδ', ∑ i, |C i|, fun z hz hr hlt i => (hC i z hz hr (hlt.trans_le (hle i))).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))
          (Real.sqrt_nonneg _))⟩
    ⟨∑ i, |B i|, fun z hz h3 hr i => ((hB i z hz h3 hr).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i))⟩
  exact fun z hz i => (mul_eq_zero.1 (congrFun (h0 z hz) i)).resolve_left
    (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

/-- At a diagonal model there is no solution of the linearised equations that is homogeneous of
degree in `[-3/2, -1/2]` and of order `√y` at the edge. -/
theorem eq_zero (hd : d ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) (hα : ∀ a, IsHomogeneous d (α a))
    (hγ : IsHomogeneous d γ) (heq : Mo.IsKernel α γ) :
    ∀ z ∈ upper, (∀ a, α a z = 0) ∧ γ z = 0 := by
  have hg := Mo.gauge_eq_zero hd hα hγ heq
  have hz' : ∀ z ∈ upper, ∀ i, ∀ μ, pd (fun u => γ u i) μ z = 0 := fun z hz i μ => by
    rw [pd, Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℂ))
      ((eventually_of_mem (isOpen_upper.mem_nhds hz) fun u hu => by simp [hg u hu]))]
    simp
  have heq₀ : Mo.IsKernel α 0 := fun z hz i => by
    have := heq z hz i
    simp only [op₁', op₃', hz' z hz i, hg z hz] at this ⊢
    simpa [pd] using this
  have h0 := Mo.potential_eq_zero hd hα heq₀
  have hoff : ∀ z ∈ offAxis, ∀ i a, α a z i = 0 := fun z hz i => by
    have hP := Mo.isClosedPair hd hα heq₀ i
    obtain ⟨⟨h1, h2⟩, -⟩ := hP.primitive_laplacian hz
    have hzero : ∀ μ : Fin 4, ∀ᶠ t in 𝓝 (z μ), Mo.potential α i (Function.update z μ t) = 0 :=
      fun μ => (eventually_line_offAxis hz μ).mono fun t ht => h0 _ ht i
    have e1 := h1.unique ((hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq (hzero 1))
    have e2 := h2.unique ((hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq (hzero 2))
    have e3 := (hP.hasDerivAt_primitive hz).unique
      ((hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq (hzero 3))
    have e4 := Mo.holo_mulVec_potential hd hα heq₀ hz i
    simp [h0 z hz] at e4
    rw [e1, zero_sub, mul_neg, neg_eq_zero] at e2
    have hne : (Real.exp (-Mo.p i z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    intro a
    fin_cases a
    exacts [(mul_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left Complex.I_ne_zero)).resolve_left hne,
      (mul_eq_zero.1 (show _ * α 1 z i = 0 by
        simpa [twist, Matrix.mulVec, dotProduct] using e4.symm)).resolve_left hne,
      (mul_eq_zero.1 e3).resolve_left hne]
  exact fun z hz => ⟨fun a => funext fun i => eq_zero_of_offAxis ((hα a).contDiff i).continuousOn
    (fun w hw => hoff w hw i a) hz, hg z hz⟩

end KapustinWitten.KnotKernel.ModelData

end
