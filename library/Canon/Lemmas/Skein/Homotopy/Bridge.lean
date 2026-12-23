/-
Bridges: embedded arcs in a chart joining the germ of one curve to the germ of another.
-/
import Canon.Lemmas.Skein.Homotopy.GenericNodes
import Canon.Lemmas.Skein.Homotopy.WholeChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bridges

Let `p` and `q` be two smooth curves of a three-manifold which, for the parameters near `σ`, lie
in the image of a whole-space chart.  A *bridge* from `p` to `q` is a smooth curve `β` which is
`p` up to the parameter `σ - τ/2` and `q` from the parameter `σ + τ/2` on, and in between is an
embedded arc in the chart.  `Skein.Homotopy.exists_bridge` constructs a bridge whose middle arc
misses finitely many given smooth curves: read in the chart, the two curves are blended linearly
and the blend is perturbed by a generic cubic polynomial curve times a weight which is positive
exactly on the middle interval.

## Main results

* `Skein.Homotopy.exists_contDiff_of_contDiffOn_Ioo`: a curve which is smooth on an open interval
  agrees on a smaller closed interval with a curve which is smooth everywhere.
* `Skein.Homotopy.exists_bridge`: bridges exist.
-/

open Set Filter Topology Function MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

/-- A curve in a normed space which is smooth on the open interval of radius `2τ` around `σ`
agrees on the closed interval of radius `τ` around `σ` with a curve which is smooth everywhere. -/
theorem exists_contDiff_of_contDiffOn_Ioo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {σ τ : ℝ} (hτ : 0 < τ)
    (hf : ContDiffOn ℝ ∞ f (Ioo (σ - 2 * τ) (σ + 2 * τ))) :
    ∃ F : ℝ → V, ContDiff ℝ ∞ F ∧ ∀ s, |s - σ| ≤ τ → F s = f s := by
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((s - σ + 3 * τ / 2) / (τ / 2)) *
    Real.smoothTransition ((σ + 3 * τ / 2 - s) / (τ / 2)) with hχ
  have hτ2 : 0 < τ / 2 := by positivity
  have hχs : ContDiff ℝ ∞ χ := by
    have h1 : ContDiff ℝ ∞ fun s : ℝ => (s - σ + 3 * τ / 2) / (τ / 2) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun s : ℝ => (σ + 3 * τ / 2 - s) / (τ / 2) := by fun_prop
    exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)
  have hχ1 : ∀ s, |s - σ| ≤ τ → χ s = 1 := by
    intro s hs
    have h1 := abs_le.1 hs
    have h2 : 1 ≤ (s - σ + 3 * τ / 2) / (τ / 2) := by
      rw [le_div_iff₀ hτ2]
      linarith [h1.1]
    have h3 : 1 ≤ (σ + 3 * τ / 2 - s) / (τ / 2) := by
      rw [le_div_iff₀ hτ2]
      linarith [h1.2]
    simp only [hχ, Real.smoothTransition.one_of_one_le h2, Real.smoothTransition.one_of_one_le h3,
      mul_one]
  have hχ0 : ∀ s, 3 * τ / 2 ≤ |s - σ| → χ s = 0 := by
    intro s hs
    rcases le_abs.1 hs with h1 | h1
    · have h2 : (σ + 3 * τ / 2 - s) / (τ / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hτ2.le
      simp only [hχ, Real.smoothTransition.zero_of_nonpos h2, mul_zero]
    · have h2 : (s - σ + 3 * τ / 2) / (τ / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hτ2.le
      simp only [hχ, Real.smoothTransition.zero_of_nonpos h2, zero_mul]
  refine ⟨fun s => χ s • f s, ?_, fun s hs => by simp only [hχ1 s hs, one_smul]⟩
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : |s - σ| < 2 * τ
  · have hmem : s ∈ Ioo (σ - 2 * τ) (σ + 2 * τ) := by
      have h1 := abs_lt.1 hs
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    exact hχs.contDiffAt.smul (hf.contDiffAt (isOpen_Ioo.mem_nhds hmem))
  · have hopen : IsOpen {t : ℝ | 3 * τ / 2 < |t - σ|} :=
      isOpen_lt continuous_const (by fun_prop)
    have hev : (fun t => χ t • f t) =ᶠ[𝓝 s] fun _ => (0 : V) := by
      filter_upwards [hopen.mem_nhds (show 3 * τ / 2 < |s - σ| by linarith [not_lt.1 hs])]
        with t ht
      rw [hχ0 t (le_of_lt ht), zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Bridges exist.**  Let `p` and `q` be smooth curves of `M` which lie in the image of the
whole-space chart `ψ` at the parameters within `2τ` of `σ`, and let `y i` be finitely many smooth
curves.  Then there is a smooth curve `β` which is `p` up to the parameter `σ - τ/2` and `q` from
`σ + τ/2` on, and on the interval in between lies in the image of the chart, has injective
differential, is injective and does not meet the curves `y i`. -/
theorem exists_bridge {o : Manifold.Orientation I M} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {g : M → EuclideanSpace ℝ (Fin 3)} (h : IsWholeChart o ψ g) {p q : ℝ → M}
    (hp : ContMDiff 𝓘(ℝ, ℝ) I ∞ p) (hq : ContMDiff 𝓘(ℝ, ℝ) I ∞ q) {σ τ : ℝ} (hτ : 0 < τ)
    (hpψ : ∀ s, |s - σ| < 2 * τ → p s ∈ range ψ) (hqψ : ∀ s, |s - σ| < 2 * τ → q s ∈ range ψ)
    {ι : Type*} [Countable ι] (y : ι → ℝ → M) (hy : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (y i)) :
    ∃ β : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ β ∧ (∀ s, s ≤ σ - τ / 2 → β s = p s) ∧
      (∀ s, σ + τ / 2 ≤ s → β s = q s) ∧
      (∀ s, |s - σ| < τ / 2 → β s ∈ range ψ ∧ Injective (mfderiv 𝓘(ℝ, ℝ) I β s) ∧
        ∀ i t, β s ≠ y i t) ∧
      InjOn β (Ioo (σ - τ / 2) (σ + τ / 2)) := by
  have hIoo : ∀ {s : ℝ}, s ∈ Ioo (σ - 2 * τ) (σ + 2 * τ) → |s - σ| < 2 * τ := fun {s} hs =>
    abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the two curves read in the chart, extended to smooth curves of `ℝ³`
  obtain ⟨P, hP, hPp⟩ := exists_contDiff_of_contDiffOn_Ioo hτ
    ((h.contDiffOn_comp hp).mono fun s hs => hpψ s (hIoo hs))
  obtain ⟨Q, hQ, hQq⟩ := exists_contDiff_of_contDiffOn_Ioo hτ
    ((h.contDiffOn_comp hq).mono fun s hs => hqψ s (hIoo hs))
  -- the blending function
  set lam : ℝ → ℝ := fun s => Real.smoothTransition ((s - (σ - τ / 2)) / τ) with hlam
  have hlams : ContDiff ℝ ∞ lam := by
    have h1 : ContDiff ℝ ∞ fun s : ℝ => (s - (σ - τ / 2)) / τ := by fun_prop
    exact Real.smoothTransition.contDiff.comp h1
  have hlam0 : ∀ s, s ≤ σ - τ / 2 → lam s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)
  have hlam1 : ∀ s, σ + τ / 2 ≤ s → lam s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hτ]; linarith)
  have hlam01 : ∀ s, |s - σ| < τ / 2 → 0 < lam s ∧ lam s < 1 := by
    intro s hs
    have h1 := abs_lt.1 hs
    exact ⟨Real.smoothTransition.pos_of_pos (div_pos (by linarith [h1.1]) hτ),
      Real.smoothTransition.lt_one_of_lt_one (by rw [div_lt_one hτ]; linarith [h1.2])⟩
  -- the blend and the weight
  set a : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => (1 - lam s) • P s + lam s • Q s with ha
  set ρ : ℝ → ℝ := fun s => lam s * (1 - lam s) with hρ
  have has : ContDiff ℝ ∞ a :=
    ((contDiff_const.sub hlams).smul hP).add (hlams.smul hQ)
  have hρs : ContDiff ℝ ∞ ρ := hlams.mul (contDiff_const.sub hlams)
  have hρne : ∀ s, |s - σ| < τ / 2 → ρ s ≠ 0 := fun s hs =>
    mul_ne_zero (hlam01 s hs).1.ne' (by linarith [(hlam01 s hs).2])
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  -- a generic perturbation
  have h1 := Generic.ae_deriv_curve_ne_zero (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    (has.of_le (WithTop.coe_le_coe.2 le_top)) (hρs.of_le (WithTop.coe_le_coe.2 le_top))
    (by rw [hdim]; norm_num)
  have h2 := Generic.ae_curve_ne (volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)))
    (has.of_le (WithTop.coe_le_coe.2 le_top)) (hρs.of_le (WithTop.coe_le_coe.2 le_top))
    (by rw [hdim]; norm_num)
  have h3 : ∀ᵐ w ∂(volume : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3))), ∀ i : ι,
      ∀ s t : ℝ, ρ s ≠ 0 → t ∈ y i ⁻¹' range ψ → a s + ρ s • Generic.poly w s ≠ g (y i t) :=
    ae_all_iff.2 fun i => Generic.ae_curve_ne_curve _ (has.of_le (WithTop.coe_le_coe.2 le_top))
      (hρs.of_le (WithTop.coe_le_coe.2 le_top)) (h.isOpen_range.preimage (hy i).continuous)
      ((h.contDiffOn_comp (hy i)).of_le (WithTop.coe_le_coe.2 le_top)) (by rw [hdim]; norm_num)
  obtain ⟨w, hw1, hw2, hw3⟩ := (h1.and (h2.and h3)).exists
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => a s + ρ s • Generic.poly w s with hc
  have hcs : ContDiff ℝ ∞ c := by
    have h4 : ContDiff ℝ ∞ fun s : ℝ => Generic.poly w s :=
      (Generic.contDiff_poly (V := EuclideanSpace ℝ (Fin 3))).comp
        (f := fun s : ℝ => (w, s)) (contDiff_const.prodMk contDiff_id)
    exact has.add (hρs.smul h4)
  -- the curve in the chart is the first curve before the middle interval, the second after it
  have hcp : ∀ s, |s - σ| ≤ τ → s ≤ σ - τ / 2 → ψ (c s) = p s := by
    intro s hs hs'
    have h4 : c s = g (p s) := by
      simp only [hc, ha, hρ, hlam0 s hs', sub_zero, one_smul, zero_smul, add_zero, zero_mul]
      exact hPp s hs
    rw [h4, h.apply_inv (hpψ s (by linarith))]
  have hcq : ∀ s, |s - σ| ≤ τ → σ + τ / 2 ≤ s → ψ (c s) = q s := by
    intro s hs hs'
    have h4 : c s = g (q s) := by
      simp only [hc, ha, hρ, hlam1 s hs', sub_self, zero_smul, one_smul, zero_add, mul_zero,
        add_zero]
      exact hQq s hs
    rw [h4, h.apply_inv (hqψ s (by linarith))]
  -- the bridge
  set β : ℝ → M := fun s => if s ≤ σ - τ then p s else if σ + τ ≤ s then q s else ψ (c s)
    with hβ
  have hβmid : ∀ s, σ - τ < s → s < σ + τ → β s = ψ (c s) := by
    intro s hs hs'
    simp only [hβ, if_neg (not_le.2 hs), if_neg (not_le.2 hs')]
  have hβp : ∀ s, s ≤ σ - τ / 2 → β s = p s := by
    intro s hs
    by_cases hs1 : s ≤ σ - τ
    · simp only [hβ, if_pos hs1]
    · rw [hβmid s (not_le.1 hs1) (by linarith)]
      exact hcp s (abs_le.2 ⟨by linarith [not_le.1 hs1], by linarith⟩) hs
  have hβq : ∀ s, σ + τ / 2 ≤ s → β s = q s := by
    intro s hs
    by_cases hs1 : σ + τ ≤ s
    · simp only [hβ, if_neg (show ¬ s ≤ σ - τ by linarith), if_pos hs1]
    · rw [hβmid s (by linarith) (not_le.1 hs1)]
      exact hcq s (abs_le.2 ⟨by linarith, by linarith [not_le.1 hs1]⟩) hs
  have hβev : ∀ s, σ - τ < s → s < σ + τ → β =ᶠ[𝓝 s] fun t => ψ (c t) := by
    intro s hs hs'
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (σ - τ) (σ + τ) from ⟨hs, hs'⟩)] with t ht
    exact hβmid t ht.1 ht.2
  have hmid : ∀ s, |s - σ| < τ / 2 → σ - τ < s ∧ s < σ + τ := fun s hs =>
    ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
  refine ⟨β, ?_, hβp, hβq, fun s hs => ⟨?_, ?_, ?_⟩, ?_⟩
  · -- smoothness
    intro s
    rcases lt_or_ge s (σ - τ / 2) with hs | hs
    · refine hp.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
      exact hβp t (le_of_lt ht)
    · rcases lt_or_ge (σ + τ / 2) s with hs' | hs'
      · refine hq.contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hs'] with t ht
        exact hβq t (le_of_lt ht)
      · exact (h.contMDiff_comp hcs).contMDiffAt.congr_of_eventuallyEq
          (hβev s (by linarith) (by linarith))
  · rw [hβmid s (hmid s hs).1 (hmid s hs).2]
    exact mem_range_self _
  · rw [(hβev s (hmid s hs).1 (hmid s hs).2).mfderiv_eq]
    exact h.injective_mfderiv_comp (hcs.differentiable (by simp)).differentiableAt
      (hw1 s (hρne s hs))
  · intro i t hit
    rw [hβmid s (hmid s hs).1 (hmid s hs).2] at hit
    have h4 : y i t ∈ range ψ := hit ▸ mem_range_self _
    refine hw3 i s t (hρne s hs) h4 ?_
    have h5 : g (ψ (c s)) = g (y i t) := congrArg g hit
    rwa [h.left_inv] at h5
  · intro s hs s' hs' hss'
    have hsm : |s - σ| < τ / 2 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsm' : |s' - σ| < τ / 2 := abs_lt.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    rw [hβmid s (hmid s hsm).1 (hmid s hsm).2, hβmid s' (hmid s' hsm').1 (hmid s' hsm').2]
      at hss'
    by_contra hne
    exact hw2 s s' (hρne s hsm) (hρne s' hsm') hne (h.injective hss')

omit [IsManifold I ∞ M] in
/-- Two differentiable curves which agree up to the parameter `a` have the same differential at
`a`. -/
theorem mfderiv_eq_of_forall_le {f f₁ : ℝ → M} {a : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f a)
    (hf₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I f₁ a) (h : ∀ s, s ≤ a → f s = f₁ s) :
    mfderiv 𝓘(ℝ, ℝ) I f a = mfderiv 𝓘(ℝ, ℝ) I f₁ a := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Iic a) a :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffWithinAt_Iic a)
  rw [← mfderivWithin_eq_mfderiv hu hf, ← mfderivWithin_eq_mfderiv hu hf₁]
  exact mfderivWithin_congr (fun s hs => h s hs) (h a le_rfl)

omit [IsManifold I ∞ M] in
/-- Two differentiable curves which agree from the parameter `a` on have the same differential
at `a`. -/
theorem mfderiv_eq_of_forall_ge {f f₁ : ℝ → M} {a : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f a)
    (hf₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I f₁ a) (h : ∀ s, a ≤ s → f s = f₁ s) :
    mfderiv 𝓘(ℝ, ℝ) I f a = mfderiv 𝓘(ℝ, ℝ) I f₁ a := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Ici a) a :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffWithinAt_Ici a)
  rw [← mfderivWithin_eq_mfderiv hu hf, ← mfderivWithin_eq_mfderiv hu hf₁]
  exact mfderivWithin_congr (fun s hs => h s hs) (h a le_rfl)

/-- The curve `β` is a **bridge** from the curve `p` to the curve `q` at the parameter `σ`, of
width `τ`, through the set `U` and off the set `T`: it is smooth with injective differential and
consists of interior points, it is `p` up to the parameter `σ - τ/2` and `q` from `σ + τ/2` on,
and on the interval in between it is injective, lies in `U` and does not meet `T`. -/
structure IsBridge (I : ModelWithCorners ℝ E H) (p q : ℝ → M) (σ τ : ℝ) (U T : Set M)
    (β : ℝ → M) : Prop where
  /-- The bridge is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ β
  /-- Before the middle interval the bridge is the first curve. -/
  eq_left : ∀ s, s ≤ σ - τ / 2 → β s = p s
  /-- After the middle interval the bridge is the second curve. -/
  eq_right : ∀ s, σ + τ / 2 ≤ s → β s = q s
  /-- The bridge is immersed. -/
  injective_mfderiv : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) I β s)
  /-- The bridge consists of interior points. -/
  isInteriorPoint : ∀ s, I.IsInteriorPoint (β s)
  /-- The bridge is injective on the middle interval. -/
  injOn : InjOn β (Ioo (σ - τ / 2) (σ + τ / 2))
  /-- On the middle interval the bridge lies in `U`. -/
  mem : ∀ s, |s - σ| < τ / 2 → β s ∈ U
  /-- On the middle interval the bridge does not meet `T`. -/
  notMem : ∀ s, |s - σ| < τ / 2 → β s ∉ T

/-- **Bridges between immersed curves.**  Let `p` and `q` be smooth immersed curves of interior
points of `M` which lie in the image of the whole-space chart `ψ` at the parameters within `2τ`
of `σ`, and let `y i` be countably many smooth curves.  Then there is a bridge from `p` to `q` at
`σ` of width `τ` through the image of the chart and off the curves `y i`. -/
theorem exists_isBridge {o : Manifold.Orientation I M} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {g : M → EuclideanSpace ℝ (Fin 3)} (h : IsWholeChart o ψ g) {p q : ℝ → M}
    (hp : ContMDiff 𝓘(ℝ, ℝ) I ∞ p) (hq : ContMDiff 𝓘(ℝ, ℝ) I ∞ q)
    (hpd : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) I p s)) (hqd : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) I q s))
    (hpi : ∀ s, I.IsInteriorPoint (p s)) (hqi : ∀ s, I.IsInteriorPoint (q s)) {σ τ : ℝ}
    (hτ : 0 < τ) (hpψ : ∀ s, |s - σ| < 2 * τ → p s ∈ range ψ)
    (hqψ : ∀ s, |s - σ| < 2 * τ → q s ∈ range ψ) {ι : Type*} [Countable ι] (y : ι → ℝ → M)
    (hy : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (y i)) :
    ∃ β : ℝ → M, IsBridge I p q σ τ (range ψ) (⋃ i, range (y i)) β := by
  obtain ⟨β, hβ, hβp, hβq, hβm, hβi⟩ := exists_bridge h hp hq hτ hpψ hqψ y hy
  have hd : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) I β s := fun s => hβ.mdifferentiableAt (by simp)
  refine ⟨β, hβ, hβp, hβq, fun s => ?_, fun s => ?_, hβi, fun s hs => (hβm s hs).1,
    fun s hs hmem => ?_⟩
  · rcases le_or_gt s (σ - τ / 2) with hs | hs
    · rw [mfderiv_eq_of_forall_le (hd s) (hp.mdifferentiableAt (by simp))
        fun t ht => hβp t (ht.trans hs)]
      exact hpd s
    · rcases le_or_gt (σ + τ / 2) s with hs' | hs'
      · rw [mfderiv_eq_of_forall_ge (hd s) (hq.mdifferentiableAt (by simp))
          fun t ht => hβq t (hs'.trans ht)]
        exact hqd s
      · exact (hβm s (abs_lt.2 ⟨by linarith, by linarith⟩)).2.1
  · rcases le_or_gt s (σ - τ / 2) with hs | hs
    · rw [hβp s hs]
      exact hpi s
    · rcases le_or_gt (σ + τ / 2) s with hs' | hs'
      · rw [hβq s hs']
        exact hqi s
      · obtain ⟨q₀, hq₀⟩ := (hβm s (abs_lt.2 ⟨by linarith, by linarith⟩)).1
        rw [← hq₀]
        exact h.isInteriorPoint q₀
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hmem
    exact (hβm s hs).2.2 i t ht.symm

end Skein.Homotopy
