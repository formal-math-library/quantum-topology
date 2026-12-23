/-
Charts along the three arcs of a slide.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideData
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Common

/-!
# Charts of a slide

The cap and the two spanning arcs of a slide are three arcs of one level which do not meet, also
not after a translation along the strip. Their coordinates may be taken so short that they do not
meet either. At a corner the two coordinates end on the knot at one height, in one monotone pass
of it, so at one point.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsSlideArcs.exists_slideCharts`
* `Manifold3.SeifertIsotopy.Thin.IsSlideCharts.shrink`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {g : ℝ × ℝ → ℝ} {t ε ε' : ℝ} {C C' : ℝ × ℝ → ℝ × ℝ}

/-- A chart may be shortened. -/
theorem IsArcChart.shrink (hC : IsArcChart g t C ε) (h' : 0 < ε') (hle : ε' ≤ ε) :
    IsArcChart g t C ε' :=
  { hC with
    pos := h'
    height := fun y hy τ hτ => hC.height y hy τ (hτ.trans hle)
    immersed := fun y hy τ hτ => hC.immersed y hy τ (hτ.trans hle)
    injOn := fun y hy r hr τ τ' hτ hτ' => hC.injOn y hy r hr τ τ' (hτ.trans hle) (hτ'.trans hle) }

/-- A chart stays in the strip. -/
theorem IsArcChart.abs_fst_le (hC : IsArcChart g t C ε) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1)
    (τ : ℝ) : |(C (y, τ)).1| ≤ 1 := by
  rcases hy.1.eq_or_lt with rfl | h1
  · rw [hC.fst_end _ _ (Or.inl rfl)]
    exact hC.start.le
  rcases hy.2.eq_or_lt with rfl | h2
  · rw [hC.fst_end _ _ (Or.inr rfl)]
    exact hC.finish.le
  · exact (hC.inside y ⟨h1, h2⟩ τ).le

/-- The height along an edge is injective near a crossing of a regular level. -/
theorem IsRegularLevel.exists_edge_injOn (hg : IsRegularLevel g t) {e p : ℝ} (he : |e| = 1)
    (hp : g (e, p) = t) : ∃ V ∈ 𝓝 p, InjOn (fun θ => g (e, θ)) V := by
  have hf : ContDiff ℝ ∞ fun θ => g (e, θ) :=
    hg.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hs := (hf.contDiffAt.hasStrictDerivAt' (hasDerivAt_edge hg.smooth e p)
    (by simp)).hasStrictFDerivAt_equiv (hg.edge (e, p) he hp)
  refine ⟨_, (hs.toOpenPartialHomeomorph _).open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source, fun x hx y hy hxy => ?_⟩
  exact (hs.toOpenPartialHomeomorph _).injOn hx hy
    (by rw [hs.toOpenPartialHomeomorph_coe]; exact hxy)

/-- Arcs which do not meet, also not translated, have short charts which do not meet. -/
theorem eventually_chart_ne (hC : Continuous C) (hC' : Continuous C')
    (h0 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
      C (y, 0) ≠ C' (r, 0) + (0, (k : ℝ))) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y ∈ Icc (-1 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
      C (y, τ) ≠ C' (r, τ) + (0, (k : ℝ)) := by
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    ).exists_bound_of_continuousOn (f := fun p : ℝ × ℝ × ℝ => (C (p.1, p.2.2)).2 -
      (C' (p.2.1, p.2.2)).2) (by fun_prop)
  have hk : ∀ k : ℤ, ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      C (q.1, τ) ≠ C' (q.2, τ) + (0, (k : ℝ)) := fun k => by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have hc : Continuous fun p : ℝ × ℝ × ℝ =>
        (C (p.2.1, p.1), C' (p.2.2, p.1) + ((0 : ℝ), (k : ℝ))) := by fun_prop
    exact (hc.continuousAt (x := ((0 : ℝ), q))).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds (h0 q.1 hq.1 q.2 hq.2 k))
  filter_upwards [(eventually_all_finset (Finset.Icc (-⌈R⌉) ⌈R⌉)).2 fun k _ => hk k,
    Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with τ hτ hτI y hy r hr k he
  refine hτ k ?_ (y, r) ⟨hy, hr⟩ he
  have h1 : (k : ℝ) = (C (y, τ)).2 - (C' (r, τ)).2 := by
    rw [he]
    simp
  have h2 := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (hR (y, r, τ) ⟨hy, hr, hτI⟩))
  have h3 := Int.le_ceil R
  rw [Finset.mem_Icc, ← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ)]
  push_cast
  constructor <;> linarith [h2.1, h2.2]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {t₀ δ pA pB p₀ q₀ : ℝ}
  {wA wl wB : ℝ → ℝ × ℝ} {CA CL CB : ℝ × ℝ → ℝ × ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Charts of a slide may be shortened. -/
theorem IsSlideCharts.shrink (hC : IsSlideCharts h a t₀ wA wl wB CA CL CB ε) (h' : 0 < ε')
    (hle : ε' ≤ ε) : IsSlideCharts h a t₀ wA wl wB CA CL CB ε' :=
  { hC with
    first := hC.first.shrink h' hle
    cap := hC.cap.shrink h' hle
    second := hC.second.shrink h' hle
    first_corner := fun τ hτ => hC.first_corner τ (hτ.trans hle)
    second_corner := fun τ hτ => hC.second_corner τ (hτ.trans hle)
    separate := fun y hy r hr τ hτ => hC.separate y hy r hr τ (hτ.trans hle) }

/-- Two points of the left edge less than a turn of the knot apart are different points. -/
theorem IsBandMap.left_edge_ne (B : IsBandMap γ α a) {x y : ℝ} (hxy : x < y)
    (hy : y < x + (α : ℝ)⁻¹) : a (-1, x) ≠ a (-1, y) := by
  intro he
  rw [B.left_edge, B.left_edge] at he
  obtain ⟨k, hk⟩ := B.knot_injective _ _ he
  have hα : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have h1 : (α : ℝ) * x < α * y := mul_lt_mul_of_pos_left hxy hα
  have h2 : (α : ℝ) * y < α * (x + (α : ℝ)⁻¹) := mul_lt_mul_of_pos_left hy hα
  rw [mul_add, mul_inv_cancel₀ hα.ne'] at h2
  have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The arcs of a slide do not meet, also not translated along the strip. -/
theorem IsSlideArcs.separate {lam : ℝ} (S : IsSlideArcs h a lam t₀ δ pA pB p₀ q₀ wA wl wB)
    (hreg : IsRegularLevel (h ∘ a) t₀) (hlam : lam ≤ 1) {y r : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1)
    (hr : r ∈ Icc (-1 : ℝ) 1) (k : ℤ) :
    wA y ≠ wB r + (0, (k : ℝ)) ∧ wA y ≠ wl r + (0, (k : ℝ)) ∧
      wB y ≠ wl r + (0, (k : ℝ)) := by
  have hny : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · rcases S.first.start_of_eq hreg (S.second.add_int hreg.period k) hy hr he with h1 | h1 <;>
      simp [S.first_left, S.second_left, S.second_right, Prod.ext_iff] at h1
    · have h2 : (-1 : ℝ) < k ∧ (k : ℝ) < 0 := by
        constructor <;> linarith [S.gap_lt, S.gap_short]
      have hk0 : (-1 : ℤ) < k := by exact_mod_cast h2.1
      have hk1 : k < (0 : ℤ) := by exact_mod_cast h2.2
      omega
    · linarith [h1.1]
  · rcases S.first.reverse.start_of_eq hreg (S.cap.arc.add_int hreg.period k) hny hr
      (by simpa using he) with h1 | h1 <;>
      simp [S.first_right, S.cap.left, S.cap.right, Prod.ext_iff] at h1 <;> linarith [h1.1]
  · rcases S.second.reverse.start_of_eq hreg (S.cap.arc.add_int hreg.period k) hny hr
      (by simpa using he) with h1 | h1 <;>
      simp [S.second_right, S.cap.left, S.cap.right, Prod.ext_iff] at h1 <;> linarith [h1.1]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- At a corner two charts end at one point, for all small heights. -/
theorem eventually_corner_eq (hreg : IsRegularLevel (h ∘ a) t₀)
    (hseam : ∀ θ : ℝ, a (1, θ) = a (-1, θ + δ)) {e₁ e₂ : ℝ}
    (hC : IsArcChart (h ∘ a) t₀ C e₁) (hC' : IsArcChart (h ∘ a) t₀ C' e₂) {y y' p : ℝ}
    (hy : y = -1 ∨ y = 1) (hy' : y' = -1 ∨ y' = 1) (hp : C (y, 0) = (1, p - δ))
    (hp' : C' (y', 0) = (-1, p)) : ∀ᶠ τ in 𝓝 (0 : ℝ), a (C (y, τ)) = a (C' (y', τ)) := by
  have hyI : ∀ {z : ℝ}, z = -1 ∨ z = 1 → z ∈ Icc (-1 : ℝ) 1 := fun {z} hz => by
    rcases hz with rfl | rfl <;> simp
  have hgp : (h ∘ a) (-1, p) = t₀ := by
    rw [← hp', hC'.height y' (hyI hy') 0 (by simpa using hC'.pos.le), add_zero]
  obtain ⟨V, hV, hinj⟩ := hreg.exists_edge_injOn (e := -1) (by simp) hgp
  have hs := hC.smooth.continuous
  have hs' := hC'.smooth.continuous
  have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), (C (y, τ)).2 + δ ∈ V :=
    (show Continuous fun τ => (C (y, τ)).2 + δ by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa [hp] using hV)
  have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), (C' (y', τ)).2 ∈ V :=
    (show Continuous fun τ => (C' (y', τ)).2 by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa [hp'] using hV)
  filter_upwards [h1, h2, Icc_mem_nhds (neg_lt_zero.2 hC.pos) hC.pos,
    Icc_mem_nhds (neg_lt_zero.2 hC'.pos) hC'.pos] with τ hτV hτV' hτ hτ'
  have e1 : C (y, τ) = (1, (C (y, τ)).2) := Prod.ext (by rw [hC.fst_end y τ hy, hp]) rfl
  have e2 : C' (y', τ) = (-1, (C' (y', τ)).2) :=
    Prod.ext (by rw [hC'.fst_end y' τ hy', hp']) rfl
  have e3 : a (C (y, τ)) = a (-1, (C (y, τ)).2 + δ) := by rw [← hseam, ← e1]
  rw [e3, e2]
  refine congrArg (fun θ => a (-1, θ)) (hinj hτV hτV' ?_)
  show h (a (-1, (C (y, τ)).2 + δ)) = h (a (-1, (C' (y', τ)).2))
  rw [← e3, ← e2]
  exact (hC.height y (hyI hy) τ (abs_le.2 hτ)).trans
    (hC'.height y' (hyI hy') τ (abs_le.2 hτ')).symm

variable [T2Space M]

/-- **The arcs of a slide have charts.** The charts fit at the two corners and do not meet
otherwise, and the ends of the chain and of the cap are two points each. -/
theorem IsSlideArcs.exists_slideCharts (B : IsBandMap γ α a)
    (hreg : IsRegularLevel (h ∘ a) t₀)
    (S : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB) :
    ∃ (CA CL CB : ℝ × ℝ → ℝ × ℝ) (ε : ℝ), IsSlideCharts h a t₀ wA wl wB CA CL CB ε ∧
      ∀ τ, |τ| ≤ ε → a (CA (-1, τ)) ≠ a (CB (-1, τ)) ∧ a (CL (-1, τ)) ≠ a (CL (1, τ)) := by
  obtain ⟨CA, eA, hA, hA0⟩ := exists_isArcChart hreg S.first
  obtain ⟨CL, eL, hL, hL0⟩ := exists_isArcChart hreg S.cap.arc
  obtain ⟨CB, eB, hB, hB0⟩ := exists_isArcChart hreg S.second
  have hlam : (α : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (by have := B.two_le; omega))
  have hsA := hA.smooth.continuous
  have hsL := hL.smooth.continuous
  have hsB := hB.smooth.continuous
  have ha := B.smooth.continuous
  have hcA := eventually_corner_eq hreg S.seam hA hL (y := 1) (y' := -1) (Or.inr rfl)
    (Or.inl rfl) (by rw [hA0, S.first_right]) (by rw [hL0, S.cap.left])
  have hcB := eventually_corner_eq hreg S.seam hB hL (y := 1) (y' := 1) (Or.inr rfl)
    (Or.inr rfl) (by rw [hB0, S.second_right]) (by rw [hL0, S.cap.right])
  have hAB := eventually_chart_ne hsA hsB fun y hy r hr k => by
    rw [hA0, hB0]
    exact (S.separate hreg hlam hy hr k).1
  have hAL := eventually_chart_ne hsA hsL fun y hy r hr k => by
    rw [hA0, hL0]
    exact (S.separate hreg hlam hy hr k).2.1
  have hBL := eventually_chart_ne hsB hsL fun y hy r hr k => by
    rw [hB0, hL0]
    exact (S.separate hreg hlam hy hr k).2.2
  have hne : ∀ {C C' : ℝ × ℝ → ℝ × ℝ} {y y' : ℝ}, Continuous C → Continuous C' →
      a (C (y, 0)) ≠ a (C' (y', 0)) →
      ∀ᶠ τ in 𝓝 (0 : ℝ), a (C (y, τ)) ≠ a (C' (y', τ)) := fun {C C' y y'} hC hC' h0 =>
    ((show Continuous fun τ => (a (C (y, τ)), a (C' (y', τ))) by fun_prop).continuousAt).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds h0)
  have hends := hne (y := -1) (y' := -1) hsA hsB (by
    rw [hA0, hB0, S.first_left, S.second_left]
    exact B.left_edge_ne S.gap_lt S.gap_short)
  have hrests := hne (y := -1) (y' := 1) hsL hsL (by
    rw [hL0, hL0, S.cap.left, S.cap.right]
    exact B.left_edge_ne S.cap.lt S.cap_short)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hcA.and (hcB.and (hAB.and (hAL.and
    (hBL.and (hends.and hrests))))))
  set ε := min (η / 2) (min eA (min eL eB))
  have hε : 0 < ε := lt_min (half_pos hη) (lt_min hA.pos (lt_min hL.pos hB.pos))
  have hd : ∀ τ, |τ| ≤ ε → dist τ 0 < η := fun τ hτ => by
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [min_le_left (η / 2) (min eA (min eL eB))]
  refine ⟨CA, CL, CB, ε, ⟨hA.shrink hε ((min_le_right _ _).trans (min_le_left _ _)),
    hL.shrink hε ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    hB.shrink hε ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
    hA0, hL0, hB0, fun τ hτ => (hball (hd τ hτ)).1, fun τ hτ => (hball (hd τ hτ)).2.1,
    fun y hy r hr τ hτ k => ?_⟩, fun τ hτ => (hball (hd τ hτ)).2.2.2.2.2⟩
  obtain ⟨-, -, h1, h2, h3, -⟩ := hball (hd τ hτ)
  exact ⟨h1 y hy r hr k, h2 y hy r hr k, h3 y hy r hr k⟩

end Manifold3.SeifertIsotopy.Thin
