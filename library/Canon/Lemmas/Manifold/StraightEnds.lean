/-
Manifolds immersed in a product with the line are isotopic to products near their two ends.
-/
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Straightening the ends of a submanifold

A manifold is embedded in `V × ℝ` between the heights `0` and `1`, with its boundary at these two
heights.  An isotopy that keeps all heights and does not move the boundary makes it a product near
its two ends: along the lines of a collar the points of `V` are slid towards the end.

## Main results

* `Manifold.exists_isotopy_straight_ends`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The slide of the half line towards its end: at time `1` the points below `a / 3` have reached
the end, and the points above `2 * a / 3` do not move. -/
private def slide (a r t : ℝ) : ℝ :=
  (1 - Real.smoothTransition r * Real.smoothTransition (2 - 3 * t / a)) * t

private theorem slide_mem {a r t : ℝ} (ht : 0 ≤ t) : slide a r t ∈ Icc 0 t := by
  have h0 := Real.smoothTransition.nonneg (2 - 3 * t / a)
  have h1 := mul_nonneg (Real.smoothTransition.nonneg r) h0
  have h2 := mul_le_one₀ (Real.smoothTransition.le_one r) h0
    (Real.smoothTransition.le_one (2 - 3 * t / a))
  exact ⟨mul_nonneg (by linarith) ht, mul_le_of_le_one_left ht (by linarith)⟩

private theorem slide_zero (a t : ℝ) : slide a 0 t = t := by
  simp [slide, Real.smoothTransition.zero]

private theorem slide_one {a t : ℝ} (ha : 0 < a) (ht : t ≤ a / 3) : slide a 1 t = 0 := by
  have h1 : 1 ≤ 2 - 3 * t / a := by
    have : 3 * t / a ≤ 1 := (div_le_one ha).2 (by linarith)
    linarith
  simp [slide, Real.smoothTransition.one, Real.smoothTransition.one_of_one_le h1]

private theorem slide_of_le {a r t : ℝ} (ha : 0 < a) (ht : 2 * a / 3 ≤ t) : slide a r t = t := by
  have h1 : 2 - 3 * t / a ≤ 0 := by
    have : 2 ≤ 3 * t / a := (le_div_iff₀ ha).2 (by linarith)
    linarith
  simp [slide, Real.smoothTransition.zero_of_nonpos h1]

private theorem contDiff_slide (a : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => slide a p.1 p.2 := by
  unfold slide
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 - 3 * p.2 / a) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (contDiff_const.sub (h1.mul h2)).mul contDiff_snd

variable {m : ℕ} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace (m + 1)) F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : F → V × ℝ}
  {c : EuclideanHalfSpace 1 × N → F} {η : N → ℝ} {a : ℝ}

/-- The map `f` in the coordinates of the collar `c`, with the points of `V` slid along the lines
of the collar and the heights kept. -/
private def slid (f : F → V × ℝ) (c : EuclideanHalfSpace 1 × N → F) (a r : ℝ)
    (p : EuclideanHalfSpace 1 × N) : V × ℝ :=
  ((f (c (halfLineMk (slide a r (halfLineCoord p.1)), p.2))).1, (f (c p)).2)

private theorem contMDiff_slid (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V × ℝ) ∞ f)
    (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 m))) 𝓘(ℝ, V × ℝ) ∞
      fun q : ℝ × (EuclideanHalfSpace 1 × N) => slid f c a q.1 q.2 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 m))) (𝓡∂ 1) ∞
      fun q : ℝ × (EuclideanHalfSpace 1 × N) => halfLineMk (slide a q.1 (halfLineCoord q.2.1)) := by
    refine contMDiff_halfLineMk_comp ((contDiff_slide a).contMDiff.comp
      (contMDiff_fst.prodMk_space
        (contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd))))
      fun q => (slide_mem (halfLineCoord_nonneg _)).1
  exact (contDiff_fst.contMDiff.comp
    (hf.comp (hc.comp (h1.prodMk (contMDiff_snd.comp contMDiff_snd))))).prodMk_space
    (contDiff_snd.contMDiff.comp (hf.comp (hc.comp contMDiff_snd)))

/-- The slid map is an immersion on the part of the collar where the lines have speed one. -/
private theorem injective_mfderiv_slid (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V × ℝ) ∞ f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, V × ℝ) f x))
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hη : Continuous η) (hη01 : ∀ y, η y = 0 ∨ η y = 1) (ha : a ≤ 1 / 3)
    (hh : ∀ s y, halfLineCoord s < a → (f (c (s, y))).2 = |η y - halfLineCoord s|) (r : ℝ)
    {p : EuclideanHalfSpace 1 × N} (hp : halfLineCoord p.1 < a) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, V × ℝ) (slid f c a r) p) := by
  obtain ⟨s₀, y₀⟩ := p
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, V × ℝ) ∞ (slid f c a r) :=
    (contMDiff_slid (a := a) hf hc.contMDiff).comp (contMDiff_const.prodMk contMDiff_id)
  have hsd := hs.mdifferentiableAt (by simp) (x := (s₀, y₀))
  -- near the point the lines belong to one end
  have hηy : ∀ᶠ y in 𝓝 y₀, η y = η y₀ := by
    filter_upwards [hη.continuousAt.eventually (Metric.ball_mem_nhds (η y₀) one_pos)] with y hy
    rw [Real.dist_eq, abs_lt] at hy
    rcases hη01 y with h1 | h1 <;> rcases hη01 y₀ with h2 | h2 <;> rw [h1, h2] at hy ⊢ <;> linarith
  have hline : ∀ s y, halfLineCoord s < a → η y = η y₀ →
      halfLineCoord s = η y₀ + (1 - 2 * η y₀) * (f (c (s, y))).2 := by
    intro s y hs hy
    have h3 := halfLineCoord_nonneg s
    rw [hh s y hs, hy]
    rcases hη01 y₀ with h2 | h2 <;> rw [h2]
    · rw [zero_sub, abs_neg, abs_of_nonneg h3]
      ring
    · rw [abs_of_nonneg (by linarith)]
      ring
  set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] V × ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, V × ℝ) (slid f c a r) (s₀, y₀) with hD
  have hDd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, V × ℝ) (slid f c a r) (s₀, y₀) D :=
    hsd.hasMFDerivAt
  -- the coordinate of the line is a function of the height
  have h1 : ∀ τ w, D (τ, w) = 0 → τ = 0 := by
    intro τ w h0
    have e1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ)
        (fun p : EuclideanHalfSpace 1 × N => halfLineCoord p.1) (s₀, y₀)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin m)))) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasMFDerivAt.comp s₀
        (ModelWithCorners.hasMFDerivAt (𝓡∂ 1))).comp (s₀, y₀) (hasMFDerivAt_fst (s₀, y₀))
    have e2 : HasFDerivAt (fun z : V × ℝ => η y₀ + (1 - 2 * η y₀) * z.2)
        ((1 - 2 * η y₀) • ContinuousLinearMap.snd ℝ V ℝ) (slid f c a r (s₀, y₀)) :=
      (hasFDerivAt_snd.const_mul _).const_add _
    have e3 := e2.hasMFDerivAt.comp (s₀, y₀) hDd
    have e4 : (fun p : EuclideanHalfSpace 1 × N => halfLineCoord p.1) =ᶠ[𝓝 (s₀, y₀)]
        (fun z : V × ℝ => η y₀ + (1 - 2 * η y₀) * z.2) ∘ slid f c a r := by
      have e5 : ∀ᶠ p : EuclideanHalfSpace 1 × N in 𝓝 (s₀, y₀), halfLineCoord p.1 < a :=
        (continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually (gt_mem_nhds hp)
      filter_upwards [e5, continuousAt_snd.eventually hηy] with p hp1 hp2
      exact hline p.1 p.2 hp1 hp2
    have e5 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ =>
      L (τ, w)) (hasMFDerivAt_unique e1 (e3.congr_of_eventuallyEq e4))
    have e6 : τ 0 = (1 - 2 * η y₀) * (D (τ, w)).2 := e5
    ext i
    rw [Subsingleton.elim i 0, e6, h0]
    simp
  -- on the slice the slid map is the map on another slice
  have h2 : ∀ w, D (0, w) = 0 → w = 0 := by
    intro w h0
    have hρ := slide_mem (a := a) (r := r) (halfLineCoord_nonneg s₀)
    set ρ := slide a r (halfLineCoord s₀) with hρe
    have hslice : ∀ s : EuclideanHalfSpace 1, HasMFDerivAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m))
        (fun y : N => (s, y)) y₀ (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1))
          (EuclideanSpace ℝ (Fin m))) := fun s =>
      (hasMFDerivAt_const (I := 𝓡 m) (I' := 𝓡∂ 1) s y₀).prodMk (hasMFDerivAt_id (I := 𝓡 m) y₀)
    have hcd := (hc (halfLineMk ρ, y₀)).mdifferentiableAt (by simp)
    have e1 := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp (halfLineMk ρ, y₀)
      hcd.hasMFDerivAt).comp y₀ (hslice (halfLineMk ρ))
    have e2 := hDd.comp y₀ (hslice s₀)
    have e3 : HasFDerivAt (fun z : V × ℝ => (z.1, |η y₀ - ρ|))
        ((ContinuousLinearMap.fst ℝ V ℝ).prod 0) (slid f c a r (s₀, y₀)) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)
    have e4 := e3.hasMFDerivAt.comp y₀ e2
    have e5 : (f ∘ c) ∘ (fun y : N => (halfLineMk ρ, y)) =ᶠ[𝓝 y₀]
        (fun z : V × ℝ => (z.1, |η y₀ - ρ|)) ∘ slid f c a r ∘ fun y : N => (s₀, y) := by
      filter_upwards [hηy] with y hy
      refine Prod.ext rfl ?_
      have h3 := hh (halfLineMk ρ) y
      rw [halfLineCoord_mk_of_nonneg hρ.1, hy] at h3
      exact h3 (hρ.2.trans_lt hp)
    have e6 := congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] V × ℝ => L w)
      (hasMFDerivAt_unique e1 (e4.congr_of_eventuallyEq e5))
    have e7 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, V × ℝ) f (c (halfLineMk ρ, y₀))
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk ρ, y₀) (0, w)) =
          ((D (0, w)).1, 0) := e6
    rw [h0] at e7
    have e8 := hd _ (e7.trans (map_zero _).symm)
    have e9 := ((hc (halfLineMk ρ, y₀)).mfderivToContinuousLinearEquiv (by simp)).injective
    have e10 := e9 (e8.trans (map_zero _).symm)
    exact congrArg Prod.snd e10
  refine (injective_iff_map_eq_zero D).2 ?_
  rintro ⟨τ, w⟩ h0
  obtain rfl := h1 τ w h0
  rw [h2 w h0]
  rfl

/-- **Straightening the ends.**  Let the boundary of a manifold which is immersed in `V × ℝ` consist
of two ends, at the heights `0` and `1`, with a collar `c` whose lines have speed one.  Then there
is an isotopy of the immersion which keeps all heights, does not move the boundary and ends at an
immersion which is a product near the two ends. -/
theorem exists_isotopy_straight_ends [T2Space F] [CompactSpace N]
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V × ℝ) ∞ f)
    (hi : Injective f) (hd : ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, V × ℝ) f x))
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c)
    (hη : Continuous η) (hη01 : ∀ y, η y = 0 ∨ η y = 1) (ha0 : 0 < a) (ha : a ≤ 1 / 3)
    (hh : ∀ s y, halfLineCoord s < a → (f (c (s, y))).2 = |η y - halfLineCoord s|)
    (hcov : ∀ x, (f x).2 < a ∨ 1 - a < (f x).2 → ∃ s y, halfLineCoord s < a ∧ c (s, y) = x) :
    ∃ H : ℝ → F → V × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, V × ℝ) ∞ (fun q : ℝ × F => H q.1 q.2) ∧
      (∀ r, Injective (H r) ∧ ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, V × ℝ) (H r) x)) ∧
      H 0 = f ∧ (∀ r x, (H r x).2 = (f x).2) ∧ (∀ r x, ∃ x', (H r x).1 = (f x').1) ∧
      (∀ r y, H r (c (halfLineMk 0, y)) = f (c (halfLineMk 0, y))) ∧
      ∀ s y, halfLineCoord s ≤ a / 3 →
        H 1 (c (s, y)) = ((f (c (halfLineMk 0, y))).1, |η y - halfLineCoord s|) := by
  classical
  set H : ℝ → F → V × ℝ := fun r x => if h : x ∈ range c then slid f c a r h.choose else f x with hH
  have hHc : ∀ r p, H r (c p) = slid f c a r p := fun r p => by
    have h : c p ∈ range c := ⟨p, rfl⟩
    simp only [hH, dif_pos h]
    rw [hci h.choose_spec]
  have hHf : ∀ r x, x ∉ c '' {p | halfLineCoord p.1 ≤ 2 * a / 3} → H r x = f x := fun r x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      have hp : 2 * a / 3 ≤ halfLineCoord p.1 := (not_le.1 fun h => hx ⟨p, h, rfl⟩).le
      rw [hHc, slid, slide_of_le ha0 hp, halfLineMk_coord]
    · simp only [hH, dif_neg h]
  have hH2 : ∀ r x, (H r x).2 = (f x).2 := fun r x => by
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [hHc, slid]
    · simp only [hH, dif_neg h]
  -- the part that moves is closed
  have hK : IsClosed (c '' {p | halfLineCoord p.1 ≤ 2 * a / 3}) := by
    have h1 : {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 ≤ 2 * a / 3} =
        (halfLineMk '' Icc 0 (2 * a / 3)) ×ˢ univ := by
      ext ⟨s, y⟩
      simp only [mem_prod, mem_univ, and_true]
      constructor
      · exact fun h => ⟨halfLineCoord s, ⟨halfLineCoord_nonneg s, h⟩, halfLineMk_coord s⟩
      · rintro ⟨t, ht, rfl⟩
        exact (halfLineCoord_mk_of_nonneg ht.1).trans_le ht.2
    rw [h1]
    exact (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
      hc.contMDiff.continuous).isClosed
  have hnear : ∀ x, x ∈ c '' {p | halfLineCoord p.1 < a} ∨
      ∀ᶠ x' in 𝓝 x, ∀ r, H r x' = f x' := fun x => by
    by_cases hx : x ∈ c '' {p | halfLineCoord p.1 ≤ 2 * a / 3}
    · obtain ⟨p, hp, rfl⟩ := hx
      exact .inl ⟨p, lt_of_le_of_lt (b := 2 * a / 3) hp (by linarith), rfl⟩
    · exact .inr (by filter_upwards [hK.isOpen_compl.mem_nhds hx] with x' hx' r using hHf r x' hx')
  have hloc : ∀ p, ∀ᶠ x in 𝓝 (c p), ∀ r, H r x = slid f c a r ((hc p).localInverse x) := fun p => by
    filter_upwards [(hc p).localInverse_eventuallyEq_right] with x hx r
    rw [← hHc]
    exact congrArg (H r) hx.symm
  refine ⟨H, fun q => ?_, fun r => ⟨fun x x' h => ?_, fun x => ?_⟩, ?_, hH2, fun r x => ?_,
    fun r y => ?_, fun s y hs => ?_⟩
  · -- smoothness
    obtain ⟨r₀, x₀⟩ := q
    rcases hnear x₀ with ⟨p, -, rfl⟩ | h
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 m))) ∞
          (fun q : ℝ × F => (q.1, (hc p).localInverse q.2)) (r₀, c p) :=
        contMDiffAt_fst.prodMk ((hc p).localInverse_contMDiffAt.comp (r₀, c p) contMDiffAt_snd)
      refine ((contMDiff_slid (a := a) hf hc.contMDiff).contMDiffAt.comp (r₀, c p)
        h1).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hloc p)] with q hq using hq q.1
    · refine (hf.contMDiffAt.comp (r₀, x₀) contMDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually h] with q hq using hq q.1
  · -- injectivity
    have h2 : (f x).2 = (f x').2 := by rw [← hH2 r, ← hH2 r, h]
    by_cases hx : (f x).2 < a ∨ 1 - a < (f x).2
    · obtain ⟨s', y', hs', rfl⟩ := hcov x' (h2 ▸ hx)
      obtain ⟨s, y, hs, rfl⟩ := hcov x hx
      rw [hh s y hs, hh s' y' hs'] at h2
      have h3 := halfLineCoord_nonneg s
      have h3' := halfLineCoord_nonneg s'
      have h4 : η y = η y' ∧ halfLineCoord s = halfLineCoord s' := by
        have e0 : |0 - halfLineCoord s| = halfLineCoord s := by
          rw [zero_sub, abs_neg, abs_of_nonneg h3]
        have e0' : |0 - halfLineCoord s'| = halfLineCoord s' := by
          rw [zero_sub, abs_neg, abs_of_nonneg h3']
        have e1 : |1 - halfLineCoord s| = 1 - halfLineCoord s := abs_of_nonneg (by linarith)
        have e1' : |1 - halfLineCoord s'| = 1 - halfLineCoord s' := abs_of_nonneg (by linarith)
        rcases hη01 y with e | e <;> rcases hη01 y' with e' | e' <;> rw [e, e'] at h2 ⊢
        · exact ⟨rfl, e0 ▸ e0' ▸ h2⟩
        · rw [e0, e1'] at h2
          linarith
        · rw [e1, e0'] at h2
          linarith
        · rw [e1, e1'] at h2
          exact ⟨rfl, by linarith⟩
      obtain rfl := halfLine_ext h4.2
      rw [hHc, hHc] at h
      have h5 := slide_mem (a := a) (r := r) h3
      have h6 : ∀ z, (f (c (halfLineMk (slide a r (halfLineCoord s)), z))).2 =
          |η z - slide a r (halfLineCoord s)| := fun z => by
        rw [hh _ _ (by rw [halfLineCoord_mk_of_nonneg h5.1]; exact h5.2.trans_lt hs),
          halfLineCoord_mk_of_nonneg h5.1]
      have h7 := hci (hi (Prod.ext (congrArg Prod.fst h :) (by rw [h6, h6, h4.1])))
      obtain rfl : y = y' := congrArg Prod.snd h7
      rfl
    · have h3 : ∀ z, (f z).2 = (f x).2 → H r z = f z := fun z hz => by
        refine hHf r z ?_
        rintro ⟨⟨s, y⟩, hs, rfl⟩
        have hs' : halfLineCoord s < a := lt_of_le_of_lt (b := 2 * a / 3) hs (by linarith)
        rw [← hz, hh s y hs'] at hx
        have h4 := halfLineCoord_nonneg s
        refine hx ?_
        rcases hη01 y with e | e <;> rw [e]
        · rw [zero_sub, abs_neg, abs_of_nonneg h4]
          exact .inl hs'
        · rw [abs_of_nonneg (by linarith)]
          exact .inr (by linarith)
      rw [h3 x rfl, h3 x' h2.symm] at h
      exact hi h
  · -- the differential
    rcases hnear x with ⟨p, hp, rfl⟩ | h
    · have h1 : H r =ᶠ[𝓝 (c p)] slid f c a r ∘ (hc p).localInverse :=
        (hloc p).mono fun x' hx' => hx' r
      have h2 : (hc p).localInverse (c p) = p :=
        (hc p).localInverse_left_inv (hc p).localInverse_mem_target
      have h3 : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, V × ℝ) ∞ (slid f c a r) :=
        (contMDiff_slid (a := a) hf hc.contMDiff).comp (contMDiff_const.prodMk contMDiff_id)
      have h4 := (hc p).localInverse_isLocalDiffeomorphAt
      rw [h1.mfderiv_eq, mfderiv_comp (c p) (h3.mdifferentiableAt (by simp))
        (h4.mdifferentiableAt (by simp)), h2]
      exact (injective_mfderiv_slid hf hd hc hη hη01 ha hh r hp).comp
        (h4.mfderivToContinuousLinearEquiv (by simp)).injective
    · have h1 : H r =ᶠ[𝓝 x] f := h.mono fun x' hx' => hx' r
      rw [h1.mfderiv_eq]
      exact hd x
  · funext x
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [hHc, slid, slide_zero, halfLineMk_coord]
    · simp only [hH, dif_neg h]
  · by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      exact ⟨_, by rw [hHc, slid]⟩
    · exact ⟨x, by simp only [hH, dif_neg h]⟩
  · have h1 := slide_mem (a := a) (r := r) le_rfl
    rw [Icc_self, mem_singleton_iff] at h1
    rw [hHc, slid, halfLineCoord_mk_of_nonneg le_rfl, h1]
  · rw [hHc, slid, slide_one ha0 hs, hh s y (by linarith)]

end Manifold
