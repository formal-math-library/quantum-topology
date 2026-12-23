/-
The strip swap in a cut system: from general position to the hypotheses of the swap.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SwapGlue
import Canon.Lemmas.Skein.FiniteGeneration.EdgeStrip
import Canon.Lemmas.Skein.FiniteGeneration.StripChart
import Canon.Lemmas.Skein.FiniteGeneration.GermReparam

/-!
# From general position to the hypotheses of the strip swap

Let `K` be a closed core curve of the thickened surface `F × ℝ` in general position with respect
to a cut system of `F`, with shadow without crossings, which crosses an edge at two different
points in the same direction.  This file puts the curve and the surface in the normal form in
which the strip swap is performed (`Skein.StripSwap.Strip`): the curve is run through by a new
parameter and the plane chart around the edge is replaced by a chart of `F` in which the two
strands of the shadow through the two points are the lines `x = 0` and `x = 1`, run through
upwards at unit speed, and the edge is the axis `t = 0`.

## Main results

* `Skein.Fibred.crossingSet_comp_reparam_subset`: a change of parameter creates no crossings.
* `Skein.StripSwap.exists_strip_of_graphs`: the normal form for a curve whose shadow runs, in a
  plane chart, along two graphs over the second coordinate.
* `Skein.CutSystem.IsGood.exists_swapStrip`: the normal form for a curve in general position
  which crosses an edge of a cut system twice in the same direction; the rectangle of the swap
  meets the edges only in its axis and contains no end point of an edge.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.Fibred

/-- The crossings of the shadows of a system of curves run through by a change of parameter which
is injective and commutes with the shift by a period are crossings of the shadows of the
system. -/
theorem crossingSet_comp_reparam_subset {M F : Type*} (p : M → F) {n : ℕ} (c : Fin n → ℝ → M)
    {θ : ℝ → ℝ} (h1 : ∀ r, θ (r + 1) = θ r + 1) (hinj : Injective θ) :
    crossingSet p (fun i r => c i (θ r)) ⊆ crossingSet p c := by
  rintro y ⟨i, j, s, s', hs, hs', hne⟩
  refine ⟨i, j, θ s, θ s', hs, hs', fun ⟨hij, k, hk⟩ => hne ⟨hij, k, hinj ?_⟩⟩
  rw [hk, apply_add_intCast_of_apply_add_one h1, mul_one]

end Skein.Fibred

namespace Skein.StripSwap

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The hypotheses of the strip swap, for a chart whose inverse is given by a map `P` of the
plane: the two strands are the lines `x = 0` and `x = 1` of `P`, and between them the shadow of
the curve lies on the graphs. -/
theorem strip_of_symm_eq {o : Manifold.Orientation I F} {K' : ℝ → F × ℝ}
    (hcore : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => K'))
    (hreg : IsRegularOver (thickenedOrientation o) Prod.fst (fun _ : Fin 1 => K') univ)
    (hsimple : crossingSet Prod.fst (fun _ : Fin 1 => K') = ∅)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (hchart : IsFibreChart (thickenedOrientation o) Prod.fst e (thick e))
    {P : ℝ × ℝ → F} (hP : ∀ v, e.symm v = P (v 0, v 1)) {d' : ℝ} (hd' : 0 < d') {sa sb : ℝ}
    (hsb : sa + 4 * d' < sb) (hsa : sb + 4 * d' < sa + 1)
    (ha : ∀ t, |t| < 2 * d' → (K' (sa + t)).1 = P (0, t))
    (hb : ∀ t, |t| < 2 * d' → (K' (sb + t)).1 = P (1, t))
    {m : ℕ} {h' : Fin m → ℝ → ℝ}
    (hmid : ∀ s ξ t, |t| < 2 * d' → 0 < ξ → ξ < 1 → (K' s).1 = P (ξ, t) → ∃ r, ξ = h' r t)
    (hsm : ∀ r t, |t| < 2 * d' → ContDiffAt ℝ 1 (h' r) t)
    (hmem : ∀ r t, |t| < 2 * d' → 0 < h' r t ∧ h' r t < 1)
    (hdisj : ∀ r r' t, |t| < 2 * d' → h' r t = h' r' t → r = r') :
    Strip (thickenedOrientation o) K' e d' h' sa sb :=
  ⟨hcore, hreg, hsimple, hchart, hd', hsb, hsa, fun t ht => by rw [ha t ht, hP]; simp,
    fun t ht => by rw [hb t ht, hP]; simp,
    fun s ξ t ht h0 h1 hs => hmid s ξ t ht h0 h1 (by rw [hs, hP]; simp), hsm, hmem, hdisj⟩

/-- **From two strands over graphs to the hypotheses of the strip swap.**  Let `K` be a closed
core curve with regular shadow without crossings, and let `ε` be a plane chart in which, over
the heights `|t| < d`, the shadow of `K` runs along the graphs `x = g₁ t` and `x = g₂ t`, at the
parameters `ρ₁ t` and `ρ₂ t`, with `g₁ < g₂`, and between them only along the pairwise disjoint
graphs `x = h r t`.  Let `σ` have the sign of the derivatives of `ρ₁` and `ρ₂` at `0`, so that
both strands run in the direction of `σ t`.  Then there are a curve `K'` with the same points as
`K` and a chart `e` of the surface for which the hypotheses of the strip swap hold.  On the
domain of `e` the second coordinate of `ε` is `σ` times the second coordinate of `e`, and the
rectangle `0 ≤ x ≤ 1`, `|t| ≤ d'` of `e` lies in the closed region between the two graphs. -/
theorem exists_strip_of_graphs [T2Space F] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) {K : Fin 1 → ℝ → F × ℝ}
    (hK : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) K)
    (hreg : IsRegularOver (thickenedOrientation o) Prod.fst K univ)
    (hcr : crossingSet Prod.fst K = ∅) {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) {d : ℝ}
    (hd : 0 < d) {ρ₁ ρ₂ g₁ g₂ : ℝ → ℝ} {m : ℕ} {h : Fin m → ℝ → ℝ} (hρ₁ : ContDiff ℝ ∞ ρ₁)
    (hρ₂ : ContDiff ℝ ∞ ρ₂) (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂)
    (hh : ∀ r, ContDiff ℝ ∞ (h r)) (h12 : ¬ ∃ k : ℤ, ρ₂ 0 = ρ₁ 0 + k)
    (hK₁ : ∀ t, |t| < d → (K 0 (ρ₁ t)).1 = ε (g₁ t, t))
    (hK₂ : ∀ t, |t| < d → (K 0 (ρ₂ t)).1 = ε (g₂ t, t)) {σ : ℝ}
    (hσ₁ : 0 < σ * deriv ρ₁ 0) (hσ₂ : 0 < σ * deriv ρ₂ 0) (hlt : ∀ t, |t| < d → g₁ t < g₂ t)
    (hmem : ∀ r t, |t| < d → g₁ t < h r t ∧ h r t < g₂ t)
    (hdisj : ∀ r r', r ≠ r' → ∀ t, |t| < d → h r t ≠ h r' t)
    (hex : ∀ s u t, |t| < d → g₁ t < u → u < g₂ t → (K 0 s).1 = ε (u, t) → ∃ r, u = h r t) :
    ∃ (K' : ℝ → F × ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d' : ℝ)
      (h' : Fin m → ℝ → ℝ) (sa sb : ℝ),
      Strip (thickenedOrientation o) K' e d' h' sa sb ∧ range K' = range (K 0) ∧
      (∀ z ∈ e.source, (planeCoord ε z).2 = σ * e z 1) ∧
      ∀ ξ t, 0 ≤ ξ → ξ ≤ 1 → |t| ≤ d' → |σ * t| < d ∧
        ∃ u, g₁ (σ * t) ≤ u ∧ u ≤ g₂ (σ * t) ∧ e.symm !₂[ξ, t] = ε (u, σ * t) := by
  have hσ : σ ≠ 0 := fun h0 => by simp [h0] at hσ₁
  have hσabs : 0 < |σ| := abs_pos.2 hσ
  -- the second parameter, moved into the period after the first
  set k : ℤ := -⌊ρ₂ 0 - ρ₁ 0⌋ with hk
  have hfr : 0 < Int.fract (ρ₂ 0 - ρ₁ 0) := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => h12 ⟨⌊ρ₂ 0 - ρ₁ 0⌋, ?_⟩
    have := Int.fract_add_floor (ρ₂ 0 - ρ₁ 0)
    linarith
  have hs12 : ρ₁ 0 < ρ₂ 0 + k := by
    have := Int.self_sub_floor (ρ₂ 0 - ρ₁ 0)
    rw [hk]
    push_cast
    linarith
  have hs21 : ρ₂ 0 + k < ρ₁ 0 + 1 := by
    have := Int.fract_lt_one (ρ₂ 0 - ρ₁ 0)
    have := Int.self_sub_floor (ρ₂ 0 - ρ₁ 0)
    rw [hk]
    push_cast
    linarith
  -- the clamp of the heights
  obtain ⟨κ₀, hκ₀sm, hκ₀id, hκ₀lt⟩ := exists_contDiff_stripClamp (η := 1) one_pos
  have hd2 : 0 < d / 2 := by linarith
  set κ : ℝ → ℝ := fun y => d / 2 * κ₀ (y / (d / 2)) with hκdef
  have hκsm : ContDiff ℝ ∞ κ := contDiff_const.mul (hκ₀sm.comp (contDiff_id.div_const _))
  have hκid : ∀ y, |y| ≤ d / 2 → κ y = y := by
    intro y hy
    have h1 : |y / (d / 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hd2]
      exact (div_le_one hd2).2 hy
    simp only [hκdef]
    rw [hκ₀id _ h1, mul_div_cancel₀ _ hd2.ne']
  have hκlt : ∀ y, |κ y| < d := by
    intro y
    simp only [hκdef]
    rw [abs_mul, abs_of_pos hd2]
    have h1 := hκ₀lt (y / (d / 2))
    nlinarith
  -- the two graphs, extended to all heights
  set A : ℝ → ℝ := fun t => g₁ (κ (σ * t)) with hAdef
  set B : ℝ → ℝ := fun t => g₂ (κ (σ * t)) with hBdef
  have hlin : ContDiff ℝ ∞ fun t : ℝ => κ (σ * t) := hκsm.comp (contDiff_const.mul contDiff_id)
  have hA : ContDiff ℝ ∞ A := hg₁.comp hlin
  have hB : ContDiff ℝ ∞ B := hg₂.comp hlin
  have hAB : ∀ t, A t < B t := fun t => hlt _ (hκlt _)
  have hpos : ∀ t, 0 < B t - A t := fun t => sub_pos.2 (hAB t)
  -- the germs of the change of parameter at the two strands
  set φ₁ : ℝ → ℝ := fun t => ρ₁ (σ * t) with hφ₁def
  set φ₂ : ℝ → ℝ := fun t => ρ₂ (σ * t) + k with hφ₂def
  have hφ₁ : ContDiff ℝ ∞ φ₁ := hρ₁.comp (contDiff_const.mul contDiff_id)
  have hφ₂ : ContDiff ℝ ∞ φ₂ := (hρ₂.comp (contDiff_const.mul contDiff_id)).add contDiff_const
  have hφ₁0 : φ₁ 0 = ρ₁ 0 := by simp only [hφ₁def, mul_zero]
  have hφ₂0 : φ₂ 0 = ρ₂ 0 + k := by simp only [hφ₂def, mul_zero]
  have hmul : HasDerivAt (fun t : ℝ => σ * t) σ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul σ
  have hdφ₁ : deriv φ₁ 0 = deriv ρ₁ 0 * σ := by
    have h1 : HasDerivAt ρ₁ (deriv ρ₁ 0) (σ * 0) := by
      rw [mul_zero]
      exact (hρ₁.differentiable (by simp) 0).hasDerivAt
    exact (h1.comp 0 hmul).deriv
  have hdφ₂ : deriv φ₂ 0 = deriv ρ₂ 0 * σ := by
    have h1 : HasDerivAt ρ₂ (deriv ρ₂ 0) (σ * 0) := by
      rw [mul_zero]
      exact (hρ₂.differentiable (by simp) 0).hasDerivAt
    exact ((h1.comp 0 hmul).add_const (k : ℝ)).deriv
  obtain ⟨δ, hδ0, hδ8, θ, hθ, hθ1, hθpos, hθa, hθb⟩ := exists_reparam_of_germs hφ₁ hφ₂
    (by rw [hφ₁0, hφ₂0]; exact hs12) (by rw [hφ₁0, hφ₂0]; exact hs21)
    (by rw [hdφ₁, mul_comm]; exact hσ₁) (by rw [hdφ₂, mul_comm]; exact hσ₂)
  -- the curve in the new parameter
  have hθinj : Injective θ := (strictMono_of_deriv_pos hθpos).injective
  have hθsurj : Surjective θ := surjective_of_add_one hθ.continuous hθ1
  set K' : ℝ → F × ℝ := fun r => K 0 (θ r) with hK'
  have hfun : (fun (i : Fin 1) (r : ℝ) => K i (θ r)) = fun _ : Fin 1 => K' := by
    funext i r
    rw [Subsingleton.elim i 0]
  have hcore : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => K') := by
    rw [← hfun]
    exact hK.comp_reparam (ρ := fun _ => θ) (fun _ => hθ) (fun _ => hθ1) (fun _ => hθpos)
  have hreg' : IsRegularOver (thickenedOrientation o) Prod.fst (fun _ : Fin 1 => K') univ := by
    rw [← hfun]
    exact IsRegularOver.comp_reparam hK hreg (ρ := fun _ => θ) (fun _ => hθ) (fun _ => hθ1)
      (fun _ => hθpos)
  have hsimple : crossingSet Prod.fst (fun _ : Fin 1 => K') = ∅ := by
    rw [← hfun]
    exact subset_empty_iff.1 (hcr ▸ crossingSet_comp_reparam_subset _ K hθ1 hθinj)
  have hrange : range K' = range (K 0) := hθsurj.range_comp (K 0)
  -- the height of the rectangle
  set d' : ℝ := min (δ / 2) (d / (4 * |σ|)) with hd'def
  have hd' : 0 < d' := lt_min (by linarith) (div_pos hd (by positivity))
  have hd'δ : 2 * d' ≤ δ := by
    have := min_le_left (δ / 2) (d / (4 * |σ|))
    linarith
  have hd'σ : ∀ t, |t| < 2 * d' → |σ * t| ≤ d / 2 := by
    intro t ht
    have h1 : d' ≤ d / (4 * |σ|) := min_le_right _ _
    have h2 : d' * (4 * |σ|) ≤ d := (le_div_iff₀ (by positivity)).1 h1
    rw [abs_mul]
    nlinarith [abs_nonneg t]
  have hκσ : ∀ t, |t| < 2 * d' → κ (σ * t) = σ * t := fun t ht => hκid _ (hd'σ t ht)
  have hσd : ∀ t, |t| < 2 * d' → |σ * t| < d := fun t ht => by
    have := hd'σ t ht
    linarith
  -- the straightened chart and the strands
  set P : ℝ × ℝ → F := fun p => ε (A p.2 + p.1 * (B p.2 - A p.2), σ * p.2) with hPdef
  have hPval : ∀ u t, |t| < 2 * d' →
      P (u, t) = ε (g₁ (σ * t) + u * (g₂ (σ * t) - g₁ (σ * t)), σ * t) := by
    intro u t ht
    simp only [hPdef, hAdef, hBdef]
    rw [hκσ t ht]
  have hstr₁ : ∀ t, |t| < 2 * d' → (K' t).1 = P (0, t) := by
    intro t ht
    rw [hPval 0 t ht, zero_mul, add_zero]
    change (K 0 (θ t)).1 = _
    rw [hθa t (ht.trans_le hd'δ)]
    exact hK₁ _ (hσd t ht)
  have hstr₂ : ∀ t, |t| < 2 * d' → (K' (1 / 2 + t)).1 = P (1, t) := by
    intro t ht
    rw [hPval 1 t ht, one_mul, add_sub_cancel]
    change (K 0 (θ (1 / 2 + t))).1 = _
    rw [hθb t (ht.trans_le hd'δ)]
    change (K 0 (ρ₂ (σ * t) + k)).1 = _
    rw [hK.apply_add_intCast]
    exact hK₂ _ (hσd t ht)
  -- the graphs between the strands
  set q : Fin m → ℝ → ℝ := fun r t => (h r (κ (σ * t)) - A t) / (B t - A t) with hq
  have hmid : ∀ s ξ t, |t| < 2 * d' → 0 < ξ → ξ < 1 → (K' s).1 = P (ξ, t) →
      ∃ r, ξ = q r t := by
    intro s ξ t ht h0 h1 hs
    rw [hPval ξ t ht] at hs
    have hp : 0 < g₂ (σ * t) - g₁ (σ * t) := sub_pos.2 (hlt _ (hσd t ht))
    obtain ⟨r, hr⟩ := hex (θ s) _ (σ * t) (hσd t ht) (by nlinarith) (by nlinarith) hs
    refine ⟨r, ?_⟩
    simp only [hq, hAdef, hBdef]
    rw [hκσ t ht, ← hr, add_sub_cancel_left, mul_div_assoc, div_self hp.ne', mul_one]
  have hqsm : ∀ r t, ContDiffAt ℝ 1 (q r) t := fun r t => by
    have h1 : ContDiff ℝ ∞ (q r) :=
      (((hh r).comp hlin).sub hA).div (hB.sub hA) fun t => (hpos t).ne'
    exact (h1.of_le (by simp)).contDiffAt
  have hqmem : ∀ r t, 0 < q r t ∧ q r t < 1 := fun r t => by
    have h1 := hmem r (κ (σ * t)) (hκlt _)
    exact ⟨div_pos (sub_pos.2 h1.1) (hpos t), (div_lt_one (hpos t)).2 (by
      simp only [hAdef, hBdef]
      linarith [h1.2])⟩
  have hqdisj : ∀ r r' t, q r t = q r' t → r = r' := by
    intro r r' t hrr
    by_contra hne
    refine hdisj r r' hne (κ (σ * t)) (hκlt _) ?_
    have h1 := (div_left_inj' (hpos t).ne').1 hrr
    linarith
  -- the chart of the surface
  obtain ⟨e, hfib, hcase⟩ := hε.exists_isFibreChart_between hE o hA hB hAB hσ
  have hsnd : (∀ v, ∃ u, e.symm v = ε (u, σ * v 1)) →
      ∀ z ∈ e.source, (planeCoord ε z).2 = σ * e z 1 := by
    intro hform z hz
    obtain ⟨u, hu⟩ := hform (e z)
    rw [e.left_inv hz] at hu
    have h1 := congrArg (fun x => (planeCoord ε x).2) hu
    simp only [hε.planeCoord_apply] at h1
    exact h1
  have h2d' : ∀ t, |t| ≤ d' → |t| < 2 * d' := fun t ht => by linarith
  rcases hcase with hA' | hB'
  · have hAP : ∀ v, e.symm v = P (v 0, v 1) := hA'
    refine ⟨K', e, d', q, 0, 1 / 2, ?_, hrange, hsnd fun v => ⟨_, hA' v⟩,
      fun ξ t h0 h1 ht => ⟨hσd t (h2d' t ht),
        g₁ (σ * t) + ξ * (g₂ (σ * t) - g₁ (σ * t)), ?_, ?_, ?_⟩⟩
    · refine strip_of_symm_eq hcore hreg' hsimple hfib hAP hd' (by linarith) (by linarith)
        (fun t ht => ?_) hstr₂ hmid (fun r t _ => hqsm r t) (fun r t _ => hqmem r t)
        (fun r r' t _ => hqdisj r r' t)
      rw [zero_add]
      exact hstr₁ t ht
    · nlinarith [sub_pos.2 (hlt _ (hσd t (h2d' t ht)))]
    · nlinarith [sub_pos.2 (hlt _ (hσd t (h2d' t ht)))]
    · rw [hAP, ← hPval ξ t (h2d' t ht)]
      simp
  · set P' : ℝ × ℝ → F := fun p => P (1 - p.1, p.2) with hP'
    have hBP : ∀ v, e.symm v = P' (v 0, v 1) := by
      intro v
      rw [hB']
      simp only [hP', hPdef]
      congr 2
      ring
    refine ⟨K', e, d', fun r t => 1 - q r t, 1 / 2, 1, ?_, hrange, hsnd fun v => ⟨_, hB' v⟩,
      fun ξ t h0 h1 ht => ⟨hσd t (h2d' t ht),
        g₁ (σ * t) + (1 - ξ) * (g₂ (σ * t) - g₁ (σ * t)), ?_, ?_, ?_⟩⟩
    · refine strip_of_symm_eq (P := P') hcore hreg' hsimple hfib hBP hd' (by linarith)
        (by linarith) (fun t ht => ?_) (fun t ht => ?_) (fun s ξ t ht h0 h1 hs => ?_)
        (fun r t _ => contDiffAt_const.sub (hqsm r t))
        (fun r t _ => ⟨by linarith [(hqmem r t).2], by linarith [(hqmem r t).1]⟩)
        (fun r r' t _ hrr => hqdisj r r' t (by linarith))
      · simp only [hP', sub_zero]
        exact hstr₂ t ht
      · simp only [hP', sub_self]
        rw [← hstr₁ t ht]
        change (K 0 (θ (1 + t))).1 = (K 0 (θ t)).1
        rw [add_comm 1 t, hθ1, hK.2.1]
      · obtain ⟨r, hr⟩ := hmid s (1 - ξ) t ht (by linarith) (by linarith) hs
        exact ⟨r, by linarith⟩
    · nlinarith [sub_pos.2 (hlt _ (hσd t (h2d' t ht)))]
    · nlinarith [sub_pos.2 (hlt _ (hσd t (h2d' t ht)))]
    · rw [hBP]
      simp only [hP']
      rw [← hPval (1 - ξ) t (h2d' t ht)]
      simp

end Skein.StripSwap

namespace Skein.CutSystem

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [FiniteDimensional ℝ E] [IsManifold I ∞ F] {cs : CutSystem I F} {o : Manifold.Orientation I F}

/-- The normal form of the strip swap for a curve in general position which crosses an edge twice
in the same direction, when the first point lies before the second on the edge. -/
theorem IsGood.exists_swapStrip_of_lt [T2Space F] (hE : Module.finrank ℝ E = 2)
    {K : Fin 1 → ℝ → F × ℝ} (hK : cs.IsGood o K) (hcr : crossingSet Prod.fst K = ∅)
    {a : cs.Edge} {s₁ s₂ : ℝ} (h12 : ¬ ∃ k : ℤ, s₂ = s₁ + k)
    (h₁ : (K 0 s₁).1 ∈ cs.edgeSet a) (h₂ : (K 0 s₂).1 ∈ cs.edgeSet a)
    (hdir : 0 < deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₁ *
      deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₂)
    (hlt : (planeCoord (cs.edge a) (K 0 s₁).1).1 < (planeCoord (cs.edge a) (K 0 s₂).1).1) :
    ∃ (K' : ℝ → F × ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (m : ℕ)
      (h : Fin m → ℝ → ℝ) (sa sb σ : ℝ),
      StripSwap.Strip (thickenedOrientation o) K' e d h sa sb ∧ range K' = range (K 0) ∧
      cs.graph ∩ StripSwap.rect e d ⊆ e.symm '' {v | v 1 = 0} ∧
      e.symm !₂[0, 0] ∈ cs.graph ∧ e.symm !₂[1, 0] ∈ cs.graph ∧
      (∀ a', a' ≠ a → Disjoint (cs.edgeSet a') (StripSwap.rect e d)) ∧
      (∀ a', ∀ x ∈ edgeEnds (cs.ray a'), cs.edge a' (x, 0) ∉ StripSwap.rect e d) ∧
      σ ≠ 0 ∧ ∀ y ∈ e.source, (planeCoord (cs.edge a) y).2 = σ * e y 1 := by
  obtain ⟨d, ρ₁, ρ₂, g₁, g₂, m, h, hd, hρ₁, hρ₂, hg₁, hg₂, hh, hρ₁0, hρ₂0, hρ₁d, hρ₂d, hS₁, hS₂,
    hlt', hmid, hdis, hex, hO, hA, hE'⟩ := hK.exists_strip_graphs_of_lt hE hcr h₁ h₂ hlt
  set D₁ : ℝ := deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₁ with hD₁
  set D₂ : ℝ := deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₂ with hD₂
  have hD₁0 : D₁ ≠ 0 := fun h0 => by simp [h0] at hdir
  have hD₂0 : D₂ ≠ 0 := fun h0 => by simp [h0] at hdir
  have hσ₁ : 0 < D₁ * deriv ρ₁ 0 := by
    rw [hρ₁d, mul_inv_cancel₀ hD₁0]
    exact one_pos
  have hσ₂ : 0 < D₁ * deriv ρ₂ 0 := by
    rw [hρ₂d]
    have h3 : D₁ * D₂⁻¹ = D₁ * D₂ * (D₂⁻¹) ^ 2 := by
      field_simp
    rw [h3]
    exact mul_pos hdir (by positivity)
  obtain ⟨K', e, d', h', sa, sb, hStrip, hrange, hcoord, hrect⟩ :=
    StripSwap.exists_strip_of_graphs hE o hK.isCoreSystem hK.isRegularOver hcr
      (cs.isPlaneChart_edge a) hd hρ₁ hρ₂ hg₁ hg₂ hh (by rw [hρ₁0, hρ₂0]; exact h12)
      (fun t ht => (hS₁ t ht).1) (fun t ht => (hS₂ t ht).1) hσ₁ hσ₂ hlt' hmid hdis
      (fun s u t ht hu1 hu2 hs => by
        rcases hex s u t ht hu1.le hu2.le hs with ⟨h3, -⟩ | ⟨h3, -⟩ | h3
        · exact absurd h3 hu1.ne'
        · exact absurd h3 hu2.ne
        · exact h3)
  -- the points of the rectangle, in the plane chart around the edge
  have hpt : ∀ z ∈ StripSwap.rect e d', ∃ (v : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      z = e.symm v ∧ |D₁ * v 1| < d ∧ g₁ (D₁ * v 1) ≤ u ∧ u ≤ g₂ (D₁ * v 1) ∧
        z = cs.edge a (u, D₁ * v 1) := by
    rintro z ⟨v, ⟨hv0, hv1, hv2⟩, rfl⟩
    obtain ⟨h3, u, hu1, hu2, hu⟩ := hrect (v 0) (v 1) hv0 hv1 hv2
    have hv : (!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2)) = v := by
      ext i
      fin_cases i <;> simp
    rw [hv] at hu
    exact ⟨v, u, rfl, h3, hu1, hu2, hu⟩
  have hpt0 : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 → e.symm !₂[ξ, 0] ∈ cs.graph := by
    intro ξ h0 h1
    obtain ⟨h3, u, hu1, hu2, hu⟩ := hrect ξ 0 h0 h1 (by simpa using hStrip.pos.le)
    rw [hu]
    exact cs.edgeSet_subset_graph a ((hA u _ h3 hu1 hu2).2 (mul_zero _))
  refine ⟨K', e, d', m, h', sa, sb, D₁, hStrip, hrange, ?_, hpt0 0 le_rfl zero_le_one,
    hpt0 1 zero_le_one le_rfl, fun a' ha' => ?_, fun a' x hx hmem => ?_, hD₁0, hcoord⟩
  · rintro z ⟨hg, hz⟩
    obtain ⟨v, u, rfl, h3, hu1, hu2, hu⟩ := hpt z hz
    obtain ⟨a', ha'⟩ := cs.mem_graph_iff.1 hg
    have haa : a' = a := by
      by_contra hne
      exact hO u _ h3 hu1 hu2 a' hne (hu ▸ ha')
    subst haa
    have h4 : D₁ * v 1 = 0 := (hA u _ h3 hu1 hu2).1 (hu ▸ ha')
    exact ⟨v, (mul_eq_zero.1 h4).resolve_left hD₁0, rfl⟩
  · refine disjoint_left.2 fun z hz hr => ?_
    obtain ⟨v, u, rfl, h3, hu1, hu2, hu⟩ := hpt z hr
    exact hO u _ h3 hu1 hu2 a' ha' (hu ▸ hz)
  · obtain ⟨v, u, hzv, h3, hu1, hu2, hu⟩ := hpt _ hmem
    exact hE' u _ h3 hu1 hu2 a' x hx hu

/-- **The normal form of the strip swap in a cut system.**  Let `K` be a closed core curve of
the thickened surface in general position with respect to a cut system, with shadow without
crossings, which crosses the edge `a` at two different points in the same direction.  Then
there are a curve `K'` with the same points as `K` and a chart `e` of the surface for which the
hypotheses of the strip swap hold, such that the rectangle of the swap meets the edges of the
cut system only in the axis `t = 0` of `e`, where it meets the edge `a` alone, the two strands
cross the axis on the edges, the rectangle contains no end point of an edge, and on the domain
of `e` the second coordinate of the plane chart around `a` is a nonzero multiple of the second
coordinate of `e`. -/
theorem IsGood.exists_swapStrip [T2Space F] (hE : Module.finrank ℝ E = 2)
    {K : Fin 1 → ℝ → F × ℝ} (hK : cs.IsGood o K) (hcr : crossingSet Prod.fst K = ∅)
    {a : cs.Edge} {s₁ s₂ : ℝ} (h12 : ¬ ∃ k : ℤ, s₂ = s₁ + k)
    (h₁ : (K 0 s₁).1 ∈ cs.edgeSet a) (h₂ : (K 0 s₂).1 ∈ cs.edgeSet a)
    (hdir : 0 < deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₁ *
      deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₂) :
    ∃ (K' : ℝ → F × ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (m : ℕ)
      (h : Fin m → ℝ → ℝ) (sa sb σ : ℝ),
      StripSwap.Strip (thickenedOrientation o) K' e d h sa sb ∧ range K' = range (K 0) ∧
      cs.graph ∩ StripSwap.rect e d ⊆ e.symm '' {v | v 1 = 0} ∧
      e.symm !₂[0, 0] ∈ cs.graph ∧ e.symm !₂[1, 0] ∈ cs.graph ∧
      (∀ a', a' ≠ a → Disjoint (cs.edgeSet a') (StripSwap.rect e d)) ∧
      (∀ a', ∀ x ∈ edgeEnds (cs.ray a'), cs.edge a' (x, 0) ∉ StripSwap.rect e d) ∧
      σ ≠ 0 ∧ ∀ y ∈ e.source, (planeCoord (cs.edge a) y).2 = σ * e y 1 := by
  rcases lt_or_gt_of_ne (planeCoord_fst_ne hcr h12 h₁ h₂) with hlt | hgt
  · exact hK.exists_swapStrip_of_lt hE hcr h12 h₁ h₂ hdir hlt
  · refine hK.exists_swapStrip_of_lt hE hcr (fun ⟨k, hk⟩ => h12 ⟨-k, ?_⟩) h₂ h₁
      (by rw [mul_comm]; exact hdir) hgt
    push_cast
    linarith

end Skein.CutSystem
