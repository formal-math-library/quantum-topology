/-
The strip swap: its hypotheses and the form of its result.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SwapPieces

/-!
# The strip swap: hypotheses and result

The strip swap cuts a simple closed core curve `K` of a thickened surface `F × ℝ`, whose shadow
crosses a strip of a chart of `F` twice in the same direction, into two closed curves and a
third system of curves, each of which meets the middle line of the strip in fewer points.  This
file fixes the two interfaces of the construction.

## Main definitions

* `Skein.StripSwap.Strip`: the hypotheses of the strip swap, without the constants of the
  construction: in the chart `e` the shadow of `K` crosses the strip `|t| < 2 d` along the lines
  `x = 0` and `x = 1`, both upwards, and between them along finitely many disjoint graphs.
* `Skein.StripSwap.rect`: the rectangle `0 ≤ x ≤ 1`, `|t| ≤ d` of the chart.
* `Skein.StripSwap.IsSwapOf`: what is kept of a system of curves produced by the swap: off the
  rectangle it runs along `K`, it crosses the middle line `t = 0` of the rectangle transversally,
  its crossings lie in the rectangle off the middle line, and it has fewer points than `K` over
  any set which meets the rectangle in the middle line only and contains the two points in which
  the two strands cross it.

## Main results

* `Skein.StripSwap.exists_profile`: the constants of the construction exist.
* `Skein.StripSwap.Strip.exists_setup`: the hypotheses of the strip swap give those of the
  construction (`Skein.StripSwap.Setup`).
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripSwap

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The rectangle `0 ≤ x ≤ 1`, `|t| ≤ d` of the chart `e`, as a subset of the surface. -/
def rect (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d : ℝ) : Set F :=
  e.symm '' {v | 0 ≤ v 0 ∧ v 0 ≤ 1 ∧ |v 1| ≤ d}

/-- **The hypotheses of the strip swap.**  The closed curve `K` in `F × ℝ` is a core system with
regular shadow without crossings; `e` is a chart of `F` onto the plane over which `thick e` is a
fibre chart; for `|t| < 2 d` the shadow of `K` at the parameters `sa + t` and `sb + t` is the
point `e⁻¹ (0, t)`, respectively `e⁻¹ (1, t)`; the two windows of parameters are disjoint; and
every point of the shadow of `K` over the part `0 < x < 1`, `|t| < 2 d` of the chart lies on one
of the pairwise disjoint graphs `x = h r t`, which are continuously differentiable and lie
between the two lines. -/
structure Strip [IsManifold I ∞ F] (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (K : ℝ → F × ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    {ι : Type*} (h : ι → ℝ → ℝ) (sa sb : ℝ) : Prop where
  /-- The curve is a core system. -/
  core : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => K)
  /-- The shadow of the curve is regular. -/
  regular : IsRegularOver o Prod.fst (fun _ : Fin 1 => K) univ
  /-- The shadow of the curve has no crossings. -/
  simple : crossingSet Prod.fst (fun _ : Fin 1 => K) = ∅
  /-- The chart of the thickened surface over `e` is a fibre chart. -/
  chart : IsFibreChart o Prod.fst e (thick e)
  /-- The half-height of the rectangle is positive. -/
  pos : 0 < d
  /-- The window of the first strand lies before that of the second. -/
  lt_sb : sa + 4 * d < sb
  /-- The window of the second strand lies before the next window of the first. -/
  lt_sa : sb + 4 * d < sa + 1
  /-- The first strand is the line `x = 0`. -/
  strand_a : ∀ t, |t| < 2 * d → (K (sa + t)).1 = e.symm !₂[0, t]
  /-- The second strand is the line `x = 1`. -/
  strand_b : ∀ t, |t| < 2 * d → (K (sb + t)).1 = e.symm !₂[1, t]
  /-- Between the strands the shadow lies on the graphs. -/
  mid : ∀ s ξ t, |t| < 2 * d → 0 < ξ → ξ < 1 → (K s).1 = e.symm !₂[ξ, t] → ∃ r, ξ = h r t
  /-- The graphs are continuously differentiable. -/
  smooth : ∀ r t, |t| < 2 * d → ContDiffAt ℝ 1 (h r) t
  /-- The graphs lie between the two strands. -/
  mem : ∀ r t, |t| < 2 * d → 0 < h r t ∧ h r t < 1
  /-- The graphs are pairwise disjoint. -/
  disjoint : ∀ r r' t, |t| < 2 * d → h r t = h r' t → r = r'

/-- **The result of the strip swap**, for one of the systems of curves `c` which it produces from
the curve `K`: `c` is a core system with regular shadows; off the rectangle of the chart its
shadow runs along the shadow of `K`, and a function on the surface which has nonzero derivative
along `K` has nonzero derivative along `c`; the shadows of `c` cross the middle line `t = 0` of
the rectangle transversally; their crossings lie in the rectangle, off the middle line; and `c`
has fewer points than `K` over every set `Γ` which meets the rectangle only in its middle line
and contains the two points in which the two strands of `K` cross it. -/
structure IsSwapOf [IsManifold I ∞ F] (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (K : ℝ → F × ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d : ℝ) {n : ℕ}
    (c : Fin n → ℝ → F × ℝ) : Prop where
  /-- The curves form a core system. -/
  core : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c
  /-- Their shadows are regular. -/
  regular : IsRegularOver o Prod.fst c univ
  /-- Off the rectangle the shadows lie on the shadow of `K`. -/
  shadow : ∀ i s, (c i s).1 ∉ rect e d → ∃ s', (K s').1 = (c i s).1
  /-- Off the rectangle a function with nonzero derivative along `K` has nonzero derivative
  along the curves. -/
  transfer : ∀ (f : F → ℝ) i s, (c i s).1 ∉ rect e d →
    (∀ s', (K s').1 = (c i s).1 → deriv (fun r => f (K r).1) s' ≠ 0) →
    deriv (fun r => f (c i r).1) s ≠ 0
  /-- The shadows cross the middle line of the rectangle transversally. -/
  transverse : ∀ i s ξ, 0 ≤ ξ → ξ ≤ 1 → (c i s).1 = e.symm !₂[ξ, 0] →
    deriv (fun r => e (c i r).1 1) s ≠ 0
  /-- The crossings of the shadows lie in the rectangle, off the middle line. -/
  crossing : ∀ y ∈ crossingSet Prod.fst c, ∃ ξ t, y = e.symm !₂[ξ, t] ∧ 0 ≤ ξ ∧ ξ ≤ 1 ∧
    |t| ≤ d ∧ t ≠ 0
  /-- The curves have fewer points than `K` over a set which meets the rectangle in the middle
  line only and contains the points of the two strands on it. -/
  hits : ∀ Γ : Set F, Γ ∩ rect e d ⊆ e.symm '' {v | v 1 = 0} → e.symm !₂[0, 0] ∈ Γ →
    e.symm !₂[1, 0] ∈ Γ → {x | (∃ s, K s = x) ∧ x.1 ∈ Γ}.Finite →
    {x | (∃ i s, c i s = x) ∧ x.1 ∈ Γ}.Finite ∧
      {x | (∃ i s, c i s = x) ∧ x.1 ∈ Γ}.ncard < {x | (∃ s, K s = x) ∧ x.1 ∈ Γ}.ncard

/-- **The constants of the strip swap exist.**  For finitely many continuously differentiable
graphs `x = h r t` over `|t| < 2 d` with values strictly between `0` and `1` there are constants
with half-height `d` such that over `|t| ≤ d` the graphs stay further than the margin `η` from
the lines `x = 0` and `x = 1` and are less steep than `Λ`, and such that near `t = 0` they stay
away from the position `x₀`, at the scale `c` of the chart of the crossing. -/
theorem exists_profile {ι : Type*} [Finite ι] {h : ι → ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hsm : ∀ r t, |t| < 2 * d → ContDiffAt ℝ 1 (h r) t)
    (hmem : ∀ r t, |t| < 2 * d → 0 < h r t ∧ h r t < 1) :
    ∃ P : Profile, P.d = d ∧ (∀ r t, |t| ≤ d → P.η < h r t ∧ h r t < 1 - P.η) ∧
      (∀ r t, |t| ≤ d → |deriv (h r) t| < P.Λ) ∧
      ∀ r t, |t| ≤ 8 * P.c → 8 * P.c * P.Λ < |h r t - P.x₀| := by
  have hcomp : IsCompact (Icc (-d) d) := isCompact_Icc
  have hne : (Icc (-d) d).Nonempty := ⟨0, by constructor <;> linarith⟩
  have hIcc : ∀ t ∈ Icc (-d) d, |t| < 2 * d := fun t ht => by
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hIcc' : ∀ t, |t| ≤ d → t ∈ Icc (-d) d := fun t ht => abs_le.1 ht
  have hcont : ∀ r, ContinuousOn (h r) (Icc (-d) d) := fun r t ht =>
    (hsm r t (hIcc t ht)).continuousAt.continuousWithinAt
  have hdiff : ∀ r, ∀ t ∈ Icc (-d) d, DifferentiableAt ℝ (h r) t := fun r t ht =>
    (hsm r t (hIcc t ht)).differentiableAt one_ne_zero
  have hcont' : ∀ r, ContinuousOn (fun t => |deriv (h r) t|) (Icc (-d) d) := by
    intro r t ht
    have h1 : ContinuousAt (fderiv ℝ (h r)) t :=
      (hsm r t (hIcc t ht)).continuousAt_fderiv one_ne_zero
    have h2 : ContinuousAt (fun t => fderiv ℝ (h r) t 1) t :=
      h1.clm_apply continuousAt_const
    exact (h2.abs).continuousWithinAt
  -- the margin
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ r, ∀ t ∈ Icc (-d) d, η < h r t ∧ h r t < 1 - η := by
    rw [eventually_all]
    intro r
    obtain ⟨t₁, ht₁, hmin⟩ := hcomp.exists_isMinOn hne (hcont r)
    obtain ⟨t₂, ht₂, hmax⟩ := hcomp.exists_isMaxOn hne (hcont r)
    have h1 := (hmem r t₁ (hIcc t₁ ht₁)).1
    have h2 := (hmem r t₂ (hIcc t₂ ht₂)).2
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < h r t₁ ∧ η < 1 - h r t₂ :=
      eventually_nhdsWithin_of_eventually_nhds
        ((eventually_lt_nhds h1).and (eventually_lt_nhds (by linarith)))
    filter_upwards [hev] with η hη t ht
    have h3 : h r t₁ ≤ h r t := isMinOn_iff.1 hmin t ht
    have h4 : h r t ≤ h r t₂ := isMaxOn_iff.1 hmax t ht
    exact ⟨lt_of_lt_of_le hη.1 h3, by linarith [hη.2]⟩
  have hη' : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 / 4 :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by norm_num))
  obtain ⟨η, ⟨hηh, hη4⟩, hη0⟩ := ((hη.and hη').and self_mem_nhdsWithin).exists
  -- the position of the crossing
  obtain ⟨x₀, hx₀, hx₀'⟩ : ∃ x₀ ∈ Ioo η (1 - η), x₀ ∉ range fun r => h r 0 :=
    ((Ioo_infinite (by linarith)).sdiff (finite_range fun r => h r 0)).nonempty
  have hgap0 : ∀ r, 0 < |h r 0 - x₀| := fun r =>
    abs_pos.2 (sub_ne_zero.2 fun h0 => hx₀' ⟨r, h0⟩)
  -- the slope
  have hΛ : ∀ᶠ Λ in (atTop : Filter ℝ), ∀ r, ∀ t ∈ Icc (-d) d, |deriv (h r) t| < Λ := by
    rw [eventually_all]
    intro r
    obtain ⟨t₃, ht₃, hmax⟩ := hcomp.exists_isMaxOn hne (hcont' r)
    filter_upwards [eventually_gt_atTop (|deriv (h r) t₃|)] with Λ hΛ t ht
    exact lt_of_le_of_lt (isMaxOn_iff.1 hmax t ht) hΛ
  obtain ⟨Λ, hΛh, hΛd⟩ := (hΛ.and (eventually_ge_atTop (2 / d))).exists
  have hΛd' : 2 ≤ Λ * d := by
    rw [div_le_iff₀ hd] at hΛd
    exact hΛd
  have hΛ0 : 0 < Λ := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  -- the scale of the chart at the crossing
  have hlt : ∀ {a : ℝ}, 0 < a → ∀ᶠ c in 𝓝[>] (0 : ℝ), c < a := fun ha =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)
  have hc : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ r, 16 * c * Λ < |h r 0 - x₀| := by
    rw [eventually_all]
    intro r
    filter_upwards [hlt (div_pos (hgap0 r) (mul_pos (by norm_num : (0 : ℝ) < 16) hΛ0))]
      with c hc
    rw [lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hΛ0)] at hc
    linarith
  obtain ⟨c, ⟨⟨⟨hcgap, hcd⟩, hcl⟩, hcr⟩, hc0⟩ := ((((hc.and (hlt (div_pos hd
    (by norm_num : (0 : ℝ) < 16)))).and (hlt (div_pos (sub_pos.2 hx₀.1)
    (mul_pos (by norm_num : (0 : ℝ) < 8) hΛ0)))).and (hlt (div_pos
    (by linarith [hx₀.2] : (0 : ℝ) < 1 - η - x₀) (mul_pos (by norm_num : (0 : ℝ) < 8) hΛ0)))).and
    self_mem_nhdsWithin).exists
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)] at hcd
  rw [lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hΛ0)] at hcl hcr
  refine ⟨⟨d, x₀, Λ, c, η, hd, hη0, hx₀.1, hx₀.2, hΛd', hc0, by linarith, by linarith,
    by linarith⟩, rfl, fun r t ht => hηh r t (hIcc' t ht), fun r t ht => hΛh r t (hIcc' t ht),
    fun r t ht => ?_⟩
  show 8 * c * Λ < |h r t - x₀|
  have ht' : t ∈ Icc (-d) d := by
    have h1 := abs_le.1 ht
    constructor <;> linarith [h1.1, h1.2]
  have h0' : (0 : ℝ) ∈ Icc (-d) d := by constructor <;> linarith
  have hmv : ‖h r t - h r 0‖ ≤ Λ * ‖t - 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (hdiff r)
      (fun x hx => by rw [Real.norm_eq_abs]; exact (hΛh r x hx).le) (convex_Icc _ _) h0' ht'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
  have h5 : |h r 0 - x₀| ≤ |h r t - x₀| + |h r t - h r 0| := by
    have h6 : h r 0 - x₀ = (h r t - x₀) - (h r t - h r 0) := by ring
    rw [h6]
    exact abs_sub _ _
  have h7 : Λ * |t| ≤ Λ * (8 * c) := mul_le_mul_of_nonneg_left ht hΛ0.le
  have := hcgap r
  linarith

namespace Strip

variable [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
  {ι : Type*} [Finite ι] {h : ι → ℝ → ℝ} {sa sb : ℝ}

/-- **From the hypotheses of the strip swap to those of its construction.**  The constants of
the construction can be chosen, with the given half-height of the rectangle. -/
theorem exists_setup (hS : Strip o K e d h sa sb) (hp : IsFibred o (Prod.fst : F × ℝ → F)) :
    ∃ P : Profile, P.d = d ∧ Setup o K e P h sa sb := by
  obtain ⟨P, rfl, hmem, hslope, hgap⟩ := exists_profile hS.pos hS.smooth hS.mem
  exact ⟨P, rfl, ⟨hp, hS.core, hS.regular, hS.simple, hS.chart, hS.lt_sb, hS.lt_sa, hS.strand_a,
    hS.strand_b, hS.mid, fun r t ht => (hS.smooth r t ht).differentiableAt one_ne_zero, hmem,
    hslope, hgap, hS.disjoint⟩⟩

end Strip

end Skein.StripSwap
