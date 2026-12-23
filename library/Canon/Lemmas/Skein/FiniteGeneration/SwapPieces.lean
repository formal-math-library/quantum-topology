/-
The arcs of the strip swap and the closed curves glued from them.
-/
import Canon.Lemmas.Skein.FiniteGeneration.PieceCurve
import Canon.Lemmas.Skein.FiniteGeneration.SwapProfile
import Canon.Lemmas.Skein.Fibred.Vertical
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# The arcs of the strip swap

Let `K` be a simple closed core curve in the thickened surface `F × ℝ` whose shadow crosses a
strip of a chart `e` of `F` in two strands `x = 0` and `x = 1`, run through in the same
direction, and, between them, in finitely many graphs `x = h r t` (`Skein.StripSwap.Setup`).
This file draws the arcs of the strip swap and glues the closed curves of the swap from them:

* the two arcs `α`, `β` into which the two strands cut `K`, at the heights `2` and `-2`;
* the two connectors `x = κ t` and `x = κ (-t)`, at the heights `2 - χ t` and `-(2 - χ t)`, which
  cross each other once, on the edge `t = 0`;
* the two fingers `x = (1 - u) κ (w t)` and `x = 1 - (1 - u) (1 - κ (-w t))`, which at the time
  `u = 0` are the smoothing of the crossing of the connectors along the edge and at the time
  `u = 1` are the two strands.

## Main definitions

* `Skein.StripSwap.thick e`: the chart of `F × ℝ` over the chart `e` of `F`.
* `Skein.StripSwap.Setup`: the hypotheses of the strip swap.
* `Skein.StripSwap.upper`, `Skein.StripSwap.lower`: the two closed curves `α ∪ k₁`, `β ∪ k₂`.
* `Skein.StripSwap.fingered`: the curve `K` with its two strands replaced by the fingers.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripSwap

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The chart of the thickened surface `F × ℝ` over the chart `e` of `F`: the point over
`e⁻¹ (x, y)` at the height `z`. -/
def thick (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (q : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  (e.symm !₂[q 0, q 1], q 2)

/-- The arc of the curve `K` from the parameter `s₀`, placed at the height `z`. -/
def arc (K : ℝ → F × ℝ) (s₀ z : ℝ) (x : ℝ) : F × ℝ :=
  ((K (s₀ + x)).1, z)

omit [TopologicalSpace F] in
/-- An arc of a curve at a constant height, at a given parameter. -/
theorem arc_eq (K : ℝ → F × ℝ) (s₀ z : ℝ) {x σ : ℝ} (hσ : s₀ + x = σ) :
    arc K s₀ z x = ((K σ).1, z) := by
  rw [arc, hσ]

/-- The arc over the graph `x = g t`, `-d ≤ t ≤ d`, of the chart `e`, at the height `z t`; it is
run through by `t = x - d`. -/
def chartArc (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d : ℝ) (g z : ℝ → ℝ)
    (x : ℝ) : F × ℝ :=
  thick e !₂[g (x - d), x - d, z (x - d)]

/-- The first component of the point `chartArc e d g z x` is the point of the chart `e` with
coordinates `(g (x - d), x - d)`. -/
theorem chartArc_fst (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (g z : ℝ → ℝ) (x : ℝ) : (chartArc e d g z x).1 = e.symm !₂[g (x - d), x - d] := by
  simp [chartArc, thick]

/-- The height of the point `chartArc e d g z x` is `z (x - d)`. -/
theorem chartArc_snd (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (d : ℝ)
    (g z : ℝ → ℝ) (x : ℝ) : (chartArc e d g z x).2 = z (x - d) := by
  simp [chartArc, thick]

/-- **The hypotheses of the strip swap.**  The closed curve `K` in `F × ℝ` is a core system with
regular shadow without crossings; `e` is a chart of `F` onto the plane over which `thick e` is a
fibre chart; for `|t| < 2 d` the shadow of `K` at the parameters `sa + t` and `sb + t` is the
point `e⁻¹ (0, t)`, respectively `e⁻¹ (1, t)`; the two windows of parameters are disjoint; and
every point of the shadow of `K` over the part `0 < x < 1`, `|t| < 2 d` of the chart lies on one
of finitely many pairwise disjoint graphs `x = h r t`, which stay further than `η` from the two
strands, are less steep than the connectors, and stay away from the chart at the crossing of the
connectors. -/
structure Setup [IsManifold I ∞ F] (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (K : ℝ → F × ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (P : Profile)
    {ι : Type*} (h : ι → ℝ → ℝ) (sa sb : ℝ) : Prop where
  /-- The thickened surface is fibred over the surface. -/
  fibred : IsFibred o (Prod.fst : F × ℝ → F)
  /-- The curve is a core system. -/
  core : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => K)
  /-- The shadow of the curve is regular. -/
  regular : IsRegularOver o Prod.fst (fun _ : Fin 1 => K) univ
  /-- The shadow of the curve has no crossings. -/
  simple : crossingSet Prod.fst (fun _ : Fin 1 => K) = ∅
  /-- The chart of the thickened surface over `e` is a fibre chart. -/
  chart : IsFibreChart o Prod.fst e (thick e)
  /-- The window of the first strand lies before that of the second. -/
  lt_sb : sa + 4 * P.d < sb
  /-- The window of the second strand lies before the next window of the first. -/
  lt_sa : sb + 4 * P.d < sa + 1
  /-- The first strand is the line `x = 0`. -/
  strand_a : ∀ t, |t| < 2 * P.d → (K (sa + t)).1 = e.symm !₂[0, t]
  /-- The second strand is the line `x = 1`. -/
  strand_b : ∀ t, |t| < 2 * P.d → (K (sb + t)).1 = e.symm !₂[1, t]
  /-- Between the strands the shadow lies on the graphs. -/
  mid : ∀ s ξ t, |t| < 2 * P.d → 0 < ξ → ξ < 1 → (K s).1 = e.symm !₂[ξ, t] → ∃ r, ξ = h r t
  /-- The graphs are differentiable. -/
  differentiable : ∀ r t, |t| < 2 * P.d → DifferentiableAt ℝ (h r) t
  /-- The graphs stay away from the two strands. -/
  mem : ∀ r t, |t| ≤ P.d → P.η < h r t ∧ h r t < 1 - P.η
  /-- The graphs are less steep than the connectors. -/
  slope : ∀ r t, |t| ≤ P.d → |deriv (h r) t| < P.Λ
  /-- The graphs stay away from the chart at the crossing of the connectors. -/
  gap : ∀ r t, |t| ≤ 8 * P.c → 8 * P.c * P.Λ < |h r t - P.x₀|
  /-- The graphs are pairwise disjoint. -/
  disjoint : ∀ r r' t, |t| < 2 * P.d → h r t = h r' t → r = r'

/-- Three smooth functions are the coordinates of a smooth map into `ℝ³`. -/
theorem contDiff_vec3 {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {a b c : N → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun x => (!₂[a x, b x, c x] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb
  · simpa using hc

section Basic

variable [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

/-- The inverse of a chart onto the plane is injective. -/
theorem symm_injective (he : e.target = univ) {v v' : EuclideanSpace ℝ (Fin 2)}
    (hvv : e.symm v = e.symm v') : v = v' := by
  have h1 := e.right_inv (x := v) (by rw [he]; exact mem_univ _)
  have h2 := e.right_inv (x := v') (by rw [he]; exact mem_univ _)
  rw [← h1, ← h2, hvv]

/-- Two points of the plane of a chart with the same image have the same coordinates. -/
theorem eq_of_symm_eq (he : e.target = univ) {ξ t ξ' t' : ℝ}
    (hvv : e.symm !₂[ξ, t] = e.symm !₂[ξ', t']) : ξ = ξ' ∧ t = t' := by
  have h1 := symm_injective he hvv
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
  simp at h2 h3
  exact ⟨h2, h3⟩

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- The curve has period `1`. -/
theorem periodic (s : ℝ) (k : ℤ) : K (s + k) = K s :=
  hS.core.apply_add_intCast 0 s k

/-- Two parameters with the same shadow differ by an integer. -/
theorem eq_add_intCast {s s' : ℝ} (hss : (K s).1 = (K s').1) : ∃ k : ℤ, s' = s + k := by
  by_contra hcon
  have hmem : (K s).1 ∈ crossingSet Prod.fst (fun _ : Fin 1 => K) :=
    ⟨0, 0, s, s', rfl, hss.symm, fun hk => hcon hk.2⟩
  rw [hS.simple] at hmem
  exact hmem

/-- **The points of the curve over the strip.**  A point of the curve whose shadow lies between
the two strands, or on them, is a point of the first strand, of the second strand, or lies over
one of the graphs. -/
theorem cases_of_fst_eq {s ξ t : ℝ} (ht : |t| < 2 * P.d) (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1)
    (hs : (K s).1 = e.symm !₂[ξ, t]) :
    (ξ = 0 ∧ ∃ k : ℤ, s = sa + t + k) ∨ (ξ = 1 ∧ ∃ k : ℤ, s = sb + t + k) ∨
      (0 < ξ ∧ ξ < 1 ∧ ∃ r, ξ = h r t) := by
  rcases eq_or_lt_of_le h0 with h0' | h0'
  · subst h0'
    exact Or.inl ⟨rfl, hS.eq_add_intCast ((hS.strand_a t ht).trans hs.symm)⟩
  · rcases eq_or_lt_of_le h1 with h1' | h1'
    · subst h1'
      exact Or.inr (Or.inl ⟨rfl, hS.eq_add_intCast ((hS.strand_b t ht).trans hs.symm)⟩)
    · exact Or.inr (Or.inr ⟨h0', h1', hS.mid s ξ t ht h0' h1' hs⟩)

/-- The lengths of the two arcs into which the strands cut the curve are positive. -/
theorem length_pos : 0 < sb - sa - 2 * P.d ∧ 0 < sa + 1 - sb - 2 * P.d := by
  constructor <;> linarith [hS.lt_sb, hS.lt_sa, P.d_pos]

/-- A point of the chart over the line `x = 0` is a point over the first strand. -/
theorem thick_zero {t : ℝ} (ht : |t| < 2 * P.d) (z : ℝ) :
    thick e !₂[0, t, z] = ((K (sa + t)).1, z) := by
  simp [thick, hS.strand_a t ht]

/-- A point of the chart over the line `x = 1` is a point over the second strand. -/
theorem thick_one {t : ℝ} (ht : |t| < 2 * P.d) (z : ℝ) :
    thick e !₂[1, t, z] = ((K (sb + t)).1, z) := by
  simp [thick, hS.strand_b t ht]

/-- An arc of the chart over the line `x = 0` is an arc over the first strand. -/
theorem chartArc_of_zero {g z : ℝ → ℝ} {x : ℝ} (hx : |x - P.d| < 2 * P.d)
    (hg : g (x - P.d) = 0) :
    chartArc e P.d g z x = ((K (sa + (x - P.d))).1, z (x - P.d)) := by
  rw [chartArc, hg, hS.thick_zero hx]

/-- An arc of the chart over the line `x = 1` is an arc over the second strand. -/
theorem chartArc_of_one {g z : ℝ → ℝ} {x : ℝ} (hx : |x - P.d| < 2 * P.d)
    (hg : g (x - P.d) = 1) :
    chartArc e P.d g z x = ((K (sb + (x - P.d))).1, z (x - P.d)) := by
  rw [chartArc, hg, hS.thick_one hx]

/-- **The points of the first arc over the strip.**  A point of the arc of the curve from the
first strand to the second whose shadow lies over the strip, between the strands or on them, is
the beginning of the arc, its end, or a point over one of the graphs. -/
theorem cases_upper {σ ξ t : ℝ} (hσ : σ ∈ Icc (sa + P.d) (sb - P.d)) (ht : |t| ≤ P.d)
    (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (hs : (K σ).1 = e.symm !₂[ξ, t]) :
    (ξ = 0 ∧ t = P.d ∧ σ = sa + P.d) ∨ (ξ = 1 ∧ t = -P.d ∧ σ = sb - P.d) ∨
      (0 < ξ ∧ ξ < 1 ∧ ∃ r, ξ = h r t) := by
  have hd := P.d_pos
  have h1' := hS.lt_sb
  have h2' := hS.lt_sa
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  rcases hS.cases_of_fst_eq (lt_of_le_of_lt ht (by linarith)) h0 h1 hs with
    ⟨hξ, k, hk⟩ | ⟨hξ, k, hk⟩ | h3
  · have hk1 : (k : ℝ) < 1 := by linarith [hσ.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hσ.1]
    have hk3 : k < 1 := by exact_mod_cast hk1
    have hk4 : -1 < k := by exact_mod_cast hk2
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, add_zero] at hk
    exact Or.inl ⟨hξ, by linarith [hσ.1], by linarith [hσ.1]⟩
  · have hk1 : (k : ℝ) < 1 := by linarith [hσ.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hσ.1]
    have hk3 : k < 1 := by exact_mod_cast hk1
    have hk4 : -1 < k := by exact_mod_cast hk2
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, add_zero] at hk
    exact Or.inr (Or.inl ⟨hξ, by linarith [hσ.2], by linarith [hσ.2]⟩)
  · exact Or.inr (Or.inr h3)

/-- **The points of the second arc over the strip.**  A point of the arc of the curve from the
second strand to the first whose shadow lies over the strip, between the strands or on them, is
the end of the arc, its beginning, or a point over one of the graphs. -/
theorem cases_lower {σ ξ t : ℝ} (hσ : σ ∈ Icc (sb + P.d) (sa + 1 - P.d)) (ht : |t| ≤ P.d)
    (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (hs : (K σ).1 = e.symm !₂[ξ, t]) :
    (ξ = 0 ∧ t = -P.d ∧ σ = sa + 1 - P.d) ∨ (ξ = 1 ∧ t = P.d ∧ σ = sb + P.d) ∨
      (0 < ξ ∧ ξ < 1 ∧ ∃ r, ξ = h r t) := by
  have hd := P.d_pos
  have h1' := hS.lt_sb
  have h2' := hS.lt_sa
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  rcases hS.cases_of_fst_eq (lt_of_le_of_lt ht (by linarith)) h0 h1 hs with
    ⟨hξ, k, hk⟩ | ⟨hξ, k, hk⟩ | h3
  · have hk1 : (k : ℝ) < 2 := by linarith [hσ.2]
    have hk2 : (0 : ℝ) < k := by linarith [hσ.1]
    have hk3 : k < 2 := by exact_mod_cast hk1
    have hk4 : 0 < k := by exact_mod_cast hk2
    have hk0 : k = 1 := by omega
    subst hk0
    simp only [Int.cast_one] at hk
    exact Or.inl ⟨hξ, by linarith [hσ.2], by linarith [hσ.2]⟩
  · have hk1 : (k : ℝ) < 1 := by linarith [hσ.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hσ.1]
    have hk3 : k < 1 := by exact_mod_cast hk1
    have hk4 : -1 < k := by exact_mod_cast hk2
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, add_zero] at hk
    exact Or.inr (Or.inl ⟨hξ, by linarith [hσ.1], by linarith [hσ.1]⟩)
  · exact Or.inr (Or.inr h3)

/-- The arcs of the curve at a constant height are smooth. -/
theorem contMDiff_arc (s₀ z : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (arc K s₀ z) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun x : ℝ => K (s₀ + x) :=
    (hS.core.1 0).comp (contDiff_const.add contDiff_id).contMDiff
  exact (contMDiff_fst.comp h1).prodMk contMDiff_const

/-- A smooth map into `ℝ³` followed by the chart is smooth. -/
theorem contMDiff_thick_comp {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {q : N → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ ∞ q) :
    ContMDiff 𝓘(ℝ, N) (I.prod 𝓘(ℝ, ℝ)) ∞ fun x => thick e (q x) :=
  hS.chart.contMDiff.comp hq.contMDiff

/-- The arcs of the curve at a constant height lie in the interior. -/
theorem isInteriorPoint_arc (s₀ z x : ℝ) :
    (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (arc K s₀ z x) :=
  isInteriorPoint_prod_real_iff.2 (show I.IsInteriorPoint (K (s₀ + x)).1 from
    isInteriorPoint_prod_real_iff.1 (hS.core.2.2.2.2 0 (s₀ + x)))

/-- The arcs of the curve at a constant height are immersed. -/
theorem injective_mfderiv_arc (s₀ z x : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (arc K s₀ z) x) := by
  have h0 : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (arc K 0 z) := hS.contMDiff_arc 0 z
  have h1 : Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (arc K 0 z) (s₀ + x)) :=
    hS.regular.injective_mfderiv_of_proj_eq hS.fibred (i := 0) h0
      (fun s => hS.isInteriorPoint_arc 0 z s) (fun s => by simp [arc]) (s₀ + x)
  have haff : HasDerivAt (fun x' : ℝ => s₀ + x') 1 x := by
    simpa using (hasDerivAt_id x).const_add s₀
  have h2 : arc K s₀ z = arc K 0 z ∘ fun x' : ℝ => s₀ + x' := by
    funext x'
    simp [arc]
  have h3 : mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (arc K 0 z ∘ fun x' : ℝ => s₀ + x') x =
      (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (arc K 0 z) (s₀ + x)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x' : ℝ => s₀ + x') x) :=
    mfderiv_comp x (h0.mdifferentiableAt (by simp)) haff.differentiableAt.mdifferentiableAt
  rw [h2, h3]
  refine h1.comp ?_
  rw [mfderiv_eq_fderiv, haff.hasFDerivAt.fderiv]
  have hinj1 : Function.Injective (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) := by
    intro a b hab
    simpa using hab
  exact hinj1

/-- The arcs over graphs of the chart are smooth. -/
theorem contMDiff_chartArc {g z : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ContDiff ℝ ∞ z) :
    ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (chartArc e P.d g z) :=
  hS.contMDiff_thick_comp (contDiff_vec3 (hg.comp (contDiff_id.sub contDiff_const))
    (contDiff_id.sub contDiff_const) (hz.comp (contDiff_id.sub contDiff_const)))

/-- The arcs over graphs of the chart which depend smoothly on a time are smooth in the time and
the parameter. -/
theorem contMDiff_chartArc_family {G : ℝ × ℝ → ℝ} {z : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hz : ContDiff ℝ ∞ z) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ => chartArc e P.d (fun t => G (q.1, t)) z q.2 :=
  hS.contMDiff_thick_comp (contDiff_vec3
    (hG.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))
    (contDiff_snd.sub contDiff_const) (hz.comp (contDiff_snd.sub contDiff_const)))

/-- The arcs over graphs of the chart are immersed. -/
theorem injective_mfderiv_chartArc {g z : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : ContDiff ℝ ∞ z)
    (x : ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (chartArc e P.d g z) x) := by
  have hΓ : ContDiff ℝ ∞ fun x : ℝ =>
      (!₂[g (x - P.d), x - P.d, z (x - P.d)] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_vec3 (hg.comp (contDiff_id.sub contDiff_const))
      (contDiff_id.sub contDiff_const) (hz.comp (contDiff_id.sub contDiff_const))
  have hd : DifferentiableAt ℝ (fun x : ℝ =>
      (!₂[g (x - P.d), x - P.d, z (x - P.d)] : EuclideanSpace ℝ (Fin 3))) x :=
    (hΓ.differentiable (by simp)).differentiableAt
  refine (hS.chart.injective_mfderiv_comp_iff hd).2 fun h0 => ?_
  have h1 := hd.hasDerivAt
  rw [h0] at h1
  have h2 := ((EuclideanSpace.proj (1 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt x h1
  have h3 : HasDerivAt (fun x : ℝ => x - P.d) 1 x := (hasDerivAt_id x).sub_const _
  have h4 : HasDerivAt (fun x : ℝ => x - P.d) 0 x := by
    simpa [Function.comp_def] using h2
  exact one_ne_zero (h3.unique h4)

/-- The arcs over graphs of the chart lie in the interior. -/
theorem isInteriorPoint_chartArc (g z : ℝ → ℝ) (x : ℝ) :
    (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (chartArc e P.d g z x) :=
  hS.chart.isInteriorPoint _

/-- An arc of the curve shorter than a period is injective. -/
theorem arc_inj {s₀ z x y : ℝ} (hxy : |x - y| < 1) (heq : arc K s₀ z x = arc K s₀ z y) :
    x = y := by
  have hfst : (arc K s₀ z x).1 = (arc K s₀ z y).1 := by rw [heq]
  obtain ⟨k, hk⟩ := hS.eq_add_intCast (show (K (s₀ + x)).1 = (K (s₀ + y)).1 from hfst)
  obtain ⟨h1, h2⟩ := abs_lt.1 hxy
  have hk1 : (k : ℝ) < 1 := by linarith
  have hk2 : (-1 : ℝ) < k := by linarith
  have hk3 : k < 1 := by exact_mod_cast hk1
  have hk4 : -1 < k := by exact_mod_cast hk2
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Int.cast_zero, add_zero] at hk
  linarith

/-- Two arcs over graphs of the chart meet only at the same parameter. -/
theorem chartArc_inj {g z g' z' : ℝ → ℝ} {x y : ℝ}
    (heq : chartArc e P.d g z x = chartArc e P.d g' z' y) :
    x = y ∧ g (x - P.d) = g' (x - P.d) ∧ z (x - P.d) = z' (x - P.d) := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  rw [chartArc_fst, chartArc_fst] at h1
  rw [chartArc_snd, chartArc_snd] at h2
  obtain ⟨h3, h4⟩ := eq_of_symm_eq hS.chart.target_eq h1
  have h5 : x = y := by linarith
  subst h5
  exact ⟨rfl, h3, h2⟩

/-- **Where the first arc meets an arc of the chart.**  A point of the arc of the curve from the
first strand to the second, at a constant height, which is a point of an arc over a graph
`x = g t` between the strands, is the beginning of the first and the end of the second, or the
end of the first and the beginning of the second, or lies over one of the graphs of the shadow
of the curve. -/
theorem arc_upper_eq_chartArc {z₀ x y : ℝ} {g z : ℝ → ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ sb - sa - 2 * P.d) (hy : 0 ≤ y) (hy' : y ≤ 2 * P.d) (hg0 : 0 ≤ g (y - P.d))
    (hg1 : g (y - P.d) ≤ 1) (heq : arc K (sa + P.d) z₀ x = chartArc e P.d g z y) :
    z₀ = z (y - P.d) ∧ ((g (y - P.d) = 0 ∧ y = 2 * P.d ∧ x = 0) ∨
      (g (y - P.d) = 1 ∧ y = 0 ∧ x = sb - sa - 2 * P.d) ∨
      (0 < g (y - P.d) ∧ g (y - P.d) < 1 ∧ ∃ r, g (y - P.d) = h r (y - P.d))) := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  rw [chartArc_fst] at h1
  rw [chartArc_snd] at h2
  refine ⟨h2, ?_⟩
  rcases hS.cases_upper (σ := sa + P.d + x) ⟨by linarith, by linarith⟩
    (abs_le.2 ⟨by linarith, by linarith⟩) hg0 hg1 h1 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | h3
  · exact Or.inl ⟨h3, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨h3, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr h3)

/-- **Where the second arc meets an arc of the chart.**  A point of the arc of the curve from
the second strand to the first, at a constant height, which is a point of an arc over a graph
`x = g t` between the strands, is the end of the first and the beginning of the second, or the
beginning of the first and the end of the second, or lies over one of the graphs of the shadow
of the curve. -/
theorem arc_lower_eq_chartArc {z₀ x y : ℝ} {g z : ℝ → ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ sa + 1 - sb - 2 * P.d) (hy : 0 ≤ y) (hy' : y ≤ 2 * P.d) (hg0 : 0 ≤ g (y - P.d))
    (hg1 : g (y - P.d) ≤ 1) (heq : arc K (sb + P.d) z₀ x = chartArc e P.d g z y) :
    z₀ = z (y - P.d) ∧ ((g (y - P.d) = 0 ∧ y = 0 ∧ x = sa + 1 - sb - 2 * P.d) ∨
      (g (y - P.d) = 1 ∧ y = 2 * P.d ∧ x = 0) ∨
      (0 < g (y - P.d) ∧ g (y - P.d) < 1 ∧ ∃ r, g (y - P.d) = h r (y - P.d))) := by
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  rw [chartArc_fst] at h1
  rw [chartArc_snd] at h2
  refine ⟨h2, ?_⟩
  rcases hS.cases_lower (σ := sb + P.d + x) ⟨by linarith, by linarith⟩
    (abs_le.2 ⟨by linarith, by linarith⟩) hg0 hg1 h1 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | h3
  · exact Or.inl ⟨h3, by linarith, by linarith⟩
  · exact Or.inr (Or.inl ⟨h3, by linarith, by linarith⟩)
  · exact Or.inr (Or.inr h3)

end Setup

end Basic

/-! ### The glued curves -/

section Curves

variable (K : ℝ → F × ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (P : Profile)
  (sa sb : ℝ)

/-- The two arcs of the upper curve: the arc `α` of the curve from the first strand to the
second, at the height `2`, and the connector `x = κ t` back, at the height `2 - χ t`. -/
def upperPiece : Fin 2 → ℝ → F × ℝ :=
  ![arc K (sa + P.d) 2, chartArc e P.d P.κ fun t => 2 - P.χ t]

/-- The lengths of the two arcs of the upper curve. -/
def upperLength : Fin 2 → ℝ :=
  ![sb - sa - 2 * P.d, 2 * P.d]

/-- The two arcs of the lower curve: the arc `β` of the curve from the second strand to the
first, at the height `-2`, and the connector `x = κ (-t)` back, at the height `-(2 - χ t)`. -/
def lowerPiece : Fin 2 → ℝ → F × ℝ :=
  ![arc K (sb + P.d) (-2), chartArc e P.d (fun t => P.κ (-t)) fun t => -(2 - P.χ t)]

/-- The lengths of the two arcs of the lower curve. -/
def lowerLength : Fin 2 → ℝ :=
  ![sa + 1 - sb - 2 * P.d, 2 * P.d]

/-- The four arcs of the fingered curve at the time `u`: the arc `α` at the height `2`, the
right finger `x = 1 - (1 - u) (1 - κ (-w t))` at the height `-hA t`, the arc `β` at the height
`-2`, and the left finger `x = (1 - u) κ (w t)` at the height `hA t`. -/
def fingerPiece (u : ℝ) : Fin 4 → ℝ → F × ℝ :=
  ![arc K (sa + P.d) 2,
    chartArc e P.d (fun t => 1 - (1 - u) * (1 - P.κ (-P.w t))) fun t => -P.hA t,
    arc K (sb + P.d) (-2),
    chartArc e P.d (fun t => (1 - u) * P.κ (P.w t)) P.hA]

/-- The lengths of the four arcs of the fingered curve. -/
def fingerLength : Fin 4 → ℝ :=
  ![sb - sa - 2 * P.d, 2 * P.d, sa + 1 - sb - 2 * P.d, 2 * P.d]

/-- The upper curve of the strip swap: the arc `α` closed by the connector `k₁`, at heights
between `1` and `2`. -/
def upper : ℝ → F × ℝ :=
  pieceCurve (upperPiece K e P sa) (upperLength P sa sb) (Equiv.swap 0 1) 0

/-- The lower curve of the strip swap: the arc `β` closed by the connector `k₂`, at heights
between `-2` and `-1`. -/
def lower : ℝ → F × ℝ :=
  pieceCurve (lowerPiece K e P sb) (lowerLength P sa sb) (Equiv.swap 0 1) 0

/-- The fingered curve at the time `u`: the curve `K` with the arc `α` at the height `2`, the
arc `β` at the height `-2`, and the two strands replaced by the fingers.  At the time `1` the
fingers are the strands; at the time `0` they are the arcs of the smoothing of the crossing of
the two connectors. -/
def fingered (u : ℝ) : ℝ → F × ℝ :=
  pieceCurve (fingerPiece K e P sa sb u) (fingerLength P sa sb) (finRotate 4) 0

end Curves

section CoreSystems

variable [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

/-- Arcs which are injective and pairwise disjoint in one order of their indices are so in
both. -/
theorem inj_of_lt {Q : Type*} [LinearOrder Q] {V : Type*} {c : Q → ℝ → V} {ℓ : Q → ℝ}
    (hdiag : ∀ p x y, 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ p → c p x = c p y → x = y)
    (hoff : ∀ p q, p < q → ∀ x y, 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → c p x ≠ c q y) :
    ∀ p q x y, 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → c p x = c q y → p = q ∧ x = y := by
  intro p q x y hx hx' hy hy' heq
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · exact absurd heq (hoff p q hpq x y hx hx' hy hy')
  · exact ⟨rfl, hdiag p x y hx hx' hy hy' heq⟩
  · exact absurd heq.symm (hoff q p hpq y x hy hy' hx hx')

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- The arcs of the upper curve have positive lengths. -/
theorem upperLength_pos (p : Fin 2) : 0 < upperLength P sa sb p := by
  have hd := P.d_pos
  have h1 := hS.length_pos.1
  fin_cases p
  · exact h1
  · show 0 < 2 * P.d
    linarith

/-- The arcs of the lower curve have positive lengths. -/
theorem lowerLength_pos (p : Fin 2) : 0 < lowerLength P sa sb p := by
  have hd := P.d_pos
  have h1 := hS.length_pos.2
  fin_cases p
  · exact h1
  · show 0 < 2 * P.d
    linarith

/-- The arcs of the fingered curve have positive lengths. -/
theorem fingerLength_pos (p : Fin 4) : 0 < fingerLength P sa sb p := by
  have hd := P.d_pos
  obtain ⟨h1, h2⟩ := hS.length_pos
  fin_cases p
  · exact h1
  · show 0 < 2 * P.d
    linarith
  · exact h2
  · show 0 < 2 * P.d
    linarith

/-- The arcs of the upper curve continue each other. -/
theorem upper_join (p : Fin 2) (x : ℝ) (hx : |x| < P.d / 4) :
    upperPiece K e P sa (Equiv.swap 0 1 p) x =
      upperPiece K e P sa p (upperLength P sa sb p + x) := by
  have hd := P.d_pos
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  fin_cases p
  · show chartArc e P.d P.κ (fun t => 2 - P.χ t) x = arc K (sa + P.d) 2 (sb - sa - 2 * P.d + x)
    rw [hS.chartArc_of_one (abs_lt.2 ⟨by linarith, by linarith⟩) (P.κ_of_le (by linarith)),
      P.χ_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith),
      arc_eq K (sa + P.d) 2 (σ := sb + (x - P.d)) (by ring), sub_zero]
  · show arc K (sa + P.d) 2 x = chartArc e P.d P.κ (fun t => 2 - P.χ t) (2 * P.d + x)
    rw [hS.chartArc_of_zero (abs_lt.2 ⟨by linarith, by linarith⟩) (P.κ_of_ge (by linarith)),
      P.χ_of_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith),
      arc_eq K (sa + P.d) 2 (σ := sa + (2 * P.d + x - P.d)) (by ring), sub_zero]

/-- The arcs of the lower curve continue each other. -/
theorem lower_join (p : Fin 2) (x : ℝ) (hx : |x| < P.d / 4) :
    lowerPiece K e P sb (Equiv.swap 0 1 p) x =
      lowerPiece K e P sb p (lowerLength P sa sb p + x) := by
  have hd := P.d_pos
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  fin_cases p
  · show chartArc e P.d (fun t => P.κ (-t)) (fun t => -(2 - P.χ t)) x =
      arc K (sb + P.d) (-2) (sa + 1 - sb - 2 * P.d + x)
    rw [hS.chartArc_of_zero (g := fun t => P.κ (-t)) (abs_lt.2 ⟨by linarith, by linarith⟩)
        (show P.κ (-(x - P.d)) = 0 from P.κ_of_ge (by linarith)),
      P.χ_of_le_abs (by rw [abs_of_nonpos (by linarith)]; linarith),
      arc_eq K (sb + P.d) (-2) (σ := sa + (x - P.d) + 1) (by ring), sub_zero]
    have h1 := hS.core.2.1 0 (sa + (x - P.d))
    simp only at h1
    rw [h1]
  · show arc K (sb + P.d) (-2) x =
      chartArc e P.d (fun t => P.κ (-t)) (fun t => -(2 - P.χ t)) (2 * P.d + x)
    rw [hS.chartArc_of_one (g := fun t => P.κ (-t)) (abs_lt.2 ⟨by linarith, by linarith⟩)
        (show P.κ (-(2 * P.d + x - P.d)) = 1 from P.κ_of_le (by linarith)),
      P.χ_of_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith),
      arc_eq K (sb + P.d) (-2) (σ := sb + (2 * P.d + x - P.d)) (by ring), sub_zero]

/-- The arcs of the fingered curve continue each other, at every time. -/
theorem finger_join (u : ℝ) (p : Fin 4) (x : ℝ) (hx : |x| < P.d / 4) :
    fingerPiece K e P sa sb u (finRotate 4 p) x =
      fingerPiece K e P sa sb u p (fingerLength P sa sb p + x) := by
  have hd := P.d_pos
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hlow : P.d / 2 ≤ |x - P.d| := by rw [abs_of_nonpos (by linarith)]; linarith
  have hhigh : P.d / 2 ≤ |2 * P.d + x - P.d| := by rw [abs_of_nonneg (by linarith)]; linarith
  fin_cases p
  · show chartArc e P.d (fun t => 1 - (1 - u) * (1 - P.κ (-P.w t))) (fun t => -P.hA t) x =
      arc K (sa + P.d) 2 (sb - sa - 2 * P.d + x)
    rw [hS.chartArc_of_one (abs_lt.2 ⟨by linarith, by linarith⟩)
        (by rw [P.κ_neg_w_of_le_abs hlow]; ring),
      P.hA_of_le' (by linarith), arc_eq K (sa + P.d) 2 (σ := sb + (x - P.d)) (by ring), neg_neg]
  · show arc K (sb + P.d) (-2) x =
      chartArc e P.d (fun t => 1 - (1 - u) * (1 - P.κ (-P.w t))) (fun t => -P.hA t)
        (2 * P.d + x)
    rw [hS.chartArc_of_one (abs_lt.2 ⟨by linarith, by linarith⟩)
        (by rw [P.κ_neg_w_of_le_abs hhigh]; ring),
      P.hA_of_ge' (by linarith),
      arc_eq K (sb + P.d) (-2) (σ := sb + (2 * P.d + x - P.d)) (by ring)]
  · show chartArc e P.d (fun t => (1 - u) * P.κ (P.w t)) P.hA x =
      arc K (sb + P.d) (-2) (sa + 1 - sb - 2 * P.d + x)
    rw [hS.chartArc_of_zero (abs_lt.2 ⟨by linarith, by linarith⟩)
        (by rw [P.κ_w_of_le_abs hlow]; ring),
      P.hA_of_le' (by linarith),
      arc_eq K (sb + P.d) (-2) (σ := sa + (x - P.d) + 1) (by ring)]
    have h1 := hS.core.2.1 0 (sa + (x - P.d))
    simp only at h1
    rw [h1]
  · show arc K (sa + P.d) 2 x =
      chartArc e P.d (fun t => (1 - u) * P.κ (P.w t)) P.hA (2 * P.d + x)
    rw [hS.chartArc_of_zero (abs_lt.2 ⟨by linarith, by linarith⟩)
        (by rw [P.κ_w_of_le_abs hhigh]; ring),
      P.hA_of_ge' (by linarith),
      arc_eq K (sa + P.d) 2 (σ := sa + (2 * P.d + x - P.d)) (by ring)]

/-- The arc `α` and the upper connector are disjoint, up to their ends. -/
theorem upper_off {x y : ℝ} (hx : 0 ≤ x) (hx' : x < sb - sa - 2 * P.d) (hy : 0 ≤ y)
    (hy' : y < 2 * P.d) :
    arc K (sa + P.d) 2 x ≠ chartArc e P.d P.κ (fun t => 2 - P.χ t) y := by
  intro heq
  obtain ⟨hz, hcase⟩ := hS.arc_upper_eq_chartArc hx hx'.le hy hy'.le (P.κ_mem _).1
    (P.κ_mem _).2 heq
  rcases hcase with ⟨-, h2, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, r, hr⟩
  · linarith
  · linarith
  · have hmem := hS.mem r (y - P.d) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hr] at hmem
    have h4 := P.abs_lt_of_κ_mem hmem.1 hmem.2
    rw [P.χ_of_abs_le h4.le] at hz
    norm_num at hz

/-- The arc `β` and the lower connector are disjoint, up to their ends. -/
theorem lower_off {x y : ℝ} (hx : 0 ≤ x) (hx' : x < sa + 1 - sb - 2 * P.d) (hy : 0 ≤ y)
    (hy' : y < 2 * P.d) :
    arc K (sb + P.d) (-2) x ≠ chartArc e P.d (fun t => P.κ (-t)) (fun t => -(2 - P.χ t)) y := by
  intro heq
  obtain ⟨hz, hcase⟩ := hS.arc_lower_eq_chartArc (g := fun t => P.κ (-t)) hx hx'.le hy
    hy'.le (P.κ_mem _).1 (P.κ_mem _).2 heq
  rcases hcase with ⟨-, -, h3⟩ | ⟨-, h2, -⟩ | ⟨-, -, r, hr⟩
  · linarith
  · linarith
  · have hmem := hS.mem r (y - P.d) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hr] at hmem
    have h4 := P.abs_lt_of_κ_mem hmem.1 hmem.2
    rw [abs_neg] at h4
    rw [P.χ_of_abs_le h4.le] at hz
    norm_num at hz

/-- The arc `α` and the right finger are disjoint, up to their ends. -/
theorem alpha_ne_fingerB {u x y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x)
    (hx' : x < sb - sa - 2 * P.d) (hy : 0 ≤ y) (hy' : y < 2 * P.d) :
    arc K (sa + P.d) 2 x ≠
      chartArc e P.d (fun t => 1 - (1 - u) * (1 - P.κ (-P.w t))) (fun t => -P.hA t) y := by
  intro heq
  obtain ⟨hz, hcase⟩ := hS.arc_upper_eq_chartArc
    (g := fun t => 1 - (1 - u) * (1 - P.κ (-P.w t))) hx hx'.le hy hy'.le
    (le_trans (P.κ_mem _).1 (P.gB_mem hu0 hu1 _).1) (P.gB_mem hu0 hu1 _).2 heq
  rcases hcase with ⟨-, h2, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, r, hr⟩
  · linarith
  · linarith
  · have hmem := hS.mem r (y - P.d) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hr] at hmem
    have h4 := abs_le.1 (P.abs_hA_le_of_gB_lt hu0 hu1 hmem.2)
    have hz' : (2 : ℝ) = -P.hA (y - P.d) := hz
    linarith [h4.1]

/-- The arc `α` and the left finger are disjoint, up to their ends. -/
theorem alpha_ne_fingerA {u x y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x)
    (hx' : x < sb - sa - 2 * P.d) (hy : 0 ≤ y) (hy' : y < 2 * P.d) :
    arc K (sa + P.d) 2 x ≠ chartArc e P.d (fun t => (1 - u) * P.κ (P.w t)) P.hA y := by
  intro heq
  obtain ⟨hz, hcase⟩ := hS.arc_upper_eq_chartArc
    (g := fun t => (1 - u) * P.κ (P.w t)) hx hx'.le hy hy'.le
    (P.gA_mem hu0 hu1 _).1 (le_trans (P.gA_mem hu0 hu1 _).2 (P.κ_mem _).2) heq
  rcases hcase with ⟨-, h2, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, r, hr⟩
  · linarith
  · linarith
  · have hmem := hS.mem r (y - P.d) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hr] at hmem
    have h4 := abs_le.1 (P.abs_hA_le_of_lt_gA hu0 hu1 hmem.1)
    linarith [h4.2]

/-- The arc `β` and the right finger are disjoint, up to their ends. -/
theorem beta_ne_fingerB {u x y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x)
    (hx' : x < sa + 1 - sb - 2 * P.d) (hy : 0 ≤ y) (hy' : y < 2 * P.d) :
    arc K (sb + P.d) (-2) x ≠
      chartArc e P.d (fun t => 1 - (1 - u) * (1 - P.κ (-P.w t))) (fun t => -P.hA t) y := by
  intro heq
  obtain ⟨hz, hcase⟩ := hS.arc_lower_eq_chartArc
    (g := fun t => 1 - (1 - u) * (1 - P.κ (-P.w t))) hx hx'.le hy hy'.le
    (le_trans (P.κ_mem _).1 (P.gB_mem hu0 hu1 _).1) (P.gB_mem hu0 hu1 _).2 heq
  rcases hcase with ⟨-, -, h3⟩ | ⟨-, h2, -⟩ | ⟨-, -, r, hr⟩
  · linarith
  · linarith
  · have hmem := hS.mem r (y - P.d) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hr] at hmem
    have h4 := abs_le.1 (P.abs_hA_le_of_gB_lt hu0 hu1 hmem.2)
    have hz' : (-2 : ℝ) = -P.hA (y - P.d) := hz
    linarith [h4.2]

/-- The arc `β` and the left finger are disjoint, up to their ends. -/
theorem beta_ne_fingerA {u x y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 ≤ x)
    (hx' : x < sa + 1 - sb - 2 * P.d) (hy : 0 ≤ y) (hy' : y < 2 * P.d) :
    arc K (sb + P.d) (-2) x ≠ chartArc e P.d (fun t => (1 - u) * P.κ (P.w t)) P.hA y := by
  intro heq
  obtain ⟨hz, hcase⟩ := hS.arc_lower_eq_chartArc
    (g := fun t => (1 - u) * P.κ (P.w t)) hx hx'.le hy hy'.le
    (P.gA_mem hu0 hu1 _).1 (le_trans (P.gA_mem hu0 hu1 _).2 (P.κ_mem _).2) heq
  rcases hcase with ⟨-, -, h3⟩ | ⟨-, h2, -⟩ | ⟨-, -, r, hr⟩
  · linarith
  · linarith
  · have hmem := hS.mem r (y - P.d) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [← hr] at hmem
    have h4 := abs_le.1 (P.abs_hA_le_of_lt_gA hu0 hu1 hmem.1)
    linarith [h4.1]

/-- The two fingers are disjoint. -/
theorem fingerB_ne_fingerA {u x y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    chartArc e P.d (fun t => 1 - (1 - u) * (1 - P.κ (-P.w t))) (fun t => -P.hA t) x ≠
      chartArc e P.d (fun t => (1 - u) * P.κ (P.w t)) P.hA y := by
  intro heq
  obtain ⟨-, h3, -⟩ := hS.chartArc_inj heq
  have h4 := P.gA_lt hu0 hu1 (x - P.d)
  have h5 := P.lt_gB hu0 hu1 (x - P.d)
  have h3' : 1 - (1 - u) * (1 - P.κ (-P.w (x - P.d))) = (1 - u) * P.κ (P.w (x - P.d)) := h3
  linarith

/-- **The upper curve is a core curve.** -/
theorem isCoreSystem_upper :
    IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => upper K e P sa sb) := by
  have hd := P.d_pos
  have h1' := hS.lt_sb
  have h2' := hS.lt_sa
  refine isCoreSystem_pieceCurve (upperPiece K e P sa) (Equiv.swap 0 1) 0 (ρ := P.d / 4)
    (by linarith) ?_ hS.upperLength_pos hS.upper_join ?_ ?_ ?_
  · intro p
    fin_cases p
    · exact hS.contMDiff_arc (sa + P.d) 2
    · exact hS.contMDiff_chartArc P.contDiff_κ (contDiff_const.sub P.contDiff_χ)
  · intro p x _ _
    fin_cases p
    · exact hS.injective_mfderiv_arc (sa + P.d) 2 x
    · exact hS.injective_mfderiv_chartArc P.contDiff_κ (contDiff_const.sub P.contDiff_χ) x
  · refine inj_of_lt ?_ ?_
    · intro p x y hx hx' hy hy' heq
      fin_cases p
      · have hx'' : x < sb - sa - 2 * P.d := hx'
        have hy'' : y < sb - sa - 2 * P.d := hy'
        exact hS.arc_inj (s₀ := sa + P.d) (z := 2) (abs_lt.2 ⟨by linarith, by linarith⟩) heq
      · exact (hS.chartArc_inj (g := P.κ) (z := fun t => 2 - P.χ t) (g' := P.κ)
          (z' := fun t => 2 - P.χ t) heq).1
    · intro p q hpq x y hx hx' hy hy' heq
      fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | skip
      exact hS.upper_off hx hx' hy hy' heq
  · intro p x _ _
    fin_cases p
    · exact hS.isInteriorPoint_arc (sa + P.d) 2 x
    · exact hS.isInteriorPoint_chartArc P.κ (fun t => 2 - P.χ t) x

/-- **The lower curve is a core curve.** -/
theorem isCoreSystem_lower :
    IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => lower K e P sa sb) := by
  have hd := P.d_pos
  have h1' := hS.lt_sb
  have h2' := hS.lt_sa
  have hκ : ContDiff ℝ ∞ fun t : ℝ => P.κ (-t) := P.contDiff_κ.comp contDiff_neg
  have hχ : ContDiff ℝ ∞ fun t : ℝ => -(2 - P.χ t) := (contDiff_const.sub P.contDiff_χ).neg
  refine isCoreSystem_pieceCurve (lowerPiece K e P sb) (Equiv.swap 0 1) 0 (ρ := P.d / 4)
    (by linarith) ?_ hS.lowerLength_pos hS.lower_join ?_ ?_ ?_
  · intro p
    fin_cases p
    · exact hS.contMDiff_arc (sb + P.d) (-2)
    · exact hS.contMDiff_chartArc hκ hχ
  · intro p x _ _
    fin_cases p
    · exact hS.injective_mfderiv_arc (sb + P.d) (-2) x
    · exact hS.injective_mfderiv_chartArc hκ hχ x
  · refine inj_of_lt ?_ ?_
    · intro p x y hx hx' hy hy' heq
      fin_cases p
      · have hx'' : x < sa + 1 - sb - 2 * P.d := hx'
        have hy'' : y < sa + 1 - sb - 2 * P.d := hy'
        exact hS.arc_inj (s₀ := sb + P.d) (z := -2) (abs_lt.2 ⟨by linarith, by linarith⟩) heq
      · exact (hS.chartArc_inj (g := fun t => P.κ (-t)) (z := fun t => -(2 - P.χ t))
          (g' := fun t => P.κ (-t)) (z' := fun t => -(2 - P.χ t)) heq).1
    · intro p q hpq x y hx hx' hy hy' heq
      fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | skip
      exact hS.lower_off hx hx' hy hy' heq
  · intro p x _ _
    fin_cases p
    · exact hS.isInteriorPoint_arc (sb + P.d) (-2) x
    · exact hS.isInteriorPoint_chartArc (fun t => P.κ (-t)) (fun t => -(2 - P.χ t)) x

/-- **The fingered curves form a smooth family of core curves.** -/
theorem isCoreFamily_fingered :
    IsCoreFamily (I.prod 𝓘(ℝ, ℝ)) (fun u (_ : Fin 1) => fingered K e P sa sb u) := by
  have hd := P.d_pos
  have h1' := hS.lt_sb
  have h2' := hS.lt_sa
  have hρ : 0 < P.d / 4 := by linarith
  refine ⟨fun _ => contMDiff_pieceCurve (fun p x u => fingerPiece K e P sa sb u p x)
    (finRotate 4) 0 hρ ?_ hS.fingerLength_pos
    (fun p x hx => funext fun u => hS.finger_join u p x hx), fun u hu => ?_⟩
  · intro p
    fin_cases p
    · exact (hS.contMDiff_arc (sa + P.d) 2).comp contDiff_snd.contMDiff
    · exact hS.contMDiff_chartArc_family (G := fun q => 1 - (1 - q.1) * (1 - P.κ (-P.w q.2)))
        P.contDiff_gB P.contDiff_hA.neg
    · exact (hS.contMDiff_arc (sb + P.d) (-2)).comp contDiff_snd.contMDiff
    · exact hS.contMDiff_chartArc_family (G := fun q => (1 - q.1) * P.κ (P.w q.2))
        P.contDiff_gA P.contDiff_hA
  · obtain ⟨hu0, hu1⟩ := hu
    have hgA : ContDiff ℝ ∞ fun t : ℝ => (1 - u) * P.κ (P.w t) :=
      contDiff_const.mul (P.contDiff_κ.comp P.contDiff_w)
    have hgB : ContDiff ℝ ∞ fun t : ℝ => 1 - (1 - u) * (1 - P.κ (-P.w t)) :=
      contDiff_const.sub (contDiff_const.mul
        (contDiff_const.sub (P.contDiff_κ.comp P.contDiff_w.neg)))
    refine isCoreSystem_pieceCurve (fingerPiece K e P sa sb u) (finRotate 4) 0 hρ ?_
      hS.fingerLength_pos (hS.finger_join u) ?_ ?_ ?_
    · intro p
      fin_cases p
      · exact hS.contMDiff_arc (sa + P.d) 2
      · exact hS.contMDiff_chartArc hgB P.contDiff_hA.neg
      · exact hS.contMDiff_arc (sb + P.d) (-2)
      · exact hS.contMDiff_chartArc hgA P.contDiff_hA
    · intro p x _ _
      fin_cases p
      · exact hS.injective_mfderiv_arc (sa + P.d) 2 x
      · exact hS.injective_mfderiv_chartArc hgB P.contDiff_hA.neg x
      · exact hS.injective_mfderiv_arc (sb + P.d) (-2) x
      · exact hS.injective_mfderiv_chartArc hgA P.contDiff_hA x
    · refine inj_of_lt ?_ ?_
      · intro p x y hx hx' hy hy' heq
        fin_cases p
        · have hx'' : x < sb - sa - 2 * P.d := hx'
          have hy'' : y < sb - sa - 2 * P.d := hy'
          exact hS.arc_inj (s₀ := sa + P.d) (z := 2) (abs_lt.2 ⟨by linarith, by linarith⟩) heq
        · exact (hS.chartArc_inj (g := fun t => 1 - (1 - u) * (1 - P.κ (-P.w t)))
            (z := fun t => -P.hA t) (g' := fun t => 1 - (1 - u) * (1 - P.κ (-P.w t)))
            (z' := fun t => -P.hA t) heq).1
        · have hx'' : x < sa + 1 - sb - 2 * P.d := hx'
          have hy'' : y < sa + 1 - sb - 2 * P.d := hy'
          exact hS.arc_inj (s₀ := sb + P.d) (z := -2) (abs_lt.2 ⟨by linarith, by linarith⟩) heq
        · exact (hS.chartArc_inj (g := fun t => (1 - u) * P.κ (P.w t)) (z := P.hA)
            (g' := fun t => (1 - u) * P.κ (P.w t)) (z' := P.hA) heq).1
      · intro p q hpq x y hx hx' hy hy' heq
        fin_cases p <;> fin_cases q <;> first | exact absurd hpq (by decide) | skip
        · exact hS.alpha_ne_fingerB hu0 hu1 hx hx' hy hy' heq
        · have h3 : (arc K (sa + P.d) 2 x).2 = (arc K (sb + P.d) (-2) y).2 :=
            congrArg Prod.snd heq
          simp only [arc] at h3
          norm_num at h3
        · exact hS.alpha_ne_fingerA hu0 hu1 hx hx' hy hy' heq
        · exact hS.beta_ne_fingerB hu0 hu1 hy hy' hx hx' heq.symm
        · exact hS.fingerB_ne_fingerA hu0 hu1 heq
        · exact hS.beta_ne_fingerA hu0 hu1 hx hx' hy hy' heq
    · intro p x _ _
      fin_cases p
      · exact hS.isInteriorPoint_arc (sa + P.d) 2 x
      · exact hS.isInteriorPoint_chartArc (fun t => 1 - (1 - u) * (1 - P.κ (-P.w t)))
          (fun t => -P.hA t) x
      · exact hS.isInteriorPoint_arc (sb + P.d) (-2) x
      · exact hS.isInteriorPoint_chartArc (fun t => (1 - u) * P.κ (P.w t)) P.hA x

end Setup

end CoreSystems

end Skein.StripSwap
