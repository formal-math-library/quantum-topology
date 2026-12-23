/-
From a picture of a family of core systems over a disc to a change of marked shadows.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.DiscChart
import Canon.Lemmas.Skein.MarkedReidemeister.EventChange
import Canon.Lemmas.Skein.MarkedReidemeister.EventPicture
import Canon.Lemmas.Skein.MarkedReidemeister.MarkSurgery
import Canon.Lemmas.Skein.MarkedReidemeister.ShadowStep

/-!
# The change of marked shadows at an event

Let `C` be a family of core systems, of period `1`, in the total space of a fibred map to a
surface, and let `K` be a picture of the family over a round disc of the base chart of a fibre
chart (`Skein.Fibred.IsDiscPicture`).  Let `a'` and `b'` be two times and `χ` a bump function of
the plane at the centre of the disc.  The hybrid cores are the cores of the time `b'` where
`χ = 1` and the cores of the time `a'` where `χ = 0`; their shadows are shown by the hybrid of
the pictures of the two times.  If the picture of the time `a'` and the hybrid picture differ
only inside a smaller round disc, which meets both in the same arcs, then every marked shadow
of the cores of the time `a'` comes with a marked shadow of the hybrid cores which has the same
marks off the arcs, and the two are in the situation of `Skein.Fibred.IsEventChange`: the move
between them can be read off the two plane pictures.

## Main results

* `Skein.Fibred.IsDiscPicture.showsOverDisc`: a picture of a family shows the shadows of the
  curves read at times depending on the parameter.
* `Skein.Fibred.IsDiscPicture.exists_isEventChange`: the statement above.
* `Skein.Fibred.chartHeight_slowCurves_lt`: the order of the heights of two branches along two
  arcs, for the cores of a time and for the hybrid cores.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {γ : Fin n → ℝ → M}
  {P : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {Cf : ℝ → Fin n → ℝ → M}
  {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {x₀ : EuclideanSpace ℝ (Fin 2)} {R₀ R : ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Two parameter points with the same shadow are both in the open disc of a picture over the
disc, or both outside it. -/
theorem ShowsOverDisc.mem_ball_iff_of_proj_eq (h : ShowsOverDisc p e γ P x₀ R)
    (he : e.target = univ) {l m : Fin n} {u v : ℝ} (heq : p (γ l u) = p (γ m v)) :
    P l u ∈ Metric.ball x₀ R ↔ P m v ∈ Metric.ball x₀ R := by
  have key : ∀ {l m : Fin n} {u v : ℝ}, p (γ l u) = p (γ m v) → P l u ∈ Metric.ball x₀ R →
      P m v ∈ Metric.ball x₀ R := by
    intro l m u v heq hu
    have hu' : P l u ∈ Metric.closedBall x₀ R := Metric.ball_subset_closedBall hu
    have hv' : P m v ∈ Metric.closedBall x₀ R := by
      rw [← h.mem_symm_image_iff he, ← heq, h.mem_symm_image_iff he]
      exact hu'
    rw [← (h.proj_eq_iff hu' hv').1 heq]
    exact hu
  exact ⟨key heq, key heq.symm⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] in
/-- **A picture shows the curves read at varying times.**  Let `K` be a picture of the family
`C` over a round disc, and let `τ` assign to every parameter point a time of `[0, 1]`, so that
the plane curves `u ↦ K (τ l u) l u` are continuous.  Then these plane curves show the shadows
of the curves `u ↦ C (τ l u) l (u / 2π)`, of period `2π`, over every smaller round disc with
the same centre. -/
theorem IsDiscPicture.showsOverDisc (hK : IsDiscPicture p e Cf K x₀ R₀) (hR : R ≤ R₀)
    {τ : Fin n → ℝ → ℝ} (hτ : ∀ l u, τ l u ∈ Icc (0 : ℝ) 1)
    (hcont : ∀ l, Continuous fun u => K (τ l u) l u) :
    ShowsOverDisc p e (fun l u => Cf (τ l u) l (u / (2 * Real.pi))) (fun l u => K (τ l u) l u)
      x₀ R := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h2 : ∀ u : ℝ, 2 * Real.pi * (u / (2 * Real.pi)) = u := fun u => mul_div_cancel₀ u hpi
  refine ⟨hcont, fun l u hu => ?_, fun l u hs hu => ?_⟩
  · have h1 := hK.eq_of_mem (τ l u) (hτ l u) l (u / (2 * Real.pi))
    rw [h2] at h1
    exact h1 (Metric.closedBall_subset_closedBall hR hu)
  · have h1 := hK.eq_of_mem' (τ l u) (hτ l u) l (u / (2 * Real.pi)) hs
      (Metric.closedBall_subset_closedBall hR hu)
    rwa [h2] at h1

/-- **The change of marked shadows at an event.**  Let `K` be a picture over the round disc of
radius `R₀` about `x₀` of the family `C` of core systems, `χ` a bump function at `x₀` of radius
`ρ ≤ R₀` with slope function `σ` at the time `c`, and `a'`, `b'` two times, such that the hybrid
cores `s ↦ C (a' + (b' - a') σ l s) l s` form a core system with regular shadows.  Suppose that
the picture of the time `a'` and the hybrid picture differ only inside the round disc of radius
`R ≤ R₀` about `x₀`, which meets both in the same arcs, that the bump function vanishes at the
points of the picture of the time `c` off the open arcs, and that no double point of the picture
of the time `a'` has a parameter point on the closed arcs which is not on the open arcs.  Then
for every marked shadow `D` of the cores of the time `a'` there are a marked shadow `D'` of the
hybrid cores and a fibre chart over the disc such that `D` and `D'` are in the situation of a
change over the disc read on the two pictures. -/
theorem IsDiscPicture.exists_isEventChange (hE' : Module.finrank ℝ E' = 2) (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) (hψ : IsFibreChart o p e ψ)
    (hK : IsDiscPicture p e Cf K x₀ R₀) {c a' b' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : Fin n → ℝ → ℝ} {ρ : ℝ} (hχ : IsBumpAt χ x₀ ρ)
    (hρ : ρ ≤ R₀) (hσ₁ : ∀ l s, p (Cf c l s) ∈ e.source → σ l s = χ (e (p (Cf c l s))))
    (hσ₀ : ∀ l s, p (Cf c l s) ∉ e.source → σ l s = 0) (hcore₁ : IsCoreSystem I (Cf a'))
    (hcore₂ : IsCoreSystem I fun l s => Cf (a' + (b' - a') * σ l s) l s)
    (hreg₂ : IsRegularOver o p (fun l s => Cf (a' + (b' - a') * σ l s) l s) univ)
    (hR : 0 < R) (hRR₀ : R ≤ R₀) {Cc O : Fin n → ℝ → Prop}
    (hch : CurvesChangedInDisc (K a') (hybridCurves K c χ a' b') x₀ R Cc O)
    (hOoff : ∀ l u, ¬ O l u → K c l u ∉ Metric.ball x₀ ρ)
    (hv : ∀ l m u v, ¬ SameParam l m u v → Cc l u → Cc m v → K a' l u = K a' m v → O l u)
    {D : MarkedDiagram J F n} (hD : D.IsMarkedShadow o p (slowCurves (Cf a'))) :
    ∃ (D' : MarkedDiagram J F n) (e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ₁ : EuclideanSpace ℝ (Fin 3) → M),
      IsEventChange o p e ψ e₁ ψ₁ (slowCurves (Cf a'))
        (slowCurves fun l s => Cf (a' + (b' - a') * σ l s) l s) D D' (K a')
        (hybridCurves K c χ a' b') x₀ R Cc O := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h2 : ∀ u : ℝ, 2 * Real.pi * (u / (2 * Real.pi)) = u := fun u => mul_div_cancel₀ u hpi
  have hsub : Metric.ball x₀ ρ ⊆ Metric.closedBall x₀ R₀ := fun y hy =>
    Metric.closedBall_subset_closedBall hρ (Metric.ball_subset_closedBall hy)
  -- the slope function is the bump function read on the picture of the time `c`
  have hσχ : ∀ l u, σ l (u / (2 * Real.pi)) = χ (K c l u) := by
    intro l u
    by_cases hin : K c l u ∈ Metric.closedBall x₀ R₀
    · have h1 := hK.eq_of_mem c hc l (u / (2 * Real.pi))
      rw [h2] at h1
      obtain ⟨hsrc, heq⟩ := h1 hin
      rw [hσ₁ l _ hsrc, heq]
    · have hχ0 : χ (K c l u) = 0 := hχ.eq_zero _ fun hb => hin (hsub hb)
      rw [hχ0]
      by_cases hsrc : p (Cf c l (u / (2 * Real.pi))) ∈ e.source
      · rw [hσ₁ l _ hsrc]
        refine hχ.eq_zero _ fun hb => hin ?_
        have h3 := hK.eq_of_mem' c hc l (u / (2 * Real.pi)) hsrc (hsub hb)
        rw [h2] at h3
        rw [h3]
        exact hsub hb
      · exact hσ₀ l _ hsrc
  -- the times at which the hybrid reads the family
  set τ : Fin n → ℝ → ℝ := fun l u => a' + (b' - a') * χ (K c l u) with hτdef
  have hτ : ∀ l u, τ l u ∈ Icc (0 : ℝ) 1 := by
    intro l u
    obtain ⟨h0, h1⟩ := hχ.mem_Icc (K c l u)
    constructor
    · simp only [hτdef]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) ha'.1, mul_nonneg h0 hb'.1]
    · simp only [hτdef]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha'.2),
        mul_nonneg h0 (sub_nonneg.2 hb'.2)]
  set γ₁ : Fin n → ℝ → M := slowCurves (Cf a') with hγ₁def
  set γ₂ : Fin n → ℝ → M := slowCurves fun l s => Cf (a' + (b' - a') * σ l s) l s with hγ₂def
  have hγ₂ : γ₂ = fun l u => Cf (τ l u) l (u / (2 * Real.pi)) := by
    funext l u
    simp only [hγ₂def, slowCurves_apply, hσχ, hτdef]
  -- the two pictures show the shadows of the two systems
  have hsh₁ : ShowsOverDisc p e γ₁ (K a') x₀ R :=
    hK.showsOverDisc hRR₀ (τ := fun _ _ => a') (fun _ _ => ha')
      fun l => (hK.contDiff_curve a' l).continuous
  have hsh₂ : ShowsOverDisc p e γ₂ (hybridCurves K c χ a' b') x₀ R := by
    rw [hγ₂]
    exact hK.showsOverDisc hRR₀ hτ
      fun l => (contDiff_hybridCurves hK.contDiff hχ.contDiff a' b' l).continuous
  -- the two systems are core systems of period `2π`
  have hcs₁ : IsCoreSystem I fun i s => γ₁ i (2 * Real.pi * s) := by
    simpa only [hγ₁def, slowCurves_two_pi_mul] using hcore₁
  have hcs₂ : IsCoreSystem I fun i s => γ₂ i (2 * Real.pi * s) := by
    simpa only [hγ₂def, slowCurves_two_pi_mul] using hcore₂
  have hreg₂' : IsRegularOver o p (fun i s => γ₂ i (2 * Real.pi * s)) univ := by
    simpa only [hγ₂def, slowCurves_two_pi_mul] using hreg₂
  -- the marks off the arcs are kept
  have hOper : ∀ l u, O l (u + 2 * Real.pi) ↔ O l u := fun l u => by
    rw [← hch.mem_ball_left, ← hch.mem_ball_left, hK.periodic a' l u]
  have hoff : ∀ l u, ¬ O l u → γ₂ l u = γ₁ l u := fun l u hu => by
    have h0 : χ (K c l u) = 0 := hχ.eq_zero _ (hOoff l u hu)
    rw [hγ₂]
    simp only [hτdef, h0, mul_zero, add_zero, hγ₁def, slowCurves_apply]
  have hnear : ∀ l m u v, p (γ₁ l u) = p (γ₁ m v) → ¬ SameParam l m u v → ¬ O l u →
      γ₂ l =ᶠ[𝓝 u] γ₁ l := by
    intro l m u v heq hne hOu
    have hCu : ¬ Cc l u := by
      intro hCu
      have hu' : K a' l u ∈ Metric.closedBall x₀ R := (hch.mem_closedBall_left l u).2 hCu
      have hv' : K a' m v ∈ Metric.closedBall x₀ R := by
        rw [← hsh₁.mem_symm_image_iff hψ.target_eq, ← heq, hsh₁.mem_symm_image_iff hψ.target_eq]
        exact hu'
      exact hOu (hv l m u v hne hCu ((hch.mem_closedBall_left m v).1 hv')
        ((hsh₁.proj_eq_iff hu' hv').1 heq))
    have hopen : ∀ᶠ u' in 𝓝 u, K a' l u' ∈ (Metric.closedBall x₀ R)ᶜ :=
      (hK.contDiff_curve a' l).continuous.continuousAt.eventually
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          fun hmem => hCu ((hch.mem_closedBall_left l u).1 hmem))
    filter_upwards [hopen] with u' hu'
    exact hoff l u' fun hO => hu' ((hch.mem_closedBall_left l u').2 (hch.closed_of_open hO))
  have hO : ∀ l m u v, p (γ₁ l u) = p (γ₁ m v) → ¬ SameParam l m u v → (O l u ↔ O m v) :=
    fun l m u v heq _ => by
      rw [← hch.mem_ball_left, ← hch.mem_ball_left]
      exact hsh₁.mem_ball_iff_of_proj_eq hψ.target_eq heq
  have hO' : ∀ l m u v, p (γ₂ l u) = p (γ₂ m v) → ¬ SameParam l m u v → (O l u ↔ O m v) :=
    fun l m u v heq _ => by
      rw [← hch.mem_ball_right, ← hch.mem_ball_right]
      exact hsh₂.mem_ball_iff_of_proj_eq hψ.target_eq heq
  obtain ⟨D', hD', hmarks⟩ :=
    hD.exists_of_off hE' hp hps hcs₁ hcs₂ hreg₂' hOper hoff hnear hO hO'
  -- the fibre chart over the disc
  obtain ⟨e₁, ψ₁, hψ₁, -, -, hdisc, hheight⟩ := hψ.exists_disc x₀ hR
  exact ⟨D', e₁, ψ₁, hD, hD', hcs₁, hcs₂, hψ, hψ₁, hψ₁.isDiscChart hps, hdisc, hheight, hsh₁,
    hsh₂, hch, hoff, hmarks⟩

/-! ### Slope functions and heights along arcs -/

variable {C : ℝ → Fin n → ℝ → M}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] in
/-- The values of the slope function of a bump function lie between `0` and `1`. -/
theorem slope_mem_Icc {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {σ : Fin n → ℝ → ℝ} {ρ c : ℝ}
    (hχ : IsBumpAt χ x₀ ρ) (hσ₁ : ∀ l s, p (C c l s) ∈ e.source → σ l s = χ (e (p (C c l s))))
    (hσ₀ : ∀ l s, p (C c l s) ∉ e.source → σ l s = 0) (l : Fin n) (s : ℝ) :
    σ l s ∈ Icc (0 : ℝ) 1 := by
  by_cases hs : p (C c l s) ∈ e.source
  · rw [hσ₁ l s hs]
    exact hχ.mem_Icc _
  · rw [hσ₀ l s hs]
    exact ⟨le_rfl, zero_le_one⟩

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] in
/-- **The order of the heights along two arcs.**  If at all times within `η` of `c` and all
parameters within `η` of `s₁` and `s₂` the curve `i` is higher than the curve `j` in a fibre
chart, then the same holds along two arcs of the circles of period `2π` within `π η` of
`2π s₁` and `2π s₂`, for the cores of a time `a'` and for the hybrid cores of two times
`a' ≤ b'`, all within `η` of `c`. -/
theorem chartHeight_slowCurves_lt {c η s₁ s₂ : ℝ} {i j : Fin n}
    (hη : ∀ u u' s s', |u - c| < η → |u' - c| < η → |s - s₁| < η → |s' - s₂| < η →
      chartHeight ψ (C u' j s') < chartHeight ψ (C u i s))
    {a' b' : ℝ} (hab : a' ≤ b') (ha : |a' - c| < η) (hb : |b' - c| < η) {σ : Fin n → ℝ → ℝ}
    (hσ : ∀ l s, σ l s ∈ Icc (0 : ℝ) 1) {a b a₂ b₂ : ℝ}
    (hsub : Icc a b ⊆ Icc (2 * Real.pi * s₁ - Real.pi * η) (2 * Real.pi * s₁ + Real.pi * η))
    (hsub' : Icc a₂ b₂ ⊆
      Icc (2 * Real.pi * s₂ - Real.pi * η) (2 * Real.pi * s₂ + Real.pi * η)) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a₂ b₂,
      chartHeight ψ (slowCurves (C a') j v) < chartHeight ψ (slowCurves (C a') i u) ∧
        chartHeight ψ (slowCurves (fun l s => C (a' + (b' - a') * σ l s) l s) j v) <
          chartHeight ψ (slowCurves (fun l s => C (a' + (b' - a') * σ l s) l s) i u) := by
  intro u hu v hv
  have hpi : 0 < Real.pi := Real.pi_pos
  have hη0 : 0 < η := lt_of_le_of_lt (abs_nonneg _) ha
  -- the parameters are within `η` of `s₁` and `s₂`
  have hpar : ∀ {w s : ℝ}, w ∈ Icc (2 * Real.pi * s - Real.pi * η)
      (2 * Real.pi * s + Real.pi * η) → |w / (2 * Real.pi) - s| < η := by
    intro w s hw
    have h1 : w / (2 * Real.pi) - s = (w - 2 * Real.pi * s) / (2 * Real.pi) := by
      field_simp
    rw [h1, abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith [hw.1, hw.2, mul_pos hpi hη0]
  -- the times of the hybrid are within `η` of `c`
  have htime : ∀ l s, |a' + (b' - a') * σ l s - c| < η := by
    intro l s
    obtain ⟨h0, h1⟩ := hσ l s
    obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
    obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
    have h2 : 0 ≤ (b' - a') * σ l s := mul_nonneg (sub_nonneg.2 hab) h0
    have h3 : 0 ≤ (b' - a') * (1 - σ l s) := mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h1)
    rw [abs_lt]
    constructor <;> nlinarith
  exact ⟨hη a' a' _ _ ha ha (hpar (hsub hu)) (hpar (hsub' hv)),
    hη _ _ _ _ (htime i _) (htime j _) (hpar (hsub hu)) (hpar (hsub' hv))⟩

end Skein.Fibred
