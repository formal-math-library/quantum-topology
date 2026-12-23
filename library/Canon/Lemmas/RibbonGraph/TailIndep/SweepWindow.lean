/-
The window of an event of a generic sweep: a ribbon that runs along the static curve of the
event, in the charts of the sweep.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.EventWindow
import Canon.Lemmas.RibbonGraph.TailIndep.StaticCurves
import Canon.Lemmas.RibbonGraph.TailIndep.SweepTransversal

/-!
# The window of an event of a sweep

At an event of a generic sweep the core of the moving tail passes through a point of a static
curve. `RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_window` describes, near this
point, any family of framed curves that runs along the static curve through an affine change
of the parameter (as the ribbons of the diagrams cut along the systems of the sweep do), in the
charts of the sweep (`RibbonGraphB.affineChart` with the cores, the shortened rows and the
normals `RibbonGraphB.Diagram.TailSystem.Sweep.normal` of the sweep): for a suitable shear of
the normals, a tube of a given half-width `r` and all small squeeze factors `μ₀`, it gives the
clauses of `RibbonGraphB.Diagram.ChartEvent` on the window of the ribbon and the sides of the
cable on which the ribbon lies shortly before and shortly after the event. It is
`RibbonGraphB.exists_chartWindow` for the static curve; the crossing is nondegenerate by
`RibbonGraphB.Diagram.TailSystem.Sweep.IsGeneric.exists_normal_transversal`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- **The window of an event of a generic sweep.** Let `p₀` be an event of a sweep, generic
with respect to the static curves of its system of tails, on the static curve `i₀`; let
`u ↦ α u + β` be an affine change of the parameter with `α ≠ 0` that maps `u₀` to the parameter
`p₀.2` of the event, and `ν₀` a smooth framing along the static curve, independent of its
velocity at the event. Let `x₀`, `r > 0` and `cmin` be numbers. Then there are a shear `lam` of
the normals with `|lam| ≤ 1`, signs `e` and `σ`, a unit vector `v₀` and positive constants
`κ ≥ cmin`, `C`, `L`, `η < η₁`, `ε` such that for every squeeze factor `μ₀ ≤ ε` and every
family of framed curves `γ'`, `ν'` that is the static curve with the framing `ν₀` at `α u + β`
for the parameters `u` within `η₁` of `u₀`, in the charts of the sweep with the squeeze factor
`μ₀` and the shear `lam`, with the first coordinate counted from `x₀`: the window
`|u - u₀| ≤ C μ₀` is at most half as long as `|u - u₀| ≤ η`; at every time `s` within `2 κ μ₀`
of the time `p₀.1` of the event and every parameter within `η` of `u₀` the curve lies at a
height at which the cores move, its first coordinate has a derivative of the sign `e` and the
flat part of its framing vector lies on the side `v₀`; its first coordinate passes from beyond
`x₀ - e r` to beyond `x₀ + e r` on the window, where its second coordinate is at most `L μ₀` in
absolute value; and where its first coordinate is within `r / 16` of `x₀` on the window, its
second coordinate has the sign `σ` at the time `p₀.1 - κ μ₀` and the sign `-σ` at the time
`p₀.1 + κ μ₀`. -/
theorem IsGeneric.exists_window
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁))
    {i₀ : Fin D.graph.ribbons ⊕ D.graph.Leg} {p₀ : ℝ × ℝ}
    (hev : S.IsEvent τ.staticCurve (τ.staticEnd c S.z₁) i₀ p₀)
    {α β u₀ η₁ : ℝ} {ν₀ : ℝ → ℝ × ℝ × ℝ} (hα : α ≠ 0) (hu₀ : α * u₀ + β = p₀.2)
    (hη₁ : 0 < η₁) (hν₀ : ContDiff ℝ ∞ ν₀)
    (hind : LinearIndependent ℝ ![deriv (τ.staticCurve i₀) p₀.2, ν₀ p₀.2])
    (x₀ : ℝ) {r : ℝ} (hr : 0 < r) (cmin : ℝ) :
    ∃ lam : ℝ, |lam| ≤ 1 ∧ ∃ (e σ : ℝ) (v₀ : ℝ × ℝ) (κ C L η ε : ℝ),
      (e = 1 ∨ e = -1) ∧ (σ = 1 ∨ σ = -1) ∧ v₀.1 ^ 2 + v₀.2 ^ 2 = 1 ∧ cmin ≤ κ ∧ 0 < κ ∧
      0 < C ∧ 0 < L ∧ 0 < η ∧ η < η₁ ∧ 0 < ε ∧
      ∀ μ₀ ∈ Ioc 0 ε, ∀ γ' ν' : ℝ × ℝ → ℝ × ℝ × ℝ,
        (∀ y : ℝ × ℝ, |y.2 - u₀| < η₁ →
          γ' y = τ.staticCurve i₀ (α * y.2 + β) ∧ ν' y = ν₀ (α * y.2 + β)) →
        2 * (C * μ₀) ≤ η ∧
        (∀ s ∈ Icc (p₀.1 - 2 * κ * μ₀) (p₀.1 + 2 * κ * μ₀),
          (∀ t ∈ Icc (u₀ - η) (u₀ + η), (γ' (s, t)).2.2 ∈ Ioo S.b S.z₀ ∧
            0 < e * deriv (fun t =>
              (chartCoord S.A (S.rows μ₀) (S.normal lam) x₀ (s, γ' (s, t))).1) t ∧
            0 < (ChartDip.flat (deriv (fun t =>
                  chartCoord S.A (S.rows μ₀) (S.normal lam) x₀ (s, γ' (s, t))) t)
                (chartFrame S.A (S.rows μ₀) (S.normal lam) x₀
                  (s, chartCoord S.A (S.rows μ₀) (S.normal lam) x₀ (s, γ' (s, t)),
                    ν' (s, t)))).1 * v₀.1 +
              (ChartDip.flat (deriv (fun t =>
                  chartCoord S.A (S.rows μ₀) (S.normal lam) x₀ (s, γ' (s, t))) t)
                (chartFrame S.A (S.rows μ₀) (S.normal lam) x₀
                  (s, chartCoord S.A (S.rows μ₀) (S.normal lam) x₀ (s, γ' (s, t)),
                    ν' (s, t)))).2 * v₀.2) ∧
          r ≤ e * (x₀ - (chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
            (s, γ' (s, u₀ - C * μ₀))).1) ∧
          r ≤ e * ((chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
            (s, γ' (s, u₀ + C * μ₀))).1 - x₀) ∧
          ∀ t ∈ Icc (u₀ - C * μ₀) (u₀ + C * μ₀),
            |(chartCoord S.A (S.rows μ₀) (S.normal lam) x₀ (s, γ' (s, t))).2.1| ≤ L * μ₀) ∧
        (∀ t ∈ Icc (u₀ - C * μ₀) (u₀ + C * μ₀),
          |(chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
              (p₀.1 - κ * μ₀, γ' (p₀.1 - κ * μ₀, t))).1 - x₀| ≤ r / 16 →
            0 < σ * (chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
              (p₀.1 - κ * μ₀, γ' (p₀.1 - κ * μ₀, t))).2.1) ∧
        ∀ t ∈ Icc (u₀ - C * μ₀) (u₀ + C * μ₀),
          |(chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
              (p₀.1 + κ * μ₀, γ' (p₀.1 + κ * μ₀, t))).1 - x₀| ≤ r / 16 →
            σ * (chartCoord S.A (S.rows μ₀) (S.normal lam) x₀
              (p₀.1 + κ * μ₀, γ' (p₀.1 + κ * μ₀, t))).2.1 < 0 := by
  have hheight := hgen.height_mem i₀ p₀ hev
  -- the static family
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ × ℝ → ℝ × ℝ × ℝ, γ = fun y => τ.staticCurve i₀ (α * y.2 + β) :=
    ⟨_, rfl⟩
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ × ℝ → ℝ × ℝ × ℝ, ν = fun y => ν₀ (α * y.2 + β) := ⟨_, rfl⟩
  have hlin : ContDiff ℝ ∞ fun y : ℝ × ℝ => α * y.2 + β :=
    (contDiff_const.mul contDiff_snd).add contDiff_const
  have hγ : ContDiff ℝ ∞ γ := by
    rw [hγdef]
    exact (τ.contDiff_staticCurve i₀).comp hlin
  have hν : ContDiff ℝ ∞ ν := by
    rw [hνdef]
    exact hν₀.comp hlin
  have hγ0 : γ (p₀.1, u₀) = τ.staticCurve i₀ p₀.2 := by
    rw [hγdef]
    simp only
    rw [hu₀]
  have hz : (γ (p₀.1, u₀)).2.2 = (τ.staticCurve i₀ p₀.2).2.2 := by rw [hγ0]
  -- the row at the event
  have hzb : S.b < (τ.staticCurve i₀ p₀.2).2.2 := hheight.1
  have hzz : (τ.staticCurve i₀ p₀.2).2.2 < S.z₀ := hheight.2
  have hw0 : S.w (τ.staticCurve i₀ p₀.2).2.2 ≠ 0 :=
    S.isRuled.row_ne_zero (by linarith [S.a_pos, S.a_lt])
      (by linarith [S.z₀_lt, S.z₁_lt])
  have hwpos : 0 < (S.w (τ.staticCurve i₀ p₀.2).2.2).1 ^ 2 +
      (S.w (τ.staticCurve i₀ p₀.2).2.2).2 ^ 2 := by
    by_contra hn
    have h3 : (S.w (τ.staticCurve i₀ p₀.2).2.2).1 = 0 := by
      nlinarith [sq_nonneg (S.w (τ.staticCurve i₀ p₀.2).2.2).1,
        sq_nonneg (S.w (τ.staticCurve i₀ p₀.2).2.2).2]
    have h4 : (S.w (τ.staticCurve i₀ p₀.2).2.2).2 = 0 := by
      nlinarith [sq_nonneg (S.w (τ.staticCurve i₀ p₀.2).2.2).1,
        sq_nonneg (S.w (τ.staticCurve i₀ p₀.2).2.2).2]
    exact hw0 (Prod.ext h3 h4)
  -- the crossing is nondegenerate, for a suitable shear of the normals
  obtain ⟨h0', hdet', lam, hlam, htan⟩ :=
    hgen.exists_normal_transversal hev (τ.contDiff_staticCurve i₀) hα hu₀
  have h0 : ((γ (p₀.1, u₀)).1, (γ (p₀.1, u₀)).2.1) - S.A (p₀.1, (γ (p₀.1, u₀)).2.2) = 0 := by
    rw [hγdef]
    exact h0'
  have hdet : (fderiv ℝ (fun y : ℝ × ℝ => ((γ y).1, (γ y).2.1) - S.A (y.1, (γ y).2.2))
      (p₀.1, u₀)).det ≠ 0 := by
    rw [hγdef]
    exact hdet'
  have htan' : det₂ (fderiv ℝ (fun y : ℝ × ℝ => ((γ y).1, (γ y).2.1) -
      S.A (y.1, (γ y).2.2)) (p₀.1, u₀) (0, 1))
      (S.normal lam (p₀.1, (τ.staticCurve i₀ p₀.2).2.2)) ≠ 0 := by
    rw [hγdef]
    exact htan
  have hlam' : |lam| ≤ 1 := by
    rcases hlam with rfl | rfl <;> simp
  -- the rows and the normals are independent at the event
  have hd : det₂ ((fun y : ℝ × ℝ => S.w y.2) (p₀.1, (τ.staticCurve i₀ p₀.2).2.2))
      (S.normal lam (p₀.1, (τ.staticCurve i₀ p₀.2).2.2)) ≠ 0 := by
    rw [S.normal_of_ge lam (p := (p₀.1, (τ.staticCurve i₀ p₀.2).2.2)) hzb.le]
    have e : det₂ (S.w (τ.staticCurve i₀ p₀.2).2.2)
        ((-(S.w (τ.staticCurve i₀ p₀.2).2.2).2, (S.w (τ.staticCurve i₀ p₀.2).2.2).1) +
          lam • S.w (τ.staticCurve i₀ p₀.2).2.2) =
        (S.w (τ.staticCurve i₀ p₀.2).2.2).1 ^ 2 + (S.w (τ.staticCurve i₀ p₀.2).2.2).2 ^ 2 := by
      simp only [det₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    simp only
    rw [e]
    exact hwpos.ne'
  -- the framing is independent of the velocity
  have hind' : LinearIndependent ℝ ![deriv (fun t => γ (p₀.1, t)) u₀, ν (p₀.1, u₀)] := by
    have h1 : HasDerivAt (τ.staticCurve i₀) (deriv (τ.staticCurve i₀) p₀.2) (α * u₀ + β) := by
      rw [hu₀]
      exact (((τ.contDiff_staticCurve i₀).differentiable (by simp)) p₀.2).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ => α * u + β) α u₀ := by
      simpa using ((hasDerivAt_id u₀).const_mul α).add_const β
    have h3 : deriv (fun t => γ (p₀.1, t)) u₀ = α • deriv (τ.staticCurve i₀) p₀.2 := by
      rw [hγdef]
      exact (h1.scomp u₀ h2).deriv
    have h4 : ν (p₀.1, u₀) = ν₀ p₀.2 := by
      rw [hνdef]
      simp only
      rw [hu₀]
    rw [h3, h4]
    rw [LinearIndependent.pair_iff] at hind ⊢
    intro a b hab
    rw [smul_smul] at hab
    obtain ⟨k1, k2⟩ := hind _ _ hab
    exact ⟨(mul_eq_zero.1 k1).resolve_right hα, k2⟩
  -- the neighbourhood on which the family runs along the static curve
  have hN₀ : {y : ℝ × ℝ | |y.2 - u₀| < η₁} ∈ 𝓝 (p₀.1, u₀) := by
    refine IsOpen.mem_nhds ?_ ?_
    · exact isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const))
        continuous_const
    · simpa using hη₁
  -- the heights near the event
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ, ζ = min ((τ.staticCurve i₀ p₀.2).2.2 - S.b)
    (S.z₀ - (τ.staticCurve i₀ p₀.2).2.2) / 2 := ⟨_, rfl⟩
  have hmpos : 0 < min ((τ.staticCurve i₀ p₀.2).2.2 - S.b)
      (S.z₀ - (τ.staticCurve i₀ p₀.2).2.2) := lt_min (by linarith) (by linarith)
  have hζ : 0 < ζ := by
    rw [hζdef]
    exact half_pos hmpos
  have hζmem : ∀ z' : ℝ, |z' - (τ.staticCurve i₀ p₀.2).2.2| ≤ ζ → z' ∈ Ioo S.b S.z₀ := by
    intro z' hz'
    have h1 : ζ < (τ.staticCurve i₀ p₀.2).2.2 - S.b := by
      rw [hζdef]
      have := min_le_left ((τ.staticCurve i₀ p₀.2).2.2 - S.b)
        (S.z₀ - (τ.staticCurve i₀ p₀.2).2.2)
      linarith
    have h2 : ζ < S.z₀ - (τ.staticCurve i₀ p₀.2).2.2 := by
      rw [hζdef]
      have := min_le_right ((τ.staticCurve i₀ p₀.2).2.2 - S.b)
        (S.z₀ - (τ.staticCurve i₀ p₀.2).2.2)
      linarith
    obtain ⟨k1, k2⟩ := abs_le.1 hz'
    exact ⟨by linarith, by linarith⟩
  obtain ⟨e, σ, v₀, c', C, L, η, r₀, he, hσ, hv₀, hcmin, hc', hC, hL, hη, hr₀, hwin⟩ :=
    exists_chartWindow (K := S.A) (w := fun y : ℝ × ℝ => S.w y.2) (n := S.normal lam)
      (x₀ := x₀) isOpen_univ S.contDiff.contDiffOn
      (S.isRuled.contDiff_row.comp contDiff_snd).contDiffOn (S.contDiff_normal lam).contDiffOn
      (mem_univ p₀.1) hγ.contDiffAt hν.contDiffAt hz hd h0 hdet htan' hind' hζ hN₀ (cmin / r)
  -- the window lies in the neighbourhood
  have hηlt : η < η₁ := by
    obtain ⟨-, hs, -, -⟩ := hwin 1 r₀ one_pos hr₀ (by rw [one_mul])
      (fun y : ℝ × ℝ => S.w y.2) γ ν (fun s _ z' _ => (one_smul ℝ _).symm)
      (fun y _ => ⟨rfl, rfl⟩)
    have h := ((hs p₀.1 ⟨by linarith [mul_pos hc' (mul_pos one_pos hr₀)],
      by linarith [mul_pos hc' (mul_pos one_pos hr₀)]⟩).2.1 (u₀ + η)
        ⟨by linarith, le_rfl⟩).1
    have h' : |u₀ + η - u₀| < η₁ := h
    rwa [add_sub_cancel_left, abs_of_pos hη] at h'
  refine ⟨lam, hlam', e, σ, v₀, c' * r, C * r, L * r, η, r₀ / r, he, hσ, hv₀,
    (div_le_iff₀ hr).1 hcmin, mul_pos hc' hr, mul_pos hC hr, mul_pos hL hr, hη, hηlt,
    div_pos hr₀ hr, fun μ₀ hμ γ' ν' hfam => ?_⟩
  have hle : μ₀ * r ≤ r₀ := (le_div_iff₀ hr).1 hμ.2
  have hsqz : ∀ s ∈ (univ : Set ℝ), ∀ z' : ℝ, |z' - (τ.staticCurve i₀ p₀.2).2.2| ≤ ζ →
      S.rows μ₀ (s, z') = μ₀ • (fun y : ℝ × ℝ => S.w y.2) (s, z') := by
    intro s _ z' hz'
    have := hζmem z' hz'
    exact S.rows_of_mem μ₀ (p := (s, z')) ⟨this.1.le, this.2.le⟩
  have hfam' : ∀ y ∈ {y : ℝ × ℝ | |y.2 - u₀| < η₁}, γ' y = γ y ∧ ν' y = ν y := by
    intro y hy
    rw [hγdef, hνdef]
    exact hfam y hy
  have key := hwin μ₀ r hμ.1 hr hle (S.rows μ₀) γ' ν' hsqz hfam'
  have e1 : C * (μ₀ * r) = C * r * μ₀ := by ring
  have e2 : 2 * c' * (μ₀ * r) = 2 * (c' * r) * μ₀ := by ring
  have e3 : c' * (μ₀ * r) = c' * r * μ₀ := by ring
  have e4 : L * (μ₀ * r) = L * r * μ₀ := by ring
  rw [e1, e2, e3, e4] at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  refine ⟨k1, fun s hs => ?_, k3, k4⟩
  obtain ⟨-, j1, j2, j3, j4⟩ := k2 s hs
  exact ⟨fun t ht => ⟨hζmem _ (j1 t ht).2.1, (j1 t ht).2.2.1, (j1 t ht).2.2.2⟩, j2, j3, j4⟩

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
