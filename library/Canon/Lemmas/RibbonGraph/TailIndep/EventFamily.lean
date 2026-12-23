/-
A ribbon of a smooth family of ribbons without coupons crosses a thin cable inside a tube of a
chart of space; the ribbon is pushed down the tube to the dip, and the pushed families are
families of diagrams.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.ChartDip
import Canon.Lemmas.RibbonGraph.EvalLaws.ReplaceWindow

/-!
# The dip of a ribbon that crosses a cable

`RibbonGraphB.Diagram.CableEvent E` is the normal form of an event: a smooth family of framed
curves `γ r (s, ·)`, numbered by the ribbons of the diagram `E` without coupons and with the
ends of `E`, together with a family of charts `Φ (s, ·)` of space, in the coordinates
`(x, y, z)` of the box of tangles. Inside the tube `|x - x₀| ≤ r`, `|y| ≤ ϱ`, `0 < z ≤ h₁` of
the chart the family consists of a thin cable in the plane `y = 0`, over `|x - x₀| ≤ r / 16`,
and of a window of the ribbon `ρ`, which crosses the tube along the `x`-axis above the height
`c₀`; below that height the chart is the rotation `RibbonGraphB.ofBox`. The window of `ρ` may
meet the cable, so the family need not be embedded.

The window of `ρ` is pushed down the tube, in the chart, to the dip
`FramedTangleB.dipCurve x₀ r ϱ c₀ σ`, on the side `σ` of the cable, and its framing is turned to
the direction `(0, -1, 0)` of the chart (`RibbonGraphB.Diagram.CableEvent.strand`,
`RibbonGraphB.Diagram.CableEvent.framing`): the stage `l ≤ 0` is the family itself, the stage
`l ≥ 1` the dip. Along a smooth path of parameters and stages on which the pushed window stays
on the side `σ` of the cable (`RibbonGraphB.Diagram.CableEvent.Admissible`), the pushed curves
are the ribbons of diagrams whose tangles are fixed-end isotopic
(`RibbonGraphB.Diagram.CableEvent.exists_fixedEndIsotopic`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace ChartDip

/-- The fraction by which the framing is flattened at the stage `l`: `0` for `l ≤ 0` and `1` for
`1 / 2 ≤ l`. -/
def stage₁ (l : ℝ) : ℝ :=
  Real.smoothTransition (2 * l)

/-- The fraction by which the strand is pushed and its framing turned at the stage `l`: `0` for
`l ≤ 1 / 2` and `1` for `1 ≤ l`. -/
def stage₂ (l : ℝ) : ℝ :=
  Real.smoothTransition (2 * l - 1)

theorem contDiff_stage₁ : ContDiff ℝ ∞ stage₁ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem contDiff_stage₂ : ContDiff ℝ ∞ stage₂ :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem stage₁_nonneg (l : ℝ) : 0 ≤ stage₁ l :=
  Real.smoothTransition.nonneg _

theorem stage₁_le_one (l : ℝ) : stage₁ l ≤ 1 :=
  Real.smoothTransition.le_one _

theorem stage₂_nonneg (l : ℝ) : 0 ≤ stage₂ l :=
  Real.smoothTransition.nonneg _

theorem stage₂_le_one (l : ℝ) : stage₂ l ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The strand is pushed only after its framing has been flattened. -/
theorem stage₁_eq_one_of_pos {l : ℝ} (h : 0 < stage₂ l) : stage₁ l = 1 := by
  have h1 : ¬2 * l - 1 ≤ 0 := fun h' => h.ne' (Real.smoothTransition.zero_of_nonpos h')
  exact Real.smoothTransition.one_of_one_le (by linarith [not_le.1 h1])

theorem stage₁_of_nonpos {l : ℝ} (h : l ≤ 0) : stage₁ l = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stage₂_of_nonpos {l : ℝ} (h : l ≤ 0) : stage₂ l = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stage₁_of_one_le {l : ℝ} (h : 1 ≤ l) : stage₁ l = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stage₂_of_one_le {l : ℝ} (h : 1 ≤ l) : stage₂ l = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The images of two independent vectors under a linear map with trivial kernel are
independent. -/
theorem linearIndependent_pair_map {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hL : ∀ v, L v = 0 → v = 0) {u v : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![L u, L v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  refine h x y (hL _ ?_)
  rw [map_add, map_smul, map_smul]
  exact hxy

/-- Two vectors with independent images under a linear map are independent. -/
theorem linearIndependent_pair_of_map (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) {u v : ℝ × ℝ × ℝ}
    (h : LinearIndependent ℝ ![L u, L v]) : LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  refine h x y ?_
  rw [← map_smul, ← map_smul, ← map_add, hxy, map_zero]

/-- The first coordinate of the velocity of a curve is the derivative of its first
coordinate. -/
theorem deriv_fst {κ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hκ : DifferentiableAt ℝ κ t) :
    (deriv κ t).1 = deriv (fun t => (κ t).1) t :=
  ((hasFDerivAt_fst (𝕜 := ℝ) (p := κ t)).comp_hasDerivAt t hκ.hasDerivAt).deriv.symm

end ChartDip

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The tube `|x - x₀| ≤ r`, `|y| ≤ ϱ`, `0 < z ≤ h₁`. -/
def eventTube (x₀ r ϱ h₁ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1 - x₀| ≤ r ∧ |p.2.1| ≤ ϱ ∧ 0 < p.2.2 ∧ p.2.2 ≤ h₁}

/-- The normal form of an event of a smooth family of framed curves `γ r (s, ·)`, `ν r (s, ·)`,
numbered by the ribbons of the diagram `E`, for the parameters `s` of the interval `(a, b)`: in
the chart `Φ (s, ·)` of space the ribbon `ρ` crosses a tube that contains nothing else than a
thin cable.

The tube is `|x - x₀| ≤ r`, `|y| ≤ ϱ`, `0 < z ≤ h₁`; the chart is injective on it, with an
injective derivative, maps it into the open cube, and is `RibbonGraphB.ofBox` at the heights
`z ≤ c₀`. On the window `[t₁, t₂]` of its parameters the ribbon `ρ` is, where it lies over
`|x - x₀| ≤ r` (the core of the window), the image of the curve `c (s, ·)` of the tube with the
framing `w (s, ·)`; the first coordinate of `c (s, ·)` is strictly monotone, in the direction of
the sign `e`, from one end of the tube to the other, and the curve lies above the height `c₀`.
Off the core the curves `γ r (s, ·)` are embedded and pairwise disjoint, and they meet the image
of the tube only in the image of its points with `|x - x₀| ≤ r / 16` and `y = 0`: the cable.
The flat parts of the framing vectors `w` modulo the velocity of `c` lie on the side of the unit
vector `v₀` of the plane. The family has the ends of `E`, independent velocities and framing
vectors, and lies in the open cube. -/
structure CableEvent (E : Diagram A B) where
  /-- The curves of the family. -/
  γ : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The framing vectors of the family. -/
  ν : Fin E.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The lower end of the interval of parameters. -/
  a : ℝ
  /-- The upper end of the interval of parameters. -/
  b : ℝ
  /-- The ribbon that crosses the tube. -/
  ρ : Fin E.graph.ribbons
  /-- The lower end of the window of the ribbon. -/
  t₁ : ℝ
  /-- The upper end of the window of the ribbon. -/
  t₂ : ℝ
  /-- The charts of space. -/
  Φ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The window of the ribbon in the charts. -/
  c : ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The framing of the window in the charts. -/
  w : ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The first coordinate of the axis of the tube. -/
  x₀ : ℝ
  /-- The half-width of the tube. -/
  r : ℝ
  /-- The half-depth of the tube. -/
  ϱ : ℝ
  /-- The height below which the charts are the rotation. -/
  c₀ : ℝ
  /-- The height of the tube. -/
  h₁ : ℝ
  /-- The direction in which the ribbon crosses the tube. -/
  e : ℝ
  /-- The side of the flat parts of the framing vectors. -/
  v₀ : ℝ × ℝ
  r_pos : 0 < r
  ϱ_pos : 0 < ϱ
  c₀_pos : 0 < c₀
  e_eq : e = 1 ∨ e = -1
  v₀_unit : v₀.1 ^ 2 + v₀.2 ^ 2 = 1
  t₁_pos : 0 < t₁
  t₁_le : t₁ ≤ t₂
  t₂_lt : t₂ < 1
  γ_contDiffOn : ∀ r', ContDiffOn ℝ ∞ (γ r') (Ioo a b ×ˢ univ)
  ν_contDiffOn : ∀ r', ContDiffOn ℝ ∞ (ν r') (Ioo a b ×ˢ univ)
  periodic : ∀ s ∈ Ioo a b, ∀ r', E.graph.annular r' = true →
    Function.Periodic (fun t => γ r' (s, t)) 1 ∧ Function.Periodic (fun t => ν r' (s, t)) 1
  ends : ∀ s ∈ Ioo a b, ∀ r', E.graph.annular r' = false → ∀ top : Bool,
    (fun t => γ r' (s, t)) =ᶠ[𝓝 (level top)] E.strand r' ∧
      (fun t => ν r' (s, t)) =ᶠ[𝓝 (level top)] E.framing r'
  independent : ∀ s ∈ Ioo a b, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (fun t => γ r' (s, t)) t, ν r' (s, t)]
  mem_openCube : ∀ s ∈ Ioo a b, ∀ r', ∀ t ∈ Icc (0 : ℝ) 1,
    (E.graph.annular r' = false → t ∈ Ioo (0 : ℝ) 1) → γ r' (s, t) ∈ openCube
  injective : ∀ s ∈ Ioo a b, ∀ r' r'' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
    ¬(r' = ρ ∧ t ∈ Icc t₁ t₂ ∧ |(c (s, t)).1 - x₀| ≤ r) →
    ¬(r'' = ρ ∧ t' ∈ Icc t₁ t₂ ∧ |(c (s, t')).1 - x₀| ≤ r) → γ r' (s, t) = γ r'' (s, t') →
      r' = r'' ∧ (t = t' ∨ E.graph.annular r' = true ∧ |t - t'| = 1)
  Φ_contDiffOn : ContDiffOn ℝ ∞ Φ (Ioo a b ×ˢ univ)
  c_contDiffOn : ContDiffOn ℝ ∞ c (Ioo a b ×ˢ univ)
  w_contDiffOn : ContDiffOn ℝ ∞ w (Ioo a b ×ˢ univ)
  injOn : ∀ s ∈ Ioo a b, InjOn (fun p => Φ (s, p)) (eventTube x₀ r ϱ h₁)
  immersion : ∀ s ∈ Ioo a b, ∀ p ∈ eventTube x₀ r ϱ h₁, ∀ v,
    fderiv ℝ (fun p => Φ (s, p)) p v = 0 → v = 0
  low : ∀ s ∈ Ioo a b, ∀ p : ℝ × ℝ × ℝ, |p.1 - x₀| ≤ r → |p.2.1| ≤ ϱ → p.2.2 ≤ c₀ →
    Φ (s, p) = ofBox p
  chart_mem_openCube : ∀ s ∈ Ioo a b, ∀ p ∈ eventTube x₀ r ϱ h₁, Φ (s, p) ∈ openCube
  pos_deriv : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂, 0 < e * deriv (fun t => (c (s, t)).1) t
  left : ∀ s ∈ Ioo a b, r ≤ e * (x₀ - (c (s, t₁)).1)
  right : ∀ s ∈ Ioo a b, r ≤ e * ((c (s, t₂)).1 - x₀)
  strand_eq : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂, |(c (s, t)).1 - x₀| ≤ r →
    γ ρ (s, t) = Φ (s, c (s, t))
  framing_eq : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂, |(c (s, t)).1 - x₀| ≤ r →
    ν ρ (s, t) = fderiv ℝ (fun p => Φ (s, p)) (c (s, t)) (w (s, t))
  mem_tube : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂, |(c (s, t)).1 - x₀| ≤ r →
    |(c (s, t)).2.1| ≤ ϱ / 2 ∧ c₀ < (c (s, t)).2.2 ∧ (c (s, t)).2.2 ≤ h₁
  half : ∀ s ∈ Ioo a b, ∀ t ∈ Icc t₁ t₂, |(c (s, t)).1 - x₀| ≤ r →
    0 < (ChartDip.flat (deriv (fun t => c (s, t)) t) (w (s, t))).1 * v₀.1 +
      (ChartDip.flat (deriv (fun t => c (s, t)) t) (w (s, t))).2 * v₀.2
  clear : ∀ s ∈ Ioo a b, ∀ r' t', t' ∈ Icc (0 : ℝ) 1 →
    ¬(r' = ρ ∧ t' ∈ Icc t₁ t₂ ∧ |(c (s, t')).1 - x₀| ≤ r) → ∀ p ∈ eventTube x₀ r ϱ h₁,
      γ r' (s, t') = Φ (s, p) → |p.1 - x₀| ≤ r / 16 ∧ p.2.1 = 0

namespace CableEvent

open ChartDip

variable {E : Diagram A B} (X : E.CableEvent)

/-- The core of the window at the parameter `s`: the parameters of the window at which the
ribbon lies over `|x - x₀| ≤ r`. -/
def Core (s t : ℝ) : Prop :=
  t ∈ Icc X.t₁ X.t₂ ∧ |(X.c (s, t)).1 - X.x₀| ≤ X.r

/-- The pushed window in the chart, at the point `(s, l, t)`: parameter `s`, stage `l`. -/
def curve (σ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  dipPoint X.x₀ X.r X.ϱ X.c₀ σ (stage₂ z.2.1) (X.c (z.1, z.2.2))

/-- The framing of the pushed window in the chart. -/
def frame (ψ₀ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  dipFrame X.x₀ X.r X.v₀ ψ₀ (stage₁ z.2.1) (stage₂ z.2.1) (X.c (z.1, z.2.2))
    (deriv (fun t => X.c (z.1, t)) z.2.2) (X.w (z.1, z.2.2))

open Classical in
/-- The ribbon `ρ` with the core of its window pushed towards the dip on the side `σ`, at the
point `(s, l, t)`. -/
def strand (σ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if X.Core z.1 z.2.2 then X.Φ (z.1, X.curve σ z) else X.γ X.ρ (z.1, z.2.2)

open Classical in
/-- The framing of the ribbon `ρ` with the core of its window pushed towards the dip. -/
def framing (σ ψ₀ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if X.Core z.1 z.2.2 then fderiv ℝ X.Φ (z.1, X.curve σ z) (0, X.frame ψ₀ z)
  else X.ν X.ρ (z.1, z.2.2)

/-- At the parameter `s` and the stage `l` the pushed window stays on the side `σ` of the cable:
over the cable the window either is pushed all the way or starts on that side. -/
def Admissible (σ s l : ℝ) : Prop :=
  ∀ t, X.Core s t → |(X.c (s, t)).1 - X.x₀| ≤ X.r / 16 →
    stage₂ l = 1 ∨ 0 < σ * (X.c (s, t)).2.1

section Basic

variable {X} {s l t σ ψ₀ : ℝ}

theorem isOpen_domain : IsOpen (Ioo X.a X.b ×ˢ (univ : Set ℝ)) :=
  isOpen_Ioo.prod isOpen_univ

/-- The chart of the parameter `s` is smooth. -/
theorem contDiff_Φ (hs : s ∈ Ioo X.a X.b) : ContDiff ℝ ∞ fun p => X.Φ (s, p) :=
  X.Φ_contDiffOn.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => ⟨hs, mem_univ _⟩

/-- The window in the chart of the parameter `s` is smooth. -/
theorem contDiff_c (hs : s ∈ Ioo X.a X.b) : ContDiff ℝ ∞ fun t => X.c (s, t) :=
  X.c_contDiffOn.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ => ⟨hs, mem_univ _⟩

/-- The derivative of the chart of the parameter `s`, as a partial derivative. -/
theorem fderiv_Φ (hs : s ∈ Ioo X.a X.b) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ X.Φ (s, p) (0, v) = fderiv ℝ (fun p => X.Φ (s, p)) p v := by
  have hd : DifferentiableAt ℝ X.Φ (s, p) :=
    (X.Φ_contDiffOn.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨hs, mem_univ _⟩)).differentiableAt (by simp)
  have h2 : HasFDerivAt (fun p => X.Φ (s, p))
      ((fderiv ℝ X.Φ (s, p)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) p :=
    hd.hasFDerivAt.comp p (hasFDerivAt_prodMk_right s p)
  rw [h2.fderiv]
  rfl

/-- The velocity of the window in the chart, as a partial derivative. -/
theorem deriv_c (hs : s ∈ Ioo X.a X.b) (t : ℝ) :
    deriv (fun t => X.c (s, t)) t = fderiv ℝ X.c (s, t) (0, 1) := by
  have hd : DifferentiableAt ℝ X.c (s, t) :=
    (X.c_contDiffOn.contDiffAt (X.isOpen_domain.mem_nhds ⟨hs, mem_univ _⟩)).differentiableAt
      (by simp)
  have h1 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact (hd.hasFDerivAt.comp_hasDerivAt t h1).deriv

theorem Core.mem_Ioo (h : X.Core s t) : t ∈ Ioo (0 : ℝ) 1 :=
  ⟨X.t₁_pos.trans_le h.1.1, h.1.2.trans_lt X.t₂_lt⟩

theorem curve_fst (σ : ℝ) (z : ℝ × ℝ × ℝ) : (X.curve σ z).1 = (X.c (z.1, z.2.2)).1 :=
  dipPoint_fst _ _ _ _ _ _ _

/-- The pushed core stays in the tube. -/
theorem curve_mem_tube (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b) (h : X.Core s t) :
    X.curve σ (s, l, t) ∈ eventTube X.x₀ X.r X.ϱ X.h₁ := by
  obtain ⟨h1, h2, h3⟩ := X.mem_tube s hs t h.1 h.2
  obtain ⟨k1, k2, k3⟩ := dipPoint_mem_tube (σ := σ) X.r_pos X.ϱ_pos X.c₀_pos hσ
    (stage₂_nonneg l) (stage₂_le_one l) h.2 h1 h2 h3
  exact ⟨by rw [curve_fst]; exact h.2, k1.trans (by linarith [X.ϱ_pos]), k2, k3⟩

/-- The pushed core misses the cable. -/
theorem curve_not_cable (hσ : σ = 1 ∨ σ = -1) (h : X.Core s t) (hadm : X.Admissible σ s l) :
    ¬(|(X.curve σ (s, l, t)).1 - X.x₀| ≤ X.r / 16 ∧ (X.curve σ (s, l, t)).2.1 = 0) := by
  rintro ⟨h1, h2⟩
  rw [curve_fst] at h1
  have h3 : 0 < σ * (X.curve σ (s, l, t)).2.1 :=
    dipPoint_depth_pos X.r_pos X.ϱ_pos hσ (stage₂_nonneg l) (stage₂_le_one l) h1
      (hadm t h h1)
  rw [h2, mul_zero] at h3
  exact lt_irrefl _ h3

/-- The first coordinate of the window in the chart is injective on the window. -/
theorem injOn_fst (hs : s ∈ Ioo X.a X.b) :
    InjOn (fun t => (X.c (s, t)).1) (Icc X.t₁ X.t₂) := by
  have hc : ContDiff ℝ ∞ fun t => (X.c (s, t)).1 := contDiff_fst.comp (X.contDiff_c hs)
  have hmono : StrictMonoOn (fun t => X.e * (X.c (s, t)).1) (Icc X.t₁ X.t₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (contDiff_const.mul hc).continuous.continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [deriv_const_mul _ ((hc.differentiable (by simp)) t)]
    exact X.pos_deriv s hs t (Ioo_subset_Icc_self ht)
  intro t ht t' ht' h
  exact hmono.injOn ht ht' (congrArg (fun x => X.e * x) h)

/-- At the ends of the window the ribbon is outside the tube. -/
theorem le_abs_left (hs : s ∈ Ioo X.a X.b) : X.r ≤ |(X.c (s, X.t₁)).1 - X.x₀| := by
  have h := X.left s hs
  rcases X.e_eq with he | he <;> rw [he] at h
  · have := neg_le_abs ((X.c (s, X.t₁)).1 - X.x₀)
    linarith
  · have := le_abs_self ((X.c (s, X.t₁)).1 - X.x₀)
    linarith

theorem le_abs_right (hs : s ∈ Ioo X.a X.b) : X.r ≤ |(X.c (s, X.t₂)).1 - X.x₀| := by
  have h := X.right s hs
  rcases X.e_eq with he | he <;> rw [he] at h
  · have := le_abs_self ((X.c (s, X.t₂)).1 - X.x₀)
    linarith
  · have := neg_le_abs ((X.c (s, X.t₂)).1 - X.x₀)
    linarith

/-- A parameter of the ribbon is inside the core, or outside the window or over the ends of
the tube. -/
theorem core_dichotomy (hs : s ∈ Ioo X.a X.b) (t : ℝ) :
    (t ∈ Ioo X.t₁ X.t₂ ∧ |(X.c (s, t)).1 - X.x₀| < X.r) ∨
      (t ∉ Icc X.t₁ X.t₂ ∨ X.r ≤ |(X.c (s, t)).1 - X.x₀|) := by
  by_cases h : X.r ≤ |(X.c (s, t)).1 - X.x₀|
  · exact Or.inr (Or.inr h)
  by_cases ht : t ∈ Icc X.t₁ X.t₂
  · refine Or.inl ⟨⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, not_le.1 h⟩
    · rintro rfl
      exact h (X.le_abs_left hs)
    · rintro rfl
      exact h (X.le_abs_right hs)
  · exact Or.inr (Or.inl ht)

theorem continuousAt_fst_c (hs : s ∈ Ioo X.a X.b) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ => (X.c (z.1, z.2.2)).1) (s, l, t) := by
  have h1 : ContinuousAt X.c (s, t) :=
    X.c_contDiffOn.continuousOn.continuousAt (X.isOpen_domain.mem_nhds ⟨hs, mem_univ _⟩)
  have h2 : ContinuousAt (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (s, l, t) := by fun_prop
  exact continuous_fst.continuousAt.comp (ContinuousAt.comp (g := X.c) h1 h2)

theorem eventually_mem (hs : s ∈ Ioo X.a X.b) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (s, l, t), z.1 ∈ Ioo X.a X.b :=
  continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hs)

/-- Near a point inside the core all points are in the core. -/
theorem eventually_core (hs : s ∈ Ioo X.a X.b) (ht : t ∈ Ioo X.t₁ X.t₂)
    (h : |(X.c (s, t)).1 - X.x₀| < X.r) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (s, l, t), z.1 ∈ Ioo X.a X.b ∧ X.Core z.1 z.2.2 := by
  have h1 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (s, l, t), z.2.2 ∈ Ioo X.t₁ X.t₂ :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)
  have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ => |(X.c (z.1, z.2.2)).1 - X.x₀|) (s, l, t) :=
    ((X.continuousAt_fst_c hs).sub continuousAt_const).abs
  filter_upwards [X.eventually_mem hs, h1, hc.eventually (gt_mem_nhds h)] with z hz hz1 hz2
  exact ⟨hz, Ioo_subset_Icc_self hz1, hz2.le⟩

/-- Near a point outside the window or over the ends of the tube all points of the core are
over the ends of the tube. -/
theorem eventually_far (hs : s ∈ Ioo X.a X.b)
    (h : t ∉ Icc X.t₁ X.t₂ ∨ X.r ≤ |(X.c (s, t)).1 - X.x₀|) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (s, l, t), z.1 ∈ Ioo X.a X.b ∧
      (X.Core z.1 z.2.2 → 15 * X.r / 16 ≤ |(X.c (z.1, z.2.2)).1 - X.x₀|) := by
  rcases h with h | h
  · have h1 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (s, l, t), z.2.2 ∈ (Icc X.t₁ X.t₂)ᶜ :=
      (continuous_snd.comp continuous_snd).continuousAt.eventually
        (isClosed_Icc.isOpen_compl.mem_nhds (show t ∈ (Icc X.t₁ X.t₂)ᶜ from h))
    filter_upwards [X.eventually_mem hs, h1] with z hz hz1
    exact ⟨hz, fun hc => absurd hc.1 hz1⟩
  · have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ => |(X.c (z.1, z.2.2)).1 - X.x₀|) (s, l, t) :=
      ((X.continuousAt_fst_c hs).sub continuousAt_const).abs
    have h2 : 15 * X.r / 16 < |(X.c (s, t)).1 - X.x₀| := by linarith [X.r_pos]
    filter_upwards [X.eventually_mem hs, hc.eventually (lt_mem_nhds h2)] with z hz hz2
    exact ⟨hz, fun _ => hz2.le⟩

/-- Where the core is over the ends of the tube, the ribbon is not changed. -/
theorem strand_of_far (hs : s ∈ Ioo X.a X.b)
    (h : X.Core s t → 15 * X.r / 16 ≤ |(X.c (s, t)).1 - X.x₀|) :
    X.strand σ (s, l, t) = X.γ X.ρ (s, t) := by
  unfold strand
  split_ifs with hc
  · have h1 := h hc
    show X.Φ (s, dipPoint X.x₀ X.r X.ϱ X.c₀ σ (stage₂ l) (X.c (s, t))) = _
    rw [dipPoint_of_le X.r_pos (by linarith [X.r_pos]), X.strand_eq s hs t hc.1 hc.2]
  · rfl

theorem framing_of_far (hs : s ∈ Ioo X.a X.b)
    (h : X.Core s t → 15 * X.r / 16 ≤ |(X.c (s, t)).1 - X.x₀|) :
    X.framing σ ψ₀ (s, l, t) = X.ν X.ρ (s, t) := by
  unfold framing
  split_ifs with hc
  · have h1 := h hc
    show fderiv ℝ X.Φ (s, dipPoint X.x₀ X.r X.ϱ X.c₀ σ (stage₂ l) (X.c (s, t)))
      (0, dipFrame X.x₀ X.r X.v₀ ψ₀ (stage₁ l) (stage₂ l) (X.c (s, t))
        (deriv (fun t => X.c (s, t)) t) (X.w (s, t))) = _
    rw [dipPoint_of_le X.r_pos (by linarith [X.r_pos]), dipFrame_of_le X.r_pos h1,
      X.fderiv_Φ hs, X.framing_eq s hs t hc.1 hc.2]
  · rfl

end Basic

/-! ### Smoothness -/

section Smooth

variable {X} {s l t σ ψ₀ : ℝ}

theorem isOpen_domain₃ : IsOpen (Ioo X.a X.b ×ˢ (univ : Set (ℝ × ℝ))) :=
  isOpen_Ioo.prod isOpen_univ

theorem contDiff_proj : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (z.1, z.2.2) :=
  contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)

theorem mapsTo_proj : ∀ z ∈ Ioo X.a X.b ×ˢ (univ : Set (ℝ × ℝ)),
    (fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) z ∈ Ioo X.a X.b ×ˢ (univ : Set ℝ) :=
  fun _ hz => ⟨hz.1, mem_univ _⟩

theorem contDiffOn_c₃ :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => X.c (z.1, z.2.2)) (Ioo X.a X.b ×ˢ univ) :=
  X.c_contDiffOn.comp contDiff_proj.contDiffOn X.mapsTo_proj

theorem contDiffOn_deriv_c : ContDiffOn ℝ ∞
    (fun z : ℝ × ℝ × ℝ => deriv (fun t => X.c (z.1, t)) z.2.2) (Ioo X.a X.b ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => fderiv ℝ X.c y ((0 : ℝ), (1 : ℝ)))
      (Ioo X.a X.b ×ˢ univ) :=
    (X.c_contDiffOn.fderiv_of_isOpen X.isOpen_domain (by simp)).clm_apply contDiffOn_const
  refine (h1.comp contDiff_proj.contDiffOn X.mapsTo_proj).congr fun z hz => ?_
  exact X.deriv_c hz.1 z.2.2

/-- The pushed window in the chart depends smoothly on the parameter, the stage and the
parameter of the ribbon. -/
theorem contDiffOn_curve (σ : ℝ) : ContDiffOn ℝ ∞ (X.curve σ) (Ioo X.a X.b ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => (stage₂ z.2.1, X.c (z.1, z.2.2)))
      (Ioo X.a X.b ×ˢ univ) :=
    (contDiff_stage₂.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.prodMk X.contDiffOn_c₃
  exact (contDiff_dipPoint X.r_pos).comp_contDiffOn h1

theorem contDiffOn_frame (ψ₀ : ℝ) : ContDiffOn ℝ ∞ (X.frame ψ₀) (Ioo X.a X.b ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => (stage₁ z.2.1, stage₂ z.2.1,
      X.c (z.1, z.2.2), deriv (fun t => X.c (z.1, t)) z.2.2, X.w (z.1, z.2.2)))
      (Ioo X.a X.b ×ˢ univ) :=
    (contDiff_stage₁.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.prodMk
      ((contDiff_stage₂.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.prodMk
        (X.contDiffOn_c₃.prodMk (X.contDiffOn_deriv_c.prodMk
          (X.w_contDiffOn.comp contDiff_proj.contDiffOn X.mapsTo_proj))))
  exact (contDiff_dipFrame X.x₀ X.r X.v₀ ψ₀).comp_contDiffOn h1

/-- The pushed ribbon depends smoothly on the parameter, the stage and the parameter of the
ribbon. -/
theorem contDiffOn_strand (σ : ℝ) : ContDiffOn ℝ ∞ (X.strand σ) (Ioo X.a X.b ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => X.Φ (z.1, X.curve σ z))
      (Ioo X.a X.b ×ˢ univ) :=
    X.Φ_contDiffOn.comp (contDiff_fst.contDiffOn.prodMk (X.contDiffOn_curve σ))
      fun z hz => ⟨hz.1, mem_univ _⟩
  have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => X.γ X.ρ (z.1, z.2.2))
      (Ioo X.a X.b ×ˢ univ) :=
    (X.γ_contDiffOn X.ρ).comp contDiff_proj.contDiffOn X.mapsTo_proj
  rintro ⟨s, l, t⟩ hz
  have hs : s ∈ Ioo X.a X.b := hz.1
  refine ContDiffAt.contDiffWithinAt ?_
  rcases X.core_dichotomy hs t with ⟨ht, h⟩ | h
  · refine (h1.contDiffAt (X.isOpen_domain₃.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [X.eventually_core (l := l) hs ht h] with z hz
    exact if_pos hz.2
  · refine (h0.contDiffAt (X.isOpen_domain₃.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [X.eventually_far (l := l) hs h] with z hz
    exact X.strand_of_far hz.1 hz.2

/-- The framing of the pushed ribbon depends smoothly on the parameter, the stage and the
parameter of the ribbon. -/
theorem contDiffOn_framing (σ ψ₀ : ℝ) :
    ContDiffOn ℝ ∞ (X.framing σ ψ₀) (Ioo X.a X.b ×ˢ univ) := by
  have hopen : IsOpen (Ioo X.a X.b ×ˢ (univ : Set (ℝ × ℝ × ℝ))) := isOpen_Ioo.prod isOpen_univ
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ =>
      fderiv ℝ X.Φ (z.1, X.curve σ z) ((0 : ℝ), X.frame ψ₀ z)) (Ioo X.a X.b ×ˢ univ) :=
    ((X.Φ_contDiffOn.fderiv_of_isOpen hopen (by simp)).comp
      (contDiff_fst.contDiffOn.prodMk (X.contDiffOn_curve σ))
        fun z hz => ⟨hz.1, mem_univ _⟩).clm_apply
      (contDiffOn_const.prodMk (X.contDiffOn_frame ψ₀))
  have h0 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => X.ν X.ρ (z.1, z.2.2))
      (Ioo X.a X.b ×ˢ univ) :=
    (X.ν_contDiffOn X.ρ).comp contDiff_proj.contDiffOn X.mapsTo_proj
  rintro ⟨s, l, t⟩ hz
  have hs : s ∈ Ioo X.a X.b := hz.1
  refine ContDiffAt.contDiffWithinAt ?_
  rcases X.core_dichotomy hs t with ⟨ht, h⟩ | h
  · refine (h1.contDiffAt (X.isOpen_domain₃.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [X.eventually_core (l := l) hs ht h] with z hz
    exact if_pos hz.2
  · refine (h0.contDiffAt (X.isOpen_domain₃.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [X.eventually_far (l := l) hs h] with z hz
    exact X.framing_of_far hz.1 hz.2

end Smooth

/-! ### The pushed ribbon at one parameter and one stage -/

section Pointwise

variable {X} {s l t σ ψ₀ : ℝ}

theorem mem_Icc_of_mem_window (ht : t ∈ Icc X.t₁ X.t₂) : t ∈ Icc (0 : ℝ) 1 :=
  ⟨(X.t₁_pos.trans_le ht.1).le, (ht.2.trans_lt X.t₂_lt).le⟩

/-- Two parameters of the window differ by less than `1`. -/
theorem abs_sub_ne_one {t' : ℝ} (ht : t ∈ Icc X.t₁ X.t₂) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    |t - t'| ≠ 1 := by
  have h1 := X.t₁_pos
  have h2 := X.t₂_lt
  have h3 : |t - t'| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  exact h3.ne

/-- The pushed window is injective. -/
theorem injOn_strand (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b) (hadm : X.Admissible σ s l) :
    InjOn (fun t => X.strand σ (s, l, t)) (Icc X.t₁ X.t₂) := by
  intro t ht t' ht' heq
  simp only [strand] at heq
  by_cases hc : X.Core s t
  · by_cases hc' : X.Core s t'
    · rw [if_pos hc, if_pos hc'] at heq
      have h1 := congrArg Prod.fst
        (X.injOn s hs (X.curve_mem_tube hσ hs hc) (X.curve_mem_tube hσ hs hc') heq)
      rw [curve_fst, curve_fst] at h1
      exact X.injOn_fst hs ht ht' h1
    · rw [if_pos hc, if_neg hc'] at heq
      exact absurd (X.clear s hs X.ρ t' (X.mem_Icc_of_mem_window ht') (fun h => hc' h.2) _
        (X.curve_mem_tube hσ hs hc) heq.symm) (X.curve_not_cable hσ hc hadm)
  · by_cases hc' : X.Core s t'
    · rw [if_neg hc, if_pos hc'] at heq
      exact absurd (X.clear s hs X.ρ t (X.mem_Icc_of_mem_window ht) (fun h => hc h.2) _
        (X.curve_mem_tube hσ hs hc') heq) (X.curve_not_cable hσ hc' hadm)
    · rw [if_neg hc, if_neg hc'] at heq
      obtain ⟨-, h⟩ := X.injective s hs X.ρ X.ρ t t' (X.mem_Icc_of_mem_window ht)
        (X.mem_Icc_of_mem_window ht') (fun h => hc h.2) (fun h => hc' h.2) heq
      rcases h with h | ⟨-, h⟩
      · exact h
      · exact absurd h (X.abs_sub_ne_one ht (X.mem_Icc_of_mem_window ht'))

/-- The pushed window misses the rest of the family. -/
theorem strand_ne (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b) (hadm : X.Admissible σ s l)
    (ht : t ∈ Icc X.t₁ X.t₂) {r' : Fin E.graph.ribbons} {t' : ℝ} (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : ¬(r' = X.ρ ∧ t' ∈ Icc X.t₁ X.t₂)) : X.strand σ (s, l, t) ≠ X.γ r' (s, t') := by
  intro heq
  simp only [strand] at heq
  by_cases hc : X.Core s t
  · rw [if_pos hc] at heq
    exact X.curve_not_cable hσ hc hadm (X.clear s hs r' t' ht' (fun h' => h ⟨h'.1, h'.2.1⟩) _
      (X.curve_mem_tube hσ hs hc) heq.symm)
  · rw [if_neg hc] at heq
    obtain ⟨h1, h2⟩ := X.injective s hs X.ρ r' t t' (X.mem_Icc_of_mem_window ht) ht'
      (fun h' => hc h'.2) (fun h' => h ⟨h'.1, h'.2.1⟩) heq
    rcases h2 with h2 | ⟨-, h2⟩
    · exact h ⟨h1.symm, h2 ▸ ht⟩
    · exact X.abs_sub_ne_one ht ht' h2

/-- The pushed window lies in the open cube. -/
theorem strand_mem_openCube (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b)
    (ht : t ∈ Icc X.t₁ X.t₂) : X.strand σ (s, l, t) ∈ openCube := by
  simp only [strand]
  split_ifs with hc
  · exact X.chart_mem_openCube s hs _ (X.curve_mem_tube hσ hs hc)
  · exact X.mem_openCube s hs X.ρ t (X.mem_Icc_of_mem_window ht)
      fun _ => ⟨X.t₁_pos.trans_le ht.1, ht.2.trans_lt X.t₂_lt⟩

/-- The velocity of the image of a curve under the chart of the parameter `s`. -/
theorem deriv_Φ_comp (hs : s ∈ Ioo X.a X.b) {κ : ℝ → ℝ × ℝ × ℝ}
    (hκ : DifferentiableAt ℝ κ t) :
    deriv (fun t => X.Φ (s, κ t)) t = fderiv ℝ (fun p => X.Φ (s, p)) (κ t) (deriv κ t) := by
  have h1 : HasFDerivAt (fun p => X.Φ (s, p)) (fderiv ℝ (fun p => X.Φ (s, p)) (κ t)) (κ t) :=
    (((X.contDiff_Φ hs).differentiable (by simp)) (κ t)).hasFDerivAt
  exact (h1.comp_hasDerivAt t hκ.hasDerivAt).deriv

theorem contDiff_curve (hs : s ∈ Ioo X.a X.b) (σ l : ℝ) :
    ContDiff ℝ ∞ fun t => X.curve σ (s, l, t) :=
  (X.contDiffOn_curve σ).comp_contDiff
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)) fun _ => ⟨hs, mem_univ _⟩

/-- The velocity of the pushed ribbon and its framing vector are independent. -/
theorem linearIndependent_strand (hσ : σ = 1 ∨ σ = -1) (hs : s ∈ Ioo X.a X.b)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ
      ![deriv (fun t => X.strand σ (s, l, t)) t, X.framing σ ψ₀ (s, l, t)] := by
  have hslice : Filter.Tendsto (fun t' : ℝ => (s, l, t')) (𝓝 t) (𝓝 (s, l, t)) :=
    (by fun_prop : Continuous fun t' : ℝ => (s, l, t')).tendsto t
  rcases X.core_dichotomy hs t with ⟨htw, h⟩ | h
  · have hc : X.Core s t := ⟨Ioo_subset_Icc_self htw, h.le⟩
    have hev := hslice.eventually (X.eventually_core (l := l) hs htw h)
    have e1 : (fun t' => X.strand σ (s, l, t')) =ᶠ[𝓝 t]
        fun t' => X.Φ (s, X.curve σ (s, l, t')) := by
      filter_upwards [hev] with t' ht'
      exact if_pos ht'.2
    have e2 : (fun t' => X.γ X.ρ (s, t')) =ᶠ[𝓝 t] fun t' => X.Φ (s, X.c (s, t')) := by
      filter_upwards [hev] with t' ht'
      exact X.strand_eq s hs t' ht'.2.1 ht'.2.2
    have hcd : DifferentiableAt ℝ (fun t => X.c (s, t)) t :=
      ((X.contDiff_c hs).differentiable (by simp)) t
    have hκd : DifferentiableAt ℝ (fun t => X.curve σ (s, l, t)) t :=
      ((X.contDiff_curve hs σ l).differentiable (by simp)) t
    have hτ : (deriv (fun t => X.c (s, t)) t).1 ≠ 0 := by
      rw [deriv_fst hcd]
      intro h0
      have := X.pos_deriv s hs t hc.1
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    have hτ' : (deriv (fun t => X.curve σ (s, l, t)) t).1 ≠ 0 := by
      rw [deriv_fst hκd]
      have e : (fun t => (X.curve σ (s, l, t)).1) = fun t => (X.c (s, t)).1 :=
        funext fun t => X.curve_fst σ _
      rw [e, ← deriv_fst hcd]
      exact hτ
    have hLI : LinearIndependent ℝ ![deriv (fun t => X.c (s, t)) t, X.w (s, t)] := by
      have := X.independent s hs X.ρ t ht
      rw [e2.deriv_eq, X.deriv_Φ_comp hs hcd, X.framing_eq s hs t hc.1 hc.2] at this
      exact linearIndependent_pair_of_map _ this
    have hframe : LinearIndependent ℝ
        ![deriv (fun t => X.curve σ (s, l, t)) t, X.frame ψ₀ (s, l, t)] := by
      refine linearIndependent_dipFrame X.r_pos X.v₀_unit (stage₁_nonneg l) (stage₁_le_one l)
        (stage₂_nonneg l) (stage₂_le_one l) (fun h => stage₁_eq_one_of_pos h) hτ hLI
        (X.half s hs t hc.1 hc.2) hτ' ?_
      rintro (h1 | h1)
      · have h2 : stage₂ l = 0 := by
          by_contra hne
          exact h1.ne (stage₁_eq_one_of_pos (lt_of_le_of_ne (stage₂_nonneg l) (Ne.symm hne)))
        have e : (fun t => X.curve σ (s, l, t)) = fun t => X.c (s, t) := by
          funext t'
          show dipPoint _ _ _ _ _ (stage₂ l) _ = _
          rw [h2, dipPoint_zero]
        rw [e]
      · have hcont : ContinuousAt (fun t' => |(X.c (s, t')).1 - X.x₀|) t :=
          ((continuous_fst.comp (X.contDiff_c hs).continuous).continuousAt.sub
            continuousAt_const).abs
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hcont.eventually (lt_mem_nhds h1)] with t' ht'
        exact dipPoint_of_le X.r_pos ht'.le
    have e3 : X.framing σ ψ₀ (s, l, t) =
        fderiv ℝ (fun p => X.Φ (s, p)) (X.curve σ (s, l, t)) (X.frame ψ₀ (s, l, t)) := by
      rw [← X.fderiv_Φ hs]
      exact if_pos hc
    rw [e1.deriv_eq, X.deriv_Φ_comp hs hκd, e3]
    exact linearIndependent_pair_map (X.immersion s hs _ (X.curve_mem_tube hσ hs hc)) hframe
  · have hev := hslice.eventually (X.eventually_far (l := l) hs h)
    have e1 : (fun t' => X.strand σ (s, l, t')) =ᶠ[𝓝 t] fun t' => X.γ X.ρ (s, t') := by
      filter_upwards [hev] with t' ht'
      exact X.strand_of_far ht'.1 ht'.2
    have e3 : X.framing σ ψ₀ (s, l, t) = X.ν X.ρ (s, t) := by
      refine X.framing_of_far hs fun hc => ?_
      rcases h with h | h
      · exact absurd hc.1 h
      · linarith [X.r_pos]
    rw [e1.deriv_eq, e3]
    exact X.independent s hs X.ρ t ht

end Pointwise

/-! ### The pushed families -/

/-- The curves of the family at the parameter `q.1`, with the ribbon `ρ` pushed towards the dip
on the side `σ`, at the stage `q.2`. -/
def strands (σ : ℝ) (q : ℝ × ℝ) (r : Fin E.graph.ribbons) (t : ℝ) : ℝ × ℝ × ℝ :=
  replaceStrand E.graph X.ρ (fun r y => X.γ r (q.1, y.2)) (fun y => X.strand σ (q.1, q.2, y.2))
    r (0, t)

/-- The framing vectors of the family at the parameter `q.1`, with the framing of the ribbon `ρ`
turned, at the stage `q.2`. -/
def framings (σ ψ₀ : ℝ) (q : ℝ × ℝ) (r : Fin E.graph.ribbons) (t : ℝ) : ℝ × ℝ × ℝ :=
  replaceStrand E.graph X.ρ (fun r y => X.ν r (q.1, y.2))
    (fun y => X.framing σ ψ₀ (q.1, q.2, y.2)) r (0, t)

/-- **The dip along a path of parameters and stages.** Let `π` be a smooth path of parameters
and stages of an event, over an open interval, along which the pushed window of the ribbon `ρ`
stays on the side `σ` of the cable. Then for any two points of the path there are diagrams with
the graph and the colours of `E` whose ribbons are the curves of the family at these points,
with the window of `ρ` pushed, and the tangles of the two diagrams are fixed-end isotopic. -/
theorem exists_fixedEndIsotopic (hA : A.IsCentred) (hB : B.IsCentred)
    (h0 : E.graph.coupons = 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ψ₀ : ℝ) {π : ℝ → ℝ × ℝ}
    (hπ : ContDiff ℝ ∞ π) {a' b' : ℝ} (hπs : ∀ x ∈ Ioo a' b', (π x).1 ∈ Ioo X.a X.b)
    (hadm : ∀ x ∈ Ioo a' b', X.Admissible σ (π x).1 (π x).2) {x x' : ℝ} (hx : x ∈ Ioo a' b')
    (hx' : x' ∈ Ioo a' b') :
    ∃ F F' : Diagram A B,
      ∃ h : F.HasStrands E.graph (X.strands σ (π x)) (X.framings σ ψ₀ (π x)),
      ∃ h' : F'.HasStrands E.graph (X.strands σ (π x')) (X.framings σ ψ₀ (π x')),
      (∀ r, F.colouring.ribbon (h.ribbon r) = E.colouring.ribbon r) ∧
      (∀ r, F'.colouring.ribbon (h'.ribbon r) = E.colouring.ribbon r) ∧
      ∀ {n k : ℕ} {T T' : FramedTangleB n k}, F.IsTangle T → F'.IsTangle T' →
        T.FixedEndIsotopic T' := by
  have hc₂ : ContDiff ℝ ∞ fun y : ℝ × ℝ => ((π y.1).1, y.2) :=
    (contDiff_fst.comp (hπ.comp contDiff_fst)).prodMk contDiff_snd
  have hc₃ : ContDiff ℝ ∞ fun y : ℝ × ℝ => ((π y.1).1, (π y.1).2, y.2) :=
    (contDiff_fst.comp (hπ.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp (hπ.comp contDiff_fst)).prodMk contDiff_snd)
  have hm₂ : ∀ y ∈ Ioo a' b' ×ˢ (univ : Set ℝ),
      ((π y.1).1, y.2) ∈ Ioo X.a X.b ×ˢ (univ : Set ℝ) := fun y hy => ⟨hπs y.1 hy.1, mem_univ _⟩
  have hm₃ : ∀ y ∈ Ioo a' b' ×ˢ (univ : Set ℝ),
      ((π y.1).1, (π y.1).2, y.2) ∈ Ioo X.a X.b ×ˢ (univ : Set (ℝ × ℝ)) :=
    fun y hy => ⟨hπs y.1 hy.1, mem_univ _⟩
  have h1 : ∀ r, ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => X.γ r ((π y.1).1, y.2))
      (Ioo a' b' ×ˢ univ) := fun r => (X.γ_contDiffOn r).comp hc₂.contDiffOn hm₂
  have h2 : ∀ r, ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => X.ν r ((π y.1).1, y.2))
      (Ioo a' b' ×ˢ univ) := fun r => (X.ν_contDiffOn r).comp hc₂.contDiffOn hm₂
  have h3 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => X.strand σ ((π y.1).1, (π y.1).2, y.2))
      (Ioo a' b' ×ˢ univ) := (X.contDiffOn_strand σ).comp hc₃.contDiffOn hm₃
  have h4 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => X.framing σ ψ₀ ((π y.1).1, (π y.1).2, y.2))
      (Ioo a' b' ×ˢ univ) := (X.contDiffOn_framing σ ψ₀).comp hc₃.contDiffOn hm₃
  have h5 : ∀ y ∈ Ioo a' b', ∀ r, E.graph.annular r = true →
      Function.Periodic (fun t => X.γ r ((π y).1, t)) 1 ∧
        Function.Periodic (fun t => X.ν r ((π y).1, t)) 1 :=
    fun y hy r ha => X.periodic _ (hπs y hy) r ha
  have h6 : ∀ y ∈ Ioo a' b', ∀ r, E.graph.annular r = false → ∀ top : Bool,
      (fun t => X.γ r ((π y).1, t)) =ᶠ[𝓝 (level top)] E.strand r ∧
        (fun t => X.ν r ((π y).1, t)) =ᶠ[𝓝 (level top)] E.framing r :=
    fun y hy r ha top => X.ends _ (hπs y hy) r ha top
  have h7 : ∀ y ∈ Ioo a' b', ∀ t, t ∉ Icc X.t₁ X.t₂ →
      X.strand σ ((π y).1, (π y).2, t) = X.γ X.ρ ((π y).1, t) ∧
        X.framing σ ψ₀ ((π y).1, (π y).2, t) = X.ν X.ρ ((π y).1, t) :=
    fun y hy t ht => ⟨X.strand_of_far (hπs y hy) fun hc => absurd hc.1 ht,
      X.framing_of_far (hπs y hy) fun hc => absurd hc.1 ht⟩
  have h8 : ∀ y ∈ Ioo a' b', ∀ r r' t t', t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      ¬(r = X.ρ ∧ t ∈ Icc X.t₁ X.t₂) → ¬(r' = X.ρ ∧ t' ∈ Icc X.t₁ X.t₂) →
      X.γ r ((π y).1, t) = X.γ r' ((π y).1, t') →
        r = r' ∧ (t = t' ∨ E.graph.annular r = true ∧ |t - t'| = 1) :=
    fun y hy r r' t t' ht ht' h1 h2 heq => X.injective _ (hπs y hy) r r' t t' ht ht'
      (fun h => h1 ⟨h.1, h.2.1⟩) (fun h => h2 ⟨h.1, h.2.1⟩) heq
  have h9 : ∀ y ∈ Ioo a' b', ∀ t ∈ Icc X.t₁ X.t₂, ∀ t' ∈ Icc X.t₁ X.t₂,
      X.strand σ ((π y).1, (π y).2, t) = X.strand σ ((π y).1, (π y).2, t') → t = t' :=
    fun y hy t ht t' ht' heq => X.injOn_strand hσ (hπs y hy) (hadm y hy) ht ht' heq
  have h10 : ∀ y ∈ Ioo a' b', ∀ t ∈ Icc X.t₁ X.t₂, ∀ r' t', t' ∈ Icc (0 : ℝ) 1 →
      ¬(r' = X.ρ ∧ t' ∈ Icc X.t₁ X.t₂) →
      X.strand σ ((π y).1, (π y).2, t) ≠ X.γ r' ((π y).1, t') :=
    fun y hy t ht r' t' ht' h => X.strand_ne hσ (hπs y hy) (hadm y hy) ht ht' h
  have h11 : ∀ y ∈ Ioo a' b', ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ¬(r = X.ρ ∧ t ∈ Icc X.t₁ X.t₂) →
      LinearIndependent ℝ ![deriv (fun t => X.γ r ((π y).1, t)) t, X.ν r ((π y).1, t)] :=
    fun y hy r t ht _ => X.independent _ (hπs y hy) r t ht
  have h12 : ∀ y ∈ Ioo a' b', ∀ t ∈ Icc X.t₁ X.t₂, LinearIndependent ℝ
      ![deriv (fun t => X.strand σ ((π y).1, (π y).2, t)) t,
        X.framing σ ψ₀ ((π y).1, (π y).2, t)] :=
    fun y hy t ht => X.linearIndependent_strand hσ (hπs y hy) (X.mem_Icc_of_mem_window ht)
  have h13 : ∀ y ∈ Ioo a' b', ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ¬(r = X.ρ ∧ t ∈ Icc X.t₁ X.t₂) →
      (E.graph.annular r = false → t ∈ Ioo (0 : ℝ) 1) → X.γ r ((π y).1, t) ∈ openCube :=
    fun y hy r t ht _ hann => X.mem_openCube _ (hπs y hy) r t ht hann
  have h14 : ∀ y ∈ Ioo a' b', ∀ t ∈ Icc X.t₁ X.t₂,
      X.strand σ ((π y).1, (π y).2, t) ∈ openCube :=
    fun y hy t ht => X.strand_mem_openCube hσ (hπs y hy) ht
  exact exists_fixedEndIsotopic_of_windowFamily hA hB E h0
    (γ := fun r y => X.γ r ((π y.1).1, y.2)) (ν := fun r y => X.ν r ((π y.1).1, y.2)) h1 h2
    h5 h6 X.ρ X.t₁_pos X.t₂_lt
    (G := fun y => X.strand σ ((π y.1).1, (π y.1).2, y.2))
    (N := fun y => X.framing σ ψ₀ ((π y.1).1, (π y.1).2, y.2)) h3 h4 h7 h8 h9 h10 h11 h12 h13
    h14 hx hx'

end CableEvent

end Diagram

end RibbonGraphB

end
