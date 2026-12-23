/-
The equations of a cobordism on one of its ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators

/-!
# Instantons on the ends are flow lines

Where the forms supported in the ends exist, an instanton in temporal gauge on the early end is a
downward flow line of the perturbed Chern-Simons functional of the slices, and the linearised
operator is `d/dt` plus the extended Hessian with the derivative of the perturbation added.

## Main results

* `FarTopology.Excision.EndFlow.perturb_leftEnd`, `FarTopology.Excision.EndFlow.perturb_rightEnd`:
  the perturbation on the ends, where the connection tends to its limits.
* `FarTopology.Excision.EndFlow.flow_leftEnd`, `FarTopology.Excision.EndFlow.flow_rightEnd`:
  instantons on the ends.
* `FarTopology.Excision.EndFlow.linearised_end`: the linearised operator on an end.
-/

noncomputable section

namespace FarTopology.Excision.EndFlow

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open EndOperators

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ}
  {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W} {right : ℝ × L'.Y → W} {S₄ w₄ : Set W}
  {φ₄ : AddSubgroup (signClasses W)} (X : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ L.curve) (β : MarkedConnection b.atlas univ L'.curve)
  (c : MarkedConnection X.atlas univ w₄)

/-- The two paths whose forms supported in the ends are the perturbation at `B` have such forms. -/
def HasEndsPerturbation (B : FrameOneForm X.atlas) : Prop :=
  ∃! v, IsEndsForm X.leftEnd X.rightEnd c.bundle
    (fun t => (0, (2 : ℝ)⁻¹ •
      X.leftTerm.term a.metric a.perturbation α.spin (-t - 2) (X.leftEnd.slice B t)))
    (fun t => (0, (2 : ℝ)⁻¹ •
      X.rightTerm.term b.metric b.perturbation β.spin (t - 2) (X.rightEnd.slice B t))) v

section Perturb

variable (hα : X.leftEnd.IsAsymptotic c α (Iic (-2))) (hβ : X.rightEnd.IsAsymptotic c β (Ici 2))
  {B : FrameOneForm X.atlas} (hp : HasEndsPerturbation X α β c B)
include hα hβ hp

/-- Where the connection tends to its two limits, the perturbation is the 2-form whose existence and
uniqueness is asked. -/
private theorem perturb_eq : X.perturb α β c B = hp.choose.2 := by
  simp only [CobordismData.perturb, Supplements.IsBetween, hα, hβ, and_self, ↓reduceIte]
  exact congrArg Prod.snd (dif_pos ⟨⟨X.isOriented, X.isEndPair.1⟩, hp⟩)

/-- On the early end the perturbation is half the term of that end at the slices of the form. -/
theorem perturb_leftEnd {i : a.atlas.Index} {t : ℝ} (ht : t < -1) {x : Coord 3}
    (hx : x ∈ a.atlas.domain i) (μ : Fin 3) :
    X.perturb α β c B (X.leftEnd.index i) (timeCons t x) 0 μ.succ =
      (2 : ℝ)⁻¹ • X.leftTerm.term a.metric a.perturbation α.spin (-t - 2) (X.leftEnd.slice B t)
        i x μ := by
  rw [perturb_eq X α β c hα hβ hp]
  exact congrFun (hp.choose_spec.1.2.2.2.2.1 i t ht x hx).2 μ

/-- On the late end the perturbation is half the term of that end at the slices of the form. -/
theorem perturb_rightEnd {i : b.atlas.Index} {t : ℝ} (ht : 1 < t) {x : Coord 3}
    (hx : x ∈ b.atlas.domain i) (μ : Fin 3) :
    X.perturb α β c B (X.rightEnd.index i) (timeCons t x) 0 μ.succ =
      (2 : ℝ)⁻¹ • X.rightTerm.term b.metric b.perturbation β.spin (t - 2) (X.rightEnd.slice B t)
        i x μ := by
  rw [perturb_eq X α β c hα hβ hp]
  exact congrFun (hp.choose_spec.1.2.2.2.2.2 i t ht x hx).2 μ

end Perturb

/-- On an end in temporal gauge twice the equation is the flow equation of the slices, with twice
the perturbation. -/
theorem flow_end {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W}
    {T : Set ℝ} (e : CylindricalEnd X.metric g₃ collar T) (h : X.IsInstanton α β c) {i : A₃.Index}
    (hgauge : ∀ z ∈ X.atlas.domain (e.index i), c.form (e.index i) z 0 = 0) {t : ℝ} (ht : t ∈ T)
    {x : Coord 3} (hx : x ∈ A₃.domain i) (μ : Fin 3) :
    deriv (fun s => e.slice c.form s i x μ) t + starTwo g₃ (curvature (e.slice c.form t)) i x μ +
      (2 : ℝ) • X.perturb α β c c.form (e.index i) (timeCons t x) 0 μ.succ = 0 := by
  have hn := (X.atlas.isOpen_domain (e.index i)).mem_nhds (mem_domain e ht hx)
  have hd : ∀ ν, DifferentiableAt ℝ (fun z => c.form (e.index i) z ν) (timeCons t x) := fun ν =>
    ((c.isConnection.1 (e.index i) ν).contDiffAt hn).differentiableAt (by simp)
  have h' := congrArg (fun q : End3 => (2 : ℝ) • q)
    (h.2.2 (e.index i) (timeCons t x) (mem_domain e ht hx) 0 μ.succ)
  simp only [smul_add, smul_zero_end] at h'
  rw [two_selfDual_end e ht hx _ (fun κ l => by simp only [curvature]; abel)] at h'
  have hs : starTwo g₃ (fun j y κ l => curvature c.form (e.index j) (timeCons t y) κ.succ l.succ)
      i x μ = starTwo g₃ (curvature (e.slice c.form t)) i x μ := by
    simp only [starTwo, curvature, pderiv_succ (hd _)]
    rfl
  have h0 : pderiv μ.succ (fun z => c.form (e.index i) z 0) (timeCons t x) = 0 := by
    have he : (fun z => c.form (e.index i) z 0) =ᶠ[𝓝 (timeCons t x)] fun _ => 0 := by
      filter_upwards [hn] with z hz using hgauge z hz
    simp [pderiv, he.fderiv_eq]
  have hc : curvature c.form (e.index i) (timeCons t x) 0 μ.succ =
      deriv (fun s => e.slice c.form s i x μ) t := by
    simp only [curvature, h0, hgauge _ (mem_domain e ht hx), pderiv_zero (hd _)]
    simp
    rfl
  rwa [hs, hc] at h'

/-- In temporal gauge an instanton is a flow line on the early end: the velocity plus `*F` plus
the perturbation of the end vanishes. -/
theorem flow_leftEnd (h : X.IsInstanton α β c) (hp : HasEndsPerturbation X α β c c.form)
    {i : a.atlas.Index}
    (hgauge : ∀ z ∈ X.atlas.domain (X.leftEnd.index i), c.form (X.leftEnd.index i) z 0 = 0)
    {t : ℝ} (ht : t < -1) {x : Coord 3} (hx : x ∈ a.atlas.domain i) (μ : Fin 3) :
    deriv (fun s => X.leftEnd.slice c.form s i x μ) t +
      starTwo a.metric (curvature (X.leftEnd.slice c.form t)) i x μ +
        X.leftTerm.term a.metric a.perturbation α.spin (-t - 2) (X.leftEnd.slice c.form t) i x μ =
      0 := by
  have h' := flow_end X α β c X.leftEnd h hgauge ht hx μ
  rwa [perturb_leftEnd X α β c h.1 h.2.1 hp ht hx, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul] at h'

/-- In temporal gauge an instanton is a flow line on the late end. -/
theorem flow_rightEnd (h : X.IsInstanton α β c) (hp : HasEndsPerturbation X α β c c.form)
    {i : b.atlas.Index}
    (hgauge : ∀ z ∈ X.atlas.domain (X.rightEnd.index i), c.form (X.rightEnd.index i) z 0 = 0)
    {t : ℝ} (ht : 1 < t) {x : Coord 3} (hx : x ∈ b.atlas.domain i) (μ : Fin 3) :
    deriv (fun s => X.rightEnd.slice c.form s i x μ) t +
      starTwo b.metric (curvature (X.rightEnd.slice c.form t)) i x μ +
        X.rightTerm.term b.metric b.perturbation β.spin (t - 2) (X.rightEnd.slice c.form t) i x μ =
      0 := by
  have h' := flow_end X α β c X.rightEnd h hgauge ht hx μ
  rwa [perturb_rightEnd X α β c h.1 h.2.1 hp ht hx, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul] at h'

/-- On an end, at a connection without time component, the linearised operator with its 2-form
doubled is `d/dt` plus the extended Hessian of the slices, plus twice the derivative of the
perturbation. -/
theorem linearised_end {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W}
    {T : Set ℝ} (e : CylindricalEnd X.metric g₃ collar T) (hT : IsOpen T) {i : A₃.Index} {t : ℝ}
    (ht : t ∈ T) {x : Coord 3} (hx : x ∈ A₃.domain i) {u : FrameOneForm X.atlas}
    (hu : c.bundle.IsOneForm u) (hgauge : c.form (e.index i) (timeCons t x) 0 = 0) (μ : Fin 3) :
    (e.valuePath (CobordismData.deformed.doubled (X.linearised α β c u)) t).1 i x =
        deriv (fun s => (e.oneFormPath u s).1 i x) t +
          -covAdjoint g₃ (e.slice c.form t) (e.slice u t) i x ∧
      (e.valuePath (CobordismData.deformed.doubled (X.linearised α β c u)) t).2 i x μ =
        deriv (fun s => e.slice u s i x μ) t +
          starTwo g₃ (covCurl (e.slice c.form t) (e.slice u t)) i x μ -
            covDeriv (e.slice c.form t) (e.oneFormPath u t).1 i x μ +
          (2 : ℝ) • deriv (fun s : ℝ =>
            X.perturb α β c (c.form + s • u) (e.index i) (timeCons t x) 0 μ.succ) 0 := by
  have hz := mem_domain e ht hx
  have hd : ∀ ν, DifferentiableAt ℝ (fun z => u (e.index i) z ν) (timeCons t x) := fun ν =>
    ((hu.1 (e.index i) ν).contDiffAt ((X.atlas.isOpen_domain _).mem_nhds hz)).differentiableAt
      (by simp)
  rw [CobordismData.linearised, extendForms_of_isOneForm hu]
  constructor
  · simp only [CylindricalEnd.valuePath, CobordismData.deformed.doubled,
      CobordismData.linearised.operator, if_pos hz]
    exact neg_covAdjoint_end e ht hx c.form u hd hT hgauge
  · simp only [CylindricalEnd.valuePath, CobordismData.deformed.doubled,
      CobordismData.linearised.operator, Pi.smul_apply, if_pos hz, smul_add]
    rw [two_selfDual_covCurl_end e ht hx c.form u hd hgauge μ]

end FarTopology.Excision.EndFlow

end
