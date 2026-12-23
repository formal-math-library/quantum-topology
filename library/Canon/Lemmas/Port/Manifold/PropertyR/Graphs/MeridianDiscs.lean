import Canon.Lemmas.Port.Manifold.PropertyR.Graphs.ChartSign
import Canon.Lemmas.Port.Manifold.Surgery.FramedSurgerySublink
import Canon.Lemmas.Port.Notions.FiniteType.HomologySphere.FramedSurgery
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Notions.Manifold.Casson.ReciprocalSurgery
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Canon.Lemmas.Port.Notions.Manifold.SphereOrientation
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocalAtTarget
import Canon.Lemmas.Port.Manifold.PropertyR.Graphs.SphereGraph
import Canon.Lemmas.LabelledGraph.Basic
import Canon.Lemmas.Port.Manifold.Cylinder
import Canon.Lemmas.Port.TQFT.Surface.CircleReparam
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Meridian discs at numbered angles

Meridian discs of a tube in a collared sphere, at distinct angles, are disjoint positive charts,
reflected according to the direction in which the core crosses the sphere there. Round a circle
that is cut by numbered gaps the next point is the next or the preceding one by that reflection.

## Main results

* `Port.PropertyR.exists_vertexCharts`
* `Port.PropertyR.CircleGaps.exists_next_angle`
-/

noncomputable section

open Set Filter Function Metric Module Topology
open scoped Manifold ContDiff Real ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Port.PropertyR

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The sign of a function at a simple zero is the sign of its derivative. -/
theorem eventually_pos_iff_units {g : ℝ → ℝ} {a D : ℝ} (hd : HasDerivAt g D a) (h0 : g a = 0)
    (hD : D ≠ 0) : ∀ᶠ θ in 𝓝 a,
      (0 < g θ ↔ 0 < (((if 0 < D then 1 else -1 : ℤˣ) : ℤ) : ℝ) * (θ - a)) := by
  rcases lt_or_gt_of_ne hD with h | h
  · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_neg (hd.deriv.symm ▸ h) h0] with θ hθ
    rw [if_neg h.not_gt, ← sign_eq_one_iff, hθ, sign_eq_one_iff]
    simp
  · filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv.symm ▸ h) h0] with θ hθ
    rw [if_pos h, ← sign_eq_one_iff, hθ, sign_eq_one_iff]
    simp

/-- A sign that holds near a simple zero is the sign of the derivative. -/
theorem deriv_pos_iff_eq_one {g : ℝ → ℝ} {a D : ℝ} (hd : HasDerivAt g D a) (h0 : g a = 0)
    (hD : D ≠ 0) {ε : ℤˣ} (hε : ∀ᶠ θ in 𝓝 a, (0 < g θ ↔ 0 < ((ε : ℤ) : ℝ) * (θ - a))) :
    0 < D ↔ ε = 1 := by
  obtain ⟨θ, ⟨h₁, h₂⟩, hθ⟩ := ((((eventually_pos_iff_units hd h0 hD).and hε).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi a))).exists
  have hθ' : 0 < θ - a := sub_pos.2 hθ
  have h := h₁.symm.trans h₂
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases lt_or_gt_of_ne hD with hlt | hlt <;>
    simp [hlt, hlt.not_gt] at h ⊢ <;>
    first | linarith [h.1 hθ] | linarith [h.2 hθ]

@[simp] theorem mirror_real_mul (s : Bool) (r : ℝ) (w : ℂ) :
    mirror s ((r : ℂ) * w) = (r : ℂ) * mirror s w := by
  cases s <;> simp

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A tube read by angle and by half the coordinate of the disc. -/
theorem isLocalDiffeomorph_angleDisc {σ : Circle × ℂ → N}
    (hσ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q : ℝ × ℂ => σ (Circle.exp q.1, q.2 / 2) := by
  let half : ℂ ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2⁻¹ : ℝ) (inv_ne_zero two_ne_zero))
  have hhalf : ⇑half = fun w => w / 2 := funext fun w => by
    show (2⁻¹ : ℝ) • w = w / 2
    rw [Complex.real_smul, div_eq_inv_mul]; simp
  have h := hσ.comp' (TQFT.isLocalDiffeomorph_circleExp.prodMap'
    half.toDiffeomorph.isLocalDiffeomorph)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hfun : (fun q : ℝ × ℂ => σ (Circle.exp q.1, q.2 / 2)) =
      σ ∘ Prod.map Circle.exp half.toDiffeomorph :=
    funext fun q => congrArg σ (Prod.ext rfl (congrFun hhalf q.2).symm)
  rw [hfun]
  exact h

/-- The meridian discs of a tube at distinct angles in a collared sphere, as disjoint positive
charts: up to one sign for all, a disc is reflected by the direction of the crossing. -/
theorem exists_vertexCharts [IsManifold (𝓡 3) ∞ N] (o : ManifoldOrientation (𝓡 3) N)
    {c : Sphere2 × ℝ → N} (hc : IsOpenEmbedding c)
    (hcd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c) {σ : Circle × ℂ → N}
    (hσ : Injective σ) (hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ)
    {ι : Type*} (a : ι → ℝ) (ε : ι → ℤˣ) (ha : Injective fun i => Circle.exp (a i))
    (hmem : ∀ i, ∀ w : ℂ, ‖w‖ < 1 → σ (Circle.exp (a i), w) ∈ range fun x => c (x, 0))
    (hε : ∀ i, ∀ᶠ θ in 𝓝 (a i), σ (Circle.exp θ, 0) ∈ range c ∧
      (0 < Function.extend c Prod.snd 0 (σ (Circle.exp θ, 0)) ↔
        0 < ((ε i : ℤ) : ℝ) * (θ - a i))) :
    ∃ (side : ι → Bool) (χ : ι → ℂ → Sphere2),
      (∀ i, ContDiffOn ℝ ∞ (fun w => (χ i w).1) (ball 0 2)) ∧ (∀ i, InjOn (χ i) (ball 0 2)) ∧
      (∀ i, ∀ w ∈ ball 0 2, 0 < chartDet (χ i) w) ∧
      (Pairwise fun i k => Disjoint (χ i '' ball 0 2) (χ k '' ball 0 2)) ∧
      (∀ i, ∀ w ∈ ball 0 2, c (χ i (mirror (side i) w), 0) = σ (Circle.exp (a i), w / 2)) ∧
      ∃ e : ℤˣ, ∀ i, side i = decide (ε i = e) := by
  choose side χ hsm hinj hdet heq using fun i => exists_tubeDiscChart hc hcd hσ hσd (hmem i)
  obtain ⟨e, he⟩ := exists_sign_chartDet o hc hcd (isLocalDiffeomorph_angleDisc hσd)
  refine ⟨side, χ, hsm, hinj, hdet, fun i k hik => disjoint_left.2 ?_, heq, e, fun i => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
    have h1 := heq i _ (mapsTo_mirror (side i) hw)
    have h2 := heq k _ (mapsTo_mirror (side k) hv)
    rw [mirror_mirror] at h1 h2
    rw [hvw, h1] at h2
    exact hik (ha (congrArg Prod.fst (hσ h2)))
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self two_pos
    have h := he (a i) 0 (fun v => χ i (mirror (side i) v)) (ε i)
      (eventually_of_mem (isOpen_ball.mem_nhds h0) (heq i)) (by simpa using hε i)
    have hdiff : DifferentiableAt ℝ (fun z => (χ i z).1) (conj 0) := by
      rw [map_zero]
      exact ((hsm i).contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
    have hpos := hdet i 0 h0
    cases hs : side i with
    | true =>
      simp only [hs, mirror_true] at h
      have := (pos_iff_pos_of_mul_pos h).2 hpos
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        rcases Int.units_eq_one_or (ε i) with hi | hi <;> simp [hi] at this ⊢ <;> linarith
    | false =>
      simp only [hs, mirror_false, chartDet_comp_conj hdiff, map_zero, mul_neg, neg_pos] at h
      have := (neg_iff_pos_of_mul_neg h).2 hpos
      rcases Int.units_eq_one_or e with rfl | rfl <;>
        rcases Int.units_eq_one_or (ε i) with hi | hi <;> simp [hi] at this ⊢ <;> linarith

end Port.PropertyR

end
