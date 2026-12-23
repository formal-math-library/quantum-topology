/-
Changes of heights of coloured ribbon diagrams over the square, for the composition of the
category of ribbon graphs (Cooke, Excision of skein categories and factorisation homology,
Definition 1.8).
-/
import Canon.RibbonGraph.Stack
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.RibbonGraph.Straighten
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Changes of heights of ribbon diagrams

Stacking two ribbon diagrams squeezes them into the two halves of the cube. The laws of the
composition compare stacks that differ by a reparametrisation of the height. This file moves
diagrams by maps of space of the form `(x, y, z) ↦ (x, y, h z)`.

* `RibbonGraphB.heightMap`: the change of heights by a function `h`.
* `RibbonGraphB.Diagram.mapHeight`, `RibbonGraphB.Diagram.exists_map_height`: the image of a
  diagram under a smooth change of heights with positive derivative that fixes `0` and `1` is
  a diagram, with figure the image of the figure.
* `RibbonGraphB.Diagram.isotopic_of_map_height`: if the change of heights is the identity near
  `0` and near `1`, the diagram and its image are isotopic.
* `RibbonGraphB.Diagram.exists_collar`: near the bottom and the top face a diagram consists of
  the vertical ribbons over the points of its bottom and of its top.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The map of space that changes heights by `h` and keeps the first two coordinates:
`(x, y, z) ↦ (x, y, h z)`. -/
def heightMap (h : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, h p.2.2)

/-- The linear map of space that multiplies heights by `c` and keeps the first two
coordinates. It is the derivative of a change of heights. -/
def heightLin (c : ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun d := (d.1, d.2.1, c * d.2.2)
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.snd_add]
    ring
  map_smul' a x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

/-- The linear map that multiplies heights by `c`, on a vector. -/
theorem heightLin_apply (c : ℝ) (d : ℝ × ℝ × ℝ) : heightLin c d = (d.1, d.2.1, c * d.2.2) :=
  rfl

/-- A smooth change of heights is a smooth map of space. -/
theorem contDiff_heightMap {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (heightMap h) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hh.comp contDiff_snd.snd))

/-- The derivative of a change of heights at a point multiplies heights by the derivative of
the change at the height of the point. -/
theorem hasFDerivAt_heightMap {h : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hh : DifferentiableAt ℝ h p.2.2) :
    HasFDerivAt (heightMap h) (LinearMap.toContinuousLinearMap (heightLin (deriv h p.2.2))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h4 := hh.hasDerivAt.comp_hasFDerivAt p h3
  have h5 := h1.prodMk (h2.prodMk h4)
  have e : LinearMap.toContinuousLinearMap (heightLin (deriv h p.2.2)) =
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (deriv h p.2.2 •
            (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) := by
    refine ContinuousLinearMap.ext fun d => ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [heightLin_apply]
  rw [e]
  exact h5

/-- The derivative of a change of heights, on a vector. -/
theorem fderiv_heightMap {h : ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hh : DifferentiableAt ℝ h p.2.2)
    (d : ℝ × ℝ × ℝ) : fderiv ℝ (heightMap h) p d = heightLin (deriv h p.2.2) d := by
  rw [(hasFDerivAt_heightMap hh).fderiv]
  rfl

/-- The derivative of a map followed by a change of heights. -/
theorem fderiv_heightMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℝ → ℝ}
    {f : E → ℝ × ℝ × ℝ} {x : E} (hh : DifferentiableAt ℝ h (f x).2.2)
    (hf : DifferentiableAt ℝ f x) (d : E) :
    fderiv ℝ (fun y => heightMap h (f y)) x d =
      heightLin (deriv h (f x).2.2) (fderiv ℝ f x d) := by
  have e := (hasFDerivAt_heightMap hh).comp x hf.hasFDerivAt
  show fderiv ℝ (heightMap h ∘ f) x d = _
  rw [e.fderiv]
  rfl

/-- The velocity of a curve followed by a change of heights. -/
theorem deriv_heightMap_comp {h : ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hh : DifferentiableAt ℝ h (γ s).2.2) (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun s => heightMap h (γ s)) s = heightLin (deriv h (γ s).2.2) (deriv γ s) := by
  have e := (hasFDerivAt_heightMap hh).comp_hasDerivAt s hγ.hasDerivAt
  show deriv (heightMap h ∘ γ) s = _
  rw [e.deriv]
  rfl

/-- A change of heights by an injective function is injective. -/
theorem heightMap_injective {h : ℝ → ℝ} (hh : Function.Injective h) :
    Function.Injective (heightMap h) := by
  intro p q hpq
  have h1 : (heightMap h p).1 = (heightMap h q).1 := congrArg (fun z : ℝ × ℝ × ℝ => z.1) hpq
  have h2 : (heightMap h p).2.1 = (heightMap h q).2.1 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpq
  have h3 : (heightMap h p).2.2 = (heightMap h q).2.2 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpq
  exact Prod.ext h1 (Prod.ext h2 (hh h3))

/-- Multiplication of heights by a nonzero number is injective. -/
theorem heightLin_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (heightLin c) := by
  intro p q hpq
  have h1 : (heightLin c p).1 = (heightLin c q).1 := congrArg (fun z : ℝ × ℝ × ℝ => z.1) hpq
  have h2 : (heightLin c p).2.1 = (heightLin c q).2.1 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpq
  have h3 : (heightLin c p).2.2 = (heightLin c q).2.2 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpq
  exact Prod.ext h1 (Prod.ext h2 (mul_left_cancel₀ hc h3))

/-- Multiplication of heights by `c` multiplies the determinant of three vectors by `c`. -/
theorem det3_heightLin (c : ℝ) (a b d : ℝ × ℝ × ℝ) :
    det3 (heightLin c a) (heightLin c b) (heightLin c d) = c * det3 a b d := by
  simp only [det3, heightLin_apply]
  ring

/-- An increasing change of heights that fixes the heights `0` and `1` carries the open cube
into itself. -/
theorem heightMap_mem_openCube {h : ℝ → ℝ} (hh : StrictMono h) (h0 : h 0 = 0) (h1 : h 1 = 1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) : heightMap h p ∈ openCube :=
  ⟨hp.1, by rw [← h0]; exact hh hp.2.1, by rw [← h1]; exact hh hp.2.2⟩

/-- A curve attached to a base of a square stays attached when both are moved by a change of
heights with positive derivative. -/
theorem IsLegAt.heightMap {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ}
    {h : ℝ → ℝ} (hh : Differentiable ℝ h) (hd : ∀ z, 0 < deriv h z) (hγ : Differentiable ℝ γ)
    (hκ : Differentiable ℝ κ) (hl : IsLegAt γ ν κ e top x) :
    IsLegAt (fun s => heightMap h (γ s)) (fun s => heightLin (deriv h (γ s).2.2) (ν s))
      (fun q => heightMap h (κ q)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := hl
  refine ⟨by simp only [h1], ⟨a, b, hb, ?_⟩, ?_⟩
  · rw [deriv_heightMap_comp (hh _) (hγ _), fderiv_heightMap_comp (hh _) (hκ _),
      fderiv_heightMap_comp (hh _) (hκ _), ← map_smul, h2, map_add, map_smul, map_smul, h1]
  · rw [fderiv_heightMap_comp (hh _) (hκ _), fderiv_heightMap_comp (hh _) (hκ _)]
    show 0 < det3 _ _ (heightLin (deriv h (γ (level e)).2.2) (ν (level e)))
    rw [h1, det3_heightLin]
    exact mul_pos (hd _) h3

/-- A curve that ends vertically at a point of a face of the cube still does so, at the same
point with the same framing, when it is moved by a change of heights that fixes the heights
`0` and `1`. -/
theorem IsVerticalEnd.heightMap {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ} {h : ℝ → ℝ}
    (h0 : h 0 = 0) (h1 : h 1 = 1) (hv : IsVerticalEnd γ ν e top p v) :
    IsVerticalEnd (fun s => heightMap h (γ s)) (fun s => heightLin (deriv h (γ s).2.2) (ν s))
      e top p v := by
  obtain ⟨e1, e2, e3⟩ := hv
  have hl : h (level top) = level top := by
    cases top
    · exact h0
    · exact h1
  have hc : ∀ c : ℝ, heightLin c (ν (level e)) = (v.1, v.2, 0) := by
    intro c
    rw [e2, heightLin_apply, mul_zero]
  refine ⟨?_, hc _, ?_⟩
  · simp only [e1, RibbonGraphB.heightMap, hl]
  · filter_upwards [e3] with s hs
    refine ⟨hs.1, hs.2.1, ?_⟩
    simp only [hs.2.2, hc]

/-- Near an end at which it is vertical, a smooth curve in the cube with nowhere vanishing
velocity has vertical velocity, and its height moves away from the face on which it ends: the
vertical component `c` of the velocity has the sign of `outward e * outward top`. -/
theorem vertical_velocity {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {e top : Bool} {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 4) {p : ℝ × ℝ} (hend : (γ (level e)).2.2 = level top)
    (hvert : ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < η → (γ s).1 = p.1 ∧ (γ s).2.1 = p.2)
    (hcube : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).2.2 ∈ Icc (0 : ℝ) 1)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, deriv γ s ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : |s - level e| < η) :
    ∃ c : ℝ, deriv γ s = (0, 0, c) ∧ 0 < outward e * outward top * c := by
  have hdiff : ∀ u, HasDerivAt γ (deriv γ u) u := fun u =>
    ((hγ.differentiable (by simp)).differentiableAt).hasDerivAt
  -- the zone
  have hJ : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ∩ Metric.ball (level e) η) := by
    refine uniqueDiffOn_convex ((convex_Icc 0 1).inter (convex_ball _ _)) ?_
    rw [interior_inter, interior_Icc, Metric.isOpen_ball.interior_eq]
    cases e
    · refine ⟨η / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, level, if_neg (by simp), sub_zero,
        abs_of_pos (by linarith)]
      linarith
    · refine ⟨1 - η / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, level, if_pos rfl,
        show 1 - η / 2 - 1 = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
  have hmemJ : ∀ u, u ∈ Icc (0 : ℝ) 1 → |u - level e| < η →
      u ∈ Icc (0 : ℝ) 1 ∩ Metric.ball (level e) η := fun u hu hu' =>
    ⟨hu, by rw [Metric.mem_ball, Real.dist_eq]; exact hu'⟩
  -- the velocity is vertical in the zone
  have hvel : ∀ u, u ∈ Icc (0 : ℝ) 1 → |u - level e| < η →
      deriv γ u = (0, 0, (deriv γ u).2.2) := by
    intro u hu hu'
    have hU := hJ u (hmemJ u hu hu')
    have h1 : HasDerivAt (fun s => (γ s).1) (deriv γ u).1 u :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt u (hdiff u)
    have h2 : HasDerivAt (fun s => (γ s).2.1) (deriv γ u).2.1 u :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt u (hdiff u)
    have c1 : HasDerivWithinAt (fun s => (γ s).1) 0
        (Icc (0 : ℝ) 1 ∩ Metric.ball (level e) η) u := by
      refine (hasDerivWithinAt_const u _ p.1).congr (fun y hy => ?_) ?_
      · exact (hvert y hy.1 (by rw [← Real.dist_eq]; exact hy.2)).1
      · exact (hvert u hu hu').1
    have c2 : HasDerivWithinAt (fun s => (γ s).2.1) 0
        (Icc (0 : ℝ) 1 ∩ Metric.ball (level e) η) u := by
      refine (hasDerivWithinAt_const u _ p.2).congr (fun y hy => ?_) ?_
      · exact (hvert y hy.1 (by rw [← Real.dist_eq]; exact hy.2)).2
      · exact (hvert u hu hu').2
    have e1 := hU.eq_deriv _ h1.hasDerivWithinAt c1
    have e2 := hU.eq_deriv _ h2.hasDerivWithinAt c2
    exact Prod.ext e1 (Prod.ext e2 rfl)
  have hc : ∀ u, u ∈ Icc (0 : ℝ) 1 → |u - level e| < η → (deriv γ u).2.2 ≠ 0 := by
    intro u hu hu' h0
    apply hne u hu
    rw [hvel u hu hu', h0]
    rfl
  -- the sign at the end
  have hle : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hle' : |level e - level e| < η := by simpa using hη
  have hz : HasDerivAt (fun s => (γ s).2.2) (deriv γ (level e)).2.2 (level e) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt _ (hdiff _)
  have hsign0 : 0 ≤ outward e * outward top * (deriv γ (level e)).2.2 := by
    have hne' : (𝓝[Icc (0 : ℝ) 1 \ {level e}] (level e)).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.1
      cases e
      · rw [show level false = (0 : ℝ) from rfl, Icc_sdiff_left, closure_Ioc zero_ne_one]
        simp
      · rw [show level true = (1 : ℝ) from rfl, Icc_sdiff_right, closure_Ico zero_ne_one]
        simp
    have ht := ((hasDerivAt_iff_tendsto_slope.1 hz).mono_left
      (nhdsWithin_mono _ (fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1 \ {level e}) => hs.2))).const_mul
        (outward e * outward top)
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu1 := hcube u hu.1
    have hne1 : u ≠ level e := hu.2
    rw [slope_def_field, hend]
    cases e <;> cases top <;>
      simp only [outward, level, if_true, Bool.false_eq_true, if_false, sub_zero] at hne1 ⊢
    · have : 0 < u := lt_of_le_of_ne hu.1.1 (Ne.symm hne1)
      have := div_nonneg hu1.1 this.le
      linarith
    · have : 0 < u := lt_of_le_of_ne hu.1.1 (Ne.symm hne1)
      have := div_nonneg (sub_nonneg.2 hu1.2) this.le
      have e : ((γ u).2.2 - 1) / u = -((1 - (γ u).2.2) / u) := by ring
      rw [e]
      linarith
    · have : u < 1 := lt_of_le_of_ne hu.1.2 hne1
      have := div_nonneg hu1.1 (sub_pos.2 this).le
      have e : (γ u).2.2 / (u - 1) = -((γ u).2.2 / (1 - u)) := by
        rw [show u - 1 = -(1 - u) by ring, div_neg]
      rw [e]
      linarith
    · have : u < 1 := lt_of_le_of_ne hu.1.2 hne1
      have := div_nonneg (sub_nonneg.2 hu1.2) (sub_pos.2 this).le
      have e : ((γ u).2.2 - 1) / (u - 1) = (1 - (γ u).2.2) / (1 - u) := by
        rw [show u - 1 = -(1 - u) by ring, show (γ u).2.2 - 1 = -(1 - (γ u).2.2) by ring,
          neg_div_neg_eq]
      rw [e]
      linarith
  have hsign0' : 0 < outward e * outward top * (deriv γ (level e)).2.2 := by
    refine lt_of_le_of_ne hsign0 (Ne.symm ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (hc _ hle hle')
    · cases e <;> simp [outward]
    · cases top <;> simp [outward]
  -- the sign in the zone, by the intermediate value theorem
  refine ⟨(deriv γ s).2.2, hvel s hs hs', ?_⟩
  by_contra hneg
  have hcont : Continuous fun u => outward e * outward top * (deriv γ u).2.2 := by
    have : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
    exact continuous_const.mul this.continuous.snd.snd
  have hmem : (0 : ℝ) ∈ Icc (outward e * outward top * (deriv γ s).2.2)
      (outward e * outward top * (deriv γ (level e)).2.2) := ⟨not_lt.1 hneg, hsign0'.le⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (a := s) (b := level e) hcont.continuousOn
    (by rw [uIcc_of_le (hmem.1.trans hmem.2)]; exact hmem)
  have huI : u ∈ Icc (0 : ℝ) 1 := by
    rcases le_total s (level e) with h | h
    · rw [uIcc_of_le h] at hu
      exact ⟨hs.1.trans hu.1, hu.2.trans hle.2⟩
    · rw [uIcc_of_ge h] at hu
      exact ⟨hle.1.trans hu.1, hu.2.trans hs.2⟩
  have hu' : |u - level e| < η := by
    rcases le_total s (level e) with h | h
    · rw [uIcc_of_le h] at hu
      rw [abs_lt] at hs' ⊢
      constructor <;> linarith [hu.1, hu.2]
    · rw [uIcc_of_ge h] at hu
      rw [abs_lt] at hs' ⊢
      constructor <;> linarith [hu.1, hu.2]
  have := hc u huI hu'
  have hk : outward e * outward top ≠ 0 := by
    cases e <;> cases top <;> simp [outward]
  exact this (by simpa [hk] using hu0)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A diagram moved by a smooth change of heights with positive derivative that fixes the
heights `0` and `1`: a diagram with the same bottom and top. -/
def mapHeight (D : Diagram A B) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ z, 0 < deriv h z)
    (h0 : h 0 = 0) (h1 : h 1 = 1) : Diagram A B where
  graph := D.graph
  colouring := D.colouring
  strand r s := heightMap h (D.strand r s)
  framing r s := heightLin (deriv h (D.strand r s).2.2) (D.framing r s)
  plaque c q := heightMap h (D.plaque c q)
  boundary_covered top a ha := by
    obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
    refine ⟨b, hb, ?_⟩
    rw [hb']
    cases top
    · simp only [RibbonGraphB.heightMap, level, h0, Bool.false_eq_true, if_false]
    · simp only [RibbonGraphB.heightMap, level, h1, if_true]
  plaque_upward c q hq := by
    rw [fderiv_heightMap_comp ((hh.differentiable (by simp)).differentiableAt)
      (((D.plaque_contDiff c).differentiable (by simp)).differentiableAt)]
    exact mul_pos (hd _) (D.plaque_upward c q hq)
  strand_contDiff r := (contDiff_heightMap hh).comp (D.strand_contDiff r)
  framing_contDiff r := by
    have hdh : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hh).2
    have hz : ContDiff ℝ ∞ (fun s => (D.strand r s).2.2) := (D.strand_contDiff r).snd.snd
    have hf := D.framing_contDiff r
    exact hf.fst.prodMk (hf.snd.fst.prodMk ((hdh.comp hz).mul hf.snd.snd))
  plaque_contDiff c := (contDiff_heightMap hh).comp (D.plaque_contDiff c)
  framing_independent r s hs := by
    rw [deriv_heightMap_comp ((hh.differentiable (by simp)).differentiableAt)
      (((D.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    have hp := LinearIndependent.pair_iff.1 (D.framing_independent r s hs)
    refine LinearIndependent.pair_iff.2 fun a b hab => hp a b ?_
    apply heightLin_injective (hd (D.strand r s).2.2).ne'
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  plaque_immersion c q hq := by
    intro x y hxy
    rw [fderiv_heightMap_comp ((hh.differentiable (by simp)).differentiableAt)
      (((D.plaque_contDiff c).differentiable (by simp)).differentiableAt),
      fderiv_heightMap_comp ((hh.differentiable (by simp)).differentiableAt)
      (((D.plaque_contDiff c).differentiable (by simp)).differentiableAt)] at hxy
    exact D.plaque_immersion c q hq (heightLin_injective (hd _).ne' hxy)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(D.annular_periodic r hr).1 s],
      fun s => by simp only [(D.annular_periodic r hr).1 s, (D.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' e :=
    D.strand_injective r r' s s' hs hs'
      (heightMap_injective (strictMono_of_deriv_pos hd).injective e)
  plaque_injective c c' q q' hq hq' e :=
    D.plaque_injective c c' q q' hq hq'
      (heightMap_injective (strictMono_of_deriv_pos hd).injective e)
  strand_plaque r c s q hs hq e :=
    D.strand_plaque r c s q hs hq (heightMap_injective (strictMono_of_deriv_pos hd).injective e)
  legs_attached c top := by
    obtain ⟨xs, e1, e2, e3⟩ := D.legs_attached c top
    exact ⟨xs, e1, e2, e3.imp fun b x hb => hb.heightMap (hh.differentiable (by simp)) hd
      ((D.strand_contDiff b.1).differentiable (by simp))
      ((D.plaque_contDiff c).differentiable (by simp))⟩
  strand_mem_openCube r s hs e :=
    heightMap_mem_openCube (strictMono_of_deriv_pos hd) h0 h1 (D.strand_mem_openCube r s hs e)
  plaque_mem_openCube c q hq :=
    heightMap_mem_openCube (strictMono_of_deriv_pos hd) h0 h1 (D.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨top, a, ha, e1, e2, e3⟩ := D.free_end b hb
    exact ⟨top, a, ha, e1, e2, e3.heightMap h0 h1⟩

/-- The figure of a diagram moved by a change of heights is the image of its figure. -/
theorem figure_mapHeight (D : Diagram A B) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ z, 0 < deriv h z) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    (D.mapHeight hh hd h0 h1).figure = D.figure.map (heightMap h) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, strandFigure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [mapHeight, fderiv_heightMap ((hh.differentiable (by simp)).differentiableAt),
        map_add, map_smul]
      rw [deriv_heightMap_comp ((hh.differentiable (by simp)).differentiableAt)
        (((D.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [mapHeight, fderiv_heightMap ((hh.differentiable (by simp)).differentiableAt),
        map_add, map_smul]
      rw [deriv_heightMap_comp ((hh.differentiable (by simp)).differentiableAt)
        (((D.strand_contDiff r).differentiable (by simp)).differentiableAt)]
  · show (D.mapHeight hh hd h0 h1).couponFigure = _
    simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

/-- A diagram moved by a smooth change of heights with positive derivative that fixes the
heights `0` and `1` is a diagram with the same bottom and top. -/
theorem exists_map_height (D : Diagram A B) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ z, 0 < deriv h z) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    ∃ E : Diagram A B, E.figure = D.figure.map (heightMap h) :=
  ⟨D.mapHeight hh hd h0 h1, D.figure_mapHeight hh hd h0 h1⟩

end Diagram

/-- The open cube lies in the interior of the closed cube. -/
theorem openCube_subset_interior_cube : openCube ⊆ interior (Icc (0 : ℝ × ℝ × ℝ) 1) := by
  have e : Icc (0 : ℝ × ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, y, z⟩
    simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      mem_prod]
    tauto
  rw [e, interior_prod_eq, interior_prod_eq, interior_Icc]
  rintro ⟨x, y, z⟩ ⟨h1, h2⟩
  simp only [openSquare, mem_prod] at h1
  exact ⟨h1.1, h1.2, h2⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Two maps of space that agree near every point of the ribbons of a figure and on its squares
have the same image of the figure. -/
theorem Figure.map_congr {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T : Figure C}
    (h1 : ∀ z ∈ T.1, f =ᶠ[𝓝 z.1] g) (h2 : ∀ w ∈ T.2, ∀ q, f (w.1 q) = g (w.1 q)) :
    T.map f = T.map g := by
  refine Prod.ext ?_ ?_
  · refine image_congr fun z hz => ?_
    rw [(h1 z hz).eq_of_nhds, (h1 z hz).fderiv_eq]
  · refine image_congr fun w hw => ?_
    have e : f ∘ w.1 = g ∘ w.1 := funext fun q => h2 w hw q
    rw [e]

namespace Diagram

variable {A B : Boundary C}

/-- A change of heights that is the identity near the heights `0` and `1` is realised by an
isotopy: a diagram and its image under a smooth change of heights with positive derivative
which is the identity near `0` and near `1` are isotopic. The isotopy moves the heights along
the segments from `z` to `h z` and is cut off away from the diagram, so it is fixed outside the
interior of the cube. -/
theorem isotopic_of_map_height {D D' : Diagram A B} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ z, 0 < deriv h z) (hn0 : ∀ᶠ z in 𝓝 0, h z = z) (hn1 : ∀ᶠ z in 𝓝 1, h z = z)
    (hfig : D'.figure = D.figure.map (heightMap h)) : D.IsotopicB D' := by
  have h0 : h 0 = 0 := hn0.self_of_nhds
  have h1 : h 1 = 1 := hn1.self_of_nhds
  -- a cut-off in the height
  obtain ⟨ε₀, hε₀, hε₀'⟩ := Metric.eventually_nhds_iff.1 hn0
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.eventually_nhds_iff.1 hn1
  have hZ₁ : IsClosed ({z : ℝ | z ≤ -ε₀} ∪ {z : ℝ | 1 + ε₁ ≤ z}) :=
    (isClosed_le continuous_id continuous_const).union
      (isClosed_le continuous_const continuous_id)
  have hdisj₁ : Disjoint (Icc (0 : ℝ) 1) ({z : ℝ | z ≤ -ε₀} ∪ {z : ℝ | 1 + ε₁ ≤ z}) := by
    refine disjoint_left.2 fun z hz hz' => ?_
    rcases hz' with hz' | hz'
    · have : z ≤ -ε₀ := hz'
      linarith [hz.1]
    · have : 1 + ε₁ ≤ z := hz'
      linarith [hz.2]
  obtain ⟨ψ, hψ, hψ1, hψ0⟩ := exists_contDiff_cutoff isCompact_Icc hZ₁ hdisj₁
  have hg : ContDiff ℝ ∞ (fun z => ψ z * (h z - z)) := hψ.mul (hh.sub contDiff_id)
  have hg0 : ∀ z, z ∉ Ioo (0 : ℝ) 1 → ψ z * (h z - z) = 0 := by
    intro z hz
    rcases le_or_gt z (-ε₀) with hz1 | hz1
    · rw [(hψ0 z (Or.inl hz1)).self_of_nhds, zero_mul]
    rcases le_or_gt (1 + ε₁) z with hz2 | hz2
    · rw [(hψ0 z (Or.inr hz2)).self_of_nhds, zero_mul]
    rcases le_or_gt z 0 with hz3 | hz3
    · rw [hε₀' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith), sub_self, mul_zero]
    · have hz4 : 1 ≤ z := by
        by_contra hlt
        exact hz ⟨hz3, not_le.1 hlt⟩
      rw [hε₁' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith), sub_self, mul_zero]
  have hg1 : ∀ z ∈ Icc (0 : ℝ) 1, (fun z => ψ z * (h z - z)) =ᶠ[𝓝 z] fun z => h z - z := by
    intro z hz
    filter_upwards [hψ1 z hz] with y hy
    rw [hy, one_mul]
  -- a cut-off over the square
  have hS₂ : IsCompact ((fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) '' D.support) :=
    D.isCompact_support.image (continuous_fst.prodMk continuous_snd.fst)
  have hZ₂ : IsClosed (openSquareᶜ : Set (ℝ × ℝ)) :=
    (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl
  have hdisj₂ : Disjoint ((fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) '' D.support) openSquareᶜ := by
    refine disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨p, hp, rfl⟩ := hq
    exact hq' (D.mem_openSquare_and_mem_Icc_of_mem_support hp).1
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_contDiff_cutoff hS₂ hZ₂ hdisj₂
  -- the straight paths of changes of heights
  have hht : ∀ t : ℝ, ContDiff ℝ ∞ (fun z => z + t * (h z - z)) := fun t =>
    contDiff_id.add (contDiff_const.mul (hh.sub contDiff_id))
  have hdt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, 0 < deriv (fun z => z + t * (h z - z)) z := by
    intro t ht z
    have e : HasDerivAt (fun z => z + t * (h z - z)) (1 + t * (deriv h z - 1)) z :=
      (hasDerivAt_id z).add
        ((((hh.differentiable (by simp)).differentiableAt.hasDerivAt).sub
          (hasDerivAt_id z)).const_mul t)
    rw [e.deriv]
    nlinarith [hd z, ht.1, ht.2, mul_nonneg ht.1 (hd z).le]
  have hnear : ∀ t : ℝ, ∀ p ∈ D.support,
      (fun p : ℝ × ℝ × ℝ =>
        ((p.1, p.2.1, p.2.2 + t * χ (p.1, p.2.1) * (ψ p.2.2 * (h p.2.2 - p.2.2)))
          : ℝ × ℝ × ℝ)) =ᶠ[𝓝 p] heightMap fun z => z + t * (h z - z) := by
    intro t p hp
    have e1 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, χ (q.1, q.2.1) = 1 :=
      (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually
        (hχ1 _ (mem_image_of_mem _ hp))
    have e2 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, ψ q.2.2 * (h q.2.2 - q.2.2) = h q.2.2 - q.2.2 :=
      continuous_snd.snd.continuousAt.eventually
        (hg1 _ (D.mem_openSquare_and_mem_Icc_of_mem_support hp).2)
    filter_upwards [e1, e2] with q hq1 hq2
    rw [hq1, hq2, mul_one]
    rfl
  refine Or.inl ⟨fun t p =>
    (p.1, p.2.1, p.2.2 + t * χ (p.1, p.2.1) * (ψ p.2.2 * (h p.2.2 - p.2.2))), ?_, ?_, ⟨Icc 0 1, isThreeBall_cube, subset_rfl, ?_⟩, ?_, congrArg _ ?_⟩
  · exact contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
      (contDiff_snd.snd.snd.add ((contDiff_fst.mul
        (hχ.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))).mul
        (hg.comp contDiff_snd.snd.snd))))
  · intro p
    simp
  · intro t p hp
    by_cases hsq : (p.1, p.2.1) ∈ openSquare
    · by_cases hz : p.2.2 ∈ Ioo (0 : ℝ) 1
      · exact absurd (openCube_subset_interior_cube ⟨hsq, hz⟩) hp
      · simp only [hg0 _ hz, mul_zero, add_zero]
    · simp only [(hχ0 _ hsq).self_of_nhds, mul_zero, zero_mul, add_zero]
  · intro t ht
    have hfigt := Figure.map_congr (T := D.figure)
      (fun z hz => hnear t z.1 (D.fst_mem_support_of_mem_figure hz))
      (fun w hw q => (hnear t _ (D.apply_mem_support_of_mem_figure hw q)).eq_of_nhds)
    refine ⟨fun p hp q hq hpq => ?_, D.mapHeight (hht t) (hdt t ht) (by simp [h0]) (by simp [h1]),
      ?_⟩
    · have ep := (hnear t p hp).eq_of_nhds
      have eq := (hnear t q hq).eq_of_nhds
      simp only at ep eq hpq
      rw [ep, eq] at hpq
      exact heightMap_injective (strictMono_of_deriv_pos (hdt t ht)).injective hpq
    · rw [D.figure_mapHeight, hfigt]
  · have hfig1 := Figure.map_congr (T := D.figure)
      (fun z hz => hnear 1 z.1 (D.fst_mem_support_of_mem_figure hz))
      (fun w hw q => (hnear 1 _ (D.apply_mem_support_of_mem_figure hw q)).eq_of_nhds)
    rw [hfig, hfig1]
    congr 2
    funext z
    ring

/-- A positive continuous function on a compact set is bounded below by a positive number. -/
theorem exists_pos_lt_of_isCompact {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) {f : α → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ δ > 0, ∀ x ∈ K, δ < f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact ⟨f x₀ / 2, half_pos (hpos x₀ hx₀), fun x hx =>
      lt_of_lt_of_le (half_lt_self (hpos x₀ hx₀)) (hmin hx)⟩

/-- The free bases of the ribbons of a diagram have a common zone of parameters in which the
ribbons are vertical: within the distance `η` of a free base the ribbon stays over the point
of the boundary at which it ends and has the framing of that point. -/
theorem exists_vertical_zone (D : Diagram A B) :
    ∃ η > 0, η ≤ 1 / 4 ∧ ∀ b : Fin D.graph.ribbons × Bool, D.graph.IsFree b →
      ∃ top, ∃ a ∈ (if top then B else A).pts, D.colouring.ribbon b.1 = a.2.2.1 ∧
        a.2.2.2 = D.graph.upward b top ∧
        D.strand b.1 (level b.2) = (a.1.1, a.1.2, level top) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < η →
          (D.strand b.1 s).1 = a.1.1 ∧ (D.strand b.1 s).2.1 = a.1.2 ∧
            D.framing b.1 s = (a.2.1.1, a.2.1.2, 0) := by
  have key : ∀ b : Fin D.graph.ribbons × Bool, ∃ ε > 0, D.graph.IsFree b →
      ∃ top, ∃ a ∈ (if top then B else A).pts, D.colouring.ribbon b.1 = a.2.2.1 ∧
        a.2.2.2 = D.graph.upward b top ∧
        D.strand b.1 (level b.2) = (a.1.1, a.1.2, level top) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, |s - level b.2| < ε →
          (D.strand b.1 s).1 = a.1.1 ∧ (D.strand b.1 s).2.1 = a.1.2 ∧
            D.framing b.1 s = (a.2.1.1, a.2.1.2, 0) := by
    intro b
    by_cases hb : D.graph.IsFree b
    · obtain ⟨top, a, ha, h1, h2, hv1, hv2, hv3⟩ := D.free_end b hb
      obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hv3)
      refine ⟨ε, hε, fun _ => ⟨top, a, ha, h1, h2, hv1, fun s hs hs' => ?_⟩⟩
      have hh := h (by rw [Real.dist_eq]; exact hs') hs
      exact ⟨hh.1, hh.2.1, by rw [hh.2.2, hv2]⟩
    · exact ⟨1, one_pos, fun h => absurd h hb⟩
  choose ε hε hprop using key
  rcases isEmpty_or_nonempty (Fin D.graph.ribbons × Bool) with hemp | hne
  · exact ⟨1 / 4, by norm_num, le_rfl, fun b => isEmptyElim b⟩
  · obtain ⟨b₀, hb₀⟩ := Finite.exists_min ε
    refine ⟨min (ε b₀) (1 / 4), lt_min (hε b₀) (by norm_num), min_le_right _ _, fun b hb => ?_⟩
    obtain ⟨top, a, ha, h1, h2, h3, h4⟩ := hprop b hb
    exact ⟨top, a, ha, h1, h2, h3, fun s hs hs' =>
      h4 s hs (lt_of_lt_of_le hs' ((min_le_left _ _).trans (hb₀ b)))⟩

/-- The direction of a point at which a ribbon ends and the direction of the ribbon determine
each other through the face and the base: the product of their signs is the sign of the base
times the sign of the face. -/
theorem outward_dir_mul_outward_upward (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (e top : Bool) :
    outward (Γ.dir r) * outward (Γ.upward (r, e) top) = outward e * outward top := by
  unfold RibbonGraphB.upward
  generalize Γ.dir r = d
  cases e <;> cases d <;> cases top <;> simp [outward]

/-- A collar of a diagram: there is a positive `δ` such that within the distance `δ` of the
bottom face and of the top face the ribbons of the diagram are exactly the vertical ribbons
over the points of its bottom and of its top, and the coupons lie at heights between `δ` and
`1 - δ`. -/
theorem exists_collar_abs (D : Diagram A B) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧
      (∀ top, ∀ z ∈ D.figure.1, |z.1.2.2 - level top| ≤ δ →
        z ∈ (if top then B else A).cylinder.1) ∧
      (∀ top, ∀ z ∈ (if top then B else A).cylinder.1, |z.1.2.2 - level top| ≤ δ →
        z ∈ D.figure.1) ∧
      ∀ w ∈ D.figure.2, ∀ q, (w.1 q).2.2 ∈ Ioo δ (1 - δ) := by
  obtain ⟨η, hη, hη', hzone⟩ := D.exists_vertical_zone
  -- the parameters far from the free bases on a face, and the points of the diagram there
  let far : Bool → Fin D.graph.ribbons → Set ℝ := fun top r =>
    Icc (0 : ℝ) 1 ∩ ⋂ e : Bool, {s | D.graph.IsFree (r, e) →
      (D.strand r (level e)).2.2 = level top → η ≤ |s - level e|}
  let K : Bool → Set (ℝ × ℝ × ℝ) := fun top =>
    (⋃ r, D.strand r '' far top r) ∪ ⋃ c, D.plaque c '' unitSquare
  have hfar : ∀ top r, IsCompact (far top r) := by
    intro top r
    refine isCompact_Icc.inter_right (isClosed_iInter fun e => ?_)
    by_cases h : D.graph.IsFree (r, e) ∧ (D.strand r (level e)).2.2 = level top
    · have : {s : ℝ | D.graph.IsFree (r, e) → (D.strand r (level e)).2.2 = level top →
          η ≤ |s - level e|} = {s : ℝ | η ≤ |s - level e|} := by
        ext s
        exact ⟨fun hs => hs h.1 h.2, fun hs _ _ => hs⟩
      rw [this]
      exact isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    · have : {s : ℝ | D.graph.IsFree (r, e) → (D.strand r (level e)).2.2 = level top →
          η ≤ |s - level e|} = univ := by
        ext s
        simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact fun h1 h2 => absurd ⟨h1, h2⟩ h
      rw [this]
      exact isClosed_univ
  have hK : ∀ top, IsCompact (K top) := by
    intro top
    refine IsCompact.union ?_ ?_
    · exact isCompact_iUnion fun r => (hfar top r).image (D.strand_contDiff r).continuous
    · exact isCompact_iUnion fun c =>
        (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous
  have hopen : ∀ top : Bool, ∀ p : ℝ × ℝ × ℝ, p ∈ openCube → p.2.2 ≠ level top := by
    intro top p hp
    cases top
    · exact hp.2.1.ne'
    · exact hp.2.2.ne
  have hKpos : ∀ top, ∀ p ∈ K top, 0 < |p.2.2 - level top| := by
    intro top p hp
    refine abs_pos.2 (sub_ne_zero.2 ?_)
    rcases hp with hp | hp
    · obtain ⟨r, hr⟩ := mem_iUnion.1 hp
      obtain ⟨s, hs, rfl⟩ := hr
      by_cases hfree : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
      · exact hopen top _ (D.strand_mem_openCube r s hs.1 hfree)
      · push Not at hfree
        obtain ⟨e, he, rfl⟩ := hfree
        intro hh
        have := mem_iInter.1 hs.2 e he hh
        rw [sub_self, abs_zero] at this
        linarith
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
      obtain ⟨q, hq, rfl⟩ := hc
      exact hopen top _ (D.plaque_mem_openCube c q hq)
  have hcont : ∀ top : Bool, Continuous fun p : ℝ × ℝ × ℝ => |p.2.2 - level top| := fun top =>
    (continuous_snd.snd.sub continuous_const).abs
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := exists_pos_lt_of_isCompact (hK false) (hcont false) (hKpos false)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_pos_lt_of_isCompact (hK true) (hcont true) (hKpos true)
  have hδK : ∀ top, ∀ p ∈ K top, min (min δ₀ δ₁) (1 / 4) < |p.2.2 - level top| := by
    intro top p hp
    cases top
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (hδ₀' p hp)
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (hδ₁' p hp)
  have hheight : ∀ (r : Fin D.graph.ribbons) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      (D.strand r u).2.2 ∈ Icc (0 : ℝ) 1 := fun r u hu =>
    (D.mem_openSquare_and_mem_Icc_of_mem_support (D.strand_mem_support r hu)).2
  have hnz : ∀ (r : Fin D.graph.ribbons) (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      deriv (D.strand r) u ≠ 0 := fun r u hu => by
    simpa using (D.framing_independent r u hu).ne_zero 0
  have hlevel : ∀ top top' : Bool, level top' = level top → top' = top := by
    intro top top' h
    cases top <;> cases top' <;> simp [level] at h ⊢
  refine ⟨min (min δ₀ δ₁) (1 / 4), lt_min (lt_min hδ₀ hδ₁) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_, ?_, ?_⟩
  · -- near a face the diagram is the cylinder
    rintro top z ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ hz
    have hnotfar : s ∉ far top r := fun hfar =>
      absurd hz (not_le.2 (hδK top _ (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hfar⟩))))
    have hex : ∃ e, D.graph.IsFree (r, e) ∧ (D.strand r (level e)).2.2 = level top ∧
        |s - level e| < η := by
      by_contra hcon
      push Not at hcon
      exact hnotfar ⟨hs, mem_iInter.2 fun e h1 h2 => hcon e h1 h2⟩
    obtain ⟨e, hfree, hhe, hse⟩ := hex
    obtain ⟨top', a₀, ha₀, hcol, hdir, hend, hzn⟩ := hzone (r, e) hfree
    have htop : top' = top := hlevel top top' (by rw [← hhe, hend])
    subst htop
    obtain ⟨c₀, hvel, hsign⟩ := vertical_velocity (D.strand_contDiff r) hη hη' (p := a₀.1)
      (e := e) (top := top') hhe (fun u hu hu' => ⟨(hzn u hu hu').1, (hzn u hu hu').2.1⟩)
      (hheight r) (hnz r) hs hse
    have hk : outward (D.graph.dir r) * outward a₀.2.2.2 * c₀ = outward e * outward top' * c₀ := by
      rw [hdir, outward_dir_mul_outward_upward]
    refine ⟨a₀, ha₀, (D.strand r s).2.2, hheight r s hs,
      a * (outward (D.graph.dir r) * outward a₀.2.2.2 * c₀), ?_, b, hb, c * c₀, ?_⟩
    · rw [hk]
      exact mul_pos ha hsign
    · obtain ⟨z1, z2, z3⟩ := hzn s hs hse
      refine Prod.ext (Prod.ext z1 (Prod.ext z2 rfl)) (Prod.ext ?_ (Prod.ext ?_ hcol))
      · rw [hvel]
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        simp only [Prod.smul_snd, smul_eq_mul]
        have := outward_mul_self a₀.2.2.2
        linear_combination (-(a * outward (D.graph.dir r) * c₀)) * this
      · rw [hvel, z3]
        refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  · -- near a face the cylinder is in the diagram
    rintro top z ⟨a₀, ha₀, t, ht, x, hx, y, hy, w, rfl⟩ hz
    obtain ⟨⟨r, e⟩, hfree, hstr⟩ := D.boundary_covered top a₀ ha₀
    obtain ⟨top', a₁, ha₁, hcol, hdir, hend, hzn⟩ := hzone (r, e) hfree
    have hpt : ((a₁.1.1, a₁.1.2, level top') : ℝ × ℝ × ℝ) = (a₀.1.1, a₀.1.2, level top) := by
      rw [← hend, ← hstr]
    have htop : top' = top := hlevel top top' (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hpt)
    subst htop
    have ha : a₁ = a₀ := by
      have h1 : a₁.1 = a₀.1 := Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hpt)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hpt)
      exact (if top' then B else A).position_injective a₁ ha₁ a₀ ha₀ h1
    subst ha
    have hhe : (D.strand r (level e)).2.2 = level top' := by
      show (D.strand (r, e).1 (level (r, e).2)).2.2 = level top'
      rw [hend]
    -- the far end of the zone
    have hle : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    have hs₁ : level e - outward e * η ∈ far top' r := by
      refine ⟨?_, mem_iInter.2 fun e' _ _ => ?_⟩
      · cases e <;> simp only [level, outward, if_true, Bool.false_eq_true, if_false, mem_Icc] <;>
          constructor <;> linarith
      · cases e <;> cases e' <;>
          simp only [level, outward, if_true, Bool.false_eq_true, if_false]
        · rw [show (0 : ℝ) - -1 * η - 0 = η by ring, abs_of_pos hη]
        · rw [show (0 : ℝ) - -1 * η - 1 = -(1 - η) by ring, abs_neg, abs_of_pos (by linarith)]
          linarith
        · rw [show (1 : ℝ) - 1 * η - 0 = 1 - η by ring, abs_of_pos (by linarith)]
          linarith
        · rw [show (1 : ℝ) - 1 * η - 1 = -η by ring, abs_neg, abs_of_pos hη]
    have hfar1 := hδK top' _ (Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs₁⟩))
    -- a parameter at the height `t`
    have hcf : Continuous fun u => |(D.strand r u).2.2 - level top'| :=
      ((D.strand_contDiff r).continuous.snd.snd.sub continuous_const).abs
    have hmem : |t - level top'| ∈ Icc (|(D.strand r (level e)).2.2 - level top'|)
        (|(D.strand r (level e - outward e * η)).2.2 - level top'|) := by
      rw [hhe, sub_self, abs_zero]
      exact ⟨abs_nonneg _, (hz.trans_lt hfar1).le⟩
    obtain ⟨s, hs, hst⟩ := intermediate_value_uIcc (a := level e)
      (b := level e - outward e * η) hcf.continuousOn
      (by rw [uIcc_of_le (hmem.1.trans hmem.2)]; exact hmem)
    have hs₁I : level e - outward e * η ∈ Icc (0 : ℝ) 1 := hs₁.1
    have hsI : s ∈ Icc (0 : ℝ) 1 := by
      rcases le_total (level e) (level e - outward e * η) with h | h
      · rw [uIcc_of_le h] at hs
        exact ⟨hle.1.trans hs.1, hs.2.trans hs₁I.2⟩
      · rw [uIcc_of_ge h] at hs
        exact ⟨hs₁I.1.trans hs.1, hs.2.trans hle.2⟩
    have hsne : s ≠ level e - outward e * η := by
      intro h
      rw [h] at hst
      have h2 : |t - level top'| ≤ min (min δ₀ δ₁) (1 / 4) := hz
      linarith
    have hse : |s - level e| < η := by
      have hs2 : |s - level e| ≤ η := by
        cases e <;> simp only [level, outward, if_true, Bool.false_eq_true, if_false] at hs ⊢
        · rw [show (0 : ℝ) - -1 * η = η by ring, uIcc_of_le hη.le] at hs
          rw [sub_zero, abs_of_nonneg hs.1]
          exact hs.2
        · rw [show (1 : ℝ) - 1 * η = 1 - η by ring, uIcc_of_ge (by linarith)] at hs
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
          linarith [hs.1]
      refine lt_of_le_of_ne hs2 fun h => hsne ?_
      cases e <;> simp only [level, outward, if_true, Bool.false_eq_true, if_false] at hs h ⊢
      · rw [show (0 : ℝ) - -1 * η = η by ring, uIcc_of_le hη.le] at hs
        rw [sub_zero, abs_of_nonneg hs.1] at h
        rw [h]
        ring
      · rw [show (1 : ℝ) - 1 * η = 1 - η by ring, uIcc_of_ge (by linarith)] at hs
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])] at h
        linarith
    have hheq : (D.strand r s).2.2 = t := by
      have h1 := hheight r s hsI
      cases top' <;> simp only [level, if_true, Bool.false_eq_true, if_false] at hst
      · rw [sub_zero, sub_zero, abs_of_nonneg h1.1, abs_of_nonneg ht.1] at hst
        exact hst
      · rw [abs_sub_comm, abs_sub_comm t, abs_of_nonneg (by linarith [h1.2]),
          abs_of_nonneg (by linarith [ht.2])] at hst
        linarith
    obtain ⟨c₀, hvel, hsign⟩ := vertical_velocity (D.strand_contDiff r) hη hη' (p := a₁.1)
      (e := e) (top := top') hhe (fun u hu hu' => ⟨(hzn u hu hu').1, (hzn u hu hu').2.1⟩)
      (hheight r) (hnz r) hsI hse
    have hk : outward (D.graph.dir r) * outward a₁.2.2.2 * c₀ = outward e * outward top' * c₀ := by
      rw [hdir, outward_dir_mul_outward_upward]
    have hc₀ : c₀ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hsign
      exact lt_irrefl _ hsign
    have hkpos : 0 < outward (D.graph.dir r) * outward a₁.2.2.2 * c₀ := by
      rw [hk]
      exact hsign
    have hk2 : outward (D.graph.dir r) * c₀ =
        outward (D.graph.dir r) * outward a₁.2.2.2 * c₀ * outward a₁.2.2.2 := by
      linear_combination (-(outward (D.graph.dir r) * c₀)) * outward_mul_self a₁.2.2.2
    obtain ⟨z1, z2, z3⟩ := hzn s hsI hse
    refine ⟨r, s, hsI, x / (outward (D.graph.dir r) * outward a₁.2.2.2 * c₀), div_pos hx hkpos,
      y, hy, w / c₀, ?_⟩
    refine Prod.ext (Prod.ext z1.symm (Prod.ext z2.symm hheq.symm))
      (Prod.ext ?_ (Prod.ext ?_ hcol.symm))
    · rw [hvel]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [Prod.smul_snd, smul_eq_mul]
      rw [mul_assoc, hk2, ← mul_assoc, div_mul_cancel₀ _ hkpos.ne']
    · rw [hvel, z3]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_add, mul_zero, zero_add]
      field_simp
  · -- the coupons
    rintro w ⟨c, rfl⟩ q
    show (D.plaque c q).2.2 ∈ Ioo _ _
    have h0 := hδK false _ (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩))
    have h1 := hδK true _ (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ q.2⟩))
    have hq := (D.plaque_mem_openCube c q q.2).2
    simp only [level, if_true, Bool.false_eq_true, if_false, sub_zero] at h0 h1
    rw [abs_of_pos hq.1] at h0
    rw [abs_sub_comm, abs_of_pos (by linarith [hq.2])] at h1
    exact ⟨h0, by linarith⟩

/-- A collar of a diagram, face by face: there is a positive `δ` such that at heights at most
`δ` the ribbons of the diagram are exactly the vertical ribbons over the points of its bottom,
at heights at least `1 - δ` they are exactly the vertical ribbons over the points of its top,
and the coupons lie at heights between `δ` and `1 - δ`. -/
theorem exists_collar (D : Diagram A B) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧
      (∀ z ∈ D.figure.1, z.1.2.2 ≤ δ → z ∈ A.cylinder.1) ∧
      (∀ z ∈ A.cylinder.1, z.1.2.2 ≤ δ → z ∈ D.figure.1) ∧
      (∀ z ∈ D.figure.1, 1 - δ ≤ z.1.2.2 → z ∈ B.cylinder.1) ∧
      (∀ z ∈ B.cylinder.1, 1 - δ ≤ z.1.2.2 → z ∈ D.figure.1) ∧
      ∀ w ∈ D.figure.2, ∀ q, (w.1 q).2.2 ∈ Ioo δ (1 - δ) := by
  obtain ⟨δ, hδ, hδ', h1, h2, h3⟩ := D.exists_collar_abs
  have hfig : ∀ z ∈ D.figure.1, z.1.2.2 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    (D.mem_openSquare_and_mem_Icc_of_mem_support (D.fst_mem_support_of_mem_figure hz)).2
  have hcyl : ∀ P : Boundary C, ∀ z ∈ P.cylinder.1, z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
    rintro P _ ⟨a, -, t, ht, x, -, y, -, w, rfl⟩
    exact ht
  refine ⟨δ, hδ, hδ', fun z hz hle => ?_, fun z hz hle => ?_, fun z hz hle => ?_,
    fun z hz hle => ?_, h3⟩
  · have := h1 false z hz
    simp only [level, Bool.false_eq_true, if_false, sub_zero] at this
    exact this (by rw [abs_of_nonneg (hfig z hz).1]; exact hle)
  · have := h2 false z
    simp only [level, Bool.false_eq_true, if_false, sub_zero] at this
    exact this hz (by rw [abs_of_nonneg (hcyl A z hz).1]; exact hle)
  · have := h1 true z hz
    simp only [level, if_true] at this
    exact this (by rw [abs_sub_comm, abs_of_nonneg (by linarith [(hfig z hz).2])]; linarith)
  · have := h2 true z
    simp only [level, if_true] at this
    exact this hz
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith [(hcyl B z hz).2])]; linarith)

end Diagram

end RibbonGraphB

end
