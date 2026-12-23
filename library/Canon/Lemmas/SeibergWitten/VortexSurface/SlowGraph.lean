/-
Slowly moving holomorphic graphs and the linearised equation along them.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Slowly moving graphs

A family of holomorphic graphs `ζ (s, t)` over a strip, with a parameter `s`, is moved slowly: at
the place `z` of the strip it has the parameter `ρ (c * im z)`.  If the moved graph is holomorphic
for an almost complex structure that depends on the parameter and on the speed, then its normal
plane has a complex frame, and the linearised equation in this frame is near those of the graphs at
rest.

## Main definitions

* `SlowGraph`: a family of graphs and of almost complex structures, with the frames of the normal
  planes at rest.

## Main results

* `exists_slowGraph`: the frame and the coefficients of the linearised equation.
-/

open Complex Filter Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

section Point

variable {D : ℂ →L[ℝ] ℂ} {j : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hj : ∀ u, j (j u) = -u)
  (hT : (j (1, D 1)).2 = D (j (1, D 1)).1)
include hj hT

/-- The tangent plane of a graph is complex if it contains the image of one of its vectors. -/
theorem apply_graph_snd (x : ℂ) : (j (x, D x)).2 = D (j (x, D x)).1 := by
  set A := (j (1, D 1)).1 with hA
  have hjT : j (1, D 1) = (A, D A) := Prod.ext rfl hT
  have hb : A.im ≠ 0 := by
    intro h
    have h1 : (A, D A) = A.re • ((1 : ℂ), D 1) := by
      have : A = A.re • (1 : ℂ) := by
        apply Complex.ext <;> simp [h]
      rw [Prod.smul_mk, ← map_smul, ← this]
    have h2 := hj (1, D 1)
    rw [hjT, h1, map_smul, hjT, h1, smul_smul] at h2
    have h3 := congrArg (fun x : ℂ × ℂ => x.1.re) h2
    simp at h3
    nlinarith
  have hx : x = (x.re - x.im / A.im * A.re) • (1 : ℂ) + (x.im / A.im) • A := by
    apply Complex.ext
    · simp
    · simp [hb]
  have h1 : (x, D x) = (x.re - x.im / A.im * A.re) • ((1 : ℂ), D 1) + (x.im / A.im) • (A, D A) := by
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← map_smul, ← map_smul, ← map_add, ← hx]
  rw [h1, map_add, map_smul, map_smul, ← hjT, hj, hjT]
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Prod.snd_neg, Prod.fst_neg,
    map_add, map_smul, map_neg]

/-- The complex structure of the normal plane of a graph. -/
theorem normal_apply_normal (v : ℂ) :
    let π (x : ℂ × ℂ) : ℂ := x.2 - D x.1
    π (j (0, π (j (0, v)))) = -v := by
  intro π
  have h1 : ((0 : ℂ), π (j (0, v))) = j (0, v) - ((j (0, v)).1, D (j (0, v)).1) :=
    Prod.ext (sub_self _).symm rfl
  simp only [π] at h1 ⊢
  rw [h1, map_sub, hj, Prod.snd_sub, Prod.fst_sub, apply_graph_snd hj hT]
  simp

end Point

/-- A family of graphs over a strip.  The graph with the parameter `s` has the value `curve (s, t)`
at the time `t`, and the almost complex structure depends on the parameter, on the speed and on the
time. -/
structure SlowGraph where
  /-- The factor between the speed and the derivative across the strip. -/
  rate : ℝ
  /-- The graphs that do not move. -/
  curve : ℝ × ℝ → ℂ
  /-- The almost complex structure. -/
  turn : (ℝ × ℝ × ℝ) × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ
  /-- The frame of the normal planes of the graphs that do not move. -/
  frame : ℝ × ℝ → ℂ →L[ℝ] ℂ

namespace SlowGraph

variable (G : SlowGraph) (p : ℝ × ℝ × ℝ)

/-- The point of the graph. -/
def point : (ℝ × ℝ × ℝ) × ℂ :=
  (p, G.curve (p.1, p.2.2))

/-- The derivative of the graph. -/
def slope : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (fderiv ℝ G.curve (p.1, p.2.2) (0, 1)) +
    imCLM.smulRight ((G.rate * p.2.1) • fderiv ℝ G.curve (p.1, p.2.2) (1, 0))

/-- The projection along the tangent plane of the graph. -/
def normal : ℂ × ℂ →L[ℝ] ℂ :=
  .snd ℝ ℂ ℂ - G.slope p ∘L .fst ℝ ℂ ℂ

/-- The image of the tangent vector `1`, as a tangent vector of the strip. -/
def lead : ℂ :=
  (G.turn (G.point p) (1, G.slope p 1)).1

/-- The complex frame of the normal plane that begins with that of the graphs at rest. -/
def moved : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (G.frame (p.1, p.2.2) 1) +
    imCLM.smulRight (G.normal p (G.turn (G.point p) (0, G.frame (p.1, p.2.2) 1)))

/-- The term of order zero of the linearised equation, for the acceleration `r`. -/
def rest (r : ℝ) : ℂ →L[ℝ] ℂ :=
  G.normal p ∘L ((fderiv ℝ G.turn (G.point p)).flip (1, G.slope p 1) ∘L .inr ℝ (ℝ × ℝ × ℝ) ℂ ∘L
      G.moved p + G.turn (G.point p) ∘L .inr ℝ ℂ ℂ ∘L fderiv ℝ G.moved p (0, 0, 1)) -
    fderiv ℝ G.moved p (G.rate * p.2.1 * (G.lead p).im, G.rate * r * (G.lead p).im, (G.lead p).re)

/-- The value of the projection. -/
theorem normal_apply (x : ℂ × ℂ) : G.normal p x = x.2 - G.slope p x.1 :=
  rfl

/-- The value of the term of order zero. -/
theorem rest_apply (r : ℝ) (y : ℂ) :
    G.rest p r y = G.normal p (fderiv ℝ G.turn (G.point p) (0, G.moved p y) (1, G.slope p 1) +
        G.turn (G.point p) (0, fderiv ℝ G.moved p (0, 0, 1) y)) -
      fderiv ℝ G.moved p (G.rate * p.2.1 * (G.lead p).im, G.rate * r * (G.lead p).im,
        (G.lead p).re) y :=
  rfl

variable {G} {U : Set ((ℝ × ℝ × ℝ) × ℂ)} (hU : IsOpen U) (hJ : ContDiffOn ℝ ∞ G.turn U)
  (hζ : ContDiff ℝ ∞ G.curve) (hE : ContDiff ℝ ∞ G.frame)

include hζ in
/-- The points of the graph depend smoothly on the parameters. -/
theorem contDiff_point : ContDiff ℝ ∞ G.point := by
  unfold point
  fun_prop

include hζ in
/-- The derivative depends smoothly on the parameters. -/
theorem contDiff_slope : ContDiff ℝ ∞ G.slope := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => fderiv ℝ G.curve (p.1, p.2.2) :=
    (hζ.fderiv_right (m := ∞) le_rfl).comp (by fun_prop)
  unfold slope
  exact (contDiff_const.smulRight (h.clm_apply contDiff_const)).add (contDiff_const.smulRight
    ((by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G.rate * p.2.1).smul
      (h.clm_apply contDiff_const)))

include hζ in
/-- The projection depends smoothly on the parameters. -/
theorem contDiff_normal : ContDiff ℝ ∞ G.normal :=
  contDiff_const.sub ((contDiff_slope hζ).clm_comp contDiff_const)

include hJ hζ in
/-- The almost complex structure along the graph is smooth. -/
theorem contDiffOn_turn : ContDiffOn ℝ ∞ (fun p => G.turn (G.point p)) (G.point ⁻¹' U) :=
  hJ.comp (contDiff_point hζ).contDiffOn fun _ h => h

include hJ hζ in
/-- The image of the tangent vector is smooth. -/
theorem contDiffOn_lead : ContDiffOn ℝ ∞ G.lead (G.point ⁻¹' U) :=
  ((contDiffOn_turn hJ hζ).clm_apply (contDiffOn_const.prodMk
    ((contDiff_slope hζ).contDiffOn.clm_apply contDiffOn_const))).fst

include hJ hζ hE in
/-- The frame is smooth. -/
theorem contDiffOn_moved : ContDiffOn ℝ ∞ G.moved (G.point ⁻¹' U) := by
  have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => G.frame (p.1, p.2.2) 1) (G.point ⁻¹' U) :=
    ((hE.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.2))).clm_apply
      contDiff_const).contDiffOn
  exact (contDiffOn_const.smulRight h).add (contDiffOn_const.smulRight
    ((contDiff_normal hζ).contDiffOn.clm_apply ((contDiffOn_turn hJ hζ).clm_apply
      (contDiffOn_const.prodMk h))))

include hU hJ hζ hE in
/-- The term of order zero is smooth. -/
theorem contDiffOn_rest :
    ContDiffOn ℝ ∞ (fun x : (ℝ × ℝ × ℝ) × ℝ => G.rest x.1 x.2) (Prod.fst ⁻¹' (G.point ⁻¹' U)) := by
  have hW := hU.preimage (contDiff_point hζ).continuous
  have hf : ContDiffOn ℝ ∞ (Prod.fst : (ℝ × ℝ × ℝ) × ℝ → _) (Prod.fst ⁻¹' (G.point ⁻¹' U)) :=
    contDiff_fst.contDiffOn
  have h1 : MapsTo Prod.fst (Prod.fst ⁻¹' (G.point ⁻¹' U) : Set ((ℝ × ℝ × ℝ) × ℝ))
    (G.point ⁻¹' U) := fun _ h => h
  have hm := contDiffOn_moved hJ hζ hE
  have hm' := ((hm.fderiv_of_isOpen hW (m := ∞) le_rfl).comp hf h1)
  have hA := (contDiffOn_lead hJ hζ).comp hf h1
  have hs := (contDiff_slope hζ).contDiffOn.comp hf h1
  have ht := ((hJ.fderiv_of_isOpen hU (m := ∞) le_rfl).comp (contDiff_point hζ).contDiffOn
    fun _ h => h).comp hf h1
  refine contDiffOn_clm_apply.2 fun y => ?_
  refine (ContDiffOn.clm_apply ((contDiff_normal hζ).contDiffOn.comp hf h1) (ContDiffOn.add
    ((ht.clm_apply (contDiffOn_const.prodMk ((hm.comp hf h1).clm_apply contDiffOn_const))).clm_apply
      (contDiffOn_const.prodMk (hs.clm_apply contDiffOn_const)))
    (((contDiffOn_turn hJ hζ).comp hf h1).clm_apply (contDiffOn_const.prodMk
      ((hm'.clm_apply contDiffOn_const).clm_apply contDiffOn_const))))).sub
        ((hm'.clm_apply (ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_))).clm_apply
          contDiffOn_const)
  · exact (by fun_prop : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × ℝ => G.rate * x.1.2.1).contDiffOn.mul
      (imCLM.contDiff.comp_contDiffOn hA)
  · exact (by fun_prop : ContDiff ℝ ∞ fun x : (ℝ × ℝ × ℝ) × ℝ => G.rate * x.2).contDiffOn.mul
      (imCLM.contDiff.comp_contDiffOn hA)
  · exact reCLM.contDiff.comp_contDiffOn hA

/-- The frame is complex where the graph is holomorphic. -/
theorem moved_I_mul {p : ℝ × ℝ × ℝ} (hj : ∀ u, G.turn (G.point p) (G.turn (G.point p) u) = -u)
    (hT : (G.turn (G.point p) (1, G.slope p 1)).2 = G.slope p (G.lead p)) (y : ℂ) :
    G.moved p (I * y) = G.normal p (G.turn (G.point p) (0, G.moved p y)) := by
  set e := G.frame (p.1, p.2.2) 1 with he
  set n := G.normal p (G.turn (G.point p) (0, e)) with hn
  have h (y : ℂ) : G.moved p y = y.re • e + y.im • n := rfl
  have h1 : G.normal p (G.turn (G.point p) (0, n)) = -e := normal_apply_normal hj hT e
  have h2 : ((0 : ℂ), G.moved p y) = y.re • (0, e) + y.im • (0, n) := by
    simp [h]
  rw [h2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hn, h1, h]
  simp
  ring

section Fixed

variable {R : Set ℝ} (hR : IsOpen R) (hR0 : ∀ s r : ℝ, ∀ t ∈ R, G.curve (s, t) = G.curve (0, t) ∧
  G.frame (s, t) = G.frame (0, t) ∧ ∀ y, ((s, r, t), y) ∈ U → ((0, 0, t), y) ∈ U ∧
    G.turn ((s, r, t), y) = G.turn ((0, 0, t), y)) {p : ℝ × ℝ × ℝ} (hp : G.point p ∈ U)
  (ht : p.2.2 ∈ R)

include hR0 hp ht in
/-- Where the graph does not depend on the parameter, its points do not either. -/
theorem point_mem_of_fixed :
    G.point (0, 0, p.2.2) ∈ U ∧ G.turn (G.point p) = G.turn (G.point (0, 0, p.2.2)) := by
  have h := (hR0 p.1 p.2.1 _ ht).2.2 _ hp
  rw [(hR0 p.1 p.2.1 _ ht).1] at h
  refine ⟨h.1, Eq.trans ?_ h.2⟩
  rw [← (hR0 p.1 p.2.1 _ ht).1]
  rfl

include hζ hR hR0 ht in
/-- Where the graph does not depend on the parameter, its derivative does not either. -/
theorem slope_eq_of_fixed : G.slope p = G.slope (0, 0, p.2.2) := by
  have h (x : ℝ × ℝ) : fderiv ℝ G.curve (p.1, p.2.2) x = fderiv ℝ G.curve (0, p.2.2) (0, x.2) := by
    let ι : ℝ × ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ × ℝ →L[ℝ] ℝ).prod (.snd ℝ ℝ ℝ)
    have h1 : G.curve =ᶠ[𝓝 (p.1, p.2.2)] G.curve ∘ ι :=
      (continuousAt_snd.eventually_mem (x := (p.1, p.2.2)) (hR.mem_nhds ht)).mono fun x hx =>
        (hR0 x.1 0 x.2 hx).1
    rw [h1.fderiv_eq, ((hζ.differentiable (by simp) _).hasFDerivAt.comp (p.1, p.2.2)
      ι.hasFDerivAt).fderiv]
    rfl
  have h0 : fderiv ℝ G.curve (0, p.2.2) (0, 0) = 0 := map_zero _
  simp [slope, h, h0]

include hζ hR hR0 hp ht in
/-- Where the graph does not depend on the parameter, the frame does not either. -/
theorem moved_eq_of_fixed :
    G.moved p = G.moved (0, 0, p.2.2) ∧ G.lead p = G.lead (0, 0, p.2.2) := by
  have h1 := (point_mem_of_fixed hR0 hp ht).2
  have h2 := slope_eq_of_fixed hζ hR hR0 ht
  rw [lead, lead, moved, moved, normal, normal, h1, h2, (hR0 p.1 0 _ ht).2.1]
  exact ⟨rfl, rfl⟩

include hU hJ hζ hE hR hR0 hp ht in
/-- The derivative of the frame where the graph does not depend on the parameter. -/
theorem fderiv_moved_of_fixed (x : ℝ × ℝ × ℝ) :
    fderiv ℝ G.moved p x = fderiv ℝ G.moved (0, 0, p.2.2) (0, 0, x.2.2) := by
  have hW := hU.preimage (contDiff_point hζ).continuous
  let ι : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod
    ((0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod (.snd ℝ ℝ ℝ ∘L .snd ℝ ℝ (ℝ × ℝ)))
  have h1 : G.moved =ᶠ[𝓝 p] G.moved ∘ ι := by
    filter_upwards [hW.mem_nhds hp,
      continuous_snd.snd.continuousAt.eventually_mem (hR.mem_nhds ht)] with x hx hx'
    exact (moved_eq_of_fixed hζ hR hR0 hx hx').1
  rw [h1.fderiv_eq, ((((contDiffOn_moved hJ hζ hE).contDiffAt (hW.mem_nhds (x := ι p)
    (point_mem_of_fixed hR0 hp ht).1)).differentiableAt (by simp)).hasFDerivAt.comp p
      ι.hasFDerivAt).fderiv]
  rfl

include hU hJ hR0 hp ht in
/-- The derivative of the structure where the graph does not depend on the parameter. -/
theorem fderiv_turn_of_fixed (y : ℂ) :
    fderiv ℝ G.turn (G.point p) (0, y) = fderiv ℝ G.turn (G.point (0, 0, p.2.2)) (0, y) := by
  have h (p : ℝ × ℝ × ℝ) (hp : G.point p ∈ U) : HasFDerivAt (fun y => G.turn (p, y))
      (fderiv ℝ G.turn (G.point p) ∘L (0 : ℂ →L[ℝ] ℝ × ℝ × ℝ).prod (.id ℝ ℂ))
      (G.curve (p.1, p.2.2)) :=
    ((hJ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp
      (G.curve (p.1, p.2.2)) ((hasFDerivAt_const p _).prodMk (hasFDerivAt_id _))
  have h1 : (fun y => G.turn (p, y)) =ᶠ[𝓝 (G.curve (p.1, p.2.2))]
      fun y => G.turn ((0, 0, p.2.2), y) := by
    have h2 : Continuous fun y : ℂ => (p, y) := by fun_prop
    filter_upwards [h2.continuousAt.eventually_mem (hU.mem_nhds hp)] with y hy
    exact ((hR0 p.1 p.2.1 _ ht).2.2 y hy).2
  rw [(hR0 p.1 0 _ ht).1] at h1
  have h2 := h p hp
  rw [(hR0 p.1 0 _ ht).1] at h2
  exact DFunLike.congr_fun (h2.unique ((h (0, 0, p.2.2)
    (point_mem_of_fixed hR0 hp ht).1).congr_of_eventuallyEq h1)) y

include hU hJ hζ hE hR hR0 hp ht in
/-- Where the graph does not depend on the parameter, the term of order zero does not either. -/
theorem rest_eq_of_fixed (r : ℝ) : G.rest p r = G.rest (0, 0, p.2.2) 0 := by
  have h0 := (point_mem_of_fixed hR0 hp ht).1
  ext1 y
  rw [rest_apply, rest_apply, normal_apply, normal_apply,
    fderiv_moved_of_fixed hU hJ hζ hE hR hR0 hp ht, fderiv_moved_of_fixed hU hJ hζ hE hR hR0 hp ht,
    fderiv_turn_of_fixed hU hJ hR0 hp ht, (moved_eq_of_fixed hζ hR hR0 hp ht).1,
    (moved_eq_of_fixed hζ hR hR0 hp ht).2, slope_eq_of_fixed hζ hR hR0 ht,
    (point_mem_of_fixed hR0 hp ht).2]
  exact congrArg (fun f : ℂ →L[ℝ] ℂ => _ - f y) (fderiv_moved_of_fixed hU hJ hζ hE hR hR0 h0 ht
    (G.rate * 0 * (G.lead _).im, G.rate * 0 * (G.lead _).im, (G.lead _).re)).symm

end Fixed

end SlowGraph

/-- **The linearised equation of a slowly moving graph** is near those of the graphs at rest. -/
theorem exists_slowGraph {c a b : ℝ} {R : Set ℝ} {U : Set ((ℝ × ℝ × ℝ) × ℂ)} (hU : IsOpen U)
    {J : (ℝ × ℝ × ℝ) × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hJ : ContDiffOn ℝ ∞ J U)
    (hJJ : ∀ x ∈ U, ∀ u, J x (J x u) = -u) {ζ : ℝ × ℝ → ℂ} (hζ : ContDiff ℝ ∞ ζ)
    {L : ℝ × ℝ → ℝ} {E₀ S₀ : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hL : ContDiff ℝ ∞ L) (hE₀ : ContDiff ℝ ∞ E₀)
    (hS₀ : ContDiff ℝ ∞ S₀)
    -- the graphs that do not move
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, ((s, 0, t), ζ (s, t)) ∈ U ∧
      let ζ' := fderiv ℝ ζ (s, t) (0, 1)
      let j := J ((s, 0, t), ζ (s, t))
      let π (x : ℂ × ℂ) : ℂ := x.2 - x.1.re * ζ'
      Function.Injective (E₀ (s, t)) ∧ j (1, ζ') = (L (s, t) * I, 0) ∧ ∀ y : ℂ,
        π (j (0, E₀ (s, t) y)) = E₀ (s, t) (I * y) ∧
        π (fderiv ℝ J ((s, 0, t), ζ (s, t)) (0, E₀ (s, t) y) (1, ζ') +
          j (0, fderiv ℝ E₀ (s, t) (0, 1) y)) = E₀ (s, t) (S₀ (s, t) y))
    -- nothing depends on the place and the speed
    (hR : IsOpen R) (hR0 : ∀ s r : ℝ, ∀ t ∈ R, ζ (s, t) = ζ (0, t) ∧ E₀ (s, t) = E₀ (0, t) ∧
      ∀ y, ((s, r, t), y) ∈ U → ((0, 0, t), y) ∈ U ∧ J ((s, r, t), y) = J ((0, 0, t), y)) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ →
      (∀ τ, ρ τ ∈ Icc 0 1 ∧ |deriv ρ τ| ≤ δ ∧ |deriv (deriv ρ) τ| ≤ δ) →
      let q (z : ℂ) : ℝ × ℝ := (ρ (c * z.im), z.re)
      let ξ (z : ℂ) : ℂ := ζ (q z)
      let J' (x : ℂ × ℂ) := J ((ρ (c * x.1.im), deriv ρ (c * x.1.im), x.1.re), x.2)
      let O : Set ℂ := {z | z.re ∈ Ioo a b}
      -- the moving graph is holomorphic
      (∀ z ∈ O, let y := J' (z, ξ z) (1, fderiv ℝ ξ z 1); y.2 = fderiv ℝ ξ z y.1) →
      ∃ (E S : ℂ → ℂ →L[ℝ] ℂ) (M N : ℂ → ℂ), ContDiffOn ℝ ∞ E O ∧ ContDiffOn ℝ ∞ S O ∧
        ContDiffOn ℝ ∞ M O ∧ ContDiffOn ℝ ∞ N O ∧ ∀ z ∈ O,
          ‖E z - E₀ (q z)‖ ≤ η ∧ ‖S z - S₀ (q z)‖ ≤ η ∧ ‖M z - 1‖ ≤ η ∧ ‖N z + L (q z)‖ ≤ η ∧
          ‖fderiv ℝ N z I‖ ≤ η ∧
          (z.re ∈ R ∨ deriv ρ (c * z.im) = 0 ∧ deriv (deriv ρ) (c * z.im) = 0 →
            E z = E₀ (q z) ∧ S z = S₀ (q z) ∧ M z = 1 ∧ N z = -L (q z)) ∧
          (let T : ℂ × ℂ := (1, fderiv ℝ ξ z 1)
          let π (x : ℂ × ℂ) : ℂ := x.2 - fderiv ℝ ξ z x.1
          let j := J' (z, ξ z)
          ∀ y : ℂ, E z (M z * (I * y)) = π (j (0, E z y)) - (j T).1.re • E z y ∧
            M z * (N z * y) = -(j T).1.im • y ∧
            E z (M z * S z y) = π (fderiv ℝ J' (z, ξ z) (0, E z y) T + j (0, fderiv ℝ E z 1 y)) -
              fderiv ℝ E z (j T).1 y) := by
  obtain hab | hab := le_or_gt b a
  · have hO (z : ℂ) : ¬ z.re ∈ Ioo a b := by simp [Ioo_eq_empty (not_lt.2 hab)]
    exact ⟨1, one_pos, fun ρ _ _ _ => ⟨0, 0, 0, 0, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, fun z hz => (hO z hz).elim⟩⟩
  let G : SlowGraph := ⟨c, ζ, J, E₀⟩
  have hp (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b) : (s, 0, t) ∈ G.point ⁻¹' U :=
    (h0 s hs t ht).1
  have hslope (s t : ℝ) (x : ℂ) : G.slope (s, 0, t) x = x.re * fderiv ℝ ζ (s, t) (0, 1) := by
    simp [SlowGraph.slope, G]
  have hm (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b) :
      G.moved (s, 0, t) = E₀ (s, t) := by
    obtain ⟨-, -, -, h⟩ := h0 s hs t ht
    ext1 y
    have h1 := (h 1).1
    rw [mul_one] at h1
    change y.re • E₀ (s, t) 1 + y.im • (_ - G.slope (s, 0, t) _) = _
    rw [hslope]
    refine (congrArg (fun x => y.re • E₀ (s, t) 1 + y.im • x) h1).trans ?_
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hl (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b) :
      G.lead (s, 0, t) = L (s, t) * I := by
    have h := congrArg Prod.fst (h0 s hs t ht).2.2.1
    rw [SlowGraph.lead, hslope, one_re, ofReal_one, one_mul]
    exact h
  have hW := hU.preimage (SlowGraph.contDiff_point (G := G) hζ).continuous
  have hmov := SlowGraph.contDiffOn_moved (G := G) hJ hζ hE₀
  have hd (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b) :
      fderiv ℝ G.moved (s, 0, t) (0, 0, 1) = fderiv ℝ E₀ (s, t) (0, 1) := by
    have h1 : HasDerivAt (fun t' : ℝ => G.moved (s, 0, t'))
        (fderiv ℝ G.moved (s, 0, t) (0, 0, 1)) t :=
      ((hmov.contDiffAt (hW.mem_nhds (hp s t hs ht))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (f := fun t' => ((s, 0, t') : ℝ × ℝ × ℝ))
          ((hasDerivAt_const t s).prodMk ((hasDerivAt_const t 0).prodMk (hasDerivAt_id t)))
    have h2 : HasDerivAt (fun t' : ℝ => E₀ (s, t')) (fderiv ℝ E₀ (s, t) (0, 1)) t :=
      (hE₀.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (f := fun t' => (s, t'))
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ h1.hasDerivWithinAt
      (h2.hasDerivWithinAt.congr (fun t' ht' => hm s t' hs ht') (hm s t hs ht))
  have hr (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b) :
      G.rest (s, 0, t) 0 = E₀ (s, t) * S₀ (s, t) := by
    ext1 y
    refine Eq.trans ?_ ((h0 s hs t ht).2.2.2 y).2
    have h1 : ((G.rate * 0 * (G.lead (s, 0, t)).im, G.rate * 0 * (G.lead (s, 0, t)).im,
        (G.lead (s, 0, t)).re) : ℝ × ℝ × ℝ) = 0 := by
      simp [hl s t hs ht]
    have h2 : G.slope (s, 0, t) 1 = fderiv ℝ ζ (s, t) (0, 1) := by
      rw [hslope, one_re, ofReal_one, one_mul]
    rw [SlowGraph.rest_apply, h1, map_zero, h2, SlowGraph.normal_apply, hslope, hm s t hs ht,
      hd s t hs ht]
    exact sub_zero _
  let M (p : ℝ × ℝ × ℝ) : ℂ := 1 + (G.lead p).re * I
  let N (p : ℝ × ℝ × ℝ) : ℂ := -(G.lead p).im * (M p)⁻¹
  let S (x : (ℝ × ℝ × ℝ) × ℝ) : ℂ →L[ℝ] ℂ :=
    (M x.1)⁻¹ • (Ring.inverse (G.moved x.1) * G.rest x.1 x.2)
  have hM0 (p) : M p ≠ 0 := fun h => by simpa [M] using congrArg Complex.re h
  have hlead := SlowGraph.contDiffOn_lead (G := G) hJ hζ
  have hM : ContDiffOn ℝ ∞ M (G.point ⁻¹' U) :=
    contDiffOn_const.add ((ofRealCLM.contDiff.comp_contDiffOn
      (reCLM.contDiff.comp_contDiffOn hlead)).mul contDiffOn_const)
  have hN : ContDiffOn ℝ ∞ N (G.point ⁻¹' U) :=
    (ofRealCLM.contDiff.comp_contDiffOn (imCLM.contDiff.comp_contDiffOn hlead)).neg.mul
      (hM.inv fun p _ => hM0 p)
  have hV : IsOpen (G.point ⁻¹' U ∩ G.moved ⁻¹' {f | IsUnit f}) :=
    hmov.continuousOn.isOpen_inter_preimage hW Units.isOpen
  have hS : ContDiffOn ℝ ∞ S (Prod.fst ⁻¹' (G.point ⁻¹' U ∩ G.moved ⁻¹' {f | IsUnit f})) := by
    intro x hx
    obtain ⟨u, hu⟩ := hx.2
    have h1 : ContDiffAt ℝ ∞ (fun x : (ℝ × ℝ × ℝ) × ℝ => G.moved x.1) x :=
      (hmov.contDiffAt (hW.mem_nhds hx.1)).comp x contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun x : (ℝ × ℝ × ℝ) × ℝ => M x.1) x :=
      (hM.contDiffAt (hW.mem_nhds hx.1)).comp x contDiffAt_fst
    have h3 : ContDiffAt ℝ ∞ Ring.inverse (G.moved x.1) := hu ▸ contDiffAt_ringInverse ℝ u
    exact ((h2.inv (hM0 _)).smul ((h3.comp x h1).mul
      ((SlowGraph.contDiffOn_rest (G := G) hU hJ hζ hE₀).contDiffAt
        ((hW.preimage continuous_fst).mem_nhds hx.1)))).contDiffWithinAt
  let g (x : (ℝ × ℝ) × ℝ × ℝ) : (ℝ × ℝ × ℝ) × ℝ := ((x.2.1, x.1.1, x.2.2), x.1.2)
  let Φ (x : (ℝ × ℝ) × ℝ × ℝ) := (G.moved (g x).1 - E₀ x.2, S (g x) - S₀ x.2, M (g x).1 - 1,
    N (g x).1 + L x.2, fderiv ℝ N (g x).1 (c * x.1.1, c * x.1.2, 0))
  have hu (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b) : IsUnit (E₀ (s, t)) :=
    have h : Function.Injective (E₀ (s, t)).toLinearMap := (h0 s hs t ht).2.1
    ContinuousLinearMap.isUnit_iff_bijective.2 ⟨h, LinearMap.injective_iff_surjective.1 h⟩
  have hΦ (y : ℝ × ℝ) (hs : y.1 ∈ Icc (0 : ℝ) 1) (ht : y.2 ∈ Icc a b) : Φ (0, y) = 0 := by
    have hM1 : M (y.1, 0, y.2) = 1 := by simp [M, hl _ _ hs ht]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact sub_eq_zero.2 (hm _ _ hs ht)
    · refine sub_eq_zero.2 ?_
      change (M (y.1, 0, y.2))⁻¹ • (Ring.inverse (G.moved (y.1, 0, y.2)) *
        G.rest (y.1, 0, y.2) 0) = _
      rw [hM1, inv_one, one_smul, hm _ _ hs ht, hr _ _ hs ht,
        Ring.inverse_mul_cancel_left _ _ (hu _ _ hs ht)]
    · exact sub_eq_zero.2 hM1
    · change -((G.lead (y.1, 0, y.2)).im : ℂ) * (M (y.1, 0, y.2))⁻¹ + L y = 0
      rw [hM1, hl _ _ hs ht]
      simp
    · change fderiv ℝ N (y.1, 0, y.2) (c * 0, c * 0, 0) = 0
      rw [mul_zero]
      exact map_zero _
  have key : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
      (g (x, y)).1 ∈ G.point ⁻¹' U ∩ G.moved ⁻¹' {f | IsUnit f} ∧ ‖Φ (x, y)‖ ≤ η := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun y ⟨hs, ht⟩ => ?_
    have hg : ContinuousAt g (0, y) := by fun_prop
    have hy : (g (0, y)).1 ∈ G.point ⁻¹' U ∩ G.moved ⁻¹' {f | IsUnit f} :=
      ⟨hp _ _ hs ht, by
        change IsUnit (G.moved (y.1, 0, y.2))
        rw [hm _ _ hs ht]
        exact hu _ _ hs ht⟩
    have hΦc : ContinuousAt Φ (0, y) := by
      have h1 {F : Type} [TopologicalSpace F] {f : ℝ × ℝ × ℝ → F}
          (hf : ContinuousOn f (G.point ⁻¹' U)) : ContinuousAt (fun x => f (g x).1) (0, y) :=
        (hf.continuousAt (hW.mem_nhds hy.1)).comp (f := fun x => (g x).1) hg.fst
      have h2 : ContinuousAt (fun x : (ℝ × ℝ) × ℝ × ℝ => (c * x.1.1, c * x.1.2, (0 : ℝ)))
        (0, y) := by fun_prop
      exact ((h1 hmov.continuousOn).sub (hE₀.continuous.continuousAt.comp continuousAt_snd)).prodMk
        ((((hS.continuousOn.continuousAt ((hV.preimage continuous_fst).mem_nhds hy)).comp hg).sub
          (hS₀.continuous.continuousAt.comp continuousAt_snd)).prodMk
        (((h1 hM.continuousOn).sub continuousAt_const).prodMk
        (((h1 hN.continuousOn).add (continuous_ofReal.continuousAt.comp
          (hL.continuous.continuousAt.comp continuousAt_snd))).prodMk
        ((h1 (hN.fderiv_of_isOpen hW (m := ∞) le_rfl).continuousOn).clm_apply h2))))
    have h1 := (hg.fst.eventually_mem (hV.mem_nhds hy))
    refine h1.and ?_
    have h2 := hΦc.norm
    rw [ContinuousAt, hΦ y hs ht, norm_zero] at h2
    exact h2.eventually_le_const hη
  obtain ⟨δ, hδ, key⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 key
  refine ⟨δ, hδ, fun ρ hρ hρδ => ?_⟩
  intro q ξ J' O hT
  let P (z : ℂ) : ℝ × ℝ × ℝ := (ρ (c * z.im), deriv ρ (c * z.im), z.re)
  let r (z : ℂ) : ℝ := deriv (deriv ρ) (c * z.im)
  have hz (z : ℂ) (hz : z ∈ O) : P z ∈ G.point ⁻¹' U ∩ G.moved ⁻¹' {f | IsUnit f} ∧
      ‖Φ ((deriv ρ (c * z.im), r z), q z)‖ ≤ η := by
    refine key (x := (deriv ρ (c * z.im), r z)) ?_ (q z) ⟨(hρδ _).1, Ioo_subset_Icc_self hz⟩
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    exact (hρδ _).2
  have hρ1 : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
  have hρ2 : ContDiff ℝ ∞ (deriv (deriv ρ)) := (contDiff_infty_iff_deriv.1 hρ1).2
  have him : ContDiff ℝ ∞ fun z : ℂ => c * z.im := contDiff_const.mul imCLM.contDiff
  have hP : ContDiff ℝ ∞ P := (hρ.comp him).prodMk ((hρ1.comp him).prodMk reCLM.contDiff)
  let P' (z : ℂ) : ℂ →L[ℝ] ℝ × ℝ × ℝ :=
    (deriv ρ (c * z.im) • c • imCLM).prod ((r z • c • imCLM).prod reCLM)
  have hP' (z : ℂ) : HasFDerivAt P (P' z) z :=
    (((hρ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
      (imCLM.hasFDerivAt.const_mul c)).prodMk
        (((hρ1.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
          (imCLM.hasFDerivAt.const_mul c)).prodMk reCLM.hasFDerivAt))
  have hPO : MapsTo P O (G.point ⁻¹' U) := fun z h => (hz z h).1.1
  have hξ (z : ℂ) : fderiv ℝ ξ z = G.slope (P z) := by
    have h1 : HasFDerivAt ξ (fderiv ℝ ζ (q z) ∘L (deriv ρ (c * z.im) • c • imCLM).prod reCLM) z :=
      (hζ.differentiable (by simp) _).hasFDerivAt.comp z (((hρ.differentiable
        (by simp) _).hasDerivAt.comp_hasFDerivAt z (imCLM.hasFDerivAt.const_mul c)).prodMk
          reCLM.hasFDerivAt)
    rw [h1.fderiv]
    ext1 x
    have h2 : ((deriv ρ (c * z.im) * (c * x.im), x.re) : ℝ × ℝ) =
        x.re • (0, 1) + x.im • (c * deriv ρ (c * z.im)) • (1, 0) := by
      simp
      ring
    change fderiv ℝ ζ (q z) (deriv ρ (c * z.im) * (c * x.im), x.re) = _
    rw [h2, map_add, map_smul, map_smul, map_smul]
    rfl
  refine ⟨fun z => G.moved (P z), fun z => S (P z, r z), fun z => M (P z), fun z => N (P z),
    hmov.comp hP.contDiffOn hPO,
    hS.comp (hP.prodMk (hρ2.comp him)).contDiffOn fun z h => (hz z h).1,
    hM.comp hP.contDiffOn hPO, hN.comp hP.contDiffOn hPO, fun z hzO => ?_⟩
  obtain ⟨⟨hW', hu'⟩, h1⟩ := hz z hzO
  simp only [norm_prod_le_iff] at h1
  have hfd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ × ℝ → F}
      (hf : ContDiffOn ℝ ∞ f (G.point ⁻¹' U)) (x : ℂ) : fderiv ℝ (fun z => f (P z)) z x =
        fderiv ℝ f (P z) (c * deriv ρ (c * z.im) * x.im, c * r z * x.im, x.re) := by
    change fderiv ℝ (f ∘ P) z x = _
    rw [(((hf.contDiffAt (hW.mem_nhds hW')).differentiableAt (by simp)).hasFDerivAt.comp z
      (hP' z)).fderiv]
    change fderiv ℝ f (P z) (deriv ρ (c * z.im) * (c * x.im), r z * (c * x.im), x.re) = _
    congr 2
    · ring
    · congr 1
      ring
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hfd hN I]
    simpa using h1.2.2.2.2
  · intro hzR
    have hs := (hρδ (c * z.im)).1
    have ht : z.re ∈ Icc a b := Ioo_subset_Icc_self hzO
    have h2 := hΦ (q z) hs ht
    obtain ⟨e1, e2, e3⟩ : G.moved (P z) = G.moved (ρ (c * z.im), 0, z.re) ∧
        G.lead (P z) = G.lead (ρ (c * z.im), 0, z.re) ∧
        G.rest (P z) (r z) = G.rest (ρ (c * z.im), 0, z.re) 0 := by
      obtain hzR | ⟨h3, h4⟩ := hzR
      · have h3 := hp _ _ hs ht
        have h4 := SlowGraph.moved_eq_of_fixed hζ hR hR0 hW' hzR
        have h5 := SlowGraph.moved_eq_of_fixed (p := (ρ (c * z.im), 0, z.re)) hζ hR hR0 h3 hzR
        exact ⟨h4.1.trans h5.1.symm, h4.2.trans h5.2.symm,
          (SlowGraph.rest_eq_of_fixed hU hJ hζ hE₀ hR hR0 hW' hzR _).trans
            (SlowGraph.rest_eq_of_fixed (p := (ρ (c * z.im), 0, z.re)) hU hJ hζ hE₀ hR hR0 h3
              hzR _).symm⟩
      · simp only [P, r, h3, h4, and_self]
    have e4 : M (P z) = M (ρ (c * z.im), 0, z.re) := by simp only [M, e2]
    refine ⟨e1.trans (sub_eq_zero.1 (congrArg Prod.fst h2)), Eq.trans ?_
      (sub_eq_zero.1 (congrArg (fun x => x.2.1) h2)), e4.trans
        (sub_eq_zero.1 (congrArg (fun x => x.2.2.1) h2)), Eq.trans ?_
          (eq_neg_of_add_eq_zero_left (congrArg (fun x => x.2.2.2.1) h2))⟩
    · change (M (P z))⁻¹ • (Ring.inverse (G.moved (P z)) * G.rest (P z) (r z)) = _
      rw [e1, e3, e4]
      rfl
    · change -((G.lead (P z)).im : ℂ) * (M (P z))⁻¹ = _
      rw [e2, e4]
      rfl
  · have hT' := hT z hzO
    simp only [hξ] at hT' ⊢
    intro y
    have hE := SlowGraph.moved_I_mul (G := G) (p := P z) (hJJ _ hW') hT'
    refine ⟨?_, ?_, ?_⟩
    · refine Eq.trans ?_ (congrArg (· - (G.lead (P z)).re • G.moved (P z) y) (hE y))
      rw [← map_smul, ← map_sub]
      congr 1
      change (1 + ((G.lead (P z)).re : ℂ) * I) * (I * y) = I * y - ((G.lead (P z)).re : ℂ) * y
      linear_combination ((G.lead (P z)).re : ℂ) * y * I_mul_I
    · change M (P z) * (-((G.lead (P z)).im : ℂ) * (M (P z))⁻¹ * y) = -(G.lead (P z)).im • y
      have h := hM0 (P z)
      rw [real_smul, ofReal_neg]
      field_simp
    · have h2 (v : ℂ) : fderiv ℝ J' (z, ξ z) (0, v) = fderiv ℝ J (G.point (P z)) (0, v) := by
        have h3 : HasFDerivAt (fun x : ℂ × ℂ => (P x.1, x.2))
            ((P' z ∘L .fst ℝ ℂ ℂ).prod (.snd ℝ ℂ ℂ)) (z, ξ z) :=
          ((hP' z).comp (f := Prod.fst) (z, ξ z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
        have h4 := ((hJ.contDiffAt (hU.mem_nhds hW')).differentiableAt (by simp)).hasFDerivAt.comp
          (f := fun x : ℂ × ℂ => (P x.1, x.2)) (z, ξ z) h3
        change fderiv ℝ (J ∘ fun x : ℂ × ℂ => (P x.1, x.2)) (z, ξ z) (0, v) = _
        rw [h4.fderiv]
        change fderiv ℝ J (G.point (P z)) (P' z 0, v) = _
        rw [map_zero]
      have h3 : G.moved (P z) (M (P z) * S (P z, r z) y) = G.rest (P z) (r z) y := by
        change G.moved (P z) (M (P z) * ((M (P z))⁻¹ * (Ring.inverse (G.moved (P z)))
          (G.rest (P z) (r z) y))) = _
        rw [mul_inv_cancel_left₀ (hM0 _)]
        exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu') _
      rw [h3, SlowGraph.rest_apply, h2, hfd hmov, hfd hmov, one_im, one_re, mul_zero, mul_zero]
      rfl

end SeibergWitten.VortexSurface

end
