/-
The framings of the family of functions `x³ - t x`.
-/
import Canon.Lemmas.Published5.FoldFunction
import Canon.Lemmas.Published5.GraphFraming

/-!
# Framings of the fold

The framing of the family `x³ - t x` at the critical points of index `1`, with a sign `σ t` that may
depend on `t`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

theorem single_eq_smul (c : ℝ) : (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 1)) =
    c • EuclideanSpace.single 0 1 := by
  ext k
  simp [Subsingleton.elim k 0]

/-- The family `x³ - t x`, with the framing of sign `σ t`. -/
def foldFamily (σ : ℝ → ℝ) (hσ : ∀ t, σ t ^ 2 = 1) (t : ℝ) :
    FramedFunction (𝓡 1) (EuclideanSpace ℝ (Fin 1)) := FramedFunction.fold (σ t) t (hσ t)

variable {σ : ℝ → ℝ} {hσ : ∀ t, σ t ^ 2 = 1}

/-- If the sign does not depend on `t`, then the framing is continuous. -/
theorem continuousOn_foldFamily {c : ℝ} (hc : ∀ t, σ t = c) (i : ℕ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) =>
      ((foldFamily σ hσ p.1).framingVector p.2 i : EuclideanSpace ℝ (Fin 1)))
      {p | (foldFamily σ hσ p.1).framingVector p.2 i ≠ 0} := by
  have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 1) =>
      (c / √(-3 * p.2 0)) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)))
      {p | p.2 0 < 0} := by
    refine ContinuousOn.smul (ContinuousOn.div continuousOn_const (Real.continuous_sqrt.comp
      (continuous_const.mul (FramedFunction.lineCoord.continuous.comp
        continuous_snd))).continuousOn fun p hp => ?_) continuousOn_const
    have h2 : p.2 0 < 0 := hp
    exact (Real.sqrt_pos.2 (show 0 < -3 * p.2 0 by linarith)).ne'
  refine (h1.mono fun p hp => (FramedFunction.of_framingVector_fold_ne_zero hp).2.1).congr
    fun p hp => ?_
  obtain ⟨h2, h3, rfl⟩ := FramedFunction.of_framingVector_fold_ne_zero hp
  refine (FramedFunction.framingVector_fold h2 h3).trans ?_
  rw [hc, single_eq_smul]

/-- The framing vectors at the critical points of index `1` that come near to the birth-death point
tend, up to positive factors, to the vector `σ 0`. -/
theorem tendsto_foldFamily (h0 : ∀ᶠ t in 𝓝 0, σ t = σ 0) :
    ∃ c : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ, (∀ p, 0 < c p) ∧
      Tendsto (fun p =>
          (c p • (foldFamily σ hσ p.1).framingVector p.2 0 : EuclideanSpace ℝ (Fin 1)))
        (𝓝[{p | (foldFamily σ hσ p.1).framingVector p.2 0 ≠ 0}] (0, 0))
        (𝓝 (EuclideanSpace.single 0 (σ 0))) := by
  refine ⟨fun p => if p.2 0 < 0 then √(-3 * p.2 0) else 1, fun p => ?_, ?_⟩
  · beta_reduce
    split_ifs with hp
    · exact Real.sqrt_pos.2 (by linarith)
    · exact one_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually h0)]
      with p hp hp'
    obtain ⟨h2, h3, -⟩ := FramedFunction.of_framingVector_fold_ne_zero hp
    have h4 : √(-3 * p.2 0) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have h5 : √(-3 * p.2 0) • (EuclideanSpace.single 0 (σ 0 / √(-3 * p.2 0)) :
        EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (σ 0) := by
      rw [single_eq_smul (_ / _), single_eq_smul (σ 0), smul_smul, mul_div_cancel₀ _ h4]
    rw [if_pos h3, ← h5, ← hp']
    exact congrArg (√(-3 * p.2 0) • ·) (FramedFunction.framingVector_fold h2 h3).symm

/-- The only birth-death point of the family is the origin for `t = 0`. -/
theorem of_isBirthDeathPoint_foldFamily {t : ℝ} {y : EuclideanSpace ℝ (Fin 1)} {j : ℕ}
    (h : IsBirthDeathPoint (𝓡 1) (foldFamily σ hσ t).toFun y j) : t = 0 ∧ y = 0 ∧ j = 0 :=
  FramedFunction.eq_zero_of_isBirthDeathPoint_foldFun h

/-- The function `x³` has the birth-death normal form in the coordinate `x`. -/
theorem exists_coordinates_cube {f : EuclideanSpace ℝ (Fin 1) → ℝ} (hf : ∀ x, f x = x 0 ^ 3) :
    ∃ (n : ℕ) (e : Module.Basis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin 1)))
      (ψ : PartialDiffeomorph (𝓡 1) (𝓡 1) (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) ∞),
      0 ∈ ψ.source ∧ ψ 0 = 0 ∧ 0 ≤ n ∧
        (∀ y ∈ ψ.source, f y = f 0 + birthDeathNormalForm n 0 (e.repr (ψ y))) ∧
          fderiv ℝ ψ 0 (EuclideanSpace.single 0 1) = e (Fin.last n) := by
  refine ⟨0, (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, FramedFunction.translation 0, mem_univ _,
    add_zero _, le_rfl, fun y _ => ?_, ?_⟩
  · rw [show FramedFunction.translation 0 y = y from zero_add y, hf, hf]
    simp [birthDeathNormalForm, morseNormalForm]
  · rw [FramedFunction.fderiv_translation]
    simp

section Frame

variable {r i : ℕ} {S : ℝ → Set (EuclideanSpace ℝ (Fin r ⊕ Fin 2))}
  {v : {p : ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin 2) // p.2 ∈ S p.1} → EuclideanSpace ℝ (Fin r ⊕ Fin 2)}
  (hv : ∀ p, v p = graphBase r 1 ((foldFamily σ hσ p.1.1).framingVector (graphProj r 1 p.1.2) i))

include hv

theorem framingVector_ne_zero_of_graph {p} (hp : v p ≠ 0) :
    (foldFamily σ hσ p.1.1).framingVector (graphProj r 1 p.1.2) i ≠ 0 := by
  intro h
  rw [hv, h] at hp
  exact hp (map_zero _)

/-- If the sign does not depend on `t`, then the framing vectors at the points of the graphs are
continuous. -/
theorem continuousOn_frame_foldFamily {c : ℝ} (hc : ∀ t, σ t = c) :
    ContinuousOn v {p | v p ≠ 0} := by
  have h : Continuous fun p : {p : ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin 2) // p.2 ∈ S p.1} =>
      (p.1.1, graphProj r 1 p.1.2) := by fun_prop
  exact ((graphBase r 1).continuous.comp_continuousOn
    ((continuousOn_foldFamily hc i).comp h.continuousOn
    fun p hp => framingVector_ne_zero_of_graph hv hp)).congr fun p _ => hv p

/-- The framing vectors near to the birth-death point of the family of graphs tend, up to positive
factors, to the vector `σ 0`. -/
theorem tendsto_frame_foldFamily (hσ0 : ∀ᶠ t in 𝓝 0, σ t = σ 0) {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 1)}
    (hy : graphMap r (foldFamily σ hσ t).toFun y ∈ S t)
    (h : IsBirthDeathPoint (𝓡 1) ((foldFamily σ hσ t).translate y).toFun 0 i) :
    i = 0 ∧ (∀ x, ((foldFamily σ hσ t).translate y).toFun x = x 0 ^ 3) ∧
      ∃ c : {p : ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin 2) // p.2 ∈ S p.1} → ℝ, (∀ p, 0 < c p) ∧
        Tendsto (fun p => c p • v p)
          (𝓝[{p | v p ≠ 0}] ⟨(t, graphMap r (foldFamily σ hσ t).toFun y), hy⟩)
          (𝓝 (fderiv ℝ (fun x => graphMap r (foldFamily σ hσ t).toFun (y + x)) 0
            (EuclideanSpace.single 0 (σ 0)))) := by
  have h' := FramedFunction.isBirthDeathPoint_of_translate h
  obtain ⟨rfl, rfl, rfl⟩ := of_isBirthDeathPoint_foldFamily h'
  obtain ⟨c, hc, h2⟩ := tendsto_foldFamily (hσ := hσ) hσ0
  refine ⟨rfl, fun x => ?_, fun p => c (p.1.1, graphProj r 1 p.1.2), fun p => hc _, ?_⟩
  · change (0 + x) 0 ^ 3 - 0 * (0 + x) 0 = _
    rw [zero_add, zero_mul, sub_zero]
  · rw [fderiv_comp_add_left, add_zero, fderiv_graphMap_of_eq_zero
      (foldFamily σ hσ 0).toFun.contMDiff.contDiff
      (by rw [fderiv_eq_zero_of_isBirthDeathPoint h']; rfl)]
    have h4 : Continuous fun p : {p : ℝ × EuclideanSpace ℝ (Fin r ⊕ Fin 2) // p.2 ∈ S p.1} =>
        (p.1.1, graphProj r 1 p.1.2) := by fun_prop
    have h5 := (h4.continuousWithinAt (s := {p | v p ≠ 0})
      (x := ⟨(0, graphMap r (foldFamily σ hσ 0).toFun 0), hy⟩)).tendsto_nhdsWithin
        (t := {p : ℝ × EuclideanSpace ℝ (Fin 1) | (foldFamily σ hσ p.1).framingVector p.2 0 ≠ 0})
        fun p hp => framingVector_ne_zero_of_graph hv hp
    rw [graphProj_graphMap] at h5
    refine (((graphBase r 1).continuous.tendsto _).comp (h2.comp h5)).congr fun p => ?_
    rw [hv]
    exact map_smul _ _ _

/-- The framing vector at the maximum of `x³ - 3x`. -/
theorem frame_foldFamily_three (hi : i = 0)
    (hb : graphMap r (foldFamily σ hσ 3).toFun (EuclideanSpace.single 0 (-1)) ∈ S 3) :
    v ⟨(3, graphMap r (foldFamily σ hσ 3).toFun (EuclideanSpace.single 0 (-1))), hb⟩ (Sum.inr 0) =
      σ 3 / √3 := by
  subst hi
  have h : ∀ x, x = EuclideanSpace.single 0 (-1) →
      graphBase r 1 ((foldFamily σ hσ 3).framingVector x 0) (Sum.inr 0) = σ 3 / √3 := by
    rintro _ rfl
    have h1 : (foldFamily σ hσ 3).framingVector (EuclideanSpace.single 0 (-1)) 0 =
        EuclideanSpace.single 0
          (σ 3 / √(-3 * (EuclideanSpace.single 0 (-1) : EuclideanSpace ℝ (Fin 1)) 0)) :=
      FramedFunction.framingVector_fold (by simp) (by simp)
    rw [h1, graphBase_single]
    norm_num
  rw [hv]
  exact h _ graphProj_graphMap

end Frame

end Published5
