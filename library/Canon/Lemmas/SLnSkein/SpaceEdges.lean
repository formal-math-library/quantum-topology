/-
Two webs of a source and a sink whose edges cross inside the standard ball.
-/
import Canon.Lemmas.SLnSkein.RelatorExamples
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Crossing examples in the thickened plane

Two edges from a source at `x = -5` to a sink at `x = 5` form a `2`-web.  Drawn over the strands
of a crossing, or of two parallel strands, they are that picture inside the standard ball and
agree with one another outside it.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.WebPicture

/-- The profile that closes strands up at `-5` and `5`: it is `1` on `[-4, 4]`. -/
def closing (t : ℝ) : ℝ :=
  fan (t + 5) * fan (5 - t)

/-- The profile `fan` is smooth. -/
theorem contDiff_fan' : ContDiff ℝ ∞ fan :=
  contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))

/-- The profile `fan` is `1` from `1` on. -/
theorem fan_eq_one {u : ℝ} (h : 1 ≤ u) : fan u = 1 := by
  simp [fan, smoothTransition.zero_of_nonpos (x := 1 - u) (by linarith)]

/-- The profile `fan` vanishes at `0`. -/
theorem fan_zero' : fan 0 = 0 := by
  simp [fan, smoothTransition.one]

/-- The profile `fan` is positive at positive points. -/
theorem fan_pos' {u : ℝ} (h : 0 < u) : 0 < fan u := by
  rcases le_or_gt 1 u with h1 | h1
  · rw [fan_eq_one h1]; exact one_pos
  · have := mul_le_mul_of_nonneg_left (smoothTransition.le_one (1 - u)) (by linarith : 0 ≤ 1 - u)
    simp only [fan]
    linarith

/-- The profile `fan` has the derivative `1` at `0`. -/
theorem hasDerivAt_fan_zero' : HasDerivAt fan 1 0 := by
  have hd : HasDerivAt smoothTransition (deriv smoothTransition 1) 1 :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by simp) 1).hasDerivAt
  have h0 : deriv smoothTransition 1 = 0 :=
    (uniqueDiffWithinAt_Ici 1).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
        (fun x hx => smoothTransition.one_of_one_le hx) smoothTransition.one)
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_sub 1
  have h2 : HasDerivAt (fun u : ℝ => smoothTransition (1 - u)) 0 0 := by
    have := HasDerivAt.comp (h₂ := smoothTransition) (0 : ℝ) (h := fun u : ℝ => 1 - u)
      (by simpa [h0] using hd) h1
    simpa [Function.comp_def] using this
  have := (h1.fun_mul h2).const_sub 1
  simp [smoothTransition.one] at this
  exact this

/-- The profile `closing` is `1` between `-4` and `4`. -/
theorem closing_eq_one {t : ℝ} (h : |t| ≤ 4) : closing t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [closing, fan_eq_one (u := t + 5) (by linarith), fan_eq_one (u := 5 - t) (by linarith)]

/-- The profile `closing` is positive between `-5` and `5`. -/
theorem closing_pos {t : ℝ} (h : t ∈ Ioo (-5 : ℝ) 5) : 0 < closing t :=
  mul_pos (fan_pos' (by linarith [h.1])) (fan_pos' (by linarith [h.2]))

/-- The curve over `x = t` with the other coordinates `g t` and `k t`. -/
def graphCurve (g k : ℝ → ℝ) : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  spaceCurve fun t => !₂[t, g t, k t]

/-- The piece of `graphCurve` over `[-5, 5]`, in the thickened plane, parametrised by `[0, 1]`. -/
def planeEdge (g k : ℝ → ℝ) :
    ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  fun s => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (graphCurve g k (affineTime (-5) 5 s))

variable {g k : ℝ → ℝ}

/-- The derivative of the base curve of `graphCurve`. -/
theorem hasDerivAt_graph {g' k' t : ℝ} (hg : HasDerivAt g g' t) (hk : HasDerivAt k k' t) :
    HasDerivAt (fun u => (!₂[u, g u, k u] : EuclideanSpace ℝ (Fin 3))) !₂[1, g', k'] t := by
  have hp : HasDerivAt (fun u => ![u, g u, k u]) ![1, g', k'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_id' t
    · simpa using hg
    · simpa using hk
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t hp

/-- The velocity of `graphCurve` on the whole line. -/
theorem curveVelocity_graph {g' k' t : ℝ} (hg : HasDerivAt g g' t) (hk : HasDerivAt k k' t) :
    @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity (graphCurve g k) univ t) !₂[1, g', k'] := by
  show mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun u => (graphCurve g k u).proj) univ t (1 : ℝ) = _
  rw [mfderivWithin_univ, mfderiv_eq_fderiv]
  exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
    (hasDerivAt_graph hg hk).hasFDerivAt.fderiv).trans (one_smul ℝ _)

/-- The base curve of `graphCurve` is smooth. -/
theorem contMDiff_graph (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => (graphCurve g k t).proj := by
  refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp [graphCurve, spaceCurve] <;> fun_prop

/-- The oriented framed points of the image in the thickened plane of a framed curve over
`[-5, 5]`, parametrised by `[0, 1]`, are the images of those of the curve. -/
theorem framedPoints_splitCurve {F : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hF : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => (F t).proj) :
    framedPoints (fun s => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit
        (F (affineTime (-5) 5 s))) (Icc 0 1) =
      tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
        {x | ∃ t ∈ Icc (-5 : ℝ) 5, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
          x = ⟨(F t).proj, a • curveVelocity F univ t,
            b • (F t).2 + c • curveVelocity F univ t⟩} := by
  have hd : ∀ t, MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => (F t).proj) univ t :=
    fun t => ((hF t).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  let G : ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    fun t => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (F t)
  have hGd : ∀ t, MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun t => (G t).proj) univ t := fun t =>
    (((contMDiff_splitEuclidean.comp hF) t).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  have hv : ∀ t, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity G univ t)
      (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit (F t).proj
        (curveVelocity F univ t)) := fun t =>
    curveVelocity_comp_map (fun p => contMDiff_splitEuclidean.mdifferentiable (by simp) p)
      uniqueDiffWithinAt_univ (mem_univ t) (hd t) fun _ _ => rfl
  refine (framedPoints_comp_affine (F := G) (s := univ) (by norm_num) (subset_univ _)
    fun t _ => hGd t).trans ?_
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, tangentPairMap_framed rfl (hv t) a b c⟩
  · rintro ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨t, ht, a, b, c, ha, hb, tangentPairMap_framed rfl (hv t) a b c⟩

/-- The oriented framed points of a plane edge are the images of those of `graphCurve` on
`[-5, 5]`. -/
theorem framedPoints_planeEdge (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    framedPoints (planeEdge g k) (Icc 0 1) = tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
      {x | ∃ t ∈ Icc (-5 : ℝ) 5, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        x = ⟨(graphCurve g k t).proj, a • curveVelocity (graphCurve g k) univ t,
          b • (graphCurve g k t).2 + c • curveVelocity (graphCurve g k) univ t⟩} :=
  framedPoints_splitCurve (contMDiff_graph hg hk)

/-- Conditions on the coordinates of two edges from the source to the sink. -/
structure IsEdgePair (g k : Fin 2 → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (g i) ∧ ContDiff ℝ ∞ (k i)
  ends : ∀ i, g i (-5) = 0 ∧ g i 5 = 0 ∧ k i (-5) = 0 ∧ k i 5 = 0
  directions : deriv (g 0) (-5) ≠ deriv (g 1) (-5) ∧ deriv (g 0) 5 ≠ deriv (g 1) 5
  separated : ∀ t ∈ Ioo (-5 : ℝ) 5, g 0 t ≠ g 1 t ∨ k 0 t ≠ k 1 t

/-- The point of a plane edge at a time. -/
theorem planeEdge_proj (g k : ℝ → ℝ) (s : ℝ) :
    (planeEdge g k s).proj = planeSplit
      (!₂[affineTime (-5) 5 s, g (affineTime (-5) 5 s), k (affineTime (-5) 5 s)]) :=
  rfl

/-- Two plane edges meet only at equal times and where their coordinates are equal. -/
theorem eq_of_planeEdge_proj {g k g' k' : ℝ → ℝ} {s s' : ℝ}
    (e : (planeEdge g k s).proj = (planeEdge g' k' s').proj) :
    s = s' ∧ g (affineTime (-5) 5 s) = g' (affineTime (-5) 5 s) ∧
      k (affineTime (-5) 5 s) = k' (affineTime (-5) 5 s) := by
  rw [planeEdge_proj, planeEdge_proj] at e
  have e' := injective_splitEuclidean e
  have h0 : affineTime (-5) 5 s = affineTime (-5) 5 s' :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e'
  obtain rfl : s = s' := by simp only [affineTime] at h0; linarith
  exact ⟨rfl, congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e',
    congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e'⟩

/-- The differential of the splitting at a point, as a map of model spaces. -/
def splitDiff (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit p

/-- The velocity of a plane edge. -/
theorem curveVelocity_planeEdge (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity (planeEdge g k) (Icc 0 1) s)
      (splitDiff (graphCurve g k (affineTime (-5) 5 s)).proj ((10 : ℝ) •
        (!₂[1, deriv g (affineTime (-5) 5 s), deriv k (affineTime (-5) 5 s)] :
          EuclideanSpace ℝ (Fin 3)))) := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      fun u => (graphCurve g k (affineTime (-5) 5 u)).proj :=
    (contMDiff_graph hg hk).comp
      (show ContDiff ℝ ∞ (affineTime (-5) 5) by unfold affineTime; fun_prop).contMDiff
  refine (curveVelocity_comp_map (φ := planeSplit)
    (F := fun u => graphCurve g k (affineTime (-5) 5 u))
    (fun p => contMDiff_splitEuclidean.mdifferentiable (by simp) p)
    ((uniqueDiffOn_Icc zero_lt_one) s hs) hs
    ((hsm s).mdifferentiableAt (by simp)).mdifferentiableWithinAt fun _ _ => rfl).trans ?_
  refine congrArg (splitDiff (graphCurve g k (affineTime (-5) 5 s)).proj) ?_
  refine (curveVelocity_comp_affine (F := graphCurve g k) (s := univ)
    (by norm_num) hs (subset_univ _)
    ((contMDiff_graph hg hk _).mdifferentiableAt (by simp)).mdifferentiableWithinAt).trans ?_
  exact congrArg₂ (· • ·) (by norm_num)
    (curveVelocity_graph (hg.differentiable (by simp) _).hasDerivAt
      (hk.differentiable (by simp) _).hasDerivAt)

/-- A plane edge is a regular framed curve. -/
theorem isFramedCurve_planeEdge (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    IsFramedCurve (planeEdge g k) (Icc 0 1) := by
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · exact (contMDiff_splitEuclidean.comp ((contMDiff_graph hg hk).comp
      (show ContDiff ℝ ∞ (affineTime (-5) 5) by unfold affineTime; fun_prop).contMDiff)).contMDiffOn
  · refine ((contMDiff_splitEuclidean.continuous_tangentMap (by simp)).comp ?_).continuousOn
    exact (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (((contMDiff_graph hg hk).continuous.comp
        (by unfold affineTime; fun_prop)).prodMk
        (continuous_const (y := (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)))))
  · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    set p := (graphCurve g k (affineTime (-5) 5 s)).proj
    set w : EuclideanSpace ℝ (Fin 3) :=
      !₂[1, deriv g (affineTime (-5) 5 s), deriv k (affineTime (-5) 5 s)] with hw
    have hl : a • ((10 : ℝ) • w) + b • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) = 0 := by
      refine injective_mfderiv_planeSplit p ?_
      show splitDiff p _ = splitDiff p 0
      rw [map_zero, map_add, (splitDiff p).map_smul a, (splitDiff p).map_smul b]
      exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × ℝ => a • x + b • y)
        (curveVelocity_planeEdge hg hk hs).symm rfl).trans hab
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hl
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hl
    simp [hw] at e0 e2
    subst e0
    exact ⟨rfl, by simpa using e2⟩

/-- The ends of two plane edges coincide exactly when they are both tails or both heads. -/
theorem endFrame_planeEdge_eq_iff {g k : Fin 2 → ℝ → ℝ} (h : IsEdgePair g k)
    (x y : Fin 2 × Bool) :
    (endFrame (fun i => planeEdge (g i) (k i)) y).proj =
      (endFrame (fun i => planeEdge (g i) (k i)) x).proj ↔ y.2 = x.2 := by
  obtain ⟨i, b⟩ := x
  obtain ⟨j, b'⟩ := y
  refine ⟨fun e => ?_, fun (e : b' = b) => ?_⟩
  · have := (eq_of_planeEdge_proj (s := endTime b') (s' := endTime b) e).1
    cases b <;> cases b' <;> simp [endTime] at this ⊢
  · subst e
    show (planeEdge (g j) (k j) (endTime b')).proj = (planeEdge (g i) (k i) (endTime b')).proj
    rw [planeEdge_proj, planeEdge_proj]
    obtain ⟨a1, a2, a3, a4⟩ := h.ends i
    obtain ⟨b1, b2, b3, b4⟩ := h.ends j
    cases b' <;> simp [endTime, affineTime, a1, a2, a3, a4, b1, b2, b3, b4]

/-- At an end the directions of the two edges differ, seen along the framing. -/
theorem endVelocity_planeEdge_ne {g k : Fin 2 → ℝ → ℝ} (h : IsEdgePair g k) {i j : Fin 2}
    (hij : i ≠ j) (b : Bool) {a r : ℝ} :
    endVelocity (fun i => planeEdge (g i) (k i)) (j, b) ≠
      a • endVelocity (fun i => planeEdge (g i) (k i)) (i, b) +
        r • endFraming (fun i => planeEdge (g i) (k i)) (i, b) := by
  intro e
  have hs : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
  set p := (graphCurve (g i) (k i) (affineTime (-5) 5 (endTime b))).proj
  have hp : (graphCurve (g j) (k j) (affineTime (-5) 5 (endTime b))).proj = p :=
    injective_splitEuclidean ((endFrame_planeEdge_eq_iff h (i, b) (j, b)).2 rfl)
  have hvi : endVelocity (fun i => planeEdge (g i) (k i)) (i, b) = splitDiff p _ :=
    curveVelocity_planeEdge (h.smooth i).1 (h.smooth i).2 hs
  have hvj : endVelocity (fun i => planeEdge (g i) (k i)) (j, b) = splitDiff p _ :=
    (curveVelocity_planeEdge (h.smooth j).1 (h.smooth j).2 hs).trans (by rw [hp])
  have hf : endFraming (fun i => planeEdge (g i) (k i)) (i, b) =
      splitDiff p (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := rfl
  rw [hvi, hvj, hf, ← (splitDiff p).map_smul a, ← (splitDiff p).map_smul r, ← map_add] at e
  have e' := injective_mfderiv_planeSplit p e
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e'
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e'
  simp at e0 e1
  subst e0
  obtain ⟨d0, d1⟩ := h.directions
  have h5 : affineTime (-5) 5 (endTime b) = bif b then 5 else -5 := by
    cases b <;> norm_num [endTime, affineTime]
  rw [h5] at e1
  have e2 : deriv (g j) (bif b then 5 else -5) = deriv (g i) (bif b then 5 else -5) := by linarith
  match i, j, hij with
  | 0, 0, h => exact h rfl
  | 1, 1, h => exact h rfl
  | 0, 1, _ => cases b <;> first | exact d0 e2.symm | exact d1 e2.symm
  | 1, 0, _ => cases b <;> first | exact d0 e2 | exact d1 e2

/-- Two such edges form a `2`-web. -/
theorem isWebParam_planeEdges {g k : Fin 2 → ℝ → ℝ} (h : IsEdgePair g k) :
    IsWebParam 2
      (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ))
      fun i => planeEdge (g i) (k i) := by
  refine ⟨fun i => i.elim0, fun j => ⟨isFramedCurve_planeEdge (h.smooth j).1 (h.smooth j).2,
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩, fun i => i.elim0, fun i => i.elim0,
    fun i j s hs s' hs' e => ?_, fun x hx => ?_, fun x y hx => ?_, fun x _ => ⟨?_, fun y hy => ?_⟩⟩
  · obtain ⟨rfl, e1, e2⟩ := eq_of_planeEdge_proj e
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inl ⟨rfl, rfl⟩
    have hi : s = 0 ∨ s = 1 := by
      by_contra hne
      rw [not_or] at hne
      have h0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne.1)
      have h1 : s < 1 := lt_of_le_of_ne hs.2 hne.2
      have ht : affineTime (-5) 5 s ∈ Ioo (-5 : ℝ) 5 := by
        simp only [affineTime, mem_Ioo]
        constructor <;> linarith
      match i, j, hij with
      | 0, 0, h => exact h rfl
      | 1, 1, h => exact h rfl
      | 0, 1, _ => exact (h.separated _ ht).elim (fun h => h e1) fun h => h e2
      | 1, 0, _ => exact (h.separated _ ht).elim (fun h => h e1.symm) fun h => h e2.symm
    exact Or.inr ⟨hi, hi, BoundarylessManifold.isInteriorPoint⟩
  · exact absurd hx (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  · exact absurd hx (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])
  · have hset : {y | (endFrame (fun i => planeEdge (g i) (k i)) y).proj =
        (endFrame (fun i => planeEdge (g i) (k i)) x).proj} = (fun j => (j, x.2)) '' univ := by
      ext y
      rw [mem_ofPred_eq, endFrame_planeEdge_eq_iff h]
      exact ⟨fun e => ⟨y.1, trivial, Prod.ext rfl e.symm⟩, fun ⟨j, _, e⟩ => e ▸ rfl⟩
    rw [hset, ncard_image_of_injective _ fun a c e => (Prod.mk.inj e).1, ncard_univ]
    simp
  · obtain ⟨i, b⟩ := x
    obtain ⟨j, b'⟩ := y
    obtain rfl : b' = b := (endFrame_planeEdge_eq_iff h _ _).1 hy
    refine ⟨rfl, ?_, or_iff_not_imp_left.2 fun hne a r _ =>
      endVelocity_planeEdge_ne h (fun e => hne (by rw [e])) b'⟩
    show tangentMap _ _ planeSplit _ = tangentMap _ _ planeSplit _
    exact congrArg _ (tangentBundle_ext (injective_splitEuclidean hy) rfl)

/-- The web of two such edges. -/
def planeWeb {g k : Fin 2 → ℝ → ℝ} (h : IsEdgePair g k) :
    FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 where
  frames := webFrames (Fin.elim0 : Fin 0 → _) fun i => planeEdge (g i) (k i)
  vertices := webVertices fun i => planeEdge (g i) (k i)
  states := webStates (fun i => planeEdge (g i) (k i)) fun _ _ => 0
  exists_param := ⟨_, _, _, _, _, isWebParam_planeEdges h, rfl, rfl, rfl⟩

/-! ### A crossing and its companions -/

/-- The second coordinate of a strand from the line `y = a` to the line `y = b`, closed up. -/
def closedStrand (a b t : ℝ) : ℝ :=
  (a + (b - a) * smoothTransition ((t + 1) / 2)) * closing t

/-- The second coordinates of the two strands from `±1/2` to `±b`, closed up. -/
def pairY (b : ℝ) : Fin 2 → ℝ → ℝ :=
  ![closedStrand (1 / 2) b, closedStrand (-1 / 2) (-b)]

/-- The heights `±h` of the two strands. -/
def pairZ (h : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun t => h * hill t, fun t => -h * hill t]

/-- A closed strand is smooth. -/
theorem contDiff_closedStrand (a b : ℝ) : ContDiff ℝ ∞ (closedStrand a b) :=
  (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const 2)))).mul
    ((contDiff_fan'.comp (contDiff_id.add contDiff_const)).mul
      (contDiff_fan'.comp (contDiff_const.sub contDiff_id)))

/-- The derivatives of a closed strand at the source and at the sink are `a` and `-b`. -/
theorem deriv_closedStrand (a b : ℝ) :
    deriv (closedStrand a b) (-5) = a ∧ deriv (closedStrand a b) 5 = -b := by
  have hd : ∀ u : ℝ, HasDerivAt fan (deriv fan u) u := fun u =>
    (contDiff_fan'.differentiable (by simp) u).hasDerivAt
  have hst : ∀ t : ℝ, HasDerivAt (fun t => a + (b - a) * smoothTransition ((t + 1) / 2))
      (deriv (fun t => a + (b - a) * smoothTransition ((t + 1) / 2)) t) t := fun t =>
    (((contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const 2)))) : ContDiff ℝ ∞ _).differentiable
      (by simp) t).hasDerivAt
  have h1 : ∀ t : ℝ, HasDerivAt (fun t => fan (t + 5)) (deriv fan (t + 5)) t := fun t =>
    HasDerivAt.comp_add_const t 5 (hd _)
  have h2 : ∀ t : ℝ, HasDerivAt (fun t => fan (5 - t)) (-deriv fan (5 - t)) t := fun t =>
    HasDerivAt.comp_const_sub 5 t (hd _)
  constructor
  · rw [show closedStrand a b = fun t => (a + (b - a) * smoothTransition ((t + 1) / 2)) *
        (fan (t + 5) * fan (5 - t)) from rfl,
      ((hst (-5)).fun_mul ((h1 (-5)).fun_mul (h2 (-5)))).deriv]
    norm_num [smoothTransition.zero_of_nonpos, fan_zero', fan_eq_one, hasDerivAt_fan_zero'.deriv]
  · rw [show closedStrand a b = fun t => (a + (b - a) * smoothTransition ((t + 1) / 2)) *
        (fan (t + 5) * fan (5 - t)) from rfl,
      ((hst 5).fun_mul ((h1 5).fun_mul (h2 5))).deriv]
    norm_num [smoothTransition.one_of_one_le, fan_zero', fan_eq_one, hasDerivAt_fan_zero'.deriv]

/-- Before the crossing a closed strand follows its first line. -/
theorem closedStrand_of_le (a b : ℝ) {t : ℝ} (h : t ≤ -1) :
    closedStrand a b t = a * closing t := by
  simp [closedStrand, smoothTransition.zero_of_nonpos (x := (t + 1) / 2) (by linarith)]

/-- After the crossing a closed strand follows its second line. -/
theorem closedStrand_of_ge (a b : ℝ) {t : ℝ} (h : 1 ≤ t) :
    closedStrand a b t = b * closing t := by
  simp [closedStrand, smoothTransition.one_of_one_le (x := (t + 1) / 2) (by linarith)]

/-- Between `-4` and `4` a closed strand is the strand. -/
theorem closedStrand_of_abs_le (a b : ℝ) {t : ℝ} (h : |t| ≤ 4) :
    closedStrand a b t = a + (b - a) * smoothTransition ((t + 1) / 2) := by
  simp [closedStrand, closing_eq_one h]

/-- Off the middle interval the heights of the strands are zero. -/
theorem pairZ_eq_zero (h : ℝ) (i : Fin 2) {t : ℝ} (ht : 1 ≤ |t|) : pairZ h i t = 0 := by
  have h0 : hill t = 0 := by
    rw [hill, smoothTransition.zero_iff_nonpos]
    nlinarith [sq_abs t, abs_nonneg t]
  fin_cases i <;> simp [pairZ, h0]

/-- The strands of a crossing, `b = -1/2` and `h ≠ 0`, and parallel strands, `b = 1/2`, give
pairs of edges. -/
theorem isEdgePair_pair {b h : ℝ} (hb : b = 1 / 2 ∨ (b = -1 / 2 ∧ h ≠ 0)) :
    IsEdgePair (pairY b) (pairZ h) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun t ht => ?_⟩
  · have hh : ContDiff ℝ ∞ hill :=
      smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
    fin_cases i
    · exact ⟨contDiff_closedStrand _ _, contDiff_const.mul hh⟩
    · exact ⟨contDiff_closedStrand _ _, contDiff_const.mul hh⟩
  · have hc : closing (-5) = 0 ∧ closing 5 = 0 := by
      constructor <;> simp [closing, fan_zero']
    refine ⟨?_, ?_, pairZ_eq_zero h i (by norm_num), pairZ_eq_zero h i (by norm_num)⟩ <;>
      fin_cases i <;> simp [pairY, closedStrand, hc]
  · simp only [pairY, Matrix.cons_val_zero, Matrix.cons_val_one, deriv_closedStrand]
    constructor
    · norm_num
    · rcases hb with rfl | ⟨rfl, -⟩ <;> norm_num
  · simp only [pairY, pairZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc := closing_pos ht
    rcases hb with rfl | ⟨rfl, hh⟩
    · refine Or.inl fun e => ?_
      simp only [closedStrand] at e
      have := mul_right_cancel₀ hc.ne' e
      norm_num at this
    by_cases h1 : |t| < 1
    · refine Or.inr fun e => hh ?_
      have hp : 0 < hill t := smoothTransition.pos_of_pos (by nlinarith [sq_abs t, abs_nonneg t])
      have : h * hill t = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hp.ne'
    · refine Or.inl fun e => ?_
      rcases le_abs.1 (not_lt.1 h1) with h1 | h1
      · rw [closedStrand_of_ge _ _ h1, closedStrand_of_ge _ _ h1] at e
        linarith [mul_right_cancel₀ hc.ne' e]
      · rw [closedStrand_of_le _ _ (by linarith), closedStrand_of_le _ _ (by linarith)] at e
        linarith [mul_right_cancel₀ hc.ne' e]

/-- The oriented framed points in `ℝ³` of two edges over `[-5, 5]`. -/
def pairFrames (g k : Fin 2 → ℝ → ℝ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  {x | ∃ i : Fin 2, ∃ t ∈ Icc (-5 : ℝ) 5, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
    x = ⟨(graphCurve (g i) (k i) t).proj, a • curveVelocity (graphCurve (g i) (k i)) univ t,
      b • (graphCurve (g i) (k i) t).2 + c • curveVelocity (graphCurve (g i) (k i)) univ t⟩}

/-- The framed points of the web of two edges are the images of their framed points. -/
theorem frames_planeWeb {g k : Fin 2 → ℝ → ℝ} (h : IsEdgePair g k) :
    (planeWeb h).frames =
      tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' pairFrames g k := by
  show (⋃ i : Fin 0, _) ∪ (⋃ i : Fin 2, framedPoints (planeEdge (g i) (k i)) (Icc 0 1)) = _
  rw [iUnion_of_empty, empty_union]
  simp only [fun i => framedPoints_planeEdge (h.smooth i).1 (h.smooth i).2]
  rw [← image_iUnion]
  congr 1
  ext x
  simp [pairFrames]

/-- Near a time where two functions agree, the framed graph curves have the same framed points. -/
theorem graphPoint_eq {g k g' k' : ℝ → ℝ} {t : ℝ} (hg : g =ᶠ[𝓝 t] g') (hk : k =ᶠ[𝓝 t] k')
    (a b c : ℝ) :
    (⟨(graphCurve g k t).proj, a • curveVelocity (graphCurve g k) univ t,
        b • (graphCurve g k t).2 + c • curveVelocity (graphCurve g k) univ t⟩ :
      TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
      ⟨(graphCurve g' k' t).proj, a • curveVelocity (graphCurve g' k') univ t,
        b • (graphCurve g' k' t).2 + c • curveVelocity (graphCurve g' k') univ t⟩ := by
  have hp : (fun u => (graphCurve g k u).proj) =ᶠ[𝓝 t] fun u => (graphCurve g' k' u).proj := by
    filter_upwards [hg, hk] with u hu hu'
    simp only [graphCurve, spaceCurve, hu, hu']
  have hv : @Eq (EuclideanSpace ℝ (Fin 3)) (curveVelocity (graphCurve g k) univ t)
      (curveVelocity (graphCurve g' k') univ t) := by
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun u => (graphCurve g k u).proj) univ t (1 : ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun u => (graphCurve g' k' u).proj) univ t (1 : ℝ)
    rw [mfderivWithin_univ, mfderivWithin_univ]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (hp.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3))
  exact tangentPair_ext hp.eq_of_nhds (congrArg (a • ·) hv)
    (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => b • x + c • y) rfl hv)

/-- The picture with the strands of the pair. -/
def strandPair (b h : ℝ) : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  strand (1 / 2) b h ∪ strand (-1 / 2) (-b) (-h)

/-- Inside the standard ball the edges of a pair are the strands. -/
theorem pairFrames_inter (b h : ℝ) :
    pairFrames (pairY b) (pairZ h) ∩ pairsOver standardBall =
      strandPair b h ∩ pairsOver standardBall := by
  have key : ∀ (i : Fin 2) {t : ℝ}, |t| ≤ 3 → ∀ α β γ : ℝ,
      (⟨(graphCurve (pairY b i) (pairZ h i) t).proj,
          α • curveVelocity (graphCurve (pairY b i) (pairZ h i)) univ t,
          β • (graphCurve (pairY b i) (pairZ h i) t).2 +
            γ • curveVelocity (graphCurve (pairY b i) (pairZ h i)) univ t⟩ :
        TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
      (let a : ℝ := ![1 / 2, -1 / 2] i
       let b' : ℝ := ![b, -b] i
       let F := graphCurve (fun t => a + (b' - a) * smoothTransition ((t + 1) / 2))
        (pairZ h i)
       ⟨(F t).proj, α • curveVelocity F univ t,
          β • (F t).2 + γ • curveVelocity F univ t⟩) := fun i t ht α β γ => by
    refine graphPoint_eq ?_ (EventuallyEq.refl _ _) α β γ
    have hn : ∀ᶠ u in 𝓝 t, |u| ≤ 4 := by
      refine (continuous_abs.continuousAt.eventually_lt continuousAt_const
        (show |t| < 4 by linarith)).mono fun u hu => hu.le
    filter_upwards [hn] with u hu
    fin_cases i <;> simp [pairY, closedStrand_of_abs_le _ _ hu]
  have hball : ∀ {F : ℝ → ℝ} {G : ℝ → ℝ} {t : ℝ}, (graphCurve F G t).proj ∈ standardBall →
      |t| ≤ 3 := fun {F G t} hx => by
    simpa [graphCurve, spaceCurve] using hx 0
  ext x
  refine ⟨fun ⟨⟨i, t, _, α, β, γ, hα, hβ, hx⟩, hB⟩ => ⟨?_, hB⟩, fun ⟨hx, hB⟩ => ⟨?_, hB⟩⟩
  · subst hx
    rw [key i (hball hB)]
    fin_cases i
    · exact Or.inl ⟨t, trivial, α, β, γ, hα, hβ, rfl⟩
    · exact Or.inr ⟨t, trivial, α, β, γ, hα, hβ, rfl⟩
  · rcases hx with ⟨t, -, α, β, γ, hα, hβ, hx⟩ | ⟨t, -, α, β, γ, hα, hβ, hx⟩ <;> subst hx
    · have ht : |t| ≤ 3 := hball (F := fun t => 1 / 2 + (b - 1 / 2) *
        smoothTransition ((t + 1) / 2)) (G := fun t => h * hill t) hB
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      exact ⟨0, t, ⟨by linarith, by linarith⟩, α, β, γ, hα, hβ, (key 0 ht α β γ).symm⟩
    · have ht : |t| ≤ 3 := hball (F := fun t => -1 / 2 + (-b - -1 / 2) *
        smoothTransition ((t + 1) / 2)) (G := fun t => -h * hill t) hB
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      exact ⟨1, t, ⟨by linarith, by linarith⟩, α, β, γ, hα, hβ, (key 1 ht α β γ).symm⟩

/-- A point of a pair over a time outside the middle interval is a point of every pair. -/
theorem exists_same_point {b b' h h' : ℝ} (hb : b = 1 / 2 ∨ b = -1 / 2)
    (hb' : b' = 1 / 2 ∨ b' = -1 / 2) (i : Fin 2) {t : ℝ} (ht : 1 < |t|) :
    ∃ j : Fin 2, pairY b i =ᶠ[𝓝 t] pairY b' j ∧ pairZ h i =ᶠ[𝓝 t] pairZ h' j := by
  rcases lt_abs.1 ht with ht | ht
  · have hn : ∀ᶠ u in 𝓝 t, 1 ≤ u := (eventually_gt_nhds ht).mono fun u hu => hu.le
    have hz : ∀ j, pairZ h i =ᶠ[𝓝 t] pairZ h' j := fun j => hn.mono fun u hu => by
      rw [pairZ_eq_zero h i (le_abs.2 (.inl hu)), pairZ_eq_zero h' j (le_abs.2 (.inl hu))]
    refine ⟨if b = b' then i else 1 - i, hn.mono fun u hu => ?_, hz _⟩
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> fin_cases i <;>
      norm_num [pairY, closedStrand_of_ge _ _ hu]
  · have hn : ∀ᶠ u in 𝓝 t, u ≤ -1 :=
      (eventually_lt_nhds (show t < -1 by linarith)).mono fun u hu => hu.le
    refine ⟨i, hn.mono fun u hu => ?_, hn.mono fun u hu => ?_⟩
    · fin_cases i <;> simp [pairY, closedStrand_of_le _ _ hu]
    · rw [pairZ_eq_zero h i (le_abs.2 (.inr (by linarith))),
        pairZ_eq_zero h' i (le_abs.2 (.inr (by linarith)))]

/-- Outside the standard ball all the pairs have the same points. -/
theorem pairFrames_sdiff {b b' h h' : ℝ} (hb : b = 1 / 2 ∨ b = -1 / 2)
    (hb' : b' = 1 / 2 ∨ b' = -1 / 2) (hh : |h| ≤ 1) :
    pairFrames (pairY b) (pairZ h) \ pairsOver standardBall ⊆
      pairFrames (pairY b') (pairZ h') \ pairsOver standardBall := by
  rintro x ⟨⟨i, t, ht, α, β, γ, hα, hβ, hx⟩, hB⟩
  subst hx
  have ht' : 1 < |t| := by
    by_contra hle
    have hle' : |t| ≤ 1 := not_lt.1 hle
    refine hB fun l => ?_
    have h4 : |t| ≤ 4 := by linarith
    have h1 := smoothTransition.nonneg ((t + 1) / 2)
    have h2 := smoothTransition.le_one ((t + 1) / 2)
    have h3 : 0 ≤ hill t ∧ hill t ≤ 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have h5 : |h| * |hill t| ≤ 1 :=
      mul_le_one₀ hh (abs_nonneg _) (abs_le.2 ⟨by linarith [h3.1], h3.2⟩)
    rw [abs_le] at hh hle'
    show |(!₂[t, pairY b i t, pairZ h i t] : EuclideanSpace ℝ (Fin 3)) l| ≤ 3
    rcases hb with rfl | rfl <;> fin_cases i <;> fin_cases l <;>
      simp [pairY, pairZ, closedStrand_of_abs_le _ _ h4, abs_le]
    all_goals (try constructor) <;> nlinarith
  obtain ⟨j, hj, hj'⟩ := exists_same_point (h := h) (h' := h') hb hb' i ht'
  rw [graphPoint_eq hj hj']
  refine ⟨⟨j, t, ht, α, β, γ, hα, hβ, rfl⟩, fun hB' => hB ?_⟩
  rw [graphPoint_eq hj hj']
  exact hB'

/-- The vertices of such a web are the source and the sink. -/
theorem vertices_planeWeb {g k : Fin 2 → ℝ → ℝ} (h : IsEdgePair g k) :
    (planeWeb h).vertices = {planeSplit !₂[-5, 0, 0], planeSplit !₂[5, 0, 0]} := by
  have e : ∀ i b, (endFrame (fun i => planeEdge (g i) (k i)) (i, b)).proj =
      planeSplit !₂[bif b then 5 else -5, 0, 0] := fun i b => by
    show (planeEdge (g i) (k i) (endTime b)).proj = _
    obtain ⟨a1, a2, a3, a4⟩ := h.ends i
    rw [planeEdge_proj]
    cases b <;> simp [endTime, affineTime, a1, a2, a3, a4]
  ext p
  constructor
  · rintro ⟨-, ⟨i, b⟩, rfl⟩
    rw [e]
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨BoundarylessManifold.isInteriorPoint, (0, false), e 0 false⟩
    · exact ⟨BoundarylessManifold.isInteriorPoint, (0, true), e 0 true⟩

/-- Such a web has no end points. -/
theorem states_planeWeb {g k : Fin 2 → ℝ → ℝ} (h : IsEdgePair g k) (l : Fin 2) :
    (planeWeb h).states l = ∅ :=
  eq_empty_iff_forall_notMem.2 fun p ⟨hp, _⟩ => by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp

/-- The positive crossing, the negative one and the parallel strands, closed up. -/
def crossingWebs : Fin 3 → FramedWeb (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 2 :=
  ![planeWeb (isEdgePair_pair (b := -1 / 2) (h := 1) (Or.inr ⟨rfl, one_ne_zero⟩)),
    planeWeb (isEdgePair_pair (b := -1 / 2) (h := -1) (Or.inr ⟨rfl, by norm_num⟩)),
    planeWeb (isEdgePair_pair (b := 1 / 2) (h := 0) (Or.inl rfl))]

/-- The pictures of the crossings and of the parallel strands are pairs of strands. -/
theorem crossingPictures_eq :
    crossing 1 = strandPair (-1 / 2) 1 ∧ crossing (-1) = strandPair (-1 / 2) (-1) ∧
      parallel = strandPair (1 / 2) 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [crossing, parallel, strandPair] <;> norm_num

/-- The splitting carries the framed points inside and outside the standard ball to those inside
and outside its image. -/
theorem image_planeSplit_inter_sdiff
    (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' A ∩
        pairsOver (planeSplit '' standardBall) =
      tangentPairMap planeSplit '' (A ∩ pairsOver standardBall) ∧
    tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit '' A \
        pairsOver (planeSplit '' standardBall) =
      tangentPairMap planeSplit '' (A \ pairsOver standardBall) := by
  have hiff : ∀ x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit x ∈
        pairsOver (planeSplit '' standardBall) ↔ x ∈ pairsOver standardBall := fun x =>
    injective_splitEuclidean.mem_set_image
  constructor <;> ext y <;> constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, (hiff x).1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hB⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hiff x).2 hB⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, fun h => hy ((hiff x).2 h)⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hB⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, fun h => hB ((hiff x).1 h)⟩

/-- A pair of edges: its picture in the ball and what lies outside. -/
theorem planeWeb_picture {b h : ℝ} (hp : IsEdgePair (pairY b) (pairZ h))
    (hb : b = 1 / 2 ∨ b = -1 / 2) (hh : |h| ≤ 1) :
    (planeWeb hp).frames ∩ pairsOver (planeSplit '' standardBall) =
        tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit ''
          (strandPair b h ∩ pairsOver standardBall) ∧
      (planeWeb hp).vertices ∩ planeSplit '' standardBall = ∅ ∧
      ∀ {b' h' : ℝ} (hp' : IsEdgePair (pairY b') (pairZ h')),
        (b' = 1 / 2 ∨ b' = -1 / 2) → |h'| ≤ 1 →
        (planeWeb hp).frames \ pairsOver (planeSplit '' standardBall) =
          (planeWeb hp').frames \ pairsOver (planeSplit '' standardBall) := by
  have hpre := image_planeSplit_inter_sdiff
  refine ⟨?_, ?_, fun hp' hb' hh' => ?_⟩
  · rw [frames_planeWeb, (hpre _).1, pairFrames_inter]
  · rw [vertices_planeWeb]
    refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, x, hx, hxp⟩ => ?_
    rcases hp with rfl | rfl <;>
      · have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (injective_splitEuclidean hxp)
        have := abs_le.1 (hx 0)
        simp_all
        norm_num at this
  · rw [frames_planeWeb, frames_planeWeb, (hpre _).2, (hpre _).2,
      subset_antisymm (pairFrames_sdiff hb hb' hh) (pairFrames_sdiff hb' hb hh')]

/-- The three webs of a crossing relation are different. -/
theorem crossingWebs_ne :
    crossingWebs 0 ≠ crossingWebs 1 ∧ crossingWebs 0 ≠ crossingWebs 2 ∧
      crossingWebs 1 ≠ crossingWebs 2 := by
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc zero_le_one smoothTransition.continuous.continuousOn
    (show (1 / 4 : ℝ) ∈ Icc (smoothTransition 0) (smoothTransition 1) by
      norm_num [smoothTransition.zero, smoothTransition.one])
  have hu0 : 0 < u := by
    by_contra hle
    rw [smoothTransition.zero_of_nonpos (not_lt.1 hle)] at hu'
    norm_num at hu'
  have hu1 : u < 1 := by
    by_contra hle
    rw [smoothTransition.one_of_one_le (not_lt.1 hle)] at hu'
    norm_num at hu'
  have hhill : 0 < hill (2 * u - 1) := smoothTransition.pos_of_pos (by nlinarith)
  have h4 : |2 * u - 1| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hy : pairY (-1 / 2) 0 (2 * u - 1) = 1 / 4 ∧ pairY (-1 / 2) 1 (2 * u - 1) = -1 / 4 := by
    simp only [pairY, Matrix.cons_val_zero, Matrix.cons_val_one, closedStrand_of_abs_le _ _ h4,
      show (2 * u - 1 + 1) / 2 = u by ring, hu']
    norm_num
  have hne : ∀ {b b' h h' : ℝ} (hp : IsEdgePair (pairY b) (pairZ h))
      (hp' : IsEdgePair (pairY b') (pairZ h')),
      (∀ j, pairY b' j (2 * u - 1) = pairY b 0 (2 * u - 1) →
        pairZ h' j (2 * u - 1) ≠ pairZ h 0 (2 * u - 1)) → planeWeb hp ≠ planeWeb hp' := by
    intro b b' h h' hp hp' hno he
    obtain ⟨X, hX, hX1⟩ : ∃ X ∈ pairFrames (pairY b) (pairZ h),
        X.1 = (graphCurve (pairY b 0) (pairZ h 0) (2 * u - 1)).proj :=
      ⟨_, ⟨0, 2 * u - 1, ⟨by linarith, by linarith⟩, 1, 1, 0, one_pos, one_pos, rfl⟩, rfl⟩
    have hmem : tangentPairMap (J' := (𝓡 2).prod 𝓘(ℝ, ℝ)) planeSplit X ∈ (planeWeb hp).frames := by
      rw [frames_planeWeb]
      exact mem_image_of_mem _ hX
    rw [he, frames_planeWeb] at hmem
    obtain ⟨y, ⟨j, t, -, a, c, d, -, -, rfl⟩, hy⟩ := hmem
    have e := (injective_splitEuclidean (congrArg Sigma.fst hy)).trans hX1
    have e0 : t = 2 * u - 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    subst e0
    exact hno j (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e)
      (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e)
  have hP := isEdgePair_pair (b := -1 / 2) (h := 1) (Or.inr ⟨rfl, one_ne_zero⟩)
  have hN := isEdgePair_pair (b := -1 / 2) (h := -1) (Or.inr ⟨rfl, by norm_num⟩)
  have h0 := isEdgePair_pair (b := 1 / 2) (h := 0) (Or.inl rfl)
  refine ⟨hne hP hN fun j e1 e2 => ?_, hne hP h0 fun j e1 e2 => ?_, hne hN h0 fun j e1 e2 => ?_⟩
  · obtain ⟨ya, yb⟩ := hy
    fin_cases j <;> simp [pairZ] at e1 e2 <;> linarith
  · fin_cases j <;> simp [pairZ] at e2 <;> linarith
  · fin_cases j <;> simp [pairZ] at e2 <;> linarith

end Skein.WebPicture

end
