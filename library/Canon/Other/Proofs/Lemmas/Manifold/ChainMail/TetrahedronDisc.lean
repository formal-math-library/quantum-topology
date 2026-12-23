import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.OrientationBridge
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The open tetrahedron of an oriented triangulation

The logarithms of the ratios of the weights to the first one make the open tetrahedron a disc. In
an oriented triangulation this disc preserves the orientation of the manifold when the sign of the
tetrahedron is `1` and reverses it when the sign is `-1`.

## Main definitions

* `ChainMail.logRatio`, `ChainMail.expPoint`: the coordinates of inner weights and their inverse.

## Main results

* `isTopologicallyOrientationPreserving_or_neg`: an open embedding of space preserves or reverses
  orientation;
* `ChainMail.isTopologicallyOrientationPreserving_tetrahedron`.
-/

noncomputable section

open Module Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An open embedding of space in a connected oriented
three-manifold preserves orientation or reverses it. -/
theorem isTopologicallyOrientationPreserving_or_neg
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
    [ConnectedSpace M] (o : ManifoldOrientation (𝓡 3) M) {p : E → M} (hp : IsOpenEmbedding p) :
    IsTopologicallyOrientationPreserving (standardOrientation 3) o p ∨
      IsTopologicallyOrientationPreserving (-standardOrientation 3) o p := by
  obtain ⟨R, hR, -⟩ :=
    exists_isometry_preserving_and_reversing Smoothing.handleStraightens_zero o hp
  have hl := (R true).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph (0 : E)
  have key : ∀ o' : ManifoldOrientation (𝓡 3) E,
      PreservesOrientationAt (standardOrientation 3) o' (R true) 0 →
      IsTopologicallyOrientationPreserving o' o p := fun o' hR' ↦
    isTopologicallyOrientationPreserving_of_at hp.continuous hp.injective
      ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
        (R true).continuous.continuousOn (R true).injective.injOn isOpen_univ (mem_univ _)
        hp.continuous.continuousOn hp.injective.injOn
        (hR'.isTopologicallyOrientationPreservingAt (R true).continuous
          (hl.mdifferentiableAt (by simp)) (bijective_differential hl (by simp)))).1 (hR.at 0))
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := standardOrientation 3)
    (bijective_differential hl (by simp)) with hR' | hR'
  · exact Or.inl (key _ hR')
  · exact Or.inr (key _ hR')

namespace ChainMail

/-- The logarithms of the ratios of four weights to the first one. -/
def logRatio (w : Fin 4 → ℝ) : E :=
  WithLp.toLp 2 fun j ↦ Real.log (w j.succ) - Real.log (w 0)

theorem logRatio_apply (w : Fin 4 → ℝ) (j : Fin 3) :
    logRatio w j = Real.log (w j.succ) - Real.log (w 0) :=
  rfl

/-- The inner point of the standard tetrahedron with given logarithmic ratios. -/
def expPoint (z : E) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i ↦ Real.exp ((Fin.cons 0 fun j ↦ z j : Fin 4 → ℝ) i) /
      ∑ k, Real.exp ((Fin.cons 0 fun j ↦ z j : Fin 4 → ℝ) k),
    fun i ↦ by positivity,
    by rw [← Finset.sum_div, div_self]; exact ne_of_gt (by positivity)⟩

theorem continuous_expPoint : Continuous expPoint := by
  have hu : Continuous fun z : E ↦ (Fin.cons 0 fun j ↦ z j : Fin 4 → ℝ) :=
    continuous_pi fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using continuous_const
      | succ j => simpa using PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j
  refine (continuous_pi fun i ↦ Continuous.div ?_ ?_ fun z ↦ ne_of_gt (by positivity)).subtype_mk _
  · exact Real.continuous_exp.comp ((continuous_apply i).comp hu)
  · exact continuous_finsetSum _ fun k _ ↦ Real.continuous_exp.comp ((continuous_apply k).comp hu)

theorem logRatio_expPoint (z : E) : logRatio (expPoint z) = z := by
  have hs : (∑ k, Real.exp ((Fin.cons 0 fun j ↦ z j : Fin 4 → ℝ) k)) ≠ 0 :=
    ne_of_gt (by positivity)
  ext j
  show Real.log (_ / _) - Real.log (_ / _) = _
  rw [Real.log_div (Real.exp_ne_zero _) hs, Real.log_div (Real.exp_ne_zero _) hs, Real.log_exp,
    Real.log_exp]
  simp

theorem expPoint_logRatio {w : stdSimplex ℝ (Fin 4)} (hw : ∀ i, 0 < w i) :
    expPoint (logRatio w) = w := by
  have h : ∀ i, Real.exp ((Fin.cons 0 fun j ↦ logRatio w j : Fin 4 → ℝ) i) = w i / w 0 := fun i ↦ by
    cases i using Fin.cases with
    | zero => simp [(hw 0).ne']
    | succ j => simp [logRatio_apply, Real.exp_sub, Real.exp_log (hw _)]
  refine Subtype.ext (funext fun i ↦ ?_)
  show _ / _ = w i
  simp only [h, ← Finset.sum_div, stdSimplex.sum_eq_one]
  field_simp [(hw 0).ne']

theorem injective_expPoint : Injective expPoint := fun a b h ↦ by
  rw [← logRatio_expPoint a, h, logRatio_expPoint]

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M] {o : ManifoldOrientation (𝓡 3) M} {h : Space T ≃ₜ M}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] in
/-- The open tetrahedron is an open disc of the manifold. -/
theorem isOpenEmbedding_tetrahedron (t : T.Simplex 3) :
    IsOpenEmbedding fun z ↦ h (t.toRealization (expPoint z)) := by
  have hc : Continuous fun z ↦ h (t.toRealization (expPoint z)) :=
    h.continuous.comp (t.toRealization.continuous.comp continuous_expPoint)
  have hi : Injective fun z ↦ h (t.toRealization (expPoint z)) := fun a b e ↦
    injective_expPoint (Subtype.ext (funext fun k ↦ by
      have e' := congrArg (fun x : Space T ↦ x.1 (t.1 k)) (h.injective e)
      simp only [OrderedSimplicialComplex.Simplex.toRealization_apply] at e'
      exact e'))
  exact .of_continuous_injective_isOpenMap hc hi (isOpenMap_of_injective_interior
    (n := 3) (fun x ↦ by rw [manifoldInterior_eq_univ_of_chartedSpace]; trivial)
    (fun x ↦ by rw [manifoldInterior_eq_univ_of_chartedSpace]; trivial) hc hi)

/-- The shrunk standard tetrahedron in logarithmic coordinates. -/
def shrunkSimplex : SingularSimplex E 3 :=
  ⟨fun u ↦ logRatio (shrinkPoint u), by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ Continuous.sub ?_ ?_) <;>
      exact Continuous.log ((continuous_apply _).comp (continuous_subtype_val.comp
        continuous_shrinkPoint)) fun u ↦ ne_of_gt (by
          show (0 : ℝ) < 1 / 6 + _
          have := u.2.1
          linarith [this j.succ, this 0])⟩

theorem expPoint_shrunkSimplex (u : stdSimplex ℝ (Fin 4)) :
    expPoint (shrunkSimplex u) = shrinkPoint u :=
  expPoint_logRatio fun i ↦ by
    show (0 : ℝ) < 1 / 6 + _
    linarith [u.2.1 i]

theorem shrunkSimplex_barycentre : shrunkSimplex SimplexSphere.barycentre = 0 := by
  ext j
  show logRatio ⇑(shrinkPoint SimplexSphere.barycentre) j = (0 : ℝ)
  rw [shrinkPoint_barycentre, logRatio_apply, SimplexSphere.barycentre_apply,
    SimplexSphere.barycentre_apply, sub_self]

/-- The shrunk standard tetrahedron has the standard class at its centre. -/
theorem hasLocalOrientationClass_shrunkSimplex :
    HasLocalOrientationClass (n := 3) (standardOrientation 3) (0 : E)
      (SingularSimplex.toChain shrunkSimplex) := by
  let v : Fin 4 → E := Fin.cons 0 fun k ↦ EuclideanSpace.single k 1
  let a : E → Fin 4 → ℝ := fun x ↦ Fin.cons (1 / 6 + (1 - ∑ k, x k) / 3) fun k ↦ 1 / 6 + x k / 3
  let F : C(E, E) := ⟨fun x ↦ logRatio fun i ↦ max (1 / 12) (a x i), by
    have ha : Continuous a := continuous_pi fun i ↦ by
      cases i using Fin.cases with
      | zero => simp only [a, Fin.cons_zero]; fun_prop
      | succ j => simp only [a, Fin.cons_succ]; fun_prop
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ Continuous.sub
      (Continuous.log (continuous_const.max ((continuous_apply _).comp ha)) fun x ↦
        ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 12).trans_le (le_max_left _ _)))
      (Continuous.log (continuous_const.max ((continuous_apply _).comp ha)) fun x ↦
        ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 12).trans_le (le_max_left _ _))))⟩
  have hcoord : ∀ (s : stdSimplex ℝ (Fin 4)) (k : Fin 3), straightSimplex v s k = s k.succ := by
    intro s k
    rw [straightSimplex_apply, Fin.sum_univ_succ (n := 3)]
    simp [v, Pi.single_apply]
  have ha₁ : ∀ s : stdSimplex ℝ (Fin 4), a (straightSimplex v s) = shrinkPoint s := fun s ↦ by
    funext i
    cases i using Fin.cases with
    | zero =>
      have h1 := stdSimplex.sum_eq_one s
      rw [Fin.sum_univ_succ] at h1
      show 1 / 6 + (1 - ∑ k, straightSimplex v s k) / 3 = 1 / 6 + s 0 / 3
      simp only [hcoord]
      linarith
    | succ j =>
      show 1 / 6 + straightSimplex v s j / 3 = 1 / 6 + s j.succ / 3
      rw [hcoord]
  have hmax : ∀ x ∈ cornerSimplex 3, ∀ i, max (1 / 12) (a x i) = a x i ∧ 0 < a x i := by
    intro x hx i
    have : 1 / 6 ≤ a x i := by
      cases i using Fin.cases with
      | zero => simp only [a, Fin.cons_zero]; linarith [hx.2]
      | succ j => simp only [a, Fin.cons_succ]; linarith [hx.1 j]
    exact ⟨max_eq_right (by linarith), by linarith⟩
  have hv : ∀ k, v k ∈ cornerSimplex 3 := fun k ↦ by
    cases k using Fin.cases with
    | zero => exact ⟨fun i ↦ by simp [v], by simp [v]⟩
    | succ j =>
      exact ⟨fun i ↦ by simp only [v, Fin.cons_succ, PiLp.single_apply]; split_ifs <;> simp,
        by simp [v]⟩
  have hF : F.comp (straightSimplex v) = shrunkSimplex := ContinuousMap.ext fun s ↦ by
    show logRatio (fun i ↦ max (1 / 12) (a (straightSimplex v s) i)) = logRatio ⇑(shrinkPoint s)
    congr 1
    funext i
    rw [(hmax _ (straightSimplex_mem convex_cornerSimplex hv s) i).1, ha₁]
  set p := straightSimplex v SimplexSphere.barycentre with hp
  have hpi : ∀ k, p k = 1 / 4 := fun k ↦ by
    rw [hp, hcoord, SimplexSphere.barycentre_apply]; norm_num
  have hFp : F p = 0 := by
    show (F.comp (straightSimplex v)) SimplexSphere.barycentre = 0
    rw [hF, shrunkSimplex_barycentre]
  have huniq : ∀ x ∈ convexHull ℝ (range v), F x = 0 → x = p := by
    intro x hx hx0
    have hxD := convexHull_min (range_subset_iff.2 hv) convex_cornerSimplex hx
    have hlog : ∀ j : Fin 3, a x j.succ = a x 0 := fun j ↦ by
      have e := congrArg (fun z : E ↦ z j) hx0
      change logRatio (fun i ↦ max (1 / 12) (a x i)) j = (0 : ℝ) at e
      rw [logRatio_apply, (hmax x hxD _).1, (hmax x hxD _).1, sub_eq_zero] at e
      exact Real.log_injOn_pos (hmax x hxD _).2 (hmax x hxD _).2 e
    ext j
    have h0 := hlog 0
    have h1 := hlog 1
    have h2 := hlog 2
    simp only [a, Fin.cons_succ, Fin.cons_zero, Fin.sum_univ_three] at h0 h1 h2
    rw [hpi]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  -- the derivative at the centre
  let D : E →L[ℝ] E := (4 / 3 : ℝ) • (ContinuousLinearMap.id ℝ E +
    (EuclideanSpace.proj 0 + EuclideanSpace.proj 1 + EuclideanSpace.proj 2 : E →L[ℝ] ℝ).smulRight
      (WithLp.toLp 2 fun _ : Fin 3 ↦ (1 : ℝ)))
  have hDapp : ∀ x j, D x j = 4 / 3 * (x j + (x 0 + x 1 + x 2)) := fun x j ↦ by
    simp [D]
    ring
  have hDinj : Injective D := fun x y hxy ↦ by
    have h := fun j ↦ congrArg (fun z : E ↦ z j) hxy
    simp only [hDapp] at h
    ext j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [h 0, h 1, h 2]
  let L := (LinearEquiv.ofInjectiveEndo D.toLinearMap hDinj).toContinuousLinearEquiv
  have hd : HasFDerivAt (extChartAt (𝓡 3) (0 : E) ∘ F) (L : E →L[ℝ] E) p := by
    have hL : (L : E →L[ℝ] E) = D := ContinuousLinearMap.ext fun x ↦ rfl
    rw [hL, show (extChartAt (𝓡 3) (0 : E) ∘ F) = F from funext fun x ↦ rfl]
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro j
    rw [hasFDerivWithinAt_univ]
    have hj : ∀ k : Fin 3, HasFDerivAt (fun x : E ↦ x k) (EuclideanSpace.proj (𝕜 := ℝ) k) p :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
    have e := ((((hj j).mul_const (1 / 3)).const_add (1 / 6)).log (by rw [hpi]; norm_num)).sub
      ((((((hj 0).add (hj 1)).add (hj 2)).const_sub 1).mul_const (1 / 3)).const_add (1 / 6) |>.log
        (by simp only [Pi.add_apply, hpi]; norm_num))
    refine (e.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext x
      simp [hDapp, hpi]
      ring
    · have hopen : IsOpen (interior (cornerSimplex 3)) := isOpen_interior
      filter_upwards [hopen.mem_nhds (mem_interior_cornerSimplex_iff.2
        ⟨fun k ↦ by rw [hpi]; norm_num, by simp only [hpi]; norm_num⟩)] with x hx
      show logRatio (fun i ↦ max (1 / 12) (a x i)) j = _
      rw [logRatio_apply, (hmax x (interior_subset hx) _).1, (hmax x (interior_subset hx) _).1]
      simp [a, Fin.sum_univ_three, div_eq_mul_inv]
  have hpos : IsPositiveFrame ((standardOrientation 3).orient (0 : E))
      fun k ↦ L (simplexEdges v (Fin.cast finrank_euclideanSpace_fin k)) := by
    show IsPositiveFrame (euclideanOrientation 3) _
    rw [isPositiveFrame_euclidean_det]
    have hLapp : ∀ x, L x = D x := fun x ↦ rfl
    simp only [hLapp]
    simp [Matrix.det_fin_three, simplexEdges, v, hDapp]
    norm_num
  rw [← hF]
  exact hasLocalOrientationClass_comp_straightSimplex (fun k ↦ by
    rw [SimplexSphere.barycentre_apply]; positivity) rfl hFp huniq hd hpos

/-- In an oriented triangulation the open tetrahedron, in logarithmic coordinates, preserves the
orientation when its sign is `1` and reverses it when its sign is `-1`. -/
theorem isTopologicallyOrientationPreserving_tetrahedron
    (hT : T.IsOrientedTriangulation h o) (t : T.Simplex 3) :
    (T.sign t = 1 → IsTopologicallyOrientationPreserving (standardOrientation 3) o
      fun z ↦ h (t.toRealization (expPoint z))) ∧
    (T.sign t = -1 → IsTopologicallyOrientationPreserving (-standardOrientation 3) o
      fun z ↦ h (t.toRealization (expPoint z))) := by
  set d := fun z ↦ h (t.toRealization (expPoint z)) with hd
  have hde := isOpenEmbedding_tetrahedron (h := h) t
  let f : C(E, M) := ⟨d, hde.continuous⟩
  have hσ : f.comp shrunkSimplex = ContinuousMap.comp ⟨h, h.continuous⟩ (tetSimplex t) :=
    ContinuousMap.ext fun u ↦ congrArg h (by
      show t.toRealization (expPoint (shrunkSimplex u)) = _
      rw [expPoint_shrunkSimplex]
      rfl)
  have hx : f 0 = h (tetSimplex t SimplexSphere.barycentre) := by
    rw [← shrunkSimplex_barycentre]
    exact congrArg (fun g : SingularSimplex M 3 ↦ g SimplexSphere.barycentre) hσ
  have hc := hasLocalOrientationClass_tetSimplex hT t
  rw [← hσ, ← pushChain_toChain, ← hx] at hc
  have hplus : IsTopologicallyOrientationPreserving (standardOrientation 3) o d →
      T.sign t = 1 := fun hd ↦ by
    refine (Int.units_eq_one_or (T.sign t)).resolve_right fun e ↦ ?_
    rw [e] at hc
    have hp := hasLocalOrientationClass_shrunkSimplex.pushChain_of_injective (f := f)
      hde.injective hd
    exact hp.not_neg (by simpa using hc.neg)
  have hminus : IsTopologicallyOrientationPreserving (-standardOrientation 3) o d →
      T.sign t = -1 := fun hd ↦ by
    refine (Int.units_eq_one_or (T.sign t)).resolve_left fun e ↦ ?_
    rw [e] at hc
    have hp := hasLocalOrientationClass_shrunkSimplex.neg.pushChain_of_injective (f := f)
      hde.injective hd
    rw [map_neg] at hp
    have := hp.neg
    rw [neg_neg] at this
    exact (show HasLocalOrientationClass (n := 3) o (f 0)
      (pushChain f 3 (SingularSimplex.toChain shrunkSimplex)) by simpa using hc).not_neg this
  rcases isTopologicallyOrientationPreserving_or_neg o hde with hd' | hd'
  · exact ⟨fun _ ↦ hd', fun e ↦ absurd ((hplus hd').symm.trans e) (by decide)⟩
  · exact ⟨fun e ↦ absurd (e.symm.trans (hminus hd')) (by decide), fun _ ↦ hd'⟩

end ChainMail

end Canon

end
