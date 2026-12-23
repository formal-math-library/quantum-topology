/-
The hidden faces of three or more vertices on the interval.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.FormLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Model

/-!
# Collapses of three or more points of the interval

Take an interaction whose coefficients do not depend on the point away from the right end, such as
the one with a triple edge.  Near an interior point its factors are then locally constant in the
coordinate, and a velocity along the fibre of a collapse tends to zero.  So the collapses of three
or more points contribute nothing.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexNeeded.eventually_interiorPoints`: the points of a collapse.
* `QuantisationTheory.BVBFV.TwoVertexNeeded.hiddenFaceIntegral_succ_eq_zero`: **no such face.**
-/

open Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexNeeded

open _root_.BVBFV Manifold IntervalForms IntervalModel IntervalPropagator

/-- The coordinate of a point. -/
abbrev coord (x : space.M) : ℝ := ((show unitInterval from x) : ℝ)

/-- At small scales the coordinates of the collapsing points and their velocities are affine. -/
theorem eventually_interiorPoints {j : ℕ} {p : space.M} (hp : (𝓡∂ (0 + 1)).IsInteriorPoint p)
    (ε : ℝ) (u : ConfigurationVector 0 j 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ v,
      coord (interiorPoints p ε t (0, u) v) = coord p + t * interiorRelative ε u v 0 ∧
      coord (interiorPoints p ε t (0, u) v) < 1 ∧
      (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 j 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 j 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints p ε t z v) (0, u)) = interiorPointDeriv t v := by
  obtain ⟨hp0, hp1⟩ := pos_and_lt_one_of_isInteriorPoint hp
  obtain ⟨δ, β, -, hone, hval⟩ := exists_chart_affine (show unitInterval from p)
  obtain ⟨rfl, rfl⟩ := hone hp1
  have hcentre : coord p = extChartAt (𝓡∂ (0 + 1)) p p 0 := by
    have h := hval _ (mem_extChartAt_target (show unitInterval from p))
    rw [(extChartAt (𝓡∂ 1) (show unitInterval from p)).left_inv (mem_extChartAt_source _),
      zero_add, one_mul] at h
    exact h
  have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, coord p + t * interiorRelative ε u v 0 < 1 := by
    refine eventually_all.2 fun v => ?_
    have hc : Continuous fun t : ℝ => coord p + t * interiorRelative ε u v 0 := by fun_prop
    exact (hc.tendsto' 0 (coord p) (by simp)).eventually_lt_const hp1
  filter_upwards [(eventually_interiorPosition hp ε u).filter_mono nhdsWithin_le_nhds,
    hlt.filter_mono nhdsWithin_le_nhds, eventually_mfderiv_interiorPoints hp ε u] with t ht hlt hd v
  have hv : coord (interiorPoints p ε t (0, u) v) = coord p + t * interiorRelative ε u v 0 := by
    have h := (hval _ (ht v).1).trans ((zero_add _).trans (one_mul _))
    rw [hcentre]
    simp only [interiorPoints, add_zero]
    exact h
  refine ⟨hv, hv ▸ hlt v, (hd v).trans (ContinuousLinearMap.ext fun z => ?_)⟩
  exact tangentCoordChange_left hp1 (show coord _ < 1 from hv ▸ hlt v) _

/-- The coefficients of the interaction with a triple edge away from the right end do not depend on
the point. -/
theorem coeffAt_congr (t : Option (Fin 2 × Fin 2)) {x y : space.M} (hx : coord x < 1)
    (hy : coord y < 1) : interaction.coeffAt t x = interaction.coeffAt t y := by
  rcases t with _ | z
  · rfl
  · refine congrArg (Sigma.mk 1) (ContinuousAlternatingMap.ext fun v => ?_)
    show pairSign z * dt (show unitInterval from x) v = pairSign z * dt (show unitInterval from y) v
    have e : ∀ (a : unitInterval) (u : Fin 1 → EuclideanSpace ℝ (Fin 1)), (a : ℝ) < 1 →
        dt a u = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) (u 0) := fun a u ha =>
      (dt_apply a u).trans (by rw [chartDirection, if_pos ha, one_mul])
    exact congrArg (pairSign z * ·) ((e _ v hx).trans (e _ v hy).symm)

/-- The propagator sees the order of two points alone. -/
theorem eta_congr {x y x' y' : space.M} (h : coord y < coord x ↔ coord y' < coord x') :
    (show (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) [⋀^Fin 0]→L[ℝ] ℝ
      from data.eta (x, y)) = data.eta (x', y') := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show stepAffine 0 0 0 (show unitInterval × unitInterval from (x, y)) =
    stepAffine 0 0 0 (show unitInterval × unitInterval from (x', y'))
  simp only [stepAffine, zero_mul, add_zero]
  exact ite_cond_congr (propext h)

variable {ι : Type} {V : Interaction 0 space.M ι}
  (hV : ∀ (t : V.Monomial) {x y : space.M}, coord x < 1 → coord y < 1 →
    V.coeffAt t x = V.coeffAt t y)

include hV

/-- The internal factors see the order of the points alone. -/
theorem internalFactors_congr {k : ℕ} {τ : Fin k → V.Monomial}
    (Q : HalfEdge V data τ ([] : List (data.variables ι).Point) →
      Option (HalfEdge V data τ ([] : List (data.variables ι).Point)))
    {x x' : Fin k → space.M}
    (y : Fin (boundaryCount data ([] : List (data.variables ι).Point)) → space.N)
    (hx : ∀ v, coord (x v) < 1) (hx' : ∀ v, coord (x' v) < 1)
    (horder : ∀ v w, coord (x w) < coord (x v) ↔ coord (x' w) < coord (x' v)) :
    internalFactors V data τ [] Q x y = internalFactors V data τ [] Q x' y := by
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (List.map_congr_left fun v _ => ?_)
    (List.map_congr_left fun b _ => b.elim0)) (List.filterMap_congr fun h _ => ?_)
  · rw [hV (τ v) (hx v) (hx' v)]
  · split
    · next h' _ _ _ =>
      rcases h with g | g
      swap
      · exact g.1.elim0
      rcases h' with g' | g'
      swap
      · exact g'.1.elim0
      have he := eta_congr (x := x g.1) (y := x g'.1) (x' := x' g.1) (y' := x' g'.1)
        (horder g.1 g'.1)
      let D := (HalfEdge.pointDeriv y (Sum.inl g : HalfEdge V data τ
        ([] : List (data.variables ι).Point))).prod (HalfEdge.pointDeriv y (Sum.inl g'))
      exact congrArg (fun a : (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1)))
        [⋀^Fin 0]→L[ℝ] ℝ =>
          (some ((⟨0, a.compContinuousLinearMap D⟩ : HomForm _), none) :
            Option (Factor 0 k _ ([] : List (data.variables ι).Point).length))) he
    · rfl

/-- The integrand of a collapse of three or more points tends to zero. -/
theorem limUnder_hiddenFaceIntegrand {j : ℕ}
    (τ'' : Fin (j + 1 + 2) → V.Monomial)
    (Q : HalfEdge V data τ'' ([] : List (data.variables ι).Point) →
      Option (HalfEdge V data τ'' ([] : List (data.variables ι).Point)))
    {p : space.M} (hp : (𝓡∂ (0 + 1)).IsInteriorPoint p) (ε : ℝ) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) (u : ConfigurationVector 0 (j + 1) 1) :
    limUnder (𝓝[>] (0 : ℝ)) (fun t => hiddenFaceIntegrand V data τ'' Q p ε v t u) =
      0 := by
  have hev := eventually_interiorPoints hp ε u
  obtain ⟨s, hs, hspos⟩ := (hev.and self_mem_nhdsWithin).exists
  set L := (internalFactors V data τ'' [] Q (interiorPoints p ε s (0, u))
    (fun b => b.elim0)).map Prod.fst
  set W : Fin (q + ((j + 1) * (0 + 1) + 1 * 0)) →
      EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 (j + 1) 1 :=
    Fin.append (fun i => (v i, 0)) fun i =>
      (0, match coordinateIndex 0 (j + 1) 1 i with
        | Sum.inl (w, a) => (Pi.single w (EuclideanSpace.single a 1), 0)
        | Sum.inr (w, a) => (0, Pi.single w (EuclideanSpace.single a 1)))
  let E : ℝ → (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 (j + 1) 1) →L[ℝ]
      ConfigurationVector 0 (j + 1 + 2) (boundaryCount data
        ([] : List (data.variables ι).Point)) := fun t =>
    (ContinuousLinearMap.pi fun w => interiorPointDeriv t w).prod 0
  refine (Tendsto.congr' (f₁ := fun t => wedgeForm _ L (E t ∘ W)) ?_ ?_).limUnder_eq
  · filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    refine Eq.symm ?_
    rw [hiddenFaceIntegrand, internalFactors_congr hV Q (fun b => b.elim0)
        (x' := interiorPoints p ε s (0, u))
      (fun w => (ht w).2.1) (fun w => (hs w).2.1) fun a b => ?_, wedgeForm_apply,
      ← wedgeValue_map_comp L (E t), List.map_map]
    · congr 1
      swap
      · refine congrArg (Fin.append _) (funext fun i => ?_)
        rcases coordinateIndex 0 (j + 1) 1 i with ⟨w, a⟩ | ⟨w, a⟩
        · rfl
        · exact a.elim0
      refine List.map_congr_left fun f _ => ?_
      have hD : (ContinuousLinearMap.pi fun w =>
          (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 (j + 1) 1) →L[ℝ]
              EuclideanSpace ℝ (Fin (0 + 1)) from
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 (j + 1) 1)
              (𝓡∂ (0 + 1)) (fun z => interiorPoints p ε t z w) (0, u))).prod 0 = E t :=
        congrArg (fun D => (ContinuousLinearMap.pi D).prod 0) (funext fun w => (ht w).2.2)
      exact congrArg (fun D => (⟨f.1.1, f.1.2.compContinuousLinearMap D⟩ : HomForm
        (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 (j + 1) 1))) hD
    · rw [(ht a).1, (ht b).1, (hs a).1, (hs b).1, add_lt_add_iff_left, add_lt_add_iff_left,
        mul_lt_mul_iff_right₀ (show (0 : ℝ) < t from htpos),
        mul_lt_mul_iff_right₀ (show (0 : ℝ) < s from hspos)]
  · have hpos : 0 < (j + 1) * (0 + 1) + 1 * 0 := by simp
    have hzero : E 0 (W (Fin.natAdd q ⟨0, hpos⟩)) = 0 := by
      simp only [W, Fin.append_right]
      ext w <;> simp [E, interiorPointDeriv]
    have hc : Continuous fun t : ℝ => E t ∘ W := by
      refine continuous_pi fun i => ?_
      show Continuous fun t : ℝ =>
        ((fun w => (W i).1 + t • interiorRelativeDeriv w (W i).2, (0 : _)) :
          ConfigurationVector 0 (j + 1 + 2) (boundaryCount data
            ([] : List (data.variables ι).Point)))
      fun_prop
    refine (((wedgeForm _ L).cont.comp hc).tendsto' 0 0 ?_).mono_left nhdsWithin_le_nhds
    exact (wedgeForm _ L).map_coord_zero _ hzero

/-- **The collapses of three or more points contribute nothing.** -/
theorem hiddenFaceIntegral_succ_eq_zero {j q : ℕ} (τ : Fin (j + 1 + 2) → V.Monomial)
    (Q : HalfEdge V data τ ([] : List (data.variables ι).Point) →
      Option (HalfEdge V data τ ([] : List (data.variables ι).Point)))
    {x : space.M} (hx : (𝓡∂ (0 + 1)).IsInteriorPoint x)
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceIntegral V data τ Q x v = 0 := by
  simp only [hiddenFaceIntegral, limUnder_hiddenFaceIntegrand hV τ Q hx,
    MeasureTheory.integral_zero, sub_self]

end QuantisationTheory.BVBFV.TwoVertexNeeded

end
