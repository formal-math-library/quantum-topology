/-
The faces of the graphs with a triple edge where the two vertices meet.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.PointIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Product

/-!
# The face where the two vertices meet

Where the two vertices of one of the graphs meet in the interior, the product of the three steps
is one on one side and zero on the other, so a form is left: for the two orders with opposite
signs.  Its integral against the fields at the two ends is not zero.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexNeeded.interiorClusterFace_graph`: the form.
* `QuantisationTheory.BVBFV.TwoVertexNeeded.graphFaceValue_interior`: **its integral.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexNeeded

open _root_.BVBFV Manifold IntervalForms IntervalModel IntervalPropagator IntervalBoundary

/-- The stratum of the two vertices. -/
def pairStratum : InteriorStratum 2 :=
  ⟨Finset.univ, le_refl 2⟩

/-- There is no other stratum in the interior. -/
theorem eq_pairStratum (T : InteriorStratum 2) : T = pairStratum :=
  Subtype.ext (Finset.eq_univ_of_card T.1
    (le_antisymm (by simpa using T.1.card_le_univ) T.2))

/-- Its points in their order. -/
theorem points_pairStratum (i : Fin (0 + 2)) :
    pairStratum.points (Sum.inl i : Fin (pairStratum.1.card - 2 + 2) ⊕ _) = (i : Fin 2) := by
  refine (finSumEquivOfFinset_inl _ _ _).trans ?_
  exact (congrFun (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin 2))) (k := 2) rfl
    (f := id) (fun x => Finset.mem_univ _) strictMono_id) i).symm

/-- The relative positions of two points form a single point. -/
theorem setIntegral_interiorDomain (ε : ℝ) (hε : ε ≠ 0) (a : ℝ) :
    ∫ _ in interiorDomain (n := 0) (j := 0) ε, a = a := by
  have hdom : interiorDomain (n := 0) (j := 0) ε = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ?_
    have h : interiorRelative ε u 0 ≠ interiorRelative ε u 1 := fun e =>
      hε (congrArg (fun r : EuclideanSpace ℝ (Fin (0 + 1)) => r 0) e).symm
    intro i j e
    rcases (show ∀ i : Fin (0 + 2), i = 0 ∨ i = 1 by decide) i with rfl | rfl <;>
      rcases (show ∀ i : Fin (0 + 2), i = 0 ∨ i = 1 by decide) j with rfl | rfl <;>
      first | rfl | exact absurd e h | exact absurd e.symm h
  have hpoint : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h
    rw [h]
    simp [volume_pi]
  have huniv : (volume : Measure (ConfigurationVector 0 0 1)) Set.univ = 1 := by
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod, volume_pi,
      Measure.pi_univ, volume_pi, Measure.pi_univ]
    simp [hpoint]
  simp [hdom, Measure.real, huniv]

/-- The velocity of the point of collapse among the vectors of the outer configurations. -/
def centreVelocity (w : Fin ((0 + 1) * (0 + 1) + boundaryCount data ends * 0) →
    ConfigurationVector 0 (0 + 1) (boundaryCount data ends)) : ℝ :=
  (w ⟨0, Nat.one_pos⟩).1 0 0

/-- The difference of the two halves: `-1` when the vertex with coefficient `dt` comes second. -/
def sideSign : Bool → ℝ
  | true => -1
  | false => 1

/-- The velocity of a point of the cluster. -/
theorem interiorClusterDeriv_apply {σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2}
    (hσ : ∀ i : Fin (0 + 2), σ (Sum.inl i) = i) {p : space.M} {ε t : ℝ}
    {u : ConfigurationVector 0 0 1}
    (h : ∀ v : Fin (0 + 2), (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints p ε t z v) (0, u)) = interiorPointDeriv t v)
    (Z : ConfigurationVector 0 (0 + 1) (boundaryCount data ends) × ConfigurationVector 0 0 1)
    (v : Fin (0 + 2)) :
    (interiorClusterDeriv σ p ε t u Z).1 v = interiorPointDeriv t v (Z.1.1 0, Z.2) := by
  simp only [interiorClusterDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply]
  rw [show σ.symm v = Sum.inl v from (Equiv.symm_apply_eq _).2 (hσ v).symm]
  exact DFunLike.congr_fun (h v) (Z.1.1 0, Z.2)

/-- One half of the relative positions. -/
theorem integral_side (σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2)
    (hσ : ∀ i : Fin (0 + 2), σ (Sum.inl i) = i) (o : Bool) (z : Fin 2 × Fin 2)
    (x' : Fin (0 + 1) → space.M)
    (hint : (𝓡∂ (0 + 1)).IsInteriorPoint (x' 0)) (y : Fin (boundaryCount data ends) → space.N)
    (w : Fin ((0 + 1) * (0 + 1) + boundaryCount data ends * 0) →
      ConfigurationVector 0 (0 + 1) (boundaryCount data ends))
    (e : Fin (0 * (0 + 1) + 1 * 0) →
      ConfigurationVector 0 (0 + 1) (boundaryCount data ends) × ConfigurationVector 0 0 1)
    (ε : ℝ) (hε : ε ≠ 0) :
      (∫ u in interiorDomain (n := 0) (j := 0) ε, limUnder (𝓝[>] 0) fun t =>
        wedgeValue (valueList data (graphPointFactors (graph (choice o z)))
            (interiorClusterPoints σ x' ε t u) y)
          (interiorClusterDeriv (m := boundaryCount data ends) σ (x' 0) ε t u ∘
            Fin.append (fun i => (w i, 0)) e)) =
        endsValue y * (if z = (0, 0) ∧ (if o then ε < 0 else 0 < ε) then 1 else 0) *
          (pairSign z * centreVelocity w) := by
  obtain ⟨hp0, hp1⟩ := pos_and_lt_one_of_isInteriorPoint hint
  rw [setIntegral_congr_fun (g := fun _ => endsValue y *
    (if z = (0, 0) ∧ (if o then ε < 0 else 0 < ε) then 1 else 0) *
      (pairSign z * centreVelocity w)) ?_ fun u _ => ?_, setIntegral_interiorDomain ε hε]
  · exact (Set.toFinite _).measurableSet
  refine (Tendsto.congr' (EventuallyEq.symm ?_) tendsto_const_nhds).limUnder_eq
  filter_upwards [eventually_interiorPoints hint ε u, self_mem_nhdsWithin,
    (eventually_interiorPosition hint ε u).filter_mono nhdsWithin_le_nhds] with t ht htpos hpos
  set x : Fin 2 → space.M := interiorClusterPoints σ x' ε t u with hxdef
  have hpoint : ∀ i : Fin (0 + 2), x i = interiorPoints (x' 0) ε t (0, u) i := fun i => by
    show Sum.elim _ _ (σ.symm i) = _
    rw [show σ.symm i = Sum.inl i from
      (Equiv.symm_apply_eq _).2 (hσ i).symm]
    rfl
  have hx : ∀ v, 0 < coord (x v) ∧ coord (x v) < 1 := fun v => by
    rw [hpoint v]
    refine ⟨?_, (ht v).2.1⟩
    rw [(ht v).1]
    have hc := (hpos v).2
    have he : extChartAt (𝓡∂ (0 + 1)) (x' 0) (x' 0) 0 = coord (x' 0) := by
      obtain ⟨δ, β, -, hone, hval⟩ := exists_chart_affine (show unitInterval from x' 0)
      obtain ⟨rfl, rfl⟩ := hone hp1
      have h := hval _ (mem_extChartAt_target (show unitInterval from x' 0))
      rw [(extChartAt (𝓡∂ 1) (show unitInterval from x' 0)).left_inv (mem_extChartAt_source _)]
        at h
      exact (h.trans ((zero_add _).trans (one_mul _))).symm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he] at hc
    exact hc
  refine (wedgeValue_valueList o z x hx y _).trans ?_
  have hstep : stepValue o z x =
      if z = (0, 0) ∧ (if o then ε < 0 else 0 < ε) then 1 else 0 := by
    have h0 : interiorRelative ε u (0 : Fin (0 + 2)) 0 = 0 := rfl
    have h1 : interiorRelative ε u (1 : Fin (0 + 2)) 0 = ε := rfl
    have hc : ∀ v : Fin (0 + 2), coord (x v) = coord (x' 0) + t * interiorRelative ε u v 0 :=
      fun v => by rw [hpoint v]; exact (ht v).1
    have hlt0 : coord (x (1 : Fin (0 + 2))) < coord (x (0 : Fin (0 + 2))) ↔ ε < 0 := by
      rw [hc, hc, h0, h1, add_lt_add_iff_left,
        mul_lt_mul_iff_right₀ (show (0 : ℝ) < t from htpos)]
    have hlt1 : coord (x (0 : Fin (0 + 2))) < coord (x (1 : Fin (0 + 2))) ↔ 0 < ε := by
      rw [hc, hc, h0, h1, add_lt_add_iff_left,
        mul_lt_mul_iff_right₀ (show (0 : ℝ) < t from htpos)]
    unfold stepValue
    cases o
    · simp only [lengthVertex, constantVertex, Bool.false_eq_true, if_false, ite_and]
      exact if_congr Iff.rfl (if_congr hlt1 rfl rfl) rfl
    · simp only [lengthVertex, constantVertex, if_true, ite_and]
      exact if_congr Iff.rfl (if_congr hlt0 rfl rfl) rfl
  rw [hstep]
  refine congrArg (fun r : ℝ => endsValue y *
    (if z = (0, 0) ∧ (if o then ε < 0 else 0 < ε) then 1 else 0) * r) ?_
  refine (wedgeValue_covector (lengthFactor o z x) _).trans ?_
  show pairSign z * dt (show unitInterval from x (lengthVertex o)) _ = _
  refine congrArg (pairSign z * ·) ((dt_apply _ _).trans ?_)
  rw [chartDirection, if_pos (hx _).2, one_mul]
  show EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    ((interiorClusterDeriv σ (x' 0) ε t u _).1 (lengthVertex o)) = centreVelocity w
  rw [interiorClusterDeriv_apply hσ fun v => (ht v).2.2]
  simp [interiorPointDeriv, centreVelocity, Fin.append, Fin.addCases]

/-- **The form of the face.** -/
theorem interiorClusterFace_graph (σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2)
    (hσ : ∀ i : Fin (0 + 2), σ (Sum.inl i) = i) (o : Bool) (z : Fin 2 × Fin 2)
    (x' : Fin (0 + 1) → space.M)
    (hint : (𝓡∂ (0 + 1)).IsInteriorPoint (x' 0)) (y : Fin (boundaryCount data ends) → space.N)
    (w : Fin ((0 + 1) * (0 + 1) + boundaryCount data ends * 0) →
      ConfigurationVector 0 (0 + 1) (boundaryCount data ends)) :
    interiorClusterFace (m := boundaryCount data ends) σ space.orientation
        (valueList data (graphPointFactors (graph (choice o z)))) x' y w =
      (-1 : ℝ) ^ (0 * boundaryCount data ends + 1) *
        (((sortingSign (interiorClusterOrder (n := 0) (m := boundaryCount data ends)
          σ) : ℤˣ) : ℤ) : ℝ) *
        ((if z = (0, 0) then sideSign o else 0) * endsValue y * centreVelocity w) := by
  have hframe : Manifold.frameSign (space.orientation.toFun (x' 0))
      (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
        EuclideanSpace ℝ (Fin (0 + 1)))) = 1 := chartSign_eq_one hint
  dsimp only [interiorClusterFace]
  erw [hframe]
  simp only [one_pow, mul_one]
  congr 1
  refine (congrArg₂ (fun a b : ℝ => a - b) (integral_side σ hσ o z x' hint y w _ 1 one_ne_zero)
    (integral_side σ hσ o z x' hint y w _ (-1) (by norm_num))).trans ?_
  cases o <;> by_cases hz : z = (0, 0) <;> simp [hz, sideSign, pairSign]

/-- A sign common to the faces of the graphs. -/
def faceConstant : ℤˣ :=
  ((configurationDimension 0 2 (boundaryCount data ends) : ℤ) +
      (data.variables (Fin 6)).listDegree ends).negOnePow *
    sortingSign (interiorClusterOrder (n := 0) (m := boundaryCount data ends)
      (j := 0) (kOut := 0) pairStratum.points)

open Classical in
/-- The two composite fields see one pair of ends, of negative sign. -/
theorem sum_endsValue [Fintype space.N] (g : ℝ) :
    (∑ e : Fin 2 → space.N, if Function.Injective e then
      (∏ v, pointSign space.boundaryOrientation (e v)) * (g * endsValue e) else 0) = -g := by
  classical
  let p : Fin 2 → space.N := ![Sum.inl 0, Sum.inr 0]
  have hp : Function.Injective p := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | simp [p] at h
  rw [Finset.sum_eq_single p, if_pos hp, Fin.prod_univ_two]
  · show pointSign space.boundaryOrientation (Sum.inl 0) *
      pointSign space.boundaryOrientation (Sum.inr 0) * (g * (1 * 1)) = -g
    rw [show pointSign space.boundaryOrientation (Sum.inl 0) = -1 from pointSign_left _ 0,
      show pointSign space.boundaryOrientation (Sum.inr 0) = 1 from pointSign_right _ 0]
    ring
  · intro e _ he
    have h : endsValue e = 0 := by
      unfold endsValue
      rcases h0 : e (0 : Fin 2) with a | a <;> rcases h1 : e (1 : Fin 2) with b | b
      · exact mul_eq_zero_of_right _ rfl
      · exact absurd (funext fun i : Fin 2 => by
          fin_cases i
          · exact h0.trans (congrArg Sum.inl (Subsingleton.elim _ _))
          · exact h1.trans (congrArg Sum.inr (Subsingleton.elim _ _))) he
      · exact mul_eq_zero_of_left rfl _
      · exact mul_eq_zero_of_left rfl _
    simp [h]
  · simp

/-- The derivative of a change of charts to the chart of a point before the right end. -/
theorem fderivWithin_chartChange {p : unitInterval} {δ β : ℝ}
    (hval : ∀ u ∈ (extChartAt (𝓡∂ 1) p).target,
      (((extChartAt (𝓡∂ 1) p).symm u : unitInterval) : ℝ) = β + δ * u 0)
    (x : unitInterval) (hx : x ∈ (extChartAt (𝓡∂ 1) p).source) (hx1 : (x : ℝ) < 1) :
    fderivWithin ℝ (extChartAt (𝓡∂ 1) x ∘ (extChartAt (𝓡∂ 1) p).symm) (Set.range (𝓡∂ 1))
      (extChartAt (𝓡∂ 1) p x) = δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨δ', β', -, hone, hval'⟩ := exists_chart_affine x
  obtain ⟨rfl, rfl⟩ := hone hx1
  have hu : UniqueDiffWithinAt ℝ (Set.range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) p x) :=
    (𝓡∂ 1).uniqueDiffOn _ (Set.mem_range_self (chartAt (EuclideanHalfSpace 1) p x))
  have key : ∀ u ∈ (extChartAt (𝓡∂ 1) p).target,
      (extChartAt (𝓡∂ 1) p).symm u ∈ (extChartAt (𝓡∂ 1) x).source →
      extChartAt (𝓡∂ 1) x ((extChartAt (𝓡∂ 1) p).symm u) = EuclideanSpace.single (0 : Fin 1) β +
        (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u := by
    intro u hu hs
    have h := hval' _ ((extChartAt (𝓡∂ 1) x).map_source hs)
    rw [(extChartAt (𝓡∂ 1) x).left_inv hs, hval u hu] at h
    have e1 : (EuclideanSpace.single (0 : Fin 1) β +
        (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u) 0 = β + δ * u 0 := by
      simp
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Eq.trans ?_ e1.symm
    linarith
  have hsrc : (extChartAt (𝓡∂ 1) p).symm ⁻¹' (extChartAt (𝓡∂ 1) x).source ∈
      𝓝 (extChartAt (𝓡∂ 1) p x) := by
    refine (continuousAt_extChartAt_symm' hx).preimage_mem_nhds ?_
    rw [(extChartAt (𝓡∂ 1) p).left_inv hx]
    exact extChartAt_source_mem_nhds x
  have ha : HasFDerivWithinAt (fun u => EuclideanSpace.single (0 : Fin 1) β +
      (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u)
      (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (Set.range (𝓡∂ 1))
      (extChartAt (𝓡∂ 1) p x) :=
    (δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivWithinAt.const_add _
  refine (ha.congr_of_eventuallyEq ?_ ?_).fderivWithin hu
  · filter_upwards [extChartAt_target_mem_nhdsWithin' hx, mem_nhdsWithin_of_mem_nhds hsrc]
      with u hu hs
    exact key u hu hs
  · refine key _ ((extChartAt (𝓡∂ 1) p).map_source hx) ?_
    rw [(extChartAt (𝓡∂ 1) p).left_inv hx]
    exact mem_extChartAt_source x

/-- The orientation is the same at all interior points. -/
theorem orientation_toFun_eq {x y : space.M} (hx : (𝓡∂ (0 + 1)).IsInteriorPoint x)
    (hy : (𝓡∂ (0 + 1)).IsInteriorPoint y) :
    space.orientation.toFun x = space.orientation.toFun y :=
  (if_pos (pos_and_lt_one_of_isInteriorPoint hx).2).trans
    (if_pos (pos_and_lt_one_of_isInteriorPoint hy).2).symm

/-- In the interior the changes of coordinates from a chart and their signs are constant. -/
theorem exists_coordChange (p : space.M) : ∃ δ S : ℝ, ∀ x : space.M,
    x ∈ (extChartAt (𝓡∂ (0 + 1)) p).source → (𝓡∂ (0 + 1)).IsInteriorPoint x →
    tangentCoordChange (𝓡∂ (0 + 1)) p x x =
      δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (0 + 1))) ∧
    Manifold.frameSign (space.orientation.toFun x)
      (fun a => (tangentCoordChange (𝓡∂ (0 + 1)) p x x
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) :
          EuclideanSpace ℝ (Fin (0 + 1)))) = S := by
  obtain ⟨δ, β, -, -, hval⟩ := exists_chart_affine (show unitInterval from p)
  have hex : ∃ q : unitInterval, (𝓡∂ 1).IsInteriorPoint q :=
    ⟨⟨1 / 2, by norm_num, by norm_num⟩, Icc_isInteriorPoint_interior ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨q, hq⟩ : ∃ q : space.M, (𝓡∂ (0 + 1)).IsInteriorPoint q := hex
  refine ⟨δ, Manifold.frameSign (space.orientation.toFun q)
    (fun a => ((δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (0 + 1))))
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) :
        EuclideanSpace ℝ (Fin (0 + 1)))), fun x hx hint => ?_⟩
  have h := fderivWithin_chartChange hval (show unitInterval from x) hx
    (pos_and_lt_one_of_isInteriorPoint hint).2
  have hc : tangentCoordChange (𝓡∂ (0 + 1)) p x x =
      δ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (0 + 1))) := h
  have ho : space.orientation.toFun x = space.orientation.toFun q := orientation_toFun_eq hint hq
  refine ⟨hc, ?_⟩
  rw [hc, ho]
  rfl

/-- Almost no configuration has its bulk point at a given place. -/
theorem ae_ne_point {m : ℕ} (a : EuclideanSpace ℝ (Fin (0 + 1))) :
    ∀ᵐ u : ConfigurationVector 0 1 m, u.1 0 ≠ a := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (0 + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have h0 : ∀ᵐ z : EuclideanSpace ℝ (Fin (0 + 1)), z ≠ a :=
    compl_mem_ae_iff.2 (measure_singleton a)
  have h1 : ∀ᵐ w : Fin 1 → EuclideanSpace ℝ (Fin (0 + 1)), w 0 ≠ a :=
    (volume_preserving_funUnique (Fin 1)
      (EuclideanSpace ℝ (Fin (0 + 1)))).quasiMeasurePreserving.ae h0
  exact Measure.quasiMeasurePreserving_fst.ae h1

/-- A point of the interval other than the ends is in the interior. -/
theorem isInteriorPoint_of_ne {z : unitInterval} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    (𝓡∂ 1).IsInteriorPoint z :=
  Icc_isInteriorPoint_interior ⟨lt_of_le_of_ne z.2.1 fun h => h0 (Subtype.ext h.symm),
    lt_of_le_of_ne z.2.2 fun h => h1 (Subtype.ext h)⟩

/-- A function on a chart is integrable if it is a multiple of the function of the partition of
unity where the bulk point is in the interior. -/
theorem integrableOn_configurationTarget {m : ℕ} (p : Fin 1 → space.M) (e : Fin m → space.N)
    (f : ConfigurationVector 0 1 m → ℂ) (C : ℂ)
    (hf : ∀ u ∈ (configurationTarget p e : Set (ConfigurationVector 0 1 m)),
      (𝓡∂ (0 + 1)).IsInteriorPoint ((extChartAt (𝓡∂ (0 + 1)) (p 0)).symm (u.1 0)) →
      f u = (((Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1 (p 0)
        ((extChartAt (𝓡∂ (0 + 1)) (p 0)).symm (u.1 0)) : ℝ) : ℂ) * C) :
    IntegrableOn f (configurationTarget p e : Set (ConfigurationVector 0 1 m)) := by
  have hbdd : Bornology.IsBounded
      (configurationTarget p e : Set (ConfigurationVector 0 1 m)) := by
    obtain ⟨δ, β, hδ, -, hval⟩ := exists_chart_affine (show unitInterval from p 0)
    have hr : 0 ≤ 1 + |β| := by positivity
    have hn : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := fun z => by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    refine (Metric.isBounded_closedBall (x := 0) (r := 1 + |β|)).subset fun u hu => ?_
    have h := hval _ (hu.1 0)
    have hmem : β + δ * u.1 0 0 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [← h]
      exact ((extChartAt (𝓡∂ 1) (show unitInterval from p 0)).symm (u.1 0)).2
    have hz : |u.1 0 0| ≤ 1 + |β| := by
      have h1 := neg_abs_le β
      have h2 := le_abs_self β
      obtain ⟨h3, h4⟩ := hmem
      rcases mul_self_eq_one_iff.1 hδ with hd | hd <;> rw [hd] at h3 h4 <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg hr).2 fun v => ?_)
      ((pi_norm_le_iff_of_nonneg hr).2 fun v => ?_)
    · obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) v 0
      exact (hn (u.1 0)).trans_le hz
    · rw [Subsingleton.elim (u.2 v) 0, norm_zero]
      exact hr
  have hpr : Continuous (fun u : ConfigurationVector 0 1 m => u.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hmeas : MeasurableSet (configurationTarget p e : Set (ConfigurationVector 0 1 m)) := by
    rcases Set.eq_empty_or_nonempty
      (configurationTarget p e : Set (ConfigurationVector 0 1 m)) with hE | ⟨⟨a₀, b₀⟩, h₀⟩
    · rw [hE]
      exact MeasurableSet.empty
    have hT : (configurationTarget p e : Set (ConfigurationVector 0 1 m)) =
        (fun u : ConfigurationVector 0 1 m => u.1 0) ⁻¹'
          (extChartAt (𝓡∂ (0 + 1)) (p 0)).target := by
      ext ⟨a, b⟩
      obtain rfl : b = b₀ := funext fun _ => Subsingleton.elim _ _
      refine ⟨fun hu => hu.1 0, fun hu => ⟨fun v => ?_, h₀.2.1,
        fun i j _ => Subsingleton.elim (α := Fin 1) i j, h₀.2.2.2⟩⟩
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) v 0
      exact hu
    rw [hT]
    refine hpr.measurable ?_
    rw [extChartAt_target]
    exact ((chartAt (EuclideanHalfSpace (0 + 1)) (p 0)).open_target.preimage
      (𝓡∂ (0 + 1)).continuous_symm).measurableSet.inter
        (𝓡∂ (0 + 1)).isClosed_range.measurableSet
  have hρ : Continuous (fun x : space.M =>
      (Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1 (p 0) x) := map_continuous _
  have hG : IntegrableOn (fun u : ConfigurationVector 0 1 m =>
      (((Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1 (p 0)
        ((extChartAt (𝓡∂ (0 + 1)) (p 0)).symm (u.1 0)) : ℝ) : ℂ) * C)
      (configurationTarget p e : Set (ConfigurationVector 0 1 m)) := by
    refine IntegrableOn.of_bound hbdd.measure_lt_top ?_ ‖C‖ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ hmeas
      exact (Complex.continuous_ofReal.comp_continuousOn (hρ.comp_continuousOn
        ((continuousOn_extChartAt_symm (p 0)).comp hpr.continuousOn
          fun u hu => hu.1 0))).mul continuousOn_const
    · refine Filter.Eventually.of_forall fun u => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        ((Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1.nonneg (p 0) _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1.le_one (p 0) _)
  have hne : ∀ c : space.M, ∀ᵐ u ∂(volume.restrict
      (configurationTarget p e : Set (ConfigurationVector 0 1 m))),
      (extChartAt (𝓡∂ (0 + 1)) (p 0)).symm (u.1 0) ≠ c := fun c => by
    filter_upwards [ae_restrict_mem hmeas,
      ae_restrict_of_ae (ae_ne_point (m := m) (extChartAt (𝓡∂ (0 + 1)) (p 0) c))] with u hu hc h
    refine hc ?_
    rw [← h]
    exact ((extChartAt (𝓡∂ (0 + 1)) (p 0)).right_inv (hu.1 0)).symm
  refine Integrable.congr hG ?_
  filter_upwards [ae_restrict_mem hmeas, hne (0 : unitInterval), hne (1 : unitInterval)]
    with u hu h0 h1
  exact (hf u hu (isInteriorPoint_of_ne h0 h1)).symm

/-- A function of the boundary points times `dt` is absolutely integrable. -/
theorem isConfigurationIntegrable_dt {m : ℕ} (f : (Fin m → space.N) → ℝ) :
    IsConfigurationIntegrable (k := 1) (m := m) space.orientation space.boundaryOrientation
      (fun x y w => ((f y * (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→L[ℝ] ℝ from
        dt (show unitInterval from x 0)) fun a => (w (Fin.cast (by simp) a)).1 0 : ℝ) : ℂ)) := by
  refine ⟨?_, fun p e => ?_⟩
  · let L : ConfigurationVector 0 (0 + 1) m →L[ℝ] EuclideanSpace ℝ (Fin (0 + 1)) :=
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (0 + 1) => EuclideanSpace ℝ (Fin (0 + 1))) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 1)))
          (Fin m → EuclideanSpace ℝ (Fin 0)))
    let A : (Fin (0 + 1) → space.M) → (Fin m → space.N) →
        ConfigurationVector 0 (0 + 1) m [⋀^Fin ((0 + 1) * (0 + 1) + m * 0)]→L[ℝ] ℂ :=
      fun x y => Complex.ofRealCLM.compContinuousAlternatingMap
        ((f y) •
          (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→L[ℝ] ℝ from
            dt (show unitInterval from x 0)).compContinuousLinearMap L)
    exact fun x y _ _ _ => ⟨(A x y).toAlternatingMap, fun _ => rfl⟩
  · obtain ⟨δ, S, hδ⟩ := exists_coordChange (p 0)
    let y₀ : Fin m → space.N := fun v => (extChartAt (𝓡 0) (e v)).symm 0
    let B : ℝ := ∏ v, (Manifold.chartPartition (𝓡 0) space.N).1 (e v) (y₀ v)
    let T : ℝ := ∏ v, Manifold.frameSign (space.boundaryOrientation.toFun (y₀ v))
      (fun a => (tangentCoordChange (𝓡 0) (e v) (y₀ v) (y₀ v)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) :
          EuclideanSpace ℝ (Fin 0)))
    refine integrableOn_configurationTarget p e _ ((B * (S * T) * (f y₀ * δ) : ℝ) : ℂ) ?_
    rintro ⟨a, b⟩ hu hint
    obtain rfl : b = 0 := funext fun _ => Subsingleton.elim _ _
    let x : Fin 1 → space.M := fun v => (extChartAt (𝓡∂ (0 + 1)) (p v)).symm (a v)
    have hx : (𝓡∂ (0 + 1)).IsInteriorPoint (x 0) := hint
    obtain ⟨hc, hS⟩ := hδ (x 0) ((extChartAt (𝓡∂ (0 + 1)) (p 0)).map_target (hu.1 0)) hx
    have hreal : ((∏ v : Fin 1, (Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1 (p v) (x v)) *
        B) * ((∏ v : Fin 1, Manifold.frameSign (space.orientation.toFun (x v))
          (fun a => (tangentCoordChange (𝓡∂ (0 + 1)) (p v) (x v) (x v)
            (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) :
              EuclideanSpace ℝ (Fin (0 + 1))))) * T) =
        ((Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1 (p 0) (x 0) * B) * (S * T) := by
      rw [Fin.prod_univ_one, Fin.prod_univ_one, hS]
    have hform : ∀ w : Fin (1 * (0 + 1) + m * 0) → ConfigurationVector 0 1 m,
        (∀ i, (w i).1 0 = δ • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (0 + 1)))) →
        ((show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→L[ℝ] ℝ from
          dt (show unitInterval from x 0)) fun a => (w (Fin.cast (by simp) a)).1 0) = δ := by
      intro w hw
      have hd : chartDirection (show unitInterval from x 0) = 1 :=
        if_pos (pos_and_lt_one_of_isInteriorPoint hx).2
      refine (dt_apply _ _).trans ((congrArg₂ (fun r t : ℝ => r * t) hd
        (congrArg (fun z : EuclideanSpace ℝ (Fin (0 + 1)) => z 0) (hw _))).trans ?_)
      simp
    unfold configurationIntegrand
    refine (congrArg₂ (fun r z : ℂ => r * z) (congrArg Complex.ofReal hreal)
      (congrArg Complex.ofReal (congrArg (fun r : ℝ => f y₀ * r)
        (hform _ fun i => ?_)))).trans ?_
    · unfold configurationFrame
      split
      next v c _ =>
        obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) v 0
        obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) c 0
        show (Pi.single (0 : Fin 1) _ : Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))) 0 = _
        rw [Pi.single_eq_same]
        exact DFunLike.congr_fun hc (EuclideanSpace.single 0 1)
      next v c _ => exact Fin.elim0 c
    · show ((((Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1 (p 0) (x 0) * B) * (S * T) : ℝ) : ℂ)
        * ((f y₀ * δ : ℝ) : ℂ) =
        (((Manifold.chartPartition (𝓡∂ (0 + 1)) space.M).1 (p 0) (x 0) : ℝ) : ℂ) *
          ((B * (S * T) * (f y₀ * δ) : ℝ) : ℂ)
      simp only [Complex.ofReal_mul]
      ring

/-- **The value of the face.** -/
theorem graphFaceValue_interior (o : Bool) (z : Fin 2 × Fin 2) (T : InteriorStratum 2) :
    graphFaceValue (graph (choice o z)) (Sum.inr T) =
      if z = (0, 0) then
        ((((graphSign (graph (choice o z)) * faceConstant : ℤˣ) : ℤ) : ℝ) * sideSign o : ℂ)
      else 0 := by
  classical
  rw [eq_pairStratum T]
  have : Finite space.N := inferInstanceAs
    (Finite (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
  let : Fintype space.N := Fintype.ofFinite _
  set m := boundaryCount data ends
  set σ : Fin (0 + 2) ⊕ Fin 0 ≃ Fin 2 := pairStratum.points
  set s : ℝ := (((sortingSign (interiorClusterOrder (n := 0) (m := m) σ) : ℤˣ) : ℤ) : ℝ)
  set c : ℝ := if z = (0, 0) then sideSign o else 0 with hc
  have hface : stratumFace data (graphPointFactors (graph (choice o z))) (Sum.inr pairStratum)
      (fun _ => 1) = ((s * c : ℝ) : ℂ) := by
    show configurationIntegral (k := 0 + 1) (m := m) space.orientation space.boundaryOrientation
      (fun x y w => ((1 : ℝ) : ℂ) * (interiorClusterFace (m := m) σ space.orientation
        (valueList data (graphPointFactors (graph (choice o z)))) x y w : ℂ)) = _
    refine (configurationIntegral_congr (F' := fun (x : Fin (0 + 1) → space.M) (y : Fin m → space.N)
        (w : Fin ((0 + 1) * (0 + 1) + m * 0) → ConfigurationVector 0 (0 + 1) m) =>
      (((-s * c * endsValue y) * (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→L[ℝ] ℝ from
        dt (show unitInterval from x 0)) fun a => (w (Fin.cast (by simp) a)).1 0 : ℝ) : ℂ))
      fun x y _ _ hx w => ?_).2.trans ?_
    · rw [interiorClusterFace_graph σ points_pairStratum o z x (hx 0) y w]
      simp only [Complex.ofReal_one, one_mul]
      refine congrArg Complex.ofReal ?_
      refine Eq.trans ?_ (congrArg ((-s * c * endsValue y) * ·) (dt_apply _ _).symm)
      rw [show chartDirection (show unitInterval from x 0) = 1 from
        if_pos (pos_and_lt_one_of_isInteriorPoint (hx 0)).2, one_mul]
      show (-1 : ℝ) ^ (0 * m + 1) * s * (c * endsValue y * centreVelocity w) =
        -s * c * endsValue y * centreVelocity w
      rw [zero_mul, zero_add, pow_one]
      ring
    refine (configurationIntegral_onePoint_of_dim_zero space.orientation space.boundaryOrientation
      (m := m) (fun y => -s * c * endsValue y) (fun x => dt (show unitInterval from x))
      (isConfigurationIntegrable_dt (m := m) fun y => -s * c * endsValue y)).trans
      (congrArg Complex.ofReal ?_)
    have hdt : Manifold.integral (𝓡∂ (0 + 1)) space.orientation
        (fun x => dt (show unitInterval from x)) = 1 := integral_dt
    rw [hdt, mul_one]
    refine (sum_endsValue (-s * c)).trans ?_
    ring
  rw [graphFaceValue, hface]
  by_cases hz : z = (0, 0)
  · simp only [hz, if_true, c, faceConstant, s]
    push_cast
    ring
  · simp [hz, c]

end QuantisationTheory.BVBFV.TwoVertexNeeded

end
