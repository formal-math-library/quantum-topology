/-
Bifolds in normal coordinates: the singular plane and products with the line.
-/
import Canon.InstantonFloer.Webs.Cobordism.Conical
import Canon.Lemmas.TopologicalTheories.Excision.PlaneModel
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.Manifold.CircleExp

/-!
# Bifolds in normal coordinates: examples and products

The squaring chart along a plane in four-space is in normal coordinates, and so is any chart that
is the squaring map up to local diffeomorphisms.  If a three-dimensional bifold is in normal
coordinates at a point, then so is its product with the line at each time.

## Main results

* `StatementNotions.ConicalBifold.isSquareAcross_square`: the squaring map of the normal plane.
* `StatementNotions.ConicalBifold.isConicalAt_of_square`: charts that square the normal plane.
* `StatementNotions.ConicalBifold.isConicalAt_product`, `isConicalAt_line`: products with the line.
-/

noncomputable section

namespace StatementNotions.ConicalBifold

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision

@[simp] theorem stretch_apply {n : ℕ} (J : Finset (Fin n)) (r : ℝ) (v : Coord n) (k : Fin n) :
    stretch J r v k = if k ∈ J then r * v k else v k := rfl

/-- Squaring the complex coordinate of the last two of four axes is a square across them. -/
theorem isSquareAcross_square :
    IsSquareAcross ({2, 3} : Finset (Fin 4)) PlaneModel.square := by
  refine ⟨fun v => coord_ext fun k => ?_, fun r _ v => coord_ext fun k => ?_, fun v => ?_,
    fun _ => PlaneModel.contDiff_square, fun h => absurd h (by decide)⟩
  · fin_cases k <;> simp [PlaneModel.square]
  · fin_cases k <;> simp [PlaneModel.square] <;> ring
  · have h : ∀ x : Coord 4, ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := fun x => by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    rw [h, h, Real.sq_sqrt (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by positivity)]
    simp [PlaneModel.square]
    ring

/-- Moving by a vector is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_add {n : ℕ} (p v : Coord n) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (fun x => p + x) v :=
  Diffeomorph.isLocalDiffeomorph
    { Equiv.addLeft p with
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } v

/-- A bifold with a chart that squares the normal plane, followed by a local diffeomorphism `f`, is
in normal coordinates over the points of the plane. -/
theorem isConicalAt_of_square {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 4 I M S} {y : Coord 4}
    (hy : y ∈ PlaneModel.plane) {f : Coord 4 → M} (hf : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) I ∞ f y) {i : A.Index}
    (hi : A.axes i = {2, 3}) (hd : y ∈ A.domain i)
    (hc : ∀ z ∈ A.domain i, A.chart i z = f (PlaneModel.square z)) : A.IsConicalAt (f y) := by
  have hs : ∀ v, PlaneModel.square (y + v) = y + PlaneModel.square v := fun v =>
    coord_ext fun k => by fin_cases k <;> simp [PlaneModel.square, hy.1, hy.2]
  have h0 : PlaneModel.square y = y := coord_ext fun k => by
    fin_cases k <;> simp [PlaneModel.square, hy.1, hy.2]
  refine ⟨i, fun v => y + v, fun v => f (y + v), PlaneModel.square, by simpa using hd, ?_,
    isLocalDiffeomorphAt_add y 0,
    (isLocalDiffeomorphAt_add y 0).comp _ _ (by simpa using hf), ?_, ?_⟩
  · beta_reduce
    rw [add_zero, hc y hd, h0]
  · have e : ({k ∈ A.axes i | (y + 0) k = 0} : Finset (Fin 4)) = {2, 3} := by
      rw [hi, add_zero]
      ext k
      fin_cases k <;> simp [hy.1, hy.2]
    rw [e]
    exact isSquareAcross_square
  · have ht : Tendsto (fun v => y + v) (𝓝 0) (𝓝 y) := by
      simpa using (continuous_const.add continuous_id).tendsto (0 : Coord 4) (f := fun v => y + v)
    filter_upwards [ht.eventually ((A.isOpen_domain i).mem_nhds hd)] with v hv
    rw [hc _ hv, hs]

/-- Time and place as a continuous linear equivalence. -/
def timeEquiv : (ℝ × Coord 3) ≃L[ℝ] Coord 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => joinTime p.1 p.2
      map_add' := fun p q => coord_ext fun k => by cases k using Fin.cases <;> simp [joinTime]
      map_smul' := fun r p => coord_ext fun k => by cases k using Fin.cases <;> simp [joinTime]
      invFun := splitTime
      left_inv := splitTime.right_inv
      right_inv := splitTime.left_inv }

theorem timeEquiv_apply (p : ℝ × Coord 3) : timeEquiv p = joinTime p.1 p.2 := rfl

theorem timeEquiv_symm_apply (z : Coord 4) : timeEquiv.symm z = (z 0, spaceProj z) := rfl

/-- A map of space at all times. -/
def overTime (q : Coord 3 → Coord 3) (z : Coord 4) : Coord 4 :=
  joinTime (z 0) (q (spaceProj z))

theorem overTime_eq (q : Coord 3 → Coord 3) :
    overTime q = timeEquiv ∘ Prod.map id q ∘ timeEquiv.symm := rfl

/-- Stretching axes of space keeps time. -/
theorem stretch_map (J : Finset (Fin 3)) (r : ℝ) (z : Coord 4) :
    stretch (J.map (Fin.succEmb 3)) r z = overTime (stretch J r) z :=
  coord_ext fun k => by
    cases k using Fin.cases <;> simp [overTime, joinTime, spaceProj_apply, Fin.succ_ne_zero]

/-- The norm of a vector of space. -/
theorem norm_joinTime_zero (x : Coord 3) : ‖joinTime 0 x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, joinTime, Fin.sum_univ_succ]

theorem overTime_comp (f g : Coord 3 → Coord 3) (z : Coord 4) :
    overTime f (overTime g z) = overTime (f ∘ g) z := rfl

theorem overTime_id (z : Coord 4) : overTime id z = z := splitTime.left_inv z

theorem norm_overTime_sub (f g : Coord 3 → Coord 3) (z : Coord 4) :
    ‖overTime f z - overTime g z‖ = ‖f (spaceProj z) - g (spaceProj z)‖ := by
  rw [← norm_joinTime_zero]
  congr 1
  exact coord_ext fun k => by cases k using Fin.cases <;> simp [overTime, joinTime]

theorem hasFDerivAt_overTime {q : Coord 3 → Coord 3} {z : Coord 4}
    (h : DifferentiableAt ℝ q (spaceProj z)) :
    HasFDerivAt (overTime q) ((timeEquiv : (ℝ × Coord 3) →L[ℝ] Coord 4).comp
      (((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ q (spaceProj z))).comp
        (timeEquiv.symm : Coord 4 →L[ℝ] ℝ × Coord 3))) z := by
  rw [overTime_eq]
  exact timeEquiv.hasFDerivAt.comp z (((hasFDerivAt_id _).prodMap (timeEquiv.symm z)
    h.hasFDerivAt).comp z timeEquiv.symm.hasFDerivAt)

theorem fderiv_overTime {q : Coord 3 → Coord 3} {z : Coord 4}
    (h : DifferentiableAt ℝ q (spaceProj z)) (w : Coord 4) :
    fderiv ℝ (overTime q) z w = joinTime (w 0) (fderiv ℝ q (spaceProj z) (spaceProj w)) := by
  rw [(hasFDerivAt_overTime h).fderiv]
  rfl

/-- A square across axes of space is one at all times. -/
theorem isSquareAcross_overTime {J : Finset (Fin 3)} {q : Coord 3 → Coord 3}
    (h : IsSquareAcross J q) : IsSquareAcross (J.map (Fin.succEmb 3)) (overTime q) := by
  obtain ⟨hz0, hmap, hnorm, hsmooth, hconf⟩ := h
  refine ⟨fun z => ?_, fun r hr z => ?_, fun z => ?_, fun hJ => ?_, fun hJ z hz => ?_⟩
  · rw [stretch_map, stretch_map, overTime_comp]
    exact congrArg (joinTime _) (hz0 _)
  · rw [stretch_map, stretch_map, overTime_comp, overTime_comp]
    exact congrArg (joinTime _) (hmap r hr _)
  · have e := norm_overTime_sub id (stretch J 0) z
    rw [overTime_id] at e
    rw [stretch_map, e, norm_overTime_sub]
    exact hnorm _
  · rw [overTime_eq]
    exact timeEquiv.contDiff.comp ((contDiff_id.prodMap (hsmooth (by simpa using hJ))).comp
      timeEquiv.symm.contDiff)
  · obtain ⟨hd, c, hc⟩ := hconf (by simpa using hJ) (spaceProj z) fun e => hz (by
      rw [stretch_map, overTime, e]
      exact overTime_id z)
    refine ⟨(hasFDerivAt_overTime hd).differentiableAt, c, fun w hw hzw => ?_⟩
    rw [stretch_map] at hw
    have h0 : w 0 = 0 := congrArg (fun v : Coord 4 => v 0) hw
    have h1 : stretch J 0 (spaceProj w) = 0 := congrArg spaceProj hw
    have hw' : w = joinTime 0 (spaceProj w) := by
      rw [← h0]
      exact (splitTime.left_inv w).symm
    have h2 : ⟪spaceProj z, spaceProj w⟫ = 0 := by
      simpa [PiLp.inner_apply, Fin.sum_univ_succ, h0, spaceProj_apply] using hzw
    rw [fderiv_overTime hd, h0, norm_joinTime_zero, hc _ h1 h2]
    conv_rhs => rw [hw', norm_joinTime_zero]

/-- Splitting time off is a local diffeomorphism to the product. -/
theorem isLocalDiffeomorph_timeEquiv_symm :
    IsLocalDiffeomorph 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) ∞ timeEquiv.symm := by
  have h : IsLocalDiffeomorph 𝓘(ℝ, Coord 4) 𝓘(ℝ, ℝ × Coord 3) ∞ timeEquiv.symm :=
    timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h

/-- Joining time and place is a local diffeomorphism from the product. -/
theorem isLocalDiffeomorph_timeEquiv :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) ∞ timeEquiv := by
  have h : IsLocalDiffeomorph 𝓘(ℝ, ℝ × Coord 3) 𝓘(ℝ, Coord 4) ∞ timeEquiv :=
    timeEquiv.toDiffeomorph.isLocalDiffeomorph
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  {S' : Set W}

/-- **Products with the line.**  If a three-dimensional bifold is in normal coordinates at `p`, so
is at `(t, p)` every four-dimensional bifold that has near this point the products of its charts
with the times, with the same axes at the point. -/
theorem isConicalAt_product {A : BifoldAtlas 3 I M S} {p : M} (h : A.IsConicalAt p)
    {B : BifoldAtlas 4 I' W S'} {e : ℝ × M → W} {t : ℝ}
    (he : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) I' ∞ e (t, p))
    (hB : ∀ i, ∀ x ∈ A.domain i, A.chart i x = p → ∃ j,
      ({k ∈ B.axes j | joinTime t x k = 0} : Finset (Fin 4)) =
        ({k ∈ A.axes i | x k = 0} : Finset (Fin 3)).map (Fin.succEmb 3) ∧
      joinTime t x ∈ B.domain j ∧
        ∀ᶠ z in 𝓝 (joinTime t x), B.chart j z = e (z 0, A.chart i (spaceProj z))) :
    B.IsConicalAt (e (t, p)) := by
  obtain ⟨i, φ, ψ, q, hd, hp, hφ, hψ, hq, hc⟩ := h
  obtain ⟨j, hj, hjd, hjc⟩ := hB i _ hd hp
  have h0 : timeEquiv.symm (0 : Coord 4) = ((0 : ℝ), (0 : Coord 3)) := map_zero _
  have hadd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => t + s) 0 :=
    Diffeomorph.isLocalDiffeomorph
      { Equiv.addLeft t with
        contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
        contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } 0
  have hψ0 : ψ 0 = p := by
    have e0 := hc.self_of_nhds
    have e1 : q 0 = 0 := by
      have h2 := hq.2.2.1 0
      have h3 : stretch {k ∈ A.axes i | φ 0 k = 0} 0 (0 : Coord 3) = 0 :=
        coord_ext fun k => by simp
      rw [h3] at h2
      simpa using h2
    rw [← hp, e0, e1]
  refine ⟨j, fun z => joinTime (t + z 0) (φ (spaceProj z)), fun z => e (t + z 0, ψ (spaceProj z)),
    overTime q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hjd
  · have e1 := hjc.self_of_nhds
    rw [show (joinTime t (φ 0)) 0 = t from rfl,
      show spaceProj (joinTime t (φ 0)) = φ 0 from coord_ext fun _ => rfl, hp] at e1
    simpa using e1
  · have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) ∞
        (Prod.map (fun s => t + s) φ) (timeEquiv.symm 0) := h0 ▸ hadd.prodMap hφ
    exact ((isLocalDiffeomorph_timeEquiv_symm 0).comp _ _ h1).comp _ _
      (isLocalDiffeomorph_timeEquiv _)
  · have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (𝓘(ℝ, ℝ).prod I) ∞
        (Prod.map (fun s => t + s) ψ) (timeEquiv.symm 0) := h0 ▸ hadd.prodMap hψ
    refine ((isLocalDiffeomorph_timeEquiv_symm 0).comp _ _ h1).comp _ _ ?_
    simpa [h0, hψ0] using he
  · have e1 : ({k ∈ B.axes j | joinTime (t + (0 : Coord 4) 0) (φ (spaceProj 0)) k = 0} :
        Finset (Fin 4)) = ({k ∈ A.axes i | φ 0 k = 0} : Finset (Fin 3)).map (Fin.succEmb 3) := by
      simpa using hj
    rw [e1]
    exact isSquareAcross_overTime hq
  · have hs : Tendsto spaceProj (𝓝 0) (𝓝 0) := by simpa using spaceProj.continuous.tendsto 0
    have ht : Tendsto (fun z : Coord 4 => joinTime (t + z 0) (φ (spaceProj z))) (𝓝 0)
        (𝓝 (joinTime t (φ 0))) := by
      have h1 : Tendsto (fun z : Coord 4 => t + z 0) (𝓝 0) (𝓝 t) := by
        have h2 : Continuous fun z : Coord 4 => t + z 0 := by fun_prop
        simpa using h2.tendsto 0
      exact (splitTime.symm.continuous.tendsto (t, φ 0)).comp
        (h1.prodMk_nhds ((hφ.contMDiffAt.continuousAt).tendsto.comp hs))
    filter_upwards [ht.eventually hjc, hs.eventually hc] with z hz hz'
    rw [hz]
    exact congrArg e (Prod.ext rfl hz')

/-- If a three-dimensional bifold is in normal coordinates at `p`, so is at `(t, p)` every
four-dimensional bifold that has near this point the products of its charts with the times. -/
theorem isConicalAt_line {A : BifoldAtlas 3 I M S} {p : M} (h : A.IsConicalAt p)
    {B : BifoldAtlas 4 I' W S'} {e : ℝ × M → W} {t : ℝ}
    (he : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) I' ∞ e (t, p))
    (hB : ∀ i, ∀ x ∈ A.domain i, A.chart i x = p → ∃ j, B.axes j = (A.axes i).map (Fin.succEmb 3) ∧
      joinTime t x ∈ B.domain j ∧
        ∀ᶠ z in 𝓝 (joinTime t x), B.chart j z = e (z 0, A.chart i (spaceProj z))) :
    B.IsConicalAt (e (t, p)) :=
  isConicalAt_product h he fun i x hx hxp => (hB i x hx hxp).imp fun j hj => ⟨by
    rw [hj.1]
    ext k
    rw [Finset.mem_filter]
    cases k using Fin.cases <;> simp [joinTime], hj.2⟩

end StatementNotions.ConicalBifold
