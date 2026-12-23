import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Ramp
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Straighten
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel

/-!
# The thickened lower graph

When the lower graph of a flow with branches to extrema is straight at the sources, it is the
spine of a graph model in any given neighbourhood: balls in the linear charts at the sources and
thin tubes along the axes of the saddles of index one.

## Main results

* `exists_graphModel`: the graph model of the lower graph.
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology

namespace Canon.GraphSplitting

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {o : ManifoldOrientation (𝓡 3) M.carrier}

/-- At a straight source there are positive linear charts, as small as wanted, in which the lower
graph is horizontal. -/
theorem IsStraightAt.exists_flat_chart (o : ManifoldOrientation (𝓡 3) M.carrier) {q : M.carrier}
    (h : IsStraightAt H q) {U : Set M.carrier} (hU : IsOpen U) (hqU : q ∈ U) :
    ∃ χ r, IsLinearChart H.field q 0 χ ∧
      PreservesOrientationAt (standardOrientation 3) o χ.symm 0 ∧ 0 < r ∧
      coordBox r ⊆ χ.target ∧ χ.symm '' coordBox r ⊆ U ∧
      ∀ y ∈ coordBox r, χ.symm y ∈ H.lowGraph → y 2 = 0 := by
  obtain ⟨φ, r, hc, hr, hsub, hflat⟩ := h
  obtain ⟨χ, hχ, hpos, -, hrel⟩ := exists_positive_of_isLinearChart (o := o) hc
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ χ.target :=
    hχ.map_center ▸ χ.map_source hχ.mem_source
  have hq : χ.symm 0 = q := by rw [← hχ.map_center, χ.left_inv hχ.mem_source]
  have hcont := χ.continuousAt_symm h0
  have hnhds : χ.symm ⁻¹' (U ∩ φ.source ∩ φ ⁻¹' coordBox r) ∩ χ.target ∈ 𝓝 0 := by
    refine inter_mem (hcont.preimage_mem_nhds ?_) (χ.open_target.mem_nhds h0)
    rw [hq]
    exact inter_mem (inter_mem (hU.mem_nhds hqU) (φ.open_source.mem_nhds hc.mem_source))
      ((φ.continuousAt hc.mem_source).preimage_mem_nhds (hc.map_center ▸ coordBox_mem_nhds hr))
  obtain ⟨ρ, hρ, hρsub⟩ := exists_coordBox_subset hnhds
  refine ⟨χ, ρ, hχ, hpos, hρ, fun y hy => (hρsub hy).2, ?_, fun y hy hmem => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hρsub hy).1.1.1
  · obtain ⟨⟨⟨-, hs⟩, hbox⟩, ht⟩ := hρsub hy
    have h2 := (hrel (χ.symm y)).1
    rw [χ.right_inv ht, hflat _ hbox (by rw [φ.left_inv hs]; exact hmem), abs_zero] at h2
    exact abs_eq_zero.1 h2

/-- Space brought into the box of half width `5 c` of a chart, linearly on the box of half width
four. -/
def ballMap (χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : M.carrier :=
  χ.symm (coordMap (fun _ x => c * squashTo 4 (1 / 3) x) y)

/-- The squashed point lies in the box. -/
theorem coordMap_squash_mem {c : ℝ} (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin 3)) :
    coordMap (fun _ x => c * squashTo 4 (1 / 3) x) y ∈ coordBox (5 * c) := fun l => by
  have h := abs_squashTo_lt (a := 4) (δ := 1 / 3) (by norm_num) (by norm_num) (y l)
  rw [coordMap_apply, abs_mul, abs_of_nonneg hc]
  nlinarith

/-- On the box of half width four the squash is a scaling. -/
theorem ballMap_of_mem (χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ coordBox 4) : ballMap χ c y = χ.symm (c • y) := by
  rw [ballMap]
  congr 1
  ext l
  rw [coordMap_apply, squashTo_eq_self (by norm_num) (hy l)]
  simp

/-- The closed ball of radius three is in that box. -/
theorem closedBall_subset_coordBox {r : ℝ} :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ coordBox r := fun y hy l =>
  (PiLp.norm_apply_le y l).trans (mem_closedBall_zero_iff.1 hy)

/-- The squashed chart is a positive embedding of space. -/
theorem isPositiveEmbedding_ballMap {q : M.carrier}
    {χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : IsLinearChart H.field q 0 χ)
    (hpos : PreservesOrientationAt (standardOrientation 3) o χ.symm 0) {c : ℝ} (hc0 : 0 < c)
    (hsub : coordBox (5 * c) ⊆ χ.target) : Skein.IsPositiveEmbedding o (ballMap χ c) := by
  set F := coordMap (fun _ x => c * squashTo 4 (1 / 3) x)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_coordMap fun _ => contDiff_const.mul contDiff_squashTo
  have hmem : ∀ y, F y ∈ χ.target := fun y => hsub (coordMap_squash_mem hc0.le y)
  have hd : ∀ y, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) F y :=
    fun y => preservesOrientationAt_coordMap (fun _ => contDiff_const.mul contDiff_squashTo)
      fun l => by
        rw [deriv_const_mul _
          ((contDiff_squashTo (a := 4) (δ := 1 / 3)).differentiable (by simp) _)]
        exact mul_pos hc0 (deriv_squashTo_pos (by norm_num) _)
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ (ballMap χ c) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).comp_contMDiff hF.contMDiff hmem
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hsm
    (fun y z h => injective_coordMap (fun _ x x' e => squashTo_injective (by norm_num)
      (mul_left_cancel₀ hc0.ne' e)) (χ.symm.injOn (hmem y) (hmem z) h)) fun y => ?_
  have hz : F 0 = 0 := by ext l; simp [F, squashTo_zero]
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun z _ => hsm.contMDiffAt.of_le (by simp)) (fun z _ => ?_)
      (x := (0 : EuclideanSpace ℝ (Fin 3)))
    trivial ?_ trivial
  · show Bijective (differential (𝓡 3) (𝓡 3) (χ.symm ∘ F) z)
    rw [differential_comp
      ((isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas (hmem z)).mdifferentiableAt
        (by simp)) (hF.differentiable (by simp) z).mdifferentiableAt]
    exact (bijective_differential (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas
      (hmem z)) (by simp)).comp (hd z).bijective
  · have hg : PreservesOrientationAt (standardOrientation 3) o χ.symm (F 0) := by
      rw [hz]; exact hpos
    exact PreservesOrientationAt.comp hg (hd 0)
      ((isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas (hmem 0)).mdifferentiableAt
        (by simp)) (hF.differentiable (by simp) 0).mdifferentiableAt

/-- **One end.** In the squashed charts each half of an axis is one horizontal radius, and it
meets no other ball. -/
theorem exists_end (hH : H.HasBranchesToExtrema) {p : M.carrier} (hp : p ∈ H.zeros 1)
    {ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    (h : IsSaddleChart H o p ψ a)
    {χ : M.carrier → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    {c : M.carrier → ℝ}
    (hχ : ∀ q ∈ H.zeros 0, IsLinearChart H.field q 0 (χ q) ∧ 0 < c q ∧
      coordBox (5 * c q) ⊆ (χ q).target ∧
      ∀ y ∈ coordBox (5 * c q), (χ q).symm y ∈ H.lowGraph → y 2 = 0)
    (s : Bool) :
    ∃ q, q ∈ H.zeros 0 ∧ ∃ A θ : ℝ, 0 < A ∧
      (∀ r, 0 < r → r ≤ 4 → ballMap (χ q) (c q) (r • Skein.radialVector θ) =
        arcMap H ψ a (axisPoint (A / r * Skein.endSign s))) ∧
      ∀ v ∈ H.zeros 0, ∀ τ, 0 < τ →
        arcMap H ψ a (axisPoint (τ * Skein.endSign s)) ∈ ballMap (χ v) (c v) '' closedBall 0 3 →
        v = q ∧ A / τ ≤ 3 := by
  obtain ⟨q, hq, W, hW, hray, hmeet⟩ := exists_branchVector hH hp h (φ := χ) (r := fun q => 5 * c q)
    (fun x hx => ⟨(hχ x hx).1, by linarith [(hχ x hx).2.1], (hχ x hx).2.2.1⟩)
    (ε := Skein.endSign s) (by cases s <;> simp [Skein.endSign])
  obtain ⟨-, hc, -, hflat⟩ := hχ q hq
  have hWn : 0 < ‖W‖ := norm_pos_iff.2 hW
  have hW2 : W 2 = 0 := by
    set t := ‖W‖ / (5 * c q) with ht
    have ht0 : 0 < t := by positivity
    have hb : t⁻¹ • W ∈ coordBox (5 * c q) := closedBall_subset_coordBox <| by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_eq_abs, abs_of_pos ht0, ht]
      exact le_of_eq (by field_simp)
    have := hflat _ hb (hray t ht0 hb ▸ h.arcMap_mem_lowGraph hp _)
    simpa [ht0.ne'] using this
  obtain ⟨θ, hθ⟩ := exists_angle hW2
  refine ⟨q, hq, ‖W‖ / c q, θ, div_pos hWn hc, fun r hr hr4 => ?_, fun v hv τ hτ hmem => ?_⟩
  · have hn : ‖Skein.radialVector θ‖ = 1 := by
      simp [Skein.radialVector, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hy : r • Skein.radialVector θ ∈ coordBox 4 := closedBall_subset_coordBox <| by
      rw [mem_closedBall_zero_iff, norm_smul, hn, mul_one, norm_eq_abs, abs_of_pos hr]
      exact hr4
    have ht : 0 < ‖W‖ / c q / r := by positivity
    have e : (‖W‖ / c q / r)⁻¹ • W = c q • (r • Skein.radialVector θ) := by
      calc _ = (‖W‖ / c q / r)⁻¹ • (‖W‖ • Skein.radialVector θ) := by rw [← hθ]
        _ = _ := ?_
      rw [smul_smul, smul_smul]
      congr 1
      field_simp
    rw [ballMap_of_mem _ _ hy, hray _ ht, e]
    rw [e]
    intro l
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    nlinarith [hy l]
  · obtain ⟨y, hy, hye⟩ := hmem
    have hy4 : y ∈ coordBox 4 := fun l => (closedBall_subset_coordBox hy l).trans (by norm_num)
    obtain ⟨-, hcv, hsubv, -⟩ := hχ v hv
    have hyb : c v • y ∈ coordBox (5 * c v) := fun l => by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hcv]
      nlinarith [hy4 l]
    rw [ballMap_of_mem _ _ hy4] at hye
    obtain ⟨rfl, hb⟩ := hmeet v hv τ hτ ⟨_, hyb, hye⟩
    refine ⟨rfl, ?_⟩
    have e : c v • y = τ⁻¹ • W := (χ v).symm.injOn (hsubv hyb) (hsubv hb) (hye.trans (hray τ hτ hb))
    have hn := congrArg norm e
    rw [norm_smul, norm_smul, norm_inv, norm_eq_abs, norm_eq_abs, abs_of_pos hcv, abs_of_pos hτ]
      at hn
    have hy3 := mem_closedBall_zero_iff.1 hy
    calc ‖W‖ / c v / τ = τ⁻¹ * ‖W‖ / c v := by ring
      _ = ‖y‖ := by rw [← hn]; field_simp
      _ ≤ 3 := hy3

/-- The port map is affine with determinant `w ^ 2`. -/
theorem preservesOrientationAt_portMap {w : ℝ} (hw : w ≠ 0) (θ : ℝ) (s : Bool)
    (y : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (Skein.portMap w θ s) y := by
  rw [preservesOrientationAt_iff_det_pos]
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
      (-(Skein.endSign s • Skein.radialVector θ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (-((Skein.endSign s * w) • Skein.radialVector (θ + π / 2))) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (w • !₂[0, 0, 1])
  have he : Skein.portMap w θ s = fun p => (4 : ℝ) • Skein.radialVector θ + L p := by
    funext p
    ext l
    fin_cases l <;> simp [Skein.portMap, L] <;> ring
  have hd : fderiv ℝ (Skein.portMap w θ s) y = L := by
    rw [he]
    exact (L.hasFDerivAt.const_add _).fderiv
  rw [hd, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, L, Skein.radialVector, cos_add_pi_div_two, sin_add_pi_div_two]
  have h1 := sin_sq_add_cos_sq θ
  have h2 : Skein.endSign s * Skein.endSign s = 1 := by cases s <;> simp [Skein.endSign]
  calc (0 : ℝ) < w ^ 2 * (Skein.endSign s * Skein.endSign s * (sin θ ^ 2 + cos θ ^ 2)) := by
        rw [h1, h2]; simp; positivity
    _ = _ := by ring

/-- The port map with width `w` is the one of width one after squeezing. -/
theorem portMap_eq_portMap_one (w θ : ℝ) (s : Bool) (p : EuclideanSpace ℝ (Fin 3)) :
    Skein.portMap w θ s p = Skein.portMap 1 θ s !₂[p 0, w * p 1, w * p 2] := by
  ext l
  fin_cases l <;> simp [Skein.portMap, mul_assoc]

/-- On the axis the port map gives a radius. -/
theorem portMap_axisPoint (w θ : ℝ) (s : Bool) (σ : ℝ) :
    Skein.portMap w θ s (axisPoint σ) = (4 - Skein.endSign s * σ) • Skein.radialVector θ := by
  ext l
  fin_cases l <;> simp [Skein.portMap, axisPoint]

/-- What the tube of one edge provides before the width is chosen. -/
structure EdgeTube (o : ManifoldOrientation (𝓡 3) M.carrier) (H : LinearZeroFlow M)
    (χ : M.carrier → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)))
    (c : M.carrier → ℝ) (p : M.carrier) where
  /-- The source at each end. -/
  endPoint : Bool → M.carrier
  /-- The direction of each end. -/
  angle : Bool → ℝ
  /-- The tube. -/
  map : EuclideanSpace ℝ (Fin 3) → M.carrier
  /-- Its domain. -/
  domain : Set (EuclideanSpace ℝ (Fin 3))
  /-- The width to which the tube agrees with the ports. -/
  width : ℝ
  endPoint_mem : ∀ s, endPoint s ∈ H.zeros 0
  width_pos : 0 < width
  isOpen_domain : IsOpen domain
  axis_subset : axisSegment (12 / 5) ⊆ domain
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ map domain
  injOn : InjOn map domain
  positive : ∀ y ∈ domain, PreservesOrientationAt (standardOrientation 3) o map y
  eq_port : ∀ s (y : EuclideanSpace ℝ (Fin 3)), 1 / 2 ≤ Skein.endSign s * y 0 →
    Skein.endSign s * y 0 ≤ 2 → |y 1| ≤ width → |y 2| ≤ width →
      map y = ballMap (χ (endPoint s)) (c (endPoint s)) (Skein.portMap 1 (angle s) s y)
  tendsto_axis : ∀ σ, |σ| ≤ 12 / 5 →
    Tendsto (fun t => H.flow t (map (axisPoint σ))) atTop (𝓝 p)
  hit : ∀ σ, |σ| ≤ 12 / 5 → ∀ v ∈ H.zeros 0,
    map (axisPoint σ) ∈ ballMap (χ v) (c v) '' closedBall 0 3 →
      ∃ s, 1 ≤ Skein.endSign s * σ ∧ endPoint s = v
  branch : ∀ x, x ∈ H.lowGraph → Tendsto (fun t => H.flow t x) atTop (𝓝 p) →
    (∃ σ, |σ| ≤ 1 ∧ map (axisPoint σ) = x) ∨
      ∃ s r, r ∈ Icc (0 : ℝ) 3 ∧
        ballMap (χ (endPoint s)) (c (endPoint s)) (r • Skein.radialVector (angle s)) = x
  radius : ∀ s (r : ℝ), 0 < r → r ≤ 3 →
    ballMap (χ (endPoint s)) (c (endPoint s)) (r • Skein.radialVector (angle s)) ∈ H.lowGraph

/-- **One edge.** The axis of a saddle, with straight ends in the balls at its two sources. -/
theorem exists_edgeTube (hH : H.HasBranchesToExtrema) {p : M.carrier} (hp : p ∈ H.zeros 1)
    {χ : M.carrier → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    {c : M.carrier → ℝ}
    (hpos : ∀ q ∈ H.zeros 0, PreservesOrientationAt (standardOrientation 3) o (χ q).symm 0)
    (hχ : ∀ q ∈ H.zeros 0, IsLinearChart H.field q 0 (χ q) ∧ 0 < c q ∧
      coordBox (5 * c q) ⊆ (χ q).target ∧
      ∀ y ∈ coordBox (5 * c q), (χ q).symm y ∈ H.lowGraph → y 2 = 0) :
    Nonempty (EdgeTube o H χ c p) := by
  obtain ⟨ψ, a, h⟩ := exists_isSaddleChart H o hp
  choose q hq A θ hA hray hmeet using exists_end hH hp h hχ
  obtain ⟨β, hβ, hβd, hβend⟩ := exists_ramp (hA true) (hA false) one_pos
  have hmono : StrictMono β := strictMono_of_deriv_pos hβd
  have hsgn : ∀ s σ, 1 / 4 ≤ Skein.endSign s * σ → Skein.endSign s * σ ≤ 5 / 2 →
      β σ = A s / (4 - Skein.endSign s * σ) * Skein.endSign s := fun s σ h1 h2 => by
    cases s
    · simp only [Skein.endSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h1 h2 ⊢
      have := (hβend (-σ) h1 h2).2
      rw [neg_neg, one_mul] at this
      rw [this]
      ring
    · simp only [Skein.endSign, ↓reduceIte, one_mul, mul_one] at h1 h2 ⊢
      rw [(hβend σ h1 h2).1, one_mul]
  have h1q : β 1 = A true / 3 ∧ β (-1) = -(A false / 3) := by
    obtain ⟨e1, e2⟩ := hβend 1 (by norm_num) (by norm_num)
    rw [e1, e2]
    norm_num
  have hfl : ∀ l : Fin 3, ContDiff ℝ ∞ (![β, id, id] l) := fun l => by
    fin_cases l <;> simp <;> first | exact hβ | exact contDiff_id
  set F := coordMap ![β, id, id]
  have hFax : ∀ σ, F (axisPoint σ) = axisPoint (β σ) := fun σ => by
    ext l; fin_cases l <;> simp [F, axisPoint]
  set G := arcMap H ψ a ∘ F
  have hF : ContDiff ℝ ∞ F := contDiff_coordMap hfl
  set Ω := F ⁻¹' arcDomain a
  have hΩ : IsOpen Ω := (isOpen_arcDomain a).preimage hF.continuous
  have hax : ∀ σ, axisPoint σ ∈ Ω := fun σ => by
    show F (axisPoint σ) ∈ arcDomain a
    rw [hFax]
    exact axisPoint_mem_arcDomain h.pos _
  have hGsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ G Ω := fun y hy =>
    ((h.isLocalDiffeomorphAt_arcMap hy).contMDiffAt.comp y
      hF.contMDiff.contMDiffAt).contMDiffWithinAt
  have hGinj : InjOn G (axisSegment (5 / 2)) := by
    rintro _ ⟨σ, -, rfl⟩ _ ⟨τ, -, rfl⟩ e
    simp only [G, comp_apply, hFax] at e
    rw [hmono.injective (h.injective_arcMap e)]
  have hGpos : ∀ y ∈ axisSegment (5 / 2),
      PreservesOrientationAt (standardOrientation 3) o G y := by
    rintro _ ⟨σ, -, rfl⟩
    refine PreservesOrientationAt.comp (by rw [hFax]; exact h.preservesOrientationAt_arcMap _)
      (preservesOrientationAt_coordMap hfl fun l => ?_) ?_
      (hF.differentiable (by simp) _).mdifferentiableAt
    · fin_cases l <;> simp [axisPoint]
      exact hβd σ
    · exact (h.isLocalDiffeomorphAt_arcMap (hax σ)).mdifferentiableAt (by simp)
  set En : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier := fun s =>
    ballMap (χ (q s)) (c (q s)) ∘ Skein.portMap 1 (θ s) s
  have hport : ∀ s, ContDiff ℝ ∞ (Skein.portMap 1 (θ s) s) := fun s => by
    refine (contDiff_piLp 2).2 fun l => ?_
    fin_cases l <;> simp [Skein.portMap] <;> fun_prop
  have hB : ∀ s, Skein.IsPositiveEmbedding o (ballMap (χ (q s)) (c (q s))) := fun s =>
    isPositiveEmbedding_ballMap (hχ _ (hq s)).1 (hpos _ (hq s)) (hχ _ (hq s)).2.1
      (hχ _ (hq s)).2.2.1
  have hE : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (En s) := fun s =>
    (hB s).2.1.comp (hport s).contMDiff
  have hEpos : ∀ s σ, PreservesOrientationAt (standardOrientation 3) o (En s) (axisPoint σ) :=
    fun s σ => PreservesOrientationAt.comp ((hB s).isOrientationPreserving _)
      (preservesOrientationAt_portMap one_ne_zero _ _ _)
      ((hB s).2.1.mdifferentiable (by simp) _)
      ((hport s).differentiable (by simp) _).mdifferentiableAt
  have hEeq : ∀ s σ, 1 / 4 ≤ Skein.endSign s * σ → Skein.endSign s * σ ≤ 5 / 2 →
      En s (axisPoint σ) = G (axisPoint σ) := fun s σ h1 h2 => by
    simp only [En, G, comp_apply, hFax, portMap_axisPoint]
    rw [hray s _ (by linarith) (by linarith), hsgn s σ h1 h2]
  obtain ⟨T, W, hWo, hseg, hT, hTinj, hTpos, hTax, η, hη, hTend⟩ :=
    exists_tube hΩ hGsm (by rintro _ ⟨σ, -, rfl⟩; exact hax σ) hGinj hGpos hE hEpos hEeq
  have hTG : ∀ σ, |σ| ≤ 12 / 5 → T (axisPoint σ) = arcMap H ψ a (axisPoint (β σ)) := fun σ hσ => by
    rw [hTax σ hσ]; simp [G, hFax]
  refine ⟨{
    endPoint := q
    angle := θ
    map := T
    domain := W
    width := η
    endPoint_mem := hq
    width_pos := hη
    isOpen_domain := hWo
    axis_subset := hseg
    contMDiffOn := hT
    injOn := hTinj
    positive := hTpos
    eq_port := hTend
    tendsto_axis := fun σ hσ => by rw [hTG σ hσ]; exact h.tendsto_arcMap _
    hit := fun σ hσ v hv hmem => ?_
    branch := fun x hx hlim => ?_
    radius := fun s r hr hr3 => by
      rw [hray s r hr (by linarith)]; exact h.arcMap_mem_lowGraph hp _ }⟩
  · rw [hTG σ hσ] at hmem
    rcases lt_trichotomy (β σ) 0 with hb | hb | hb
    · obtain ⟨rfl, h3⟩ := hmeet false v hv (-β σ) (by linarith)
        (by simpa [Skein.endSign] using hmem)
      refine ⟨false, ?_, rfl⟩
      have : β σ ≤ β (-1) := by
        rw [h1q.2]
        rw [div_le_iff₀ (by linarith)] at h3
        linarith
      simpa [Skein.endSign] using neg_le_neg (hmono.le_iff_le.1 this)
    · rw [hb, h.arcMap_zero] at hmem
      obtain ⟨y, hy, hye⟩ := hmem
      have hy4 : y ∈ coordBox 4 := fun l => (closedBall_subset_coordBox hy l).trans (by norm_num)
      obtain ⟨hcv, hc0, hsub, -⟩ := hχ v hv
      rw [ballMap_of_mem _ _ hy4] at hye
      have hyb : c v • y ∈ coordBox (5 * c v) := fun l => by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc0]
        nlinarith [hy4 l]
      have hlim := tendsto_atBot_of_mem_box hcv (by linarith) hsub ⟨_, hyb, hye⟩
      simp only [H.flow_zero_eq hp] at hlim
      exact absurd hv (LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one
        (tendsto_nhds_unique tendsto_const_nhds hlim ▸ hp))
    · obtain ⟨rfl, h3⟩ := hmeet true v hv (β σ) hb (by simpa [Skein.endSign] using hmem)
      refine ⟨true, ?_, rfl⟩
      have : β 1 ≤ β σ := by
        rw [h1q.1]
        rw [div_le_iff₀ hb] at h3
        linarith
      simpa [Skein.endSign] using hmono.le_iff_le.1 this
  · obtain ⟨t, rfl⟩ := h.exists_eq_arcMap hlim
    have h1t := h1q
    by_cases htm : t ∈ Icc (β (-1)) (β 1)
    · obtain ⟨σ, hσ, rfl⟩ :=
        intermediate_value_Icc (by norm_num) hβ.continuous.continuousOn htm
      exact .inl ⟨σ, abs_le.2 hσ, hTG σ ((abs_le.2 hσ).trans (by norm_num))⟩
    refine .inr ?_
    rcases not_and_or.1 htm with ht | ht
    · rw [not_le, h1q.2] at ht
      have ht0 : t < 0 := by linarith [hA false]
      have hr : 0 < A false / -t := div_pos (hA false) (by linarith)
      have hr3 : A false / -t ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      refine ⟨false, _, ⟨hr.le, hr3⟩, ?_⟩
      rw [hray false _ hr (by linarith), div_div_cancel₀ (hA false).ne']
      simp [Skein.endSign]
    · rw [not_le, h1q.1] at ht
      have ht0 : 0 < t := by linarith [hA true]
      have hr : 0 < A true / t := div_pos (hA true) ht0
      have hr3 : A true / t ≤ 3 := by rw [div_le_iff₀ ht0]; linarith
      refine ⟨true, _, ⟨hr.le, hr3⟩, ?_⟩
      rw [hray true _ hr (by linarith), div_div_cancel₀ (hA true).ne']
      simp [Skein.endSign]

namespace EdgeTube

variable {χ : M.carrier → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
  {c : M.carrier → ℝ} {p : M.carrier}

/-- Thin slabs of the tube over a compact part of the axis stay in an open set around its image. -/
theorem eventually_map_mem (T : EdgeTube o H χ c p) {J : Set ℝ} (hJ : IsCompact J)
    (hJsub : J ⊆ Icc (-(12 / 5)) (12 / 5)) {N : Set M.carrier} (hN : IsOpen N)
    (hmem : ∀ σ ∈ J, T.map (axisPoint σ) ∈ N) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ y, slabBox w y 0 ∈ J → T.map (slabBox w y) ∈ N := by
  filter_upwards [eventually_slabBox_mem hJ
    (T.contMDiffOn.continuousOn.isOpen_inter_preimage T.isOpen_domain hN) (by
      rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨T.axis_subset ⟨σ, hJsub hσ, rfl⟩, hmem σ hσ⟩)] with w hw y hy
  exact (hw y hy).2

/-- The axis segment of the tube has compact image. -/
theorem isCompact_axis (T : EdgeTube o H χ c p) :
    IsCompact ((fun σ => T.map (axisPoint σ)) '' Icc (-2) 2) :=
  isCompact_Icc.image_of_continuousOn (T.contMDiffOn.continuousOn.comp
    contDiff_axisPoint.continuous.continuousOn fun σ hσ =>
      T.axis_subset ⟨σ, ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, rfl⟩)

end EdgeTube

/-- Squeezing keeps the first coordinate of a point of the closed slab. -/
theorem slabBox_apply_zero {w : ℝ} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Skein.closedSlab) :
    slabBox w y 0 = y 0 := by
  simp [slabBox_of_mem w hy]

/-- **The thickened lower graph.** Straight at the sources, the lower graph is the spine of a
graph model in any given neighbourhood. -/
theorem exists_graphModel (o : ManifoldOrientation (𝓡 3) M.carrier)
    (hH : H.HasBranchesToExtrema) (hs : IsStraight H) {U : Set M.carrier} (hU : IsOpen U)
    (hGU : H.lowGraph ⊆ U) :
    ∃ Γ : Skein.GraphModel o, Γ.spine = H.lowGraph ∧ Γ.closedRegion ⊆ U := by
  classical
  have hch : ∀ q, ∃ χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)), ∃ c : ℝ,
      q ∈ H.zeros 0 → (IsLinearChart H.field q 0 χ ∧ 0 < c ∧ coordBox (5 * c) ⊆ χ.target ∧
        ∀ y ∈ coordBox (5 * c), χ.symm y ∈ H.lowGraph → y 2 = 0) ∧
        PreservesOrientationAt (standardOrientation 3) o χ.symm 0 ∧
        χ.symm '' coordBox (5 * c) ⊆ U := fun q => by
    by_cases hq : q ∈ H.zeros 0
    · obtain ⟨χ, r, h1, h2, h3, h4, h5, h6⟩ :=
        (hs q hq).exists_flat_chart o hU (hGU (Or.inl hq))
      have e : 5 * (r / 5) = r := by ring
      exact ⟨χ, r / 5, fun _ => ⟨⟨h1, by linarith, by rwa [e], by rwa [e]⟩, h2, by rwa [e]⟩⟩
    · exact ⟨chartAt _ q, 0, fun h => absurd h hq⟩
  choose χ c hχall using hch
  have hχ : ∀ q ∈ H.zeros 0, _ := fun q hq => (hχall q hq).1
  have hpos : ∀ q ∈ H.zeros 0, _ := fun q hq => (hχall q hq).2.1
  have hball : ∀ v : {q // q ∈ H.zeros 0},
      Skein.IsPositiveEmbedding o (ballMap (χ v.1) (c v.1)) := fun v =>
    isPositiveEmbedding_ballMap (hχ _ v.2).1 (hpos _ v.2) (hχ _ v.2).2.1 (hχ _ v.2).2.2.1
  have hbox : ∀ q ∈ H.zeros 0, ∀ y,
      ballMap (χ q) (c q) y ∈ (χ q).symm '' coordBox (5 * c q) := fun q hq y =>
    mem_image_of_mem _ (coordMap_squash_mem (hχ q hq).2.1.le y)
  have hlim : ∀ q ∈ H.zeros 0, ∀ y,
      Tendsto (fun t => H.flow t (ballMap (χ q) (c q) y)) atBot (𝓝 q) := fun q hq y =>
    tendsto_atBot_of_mem_box (hχ q hq).1 (by linarith [(hχ q hq).2.1]) (hχ q hq).2.2.1
      (hbox q hq y)
  have hdisj : ∀ v v' : {q // q ∈ H.zeros 0}, v ≠ v' →
      Disjoint (ballMap (χ v.1) (c v.1) '' closedBall 0 3)
        (ballMap (χ v'.1) (c v'.1) '' closedBall 0 3) := fun v v' hne => by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, -, rfl⟩ ⟨y', -, e⟩
    exact hne (Subtype.ext (tendsto_nhds_unique (hlim _ v.2 y) (e ▸ hlim _ v'.2 y')))
  have T : ∀ e : {p // p ∈ H.zeros 1}, EdgeTube o H χ c e.1 := fun e =>
    (exists_edgeTube (o := o) hH e.2 hpos hχ).some
  have hK : ∀ v : {q // q ∈ H.zeros 0},
      IsClosed (ballMap (χ v.1) (c v.1) '' closedBall 0 3) := fun v =>
    ((isCompact_closedBall _ _).image (hball v).1.continuous).isClosed
  have hlow : ∀ (e : {p // p ∈ H.zeros 1}) σ, |σ| ≤ 12 / 5 →
      (T e).map (axisPoint σ) ∈ H.lowGraph := fun e σ hσ =>
    .inr ⟨e.1, e.2, (T e).tendsto_axis σ hσ⟩
  have hsep : ∀ e e' : {p // p ∈ H.zeros 1}, e ≠ e' →
      SeparatedNhds ((fun σ => (T e).map (axisPoint σ)) '' Icc (-2) 2)
        ((fun σ => (T e').map (axisPoint σ)) '' Icc (-2) 2) := fun e e' hne => by
    refine SeparatedNhds.of_isCompact_isCompact (T e).isCompact_axis (T e').isCompact_axis
      (disjoint_left.2 ?_)
    rintro _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, e0⟩
    have hτ' := (T e').tendsto_axis τ ((abs_le.2 hτ).trans (by norm_num))
    simp only at e0
    rw [e0] at hτ'
    exact hne (Subtype.ext (tendsto_nhds_unique
      ((T e).tendsto_axis σ ((abs_le.2 hσ).trans (by norm_num))) hτ'))
  have hI : Icc (-2 : ℝ) 2 ⊆ Icc (-(12 / 5)) (12 / 5) := Icc_subset_Icc (by norm_num) (by norm_num)
  -- the conditions on the width
  have E1 : ∀ e, ∀ᶠ w in 𝓝[>] (0 : ℝ), Skein.IsPositiveEmbedding o ((T e).map ∘ slabBox w) ∧
      w ≤ (T e).width ∧ ∀ y ∈ Skein.closedSlab, (T e).map (slabBox w y) ∈ U := fun e => by
    filter_upwards [isPositiveEmbedding_comp_slabBox (T e).isOpen_domain (T e).axis_subset
      (T e).contMDiffOn (T e).injOn (T e).positive,
      Ioc_mem_nhdsGT (T e).width_pos,
      (T e).eventually_map_mem isCompact_Icc hI hU fun σ hσ =>
        hGU (hlow e σ ((abs_le.2 hσ).trans (by norm_num)))] with w h1 h2 h3
    exact ⟨h1, h2.2, fun y hy => h3 y (by rw [slabBox_apply_zero hy]; exact abs_le.1 hy.1)⟩
  have E2 : ∀ e e' : {p // p ∈ H.zeros 1}, ∀ᶠ w in 𝓝[>] (0 : ℝ), e ≠ e' →
      Disjoint ((T e).map '' (slabBox w '' Skein.closedSlab))
        ((T e').map '' (slabBox w '' Skein.closedSlab)) := fun e e' => by
    by_cases hne : e = e'
    · exact .of_forall fun _ h => absurd hne h
    obtain ⟨N, N', hN, hN', hsub, hsub', hd⟩ := hsep e e' hne
    filter_upwards [(T e).eventually_map_mem isCompact_Icc hI hN fun σ hσ =>
        hsub (mem_image_of_mem _ hσ),
      (T e').eventually_map_mem isCompact_Icc hI hN' fun σ hσ =>
        hsub' (mem_image_of_mem _ hσ)] with w h1 h2 _
    refine hd.mono ?_ ?_ <;> rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    · exact h1 y (by rw [slabBox_apply_zero hy]; exact abs_le.1 hy.1)
    · exact h2 y (by rw [slabBox_apply_zero hy]; exact abs_le.1 hy.1)
  have E3 : ∀ (e : {p // p ∈ H.zeros 1}) (v : {q // q ∈ H.zeros 0}), ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ∀ y ∈ Skein.closedSlab, (T e).map (slabBox w y) ∈ ballMap (χ v.1) (c v.1) '' closedBall 0 3 →
        ∃ s, 1 / 2 ≤ Skein.endSign s * y 0 ∧ (T e).endPoint s = v.1 := fun e v => by
    set J : Set ℝ := {σ ∈ Icc (-2 : ℝ) 2 | ∀ s, (T e).endPoint s = v.1 →
      Skein.endSign s * σ ≤ 3 / 4}
    have hJc : IsCompact J := by
      have hcl : IsClosed {σ : ℝ | ∀ s, (T e).endPoint s = v.1 →
          Skein.endSign s * σ ≤ 3 / 4} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun s => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) continuous_const
      exact isCompact_Icc.inter_right hcl
    filter_upwards [(T e).eventually_map_mem hJc (fun σ hσ => hI hσ.1) (hK v).isOpen_compl
      fun σ hσ hm => by
        obtain ⟨s, h1, h2⟩ := (T e).hit σ ((abs_le.2 hσ.1).trans (by norm_num)) v.1 v.2 hm
        linarith [hσ.2 s h2]] with w hw y hy hm
    by_contra hcon
    push Not at hcon
    refine hw y ?_ hm
    rw [slabBox_apply_zero hy]
    refine ⟨abs_le.1 hy.1, fun s hs => ?_⟩
    by_contra hlt
    exact hcon s (by linarith) hs
  obtain ⟨w, ⟨hw1, hw2⟩, hwI, hw3⟩ : ∃ w : ℝ, (_ ∧ _) ∧ w ∈ Ioc (0 : ℝ) (1 / 4) ∧ _ :=
    (((eventually_all.2 E1).and (eventually_all.2 fun e => eventually_all.2 (E2 e))).and
      ((eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) fun _ h => h).and
        (eventually_all.2 fun e => eventually_all.2 (E3 e)))).exists
  have htube : ∀ e s, ∀ y ∈ Skein.closedSlab, 1 / 2 ≤ Skein.endSign s * y 0 →
      (T e).map (slabBox w y) = ballMap (χ ((T e).endPoint s)) (c ((T e).endPoint s))
        (Skein.portMap w ((T e).angle s) s y) := fun e s y hy h => by
    obtain ⟨h0, h1, h2⟩ := hy
    rw [slabBox_of_mem w ⟨h0, h1, h2⟩, portMap_eq_portMap_one w]
    refine (T e).eq_port s _ (by simpa using h) ?_ ?_ ?_
    · simpa using (le_abs_self _).trans ((abs_mul _ _).trans_le (by
        cases s <;> simpa [Skein.endSign] using h0))
    · simp only [Matrix.cons_val, abs_mul, abs_of_pos hwI.1]
      exact (mul_le_of_le_one_right hwI.1.le h1).trans (hw1 e).2.1
    · simp only [Matrix.cons_val, abs_mul, abs_of_pos hwI.1]
      exact (mul_le_of_le_one_right hwI.1.le h2).trans (hw1 e).2.1
  let Γ : Skein.GraphModel o :=
    { Vertex := {q // q ∈ H.zeros 0}
      Edge := {p // p ∈ H.zeros 1}
      endPoint := fun a => ⟨(T a.1).endPoint a.2, (T a.1).endPoint_mem a.2⟩
      angle := fun a => (T a.1).angle a.2
      width := w
      width_pos := hwI.1
      width_le := hwI.2
      ball := fun v => ballMap (χ v.1) (c v.1)
      tube := fun e => (T e).map ∘ slabBox w
      isPositiveEmbedding_ball := hball
      isPositiveEmbedding_tube := fun e => (hw1 e).1
      disjoint_ball := hdisj
      disjoint_tube := fun e e' hne => by
        simpa only [image_comp] using hw2 e e' hne
      tube_eq_ball := fun e s y hy h => htube e s y hy h
      eq_portMap_of_ball_eq_tube := fun v e y hy z hz h => by
        obtain ⟨s, h1, h2⟩ := hw3 e v z hz ⟨y, hy, h⟩
        refine ⟨s, h1, Subtype.ext h2, (hball v).1.injective ?_⟩
        show ballMap (χ v.1) (c v.1) y = ballMap (χ v.1) (c v.1) _
        rw [h]
        show (T e).map (slabBox w z) = _
        rw [htube e s z hz h1, h2] }
  have hc0 : ∀ v : {q // q ∈ H.zeros 0}, ballMap (χ v.1) (c v.1) 0 = v.1 := fun v => by
    obtain ⟨hc, -, -, -⟩ := hχ _ v.2
    rw [ballMap_of_mem _ _ (fun l => by simp), smul_zero, ← hc.map_center,
      (χ v.1).left_inv hc.mem_source]
  have haxis : ∀ (e : {p // p ∈ H.zeros 1}) t, |t| ≤ 2 →
      slabBox w !₂[t, 0, 0] = axisPoint t := fun e t ht => by
    rw [slabBox_of_mem w ⟨by simpa using ht, by simp, by simp⟩]
    ext l
    fin_cases l <;> simp [axisPoint]
  refine ⟨Γ, subset_antisymm (union_subset (union_subset ?_ ?_) ?_) ?_, ?_⟩
  · refine iUnion_subset fun v => singleton_subset_iff.2 ?_
    show ballMap (χ v.1) (c v.1) 0 ∈ _
    rw [hc0 v]
    exact .inl v.2
  · rintro x hx
    obtain ⟨⟨e, s⟩, r, ⟨hr0, hr⟩, rfl⟩ := mem_iUnion.1 hx
    rcases hr0.lt_or_eq with hr0 | rfl
    · exact (T e).radius s r hr0 hr
    · show ballMap _ _ ((0 : ℝ) • _) ∈ _
      rw [zero_smul, hc0 ⟨_, (T e).endPoint_mem s⟩]
      exact .inl ((T e).endPoint_mem s)
  · rintro x hx
    obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    show (T e).map (slabBox w _) ∈ _
    rw [haxis e t ((abs_le.2 ht).trans one_le_two)]
    exact hlow e t ((abs_le.2 ht).trans (by norm_num))
  · rintro x (hx | ⟨p, hp, hx⟩)
    · exact .inl (.inl (mem_iUnion.2 ⟨⟨x, hx⟩, (hc0 ⟨x, hx⟩).symm⟩))
    · rcases (T ⟨p, hp⟩).branch x (.inr ⟨p, hp, hx⟩) hx with ⟨σ, hσ, rfl⟩ | ⟨s, r, hr, rfl⟩
      · refine .inr (mem_iUnion.2 ⟨⟨p, hp⟩, σ, abs_le.1 hσ, ?_⟩)
        show (T _).map (slabBox w _) = _
        rw [haxis ⟨p, hp⟩ σ (hσ.trans one_le_two)]
      · exact .inl (.inr (mem_iUnion.2 ⟨(⟨p, hp⟩, s), r, hr, rfl⟩))
  · refine union_subset (iUnion_subset fun v => ?_) (iUnion_subset fun e => ?_)
    · rintro _ ⟨y, -, rfl⟩
      exact (hχall _ v.2).2.2 (hbox _ v.2 y)
    · rintro _ ⟨y, hy, rfl⟩
      exact (hw1 e).2.2 y hy

end Canon.GraphSplitting
