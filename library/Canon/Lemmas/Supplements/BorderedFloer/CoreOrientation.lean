/-
Parametrisations of the boundary that agree on the cores of the handles.
-/
import Canon.BorderedFloer.TorusBoundary
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Hex.TorusParametrisation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Orientation
import Canon.Lemmas.FurtherNotions.SolidTorusInvariant
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.HyperplaneSides
import Canon.Lemmas.Topology.RayOrder

/-!
# The cores of the handles fix the orientation

Two parametrisations of the boundary of a three-manifold by the surface of a pointed matched
circle that agree on the cores of the handles, closed up through the centre of the disc, preserve
the same orientation of the manifold.  For the torus this ties the orientation of a bordered
manifold to the parametrisation of its boundary by the plane.

## Main results

* `Supplements.CoreOrientation.isBorderedManifold_of_eqOn_rays`: a second parametrisation that
  agrees on the cores preserves the same orientation.
* `Supplements.CoreOrientation.orientation_eq_of_agreeOnCores`: the parametrisation of the
  boundary by the plane determines the orientation of the manifold.
* `Supplements.CoreOrientation.preservesOrientationAt_plane`: the parametrisation by the plane
  carries the usual orientation of the plane to the boundary orientation.
* `Supplements.CoreOrientation.orientation_eq_neg_of_reflection`: a reflection of the plane
  reverses the orientation of the manifold.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Metric Function BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace Supplements.CoreOrientation

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A homeomorphism of the surface of a circle that keeps the centre, read in the disc. -/
theorem exists_germ (F : Z.Surface ≃ₜ Z.Surface) (h0 : F (Z.planePoint 0) = Z.planePoint 0) :
    ∃ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ (0 : ℂ) ∈ U ∧ U ⊆ ball 0 1 ∧ ContinuousOn g U ∧
      InjOn g U ∧ g 0 = 0 ∧ ∀ z ∈ U, ‖g z‖ < 1 ∧ F (Z.planePoint z) = Z.planePoint (g z) := by
  have hE := Z.isOpenEmbedding_discEmb
  have : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  set e := hE.toOpenPartialHomeomorph
  have hFc : ContinuousOn (fun z => F (Z.planePoint z)) (ball 0 1) :=
    F.continuous.comp_continuousOn (Z.continuousOn_planePoint.mono ball_subset_closedBall)
  set U := ball (0 : ℂ) 1 ∩ (fun z => F (Z.planePoint z)) ⁻¹' range Z.discEmb
  have hU : IsOpen U := hFc.isOpen_inter_preimage isOpen_ball hE.isOpen_range
  have h00 : (0 : ℂ) ∈ U := ⟨mem_ball_self one_pos, ⟨0, mem_ball_self one_pos⟩, h0.symm⟩
  have hval : ∀ z ∈ U, Z.planePoint (e.symm (F (Z.planePoint z)) : ℂ) = F (Z.planePoint z) :=
    fun z hz => e.right_inv (x := F (Z.planePoint z)) (by simpa [e] using hz.2)
  refine ⟨fun z => (e.symm (F (Z.planePoint z)) : ℂ), U, hU, h00, inter_subset_left, ?_, ?_, ?_,
    fun z hz => ⟨mem_ball_zero_iff.1 (e.symm (F (Z.planePoint z))).2, (hval z hz).symm⟩⟩
  · exact continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.comp
      (hFc.mono inter_subset_left) fun z hz => by simpa [e] using hz.2)
  · intro a ha b hb hab
    refine Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 ha.1) (mem_ball_zero_iff.1 hb.1).le
      (F.injective ?_)
    rw [← hval a ha, ← hval b hb]
    exact congrArg Z.planePoint hab
  · exact Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 (e.symm (F (Z.planePoint 0))).2) (by simp)
      ((hval 0 h00).trans h0)

/-- **The rays to the points of the circle fix the orientation.**  A homeomorphism of the surface
that keeps every point of these rays preserves orientation at the centre. -/
theorem exists_isOrientationPreservingAt_of_rays (hk : 0 < k) (F : Z.Surface ≃ₜ Z.Surface)
    (hF : ∀ q : Fin (4 * k), ∀ r ∈ Icc (0 : ℝ) 1,
      F (Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k))) =
        Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k))) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ IsOrientationPreservingAt g 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), F (Z.planePoint z) = Z.planePoint (g z) := by
  have hk' : (0 : ℝ) < 4 * k := by positivity
  let w (q : ℕ) : Circle := Circle.exp (2 * π * (((q : ℝ) + 1 / 2) / (4 * k)))
  have hray : ∀ q < 4 * k, ∀ r ∈ Icc (0 : ℝ) 1,
      F (Z.planePoint ((r : ℂ) * w q)) = Z.planePoint ((r : ℂ) * w q) := fun q hq r hr => by
    have h := hF ⟨q, hq⟩ r hr
    rwa [Z.polar_eq_planePoint hr, ← Circle.coe_exp] at h
  have h0 : F (Z.planePoint 0) = Z.planePoint 0 := by
    simpa using hray 0 (by omega) 0 (by simp)
  obtain ⟨g, U, hU, hU0, hU1, hg, hgi, hg0, hgF⟩ := exists_germ F h0
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), F (Z.planePoint z) = Z.planePoint (g z) :=
    Filter.mem_of_superset (IsOpen.mem_nhds hU hU0) fun z hz => (hgF z hz).2
  refine (Complex.isOrientationPreservingAt_or_conj hU hg hgi hU0).elim
    (fun h => ⟨g, hg0, h, hev⟩) fun h => ?_
  -- the reflection in the first ray keeps this ray but not the next one
  exfalso
  set c : ℂ := ((w 0 ^ 2 : Circle) : ℂ)
  have ho : IsOrientationPreservingAt (fun z => c * conj (g z)) 0 :=
    ((BordismPresentation.GenusZero.isOrientationPreservingAt_affine (c := c)
      (Circle.coe_ne_zero _) 0 _).comp h).congr (Eventually.of_forall fun z => by simp)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU 0 hU0
  have hmem : ∀ {q : ℕ}, q < 4 * k → w q ∈ w '' Iio (4 * k) := fun hq => mem_image_of_mem w hq
  have key : w 0 ^ 2 * (w 1)⁻¹ = w 1 := by
    refine ho.eq_of_rays (by simp [hg0]) ((finite_Iio (4 * k)).image w)
      (σ := fun v => w 0 ^ 2 * v⁻¹) ?_ hρ ?_ (hmem (q := 0) (by omega)) (by simp [pow_two])
      (hmem (q := 1) (by omega))
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨if q = 0 then 0 else 4 * k - q, ?_, ?_⟩
      · simp only [mem_Iio] at hq ⊢
        split_ifs <;> omega
      · rw [eq_mul_inv_iff_mul_eq]
        rcases eq_or_ne q 0 with rfl | h0
        · rw [if_pos rfl, pow_two]
        · rw [if_neg h0, pow_two]
          simp only [w, ← Circle.exp_add]
          refine Circle.exp_eq_exp.2 ⟨1, ?_⟩
          rw [Nat.cast_sub (le_of_lt hq)]
          push_cast
          field_simp
          ring
    · rintro _ ⟨q, hq, rfl⟩ z hz hzρ
      have hzU : z ∈ U := hρU (mem_ball_zero_iff.2 hzρ)
      have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 (hU1 hzU)).le
      have hiff : c * conj (g z) = ‖c * conj (g z)‖ * ((w 0 ^ 2 * (w q)⁻¹ : Circle) : ℂ) ↔
          g z = ‖g z‖ * w q := by
        rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj, Circle.coe_mul,
          Circle.coe_inv_eq_conj, mul_left_comm, mul_right_inj' (Circle.coe_ne_zero _),
          ← (starRingEnd ℂ).injective.eq_iff]
        simp
      rw [hiff]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · have h1 := hray q hq ‖g z‖ ⟨norm_nonneg _, (hgF z hzU).1.le⟩
        rw [← e] at h1
        rwa [Z.eq_of_planePoint_eq (hgF z hzU).1 hz1
          (F.injective (h1.trans (hgF z hzU).2.symm))] at e
      · have h1 := hray q hq ‖z‖ ⟨norm_nonneg _, hz1⟩
        rw [← e, (hgF z hzU).2] at h1
        rwa [Z.eq_of_planePoint_eq (hgF z hzU).1 hz1 h1]
  have e : w 0 ^ 2 * (w 1)⁻¹ =
      Circle.exp (2 * (2 * π * ((0 + 1 / 2) / (4 * k))) - 2 * π * ((1 + 1 / 2) / (4 * k))) := by
    rw [two_mul, sub_eq_add_neg, Circle.exp_add, Circle.exp_add, Circle.exp_neg, pow_two]
    simp [w]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (e.symm.trans key)
  have h2 : 2 * (k * m : ℤ) = -1 := by
    push_cast at hm
    field_simp at hm
    have h3 : 2 * ((k : ℝ) * m) = -1 := by linarith
    exact_mod_cast h3
  generalize (k * m : ℤ) = x at h2
  omega

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y}

/-- **The cores of the handles fix the orientation.**  A second parametrisation of the boundary of
a bordered manifold that agrees with the first one on the rays to the points of the circle
preserves the same orientation. -/
theorem isBorderedManifold_of_eqOn_rays (hk : 0 < k) {ψ ψ' : Z.Surface → Y}
    (h : IsBorderedManifold Z o ψ)
    (h' : Topology.IsEmbedding ψ' ∧ range ψ' = (𝓡∂ 3).boundary Y)
    (he : ∀ q : Fin (4 * k), ∀ r ∈ Icc (0 : ℝ) 1,
      ψ' (Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k))) =
        ψ (Surface.polar Z r (((q : ℝ) + 1 / 2) / (4 * k)))) :
    IsBorderedManifold Z o ψ' := by
  refine ⟨h.compactSpace, h.connectedSpace, h', ?_⟩
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary Y) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 Y
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 Y
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary Y) := Manifold.BoundaryChart.isManifold_boundary 3 Y
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o
  obtain ⟨hi, hr⟩ := h.isEmbedding_boundary
  let β : Z.Surface ≃ₜ (𝓡∂ 3).boundary Y := hi.toHomeomorph.trans (Homeomorph.setCongr hr)
  let β' : Z.Surface ≃ₜ (𝓡∂ 3).boundary Y := h'.1.toHomeomorph.trans (Homeomorph.setCongr h'.2)
  obtain ⟨g, hg0, hg, hev⟩ := exists_isOrientationPreservingAt_of_rays hk (β'.trans β.symm)
    fun q r hr => by
      rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
      exact Subtype.ext (he q r hr)
  have h1 := (preservesBoundaryOrientation_iff hcs hoB β).1 h.orientation
  refine (preservesBoundaryOrientation_iff hcs hoB β').2 ?_
  refine (_root_.Surface.PreservesOrientationAt.comp_right (g := g) (z := 0)
    (by rwa [hg0]) hg).congr (hev.mono fun z hz => ?_)
  rw [comp_apply, ← hz]
  exact β.apply_symm_apply _

variable {φ : ℝ × ℝ → Y} {ψ : torusCircle.Surface → Y}

/-- **The orientation of a manifold with torus boundary is that of its parametrisation.**  If a
parametrisation by the polygon of the torus agrees on the cores with one by the plane and borders
the oriented manifold, then the parametrisation by the plane, read on the polygon, carries its
orientation to the boundary orientation. -/
theorem isBorderedManifold_torusParametrisation
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary Y) φ) (hA : AgreeOnCores φ ψ)
    (h : IsBorderedManifold torusCircle o ψ) :
    IsBorderedManifold torusCircle o (torusParametrisation φ) := by
  have hA' : AgreeOnCores φ (torusParametrisation φ) :=
    agreeOnCores_of_polygon fun x => (torusParametrisation_mk hφ x).symm
  refine isBorderedManifold_of_eqOn_rays one_pos h
    ⟨isEmbedding_torusParametrisation hφ, range_torusParametrisation hφ⟩ fun q r hr => ?_
  obtain ⟨h1, h3, h5, h7⟩ := hA r hr
  obtain ⟨k1, k3, k5, k7⟩ := hA' r hr
  have hq : (((q : ℝ) + 1 / 2) / (4 * (1 : ℕ)) : ℝ) = 1 / 8 ∨
      (((q : ℝ) + 1 / 2) / (4 * (1 : ℕ)) : ℝ) = 3 / 8 ∨
      (((q : ℝ) + 1 / 2) / (4 * (1 : ℕ)) : ℝ) = 5 / 8 ∨
      (((q : ℝ) + 1 / 2) / (4 * (1 : ℕ)) : ℝ) = 7 / 8 := by
    fin_cases q <;> norm_num
  rcases hq with e | e | e | e <;> rw [e]
  exacts [k1.trans h1.symm, k3.trans h3.symm, k5.trans h5.symm, k7.trans h7.symm]

/-- The orientation of a manifold with torus boundary is determined by the parametrisation of the
boundary by the plane. -/
theorem orientation_eq_of_agreeOnCores {o' : Manifold.Orientation (𝓡∂ 3) Y}
    {ψ' : torusCircle.Surface → Y} (hφ : IsBorderedStructure ((𝓡∂ 3).boundary Y) φ)
    (hA : AgreeOnCores φ ψ) (h : IsBorderedManifold torusCircle o ψ) (hA' : AgreeOnCores φ ψ')
    (h' : IsBorderedManifold torusCircle o' ψ') : o = o' :=
  orientation_eq_of_isBorderedManifold (isBorderedManifold_torusParametrisation hφ hA h)
    (isBorderedManifold_torusParametrisation hφ hA' h')

/-- The map from the polygon to the plane preserves orientation. -/
theorem isOrientationPreservingAt_torusCoord :
    IsOrientationPreservingAt (fun z => (⟨(torusCoord z).1, (torusCoord z).2⟩ : ℂ)) 0 := by
  set c : ℂ := ⟨-1 / 2, -1 / 2⟩
  have hc : c ≠ 0 := fun h => by simpa [c] using congrArg Complex.re h
  have hT : ∀ z, (⟨(torusCoord z).1, (torusCoord z).2⟩ : ℂ) =
      ((‖z‖ / (|z.re| + |z.im|) : ℝ) : ℂ) * (c * z) := fun z => by
    apply Complex.ext <;>
      simp [torusCoord, TorusSurface.squareCoord, TorusSurface.toSquare, c] <;> ring
  have hcont : Continuous fun z => (⟨(torusCoord z).1, (torusCoord z).2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_torusCoord
  refine (BordismPresentation.GenusZero.isOrientationPreservingAt_affine hc 0 0).of_segment one_pos
    (by fun_prop) hcont.continuousOn fun t ht y hy => ?_
  have hy0 : y ≠ 0 := hy.2
  have hpos : 0 < ‖y‖ / (|y.re| + |y.im|) :=
    div_pos (norm_pos_iff.2 hy0) (TorusSurface.abs_add_abs_pos hy0)
  have e : (1 - t) • ((c * y + 0) - (c * 0 + 0)) +
      t • ((⟨(torusCoord y).1, (torusCoord y).2⟩ : ℂ) - ⟨(torusCoord 0).1, (torusCoord 0).2⟩) =
      (((1 - t) + t * (‖y‖ / (|y.re| + |y.im|)) : ℝ) : ℂ) * (c * y) := by
    rw [hT, hT]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [e]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (mul_ne_zero hc hy0)
  rcases ht.1.eq_or_lt with rfl | h0
  · simp
  · have := mul_pos h0 hpos
    linarith [ht.2]

/-- **The parametrisation by the plane carries the usual orientation of the plane to the boundary
orientation**, outward normal first. -/
theorem preservesOrientationAt_plane [cs : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      ((𝓡∂ 3).boundary Y)] [IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary Y)]
    {oB : Manifold.Orientation (𝓡 2) ((𝓡∂ 3).boundary Y)}
    (hcs : Manifold.BoundaryStatement.ChartsRestrict (n := 3) cs)
    (hoB : oB.IsBoundary Subtype.val o) (hφ : IsBorderedStructure ((𝓡∂ 3).boundary Y) φ)
    (hA : AgreeOnCores φ ψ) (h : IsBorderedManifold torusCircle o ψ) :
    _root_.Surface.PreservesOrientationAt oB (fun w : ℂ =>
      (⟨φ (w.re, w.im), hφ.range_eq ▸ mem_range_self _⟩ : (𝓡∂ 3).boundary Y)) 0 := by
  have h' := isBorderedManifold_torusParametrisation hφ hA h
  obtain ⟨hi, hr⟩ := h'.isEmbedding_boundary
  let β : torusCircle.Surface ≃ₜ (𝓡∂ 3).boundary Y :=
    hi.toHomeomorph.trans (Homeomorph.setCongr hr)
  have h1 := (preservesBoundaryOrientation_iff hcs hoB β).1 h'.orientation
  have hT := isOrientationPreservingAt_torusCoord
  set T : ℂ → ℂ := fun z => ⟨(torusCoord z).1, (torusCoord z).2⟩
  have hTc : Continuous T := Complex.equivRealProdCLM.symm.continuous.comp continuous_torusCoord
  have hTi : Injective T := fun a b e => TorusSurface.squareCoord_injective <| by
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [T, torusCoord, neg_inj] at e1 e2
    exact Prod.ext e2 e1
  have hT0 : T 0 = 0 := by
    simp [T, torusCoord, TorusSurface.squareCoord, TorusSurface.toSquare, Complex.ext_iff]
  obtain ⟨κ, hκ, hκc, hTκ, -⟩ :=
    LocalDegree.exists_local_inverse isOpen_univ hTc.continuousOn hTi.injOn (mem_univ (0 : ℂ))
  have hκo := hT.of_leftInverse hκ hκc hTκ
  rw [hT0] at hκ hκc hTκ hκo
  refine (_root_.Surface.PreservesOrientationAt.comp_right (by rwa [hκ]) hκo).congr ?_
  have hκ1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖κ z‖ < 1 := by
    have h0 : ContinuousAt (fun z => ‖κ z‖) 0 := hκc.self_of_nhds.norm
    exact h0.eventually_lt continuousAt_const (by simp [hκ])
  filter_upwards [hTκ, hκ1] with z hz hz1
  refine Subtype.ext ?_
  change torusParametrisation φ (torusCircle.planePoint (κ z)) = φ (z.re, z.im)
  rw [torusParametrisation_planePoint hφ hz1.le]
  exact congrArg φ (Prod.ext (congrArg Complex.re hz) (congrArg Complex.im hz))

/-- **A reflection of the plane reverses the orientation of the manifold.** -/
theorem orientation_eq_neg_of_reflection {o' : Manifold.Orientation (𝓡∂ 3) Y}
    {φ' : ℝ × ℝ → Y} {ψ' : torusCircle.Surface → Y}
    (hr : ∀ x y, φ' (x, y) = φ (-x, y)) (hφ : IsBorderedStructure ((𝓡∂ 3).boundary Y) φ)
    (hA : AgreeOnCores φ ψ) (h : IsBorderedManifold torusCircle o ψ)
    (hφ' : IsBorderedStructure ((𝓡∂ 3).boundary Y) φ') (hA' : AgreeOnCores φ' ψ')
    (h' : IsBorderedManifold torusCircle o' ψ') : o' = -o := by
  have := h.connectedSpace
  refine (Manifold.Orientation.eq_or_eq_neg o' o).resolve_left ?_
  rintro rfl
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary Y) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 Y
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 Y
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary Y) := Manifold.BoundaryChart.isManifold_boundary 3 Y
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o'
  have h1 := preservesOrientationAt_plane hcs hoB hφ hA h
  have h2 := preservesOrientationAt_plane hcs hoB hφ' hA' h'
  refine BordismPresentation.not_preservesOrientationAt_conj h1 ?_
  rw [map_zero]
  refine (_root_.Surface.PreservesOrientationAt.comp_right (g := fun w : ℂ => -1 * w + 0) (z := 0)
    (by simpa using h2) (BordismPresentation.GenusZero.isOrientationPreservingAt_affine
      (neg_ne_zero.2 one_ne_zero) 0 0)).congr (Eventually.of_forall fun w => Subtype.ext ?_)
  simp [hr]

end Supplements.CoreOrientation

end
