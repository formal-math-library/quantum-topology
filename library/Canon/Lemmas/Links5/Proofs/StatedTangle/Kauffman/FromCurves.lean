/-
Skein triples of bands from Kauffman triples of framed curves.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.Profiles
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.StraightStrands
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.ThinPicture
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.Thickening
import Canon.Lemmas.Links5.Proofs.StatedTangle.Stack
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Skein.Bridge.Ribbon

/-!
# Skein triples of bands from triples of curves

Three stated tangles of framed curves which are a crossing and its two smoothings in a column have
thickenings which form a skein triple of tangles of bands.

## Main results

* `Links5.exists_isWindows`: the curves are run through at constant speed in the crossing.
* `Links5.exists_isSkeinTriple_of_isWindows`: the thickenings of such curves.
* `Links5.exists_isSkeinTriple_of_isStatedKauffmanTriple`: the classes of the tangles of a Kauffman
  triple contain the members of a skein triple.
-/

open Set Function Filter Skein
open Canon.Skein (FramedPoint TangleClass modelBox planePoint AgreesInColumn IsColumn
  IsPositivePlaneChart IsPlaneChartMap IsStatedKauffmanTriple)
open Skein.Bridge (thinMap)
open Skein.KRel (coreDom)
open Skein.MarkedBridge (IsWindows curvePoint crossStrip crossAxis)
open scoped Manifold ContDiff Topology

namespace Links5

/-! ### The squeeze of the cube -/

section Squeeze

variable {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk' : ∀ x, 0 < deriv k x)
  (h2 : ∀ x, |x| ≤ 2 → k x = x)

include hk' h2 in
/-- The squeeze maps the middle lines of the crossing to themselves. -/
theorem thinMap_crossStrip (w : Fin 2) (X : ℝ) :
    thinMap k (fun p => p 2) (crossStrip w (X, 0)) = crossStrip w (k X, 0) := by
  have h0 : k (0 / 4) = 0 / 4 := h2 _ (by norm_num)
  have hh : |hill X| ≤ 2 := by
    rw [abs_of_nonneg (hill_nonneg X)]
    linarith [hill_le_one X]
  have e := Bridge.hill_squeeze hk' h2 X
  ext i
  fin_cases w <;> fin_cases i
  exacts [rfl, h0, (h2 _ hh).trans e.symm, h0, rfl,
    (h2 _ ((abs_neg _).trans_le hh)).trans (congrArg Neg.neg e.symm)]

include hk' in
theorem injective_thinMap_two : Injective (thinMap k fun p => p 2) :=
  Bridge.injective_thinMap (strictMono_of_deriv_pos hk').injective fun _ _ _ _ h => h

include hk' h2 in
/-- Only points of the middle lines of the crossing are squeezed onto these lines. -/
theorem eq_crossStrip_of_thinMap_eq {p : EuclideanSpace ℝ (Fin 3)} {w : Fin 2} {X : ℝ}
    (h : thinMap k (fun p => p 2) p = crossStrip w (X, 0)) :
    p = crossStrip w (p (crossAxis w), 0) := by
  refine injective_thinMap_two hk' (h.trans ?_)
  rw [thinMap_crossStrip hk' h2]
  have e := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q (crossAxis w)) h
  rw [MarkedBridge.crossStrip_crossAxis] at e
  refine congrArg (fun x => crossStrip w (x, 0)) (e.symm.trans ?_)
  fin_cases w <;> rfl

include hk in
theorem contDiff_thinMap_two : ContDiff ℝ ∞ (thinMap k fun p => p 2) :=
  Bridge.contDiff_thinMap hk
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

include hk hk' in
/-- The squeeze has bijective derivatives. -/
theorem bijective_mfderiv_thinMap_two (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (thinMap k fun p => p 2) p) := by
  have hζ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hpos : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (thinMap k fun p => p 2) p := by
    refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    rw [Bridge.det_fderiv_thinMap hk hζ]
    refine mul_pos (mul_pos (hk' _) (hk' _)) (mul_pos (hk' _) ?_)
    rw [show (fun p : EuclideanSpace ℝ (Fin 3) => p 2) =
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    simp
  obtain ⟨A, hA, -⟩ := hpos
  rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) (thinMap k fun p => p 2) p) = A from
    funext fun v => (hA v).symm]
  exact A.bijective

include hk hk' in
theorem isOpenEmbedding_thinMap_two : Topology.IsOpenEmbedding (thinMap k fun p => p 2) :=
  .of_continuous_injective_isOpenMap (contDiff_thinMap_two hk).continuous
    (injective_thinMap_two hk') (Manifold.isOpenMap_of_bijective_mfderiv
      ((contDiff_thinMap_two hk).contMDiff.of_le (by simp)) (bijective_mfderiv_thinMap_two hk hk'))

end Squeeze

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ} {K : Set (FramedPoint F)}
  {E : Set ((F × ℝ) × ℤˣ)} {k : ℝ → ℝ} (hk' : ∀ x, 0 < deriv k x)
  (h2 : ∀ x, |x| ≤ 2 → k x = x) (h3 : ∀ x, 14 / 5 ≤ |x| → k x = 5 / 6 * x)

include hk' h3 in
/-- The squeeze keeps the cube of half side `4`. -/
theorem abs_squeeze_lt {x : ℝ} (hx : |x| < 4) : |k x| < 4 := by
  have hm := strictMono_of_deriv_pos hk'
  have h4 : k 4 = 10 / 3 := (h3 4 (by norm_num)).trans (by norm_num)
  have h4' : k (-4) = -(10 / 3) := (h3 (-4) (by norm_num)).trans (by norm_num)
  have h1 := hm (abs_lt.1 hx).1
  have h1' := hm (abs_lt.1 hx).2
  rw [abs_lt]
  constructor <;> linarith

include hk' h2 h3 in
/-- A tangle with a crossing in a column has the framed points and the ends of one whose parameters
are affine along the two squeezed strands. -/
theorem exists_isWindows [T2Space F] (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K) (hk : ContDiff ℝ ∞ k)
    {γ : Canon.Skein.StatedTangle F}
    (hγ : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (cubePicture (1 / 4) 0) ∅ γ) :
    ∃ β : Canon.Skein.StatedTangle F, β.support = γ.support ∧ β.statedEnds = γ.statedEnds ∧
      ∃ ι τ v, IsWindows (cubeChart ψ c r (1 / 4) ∘ thinMap k fun p => p 2)
        (curvePoint β.loop β.arc) ι τ v := by
  have hl : (1 : ℝ) / 8 ≤ 1 / 4 := by norm_num
  have hlt : ∀ x, |x| < 4 → |k x| < 1 / (1 / 4) := fun x hx =>
    (abs_squeeze_lt hk' h3 hx).trans_le (by norm_num)
  refine exists_straight_strands γ ((isOpenEmbedding_cubeChart hψ hK.1.ne' hl).comp
    (isOpenEmbedding_thinMap_two hk hk')) ((contMDiff_cubeChart hψ).comp
      (contDiff_thinMap_two hk).contMDiff) (fun p => ?_) (fun p => hψ.isInteriorPoint _)
      (fun x hx p hp e => ?_) fun w => ?_
  · rw [mfderiv_comp p ((contMDiff_cubeChart hψ).mdifferentiableAt (by simp))
      ((contDiff_thinMap_two hk).contMDiff.mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_cubeChart hψ hK.1.ne' hl _).comp
      (bijective_mfderiv_thinMap_two hk hk' p)
  · obtain ⟨w, X, h⟩ := (mem_pictureCores_of_mem_support hψ hl (by norm_num) hK hγ hx
      (fun i => by fin_cases i <;> exact hlt _ (hp _)) e).1
    exact ⟨w, _, eq_crossStrip_of_thinMap_eq hk' h2 h⟩
  · refine ⟨_, mem_support_of_mem_pictureCores hl (by norm_num) hγ ⟨w, 0, rfl⟩ fun i => ?_, ?_⟩
    · exact MarkedBridge.abs_crossStrip_lt (by norm_num) (by norm_num) (by norm_num) i
    · rw [comp_apply, thinMap_crossStrip hk' h2, h2 0 (by norm_num)]

/-- The ends of a tangle with a picture in a column are not in the column. -/
theorem mem_support_of_mem_statedEnds (hψ : IsPlaneChartMap ψ) {l : ℝ} {j j' : Fin 3}
    {γ γ' : Canon.Skein.StatedTangle F}
    (hγ : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (cubePicture l j) ∅ γ)
    (hγ' : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (cubePicture l j') ∅ γ')
    {x : FramedPoint F} (hx : x ∈ γ.support) {ε : ℤˣ} (he : (x.proj, ε) ∈ γ.statedEnds) :
    x ∈ γ'.support := by
  obtain ⟨⟨i, b⟩, e⟩ := he
  have hb : x.proj.1 ∈ (𝓡∂ 2).boundary F :=
    congrArg (fun y => y.1.1) e ▸ γ.isTangleBand.end_boundary i b
  rcases hγ.1.subset hx with h | ⟨q, -, rfl⟩
  · exact hγ'.1.superset (.inl h)
  · exact absurd (hψ.isInteriorPoint _) fun h =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 h hb

include hk' h2 h3 in
/-- **Thin bands of a crossing of curves.**  Tangles with a crossing and its two smoothings in a
column, the crossing being run through at constant speed, have thickenings which form a skein
triple. -/
theorem exists_isSkeinTriple_of_isWindows [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F}
    (hψ : IsPositivePlaneChart o.toOther ψ) (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hchart : ∀ {w : ℝ}, 0 < w → w ≤ 1 → ∃ φ : EuclideanSpace ℝ (Fin 3) → F × ℝ,
      IsOrientedBall (thickenedOrientation o) φ ∧
        (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, φ (overRibbon (x, s)) =
          cubeChart ψ c r (1 / 4) !₂[k x, 0, hill (k x) + w * s / 4]) ∧
        (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, φ (underRibbon (y, s)) =
          cubeChart ψ c r (1 / 4) !₂[0, k y, -hill (k y) + w * s / 4]) ∧
        φ '' standardBall ⊆ cubeChart ψ c r (1 / 4) '' KauffmanSphere.crossBox ∧
        φ '' (ribbonCrossing ∩ standardBall) =
          cubeChart ψ c r (1 / 4) '' (Bridge.thinCrossing w ∩ KauffmanSphere.crossBox) ∧
        φ '' (ribbonASmoothing ∩ standardBall) = cubeChart ψ c r (1 / 4) ''
          (Bridge.thinRibbon w KauffmanSphere.zeroArcs ∩ KauffmanSphere.crossBox) ∧
        φ '' (ribbonBSmoothing ∩ standardBall) = cubeChart ψ c r (1 / 4) ''
          (Bridge.thinRibbon w KauffmanSphere.inftyArcs ∩ KauffmanSphere.crossBox))
    {γ : Fin 3 → Canon.Skein.StatedTangle F}
    (hγ : ∀ j, AgreesInColumn (ψ ∘ planePoint) modelBox c r K E (cubePicture (1 / 4) j) ∅ (γ j))
    {ι : Fin 2 → Fin (γ 0).numLoops ⊕ Fin (γ 0).numArcs} {τ v : Fin 2 → ℝ}
    (hwin : IsWindows (cubeChart ψ c r (1 / 4) ∘ thinMap k fun p => p 2)
      (curvePoint (γ 0).loop (γ 0).arc) ι τ v) :
    ∃ T : Fin 3 → StatedSurfaceTangle (𝓡∂ 2) F, StatedTangle.IsSkeinTriple o (T 0) (T 1) (T 2) ∧
      ∀ j, Thickens (γ j) (T j) := by
  have hψ' := hψ.isPlaneChartMap
  have hl : (1 : ℝ) / 8 ≤ 1 / 4 := by norm_num
  obtain ⟨R, hR, hT⟩ := exists_thickening γ
  choose w₀ hw₀ hT using hT
  have h0 : ∀ j, ∀ x ∈ (γ j).support, R x 0 = x.proj := by
    intro j x hx
    have hal := (hT j _ (hw₀ j) le_rfl).2
    rcases hx with hx | hx
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      simpa using hal.loop_core i t
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      simpa using hal.arc_core i t ht
  -- the half width
  have hA : IsOpen (cubeChart ψ c r (1 / 4) '' {p | ∀ i, |p i| < 3}) := by
    refine (isOpenEmbedding_cubeChart hψ' hK.1.ne' hl).isOpenMap _ ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hB : IsCompact (cubeChart ψ c r (1 / 4) '' KauffmanSphere.crossBox) :=
    Bridge.isCompact_crossBox.image (isOpenEmbedding_cubeChart hψ' hK.1.ne' hl).continuous
  have hBA : cubeChart ψ c r (1 / 4) '' KauffmanSphere.crossBox ⊆
      cubeChart ψ c r (1 / 4) '' {p | ∀ i, |p i| < 3} :=
    image_mono fun p hp i => (hp i).trans_lt (by norm_num)
  obtain ⟨w, ⟨hwle, hw1, hoff⟩, hw⟩ := ((eventually_all.2 fun j =>
    (eventually_le_nhds (hw₀ j)).filter_mono nhdsWithin_le_nhds).and
      (((eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 128)).filter_mono nhdsWithin_le_nhds).and
        (eventually_all.2 fun j => eventually_forall_pointBands_notMem (hw₀ j)
          (hT j _ (hw₀ j) le_rfl).1 (h0 j) hA hB hBA)) |>.and self_mem_nhdsWithin).exists
  have hw : 0 < w := hw
  have hw128 : 128 * w ≤ 1 := by linarith
  let T : Fin 3 → StatedSurfaceTangle (𝓡∂ 2) F := fun j =>
    StatedTangle.ofParam (hT j w hw (hwle j)).1 fun i b => (γ j).state (i, b)
  refine ⟨T, ?_, fun j => ⟨_, _, (hT j w hw (hwle j)).1, (hT j w hw (hwle j)).2, rfl⟩⟩
  have hset : ∀ j, (T j).1.1 = {y | ∃ x ∈ (γ j).support, ∃ s ∈ Icc (-1 : ℝ) 1, R x (w * s) = y} :=
    fun j => bandSystemSet_pointBands (γ j)
  have hends : ∀ i j, (T i).1.2 = (T j).1.2 := by
    have h : ∀ i j ε, (T i).1.2 ε ⊆ (T j).1.2 ε := by
      intro i j ε
      rw [show (T i).1.2 ε = _ from bandEnds_pointBands (γ i) ε,
        show (T j).1.2 ε = _ from bandEnds_pointBands (γ j) ε]
      rintro y ⟨x, hx, he, h⟩
      exact ⟨x, mem_support_of_mem_statedEnds hψ' (hγ i) (hγ j) hx he,
        (hγ j).2.superset ((hγ i).2.subset he), h⟩
    exact fun i j => funext fun ε => (h i j ε).antisymm (h j i ε)
  obtain ⟨φ, hφ, hover, hunder, hsub, hX, hA, hB⟩ := hchart (mul_pos (by norm_num) hw) hw128
  have hpic : ∀ {j S}, φ '' (S ∩ standardBall) = cubeChart ψ c r (1 / 4) ''
      (thinPicture (128 * w) j ∩ KauffmanSphere.crossBox) →
      (T j).1.1 ∩ φ '' standardBall = φ '' (S ∩ standardBall) ∧
        (T j).1.1 ∩ cubeChart ψ c r (1 / 4) '' KauffmanSphere.crossBox ⊆ φ '' standardBall := by
    intro j S h
    have e := inter_crossBox_eq hψ' hK hR hw hw128 (hγ j) (hoff j)
    rw [← hset j, ← h] at e
    refine ⟨Subset.antisymm ?_ ?_, e.subset.trans (image_mono inter_subset_right)⟩
    · exact (subset_inter (inter_subset_left) (inter_subset_right.trans hsub)).trans e.subset
    · exact subset_inter (e.superset.trans inter_subset_left) (image_mono inter_subset_right)
  have h1 := hpic (j := 0) (hX.trans (by rw [thinPicture_zero]))
  have h2' := hpic (j := 1) (hA.trans (by rw [thinPicture_one]))
  have h3' := hpic (j := 2) (hB.trans (by rw [thinPicture_two]))
  have hout : ∀ i j, (T i).1.1 ∩ cubeChart ψ c r (1 / 4) '' KauffmanSphere.crossBox ⊆
      φ '' standardBall → (T i).1.1 \ φ '' standardBall ⊆ (T j).1.1 \ φ '' standardBall := by
    rintro i j h y ⟨hy, hy'⟩
    refine ⟨?_, hy'⟩
    have := diff_crossBox_subset hR hw hw128 (hγ i) (hγ j)
    rw [← hset i, ← hset j] at this
    exact this ⟨hy, fun hc => hy' (h ⟨hy, hc⟩)⟩
  have hstrip : ∀ u, ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, τ u + v u * x ∈ coreDom (ι u) ∧
      Sum.elim (pointBands R w (γ 0).loop) (pointBands R w (γ 0).arc) (ι u)
          (τ u + v u * x, 1 * s) =
        cubeChart ψ c r (1 / 4) !₂[crossStrip u (k x, 0) 0, crossStrip u (k x, 0) 1,
          crossStrip u (k x, 0) 2 + 128 * w * s / 4] := by
    intro u x hx s hs
    have hx3 : |x| ≤ 3 := abs_le.2 hx
    have hmem := interior_subset (hwin.mem u x (hx3.trans (by norm_num)))
    refine ⟨hmem, ?_⟩
    have e := hwin.core_eq u x (hx3.trans (by norm_num))
    rw [comp_apply, thinMap_crossStrip hk' h2] at e
    have hp : ∀ i, |crossStrip u (k x, 0) i| < 1 / (1 / 4) := fun i =>
      (MarkedBridge.abs_crossStrip_lt (by norm_num)
        (abs_squeeze_lt hk' h3 (hx3.trans_lt (by norm_num))) (by norm_num) i).trans_le (by norm_num)
    have hs' : |32 * (w * (1 * s))| ≤ 1 / 4 := by
      rw [one_mul, abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
      have := abs_le.2 hs
      nlinarith
    have key : ∀ y ∈ (γ 0).support, y.proj = cubeChart ψ c r (1 / 4) (crossStrip u (k x, 0)) →
        R y (w * (1 * s)) = cubeChart ψ c r (1 / 4) !₂[crossStrip u (k x, 0) 0,
          crossStrip u (k x, 0) 1, crossStrip u (k x, 0) 2 + 128 * w * s / 4] := by
      intro y hy e
      obtain ⟨hpc, rfl⟩ := mem_pictureCores_of_mem_support hψ' hl (by norm_num) hK (hγ 0) hy hp e
      rw [apply_columnPoint hR hpc hs', show 32 * (w * (1 * s)) = 128 * w * s / 4 by ring]
    revert hmem e
    cases ι u with
    | inl i => exact fun _ e => key _ (.inl (mem_iUnion.2 ⟨i, _, rfl⟩)) e
    | inr j => exact fun ht e => key _ (.inr (mem_iUnion.2 ⟨j, _, KRel.coreDom_inr j ▸ ht, rfl⟩)) e
  refine ⟨φ, hφ, ⟨_, _, _, _, (hT 0 w hw (hwle 0)).1, rfl,
    RibbonSurgery.isCrossStrip_or_of_strip (k := ι 0) (s₀ := τ 0) (hwin.v_ne 0) abs_one
      fun x hx s hs => ?_,
    RibbonSurgery.isCrossStrip_or_of_strip (k := ι 1) (s₀ := τ 1) (hwin.v_ne 1) abs_one
      fun x hx s hs => ?_⟩,
    h1.1, h2'.1, h3'.1, (hout 0 1 h1.2).antisymm (hout 1 0 h2'.2),
    (hout 0 2 h1.2).antisymm (hout 2 0 h3'.2), hends 0 1, hends 0 2⟩
  · refine ⟨(hstrip 0 x hx s hs).1, (hstrip 0 x hx s hs).2.trans ?_⟩
    rw [hover x hx s hs]
    exact congrArg (fun y => cubeChart ψ c r (1 / 4) !₂[k x, y, hill (k x) + 128 * w * s / 4])
      (zero_div _)
  · refine ⟨(hstrip 1 x hx s hs).1, (hstrip 1 x hx s hs).2.trans ?_⟩
    rw [hunder x hx s hs]
    exact congrArg (fun y => cubeChart ψ c r (1 / 4) !₂[y, k x, -hill (k x) + 128 * w * s / 4])
      (zero_div _)

/-- **Skein triples of bands from Kauffman triples of curves.** -/
theorem exists_isSkeinTriple_of_isStatedKauffmanTriple [T2Space F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {α αA αB : Canon.Skein.StatedTangle F}
    (h : IsStatedKauffmanTriple o.toOther α αA αB) :
    ∃ Tp TA TB : StatedSurfaceTangle (𝓡∂ 2) F, StatedTangle.IsSkeinTriple o Tp TA TB ∧
      tangleClassEquiv o (Quot.mk _ Tp) = TangleClass.mk α ∧
      tangleClassEquiv o (Quot.mk _ TA) = TangleClass.mk αA ∧
      tangleClassEquiv o (Quot.mk _ TB) = TangleClass.mk αB := by
  obtain ⟨ψ, c, r, K, E, hψ, hK, hα, hA, hB⟩ := h
  have hl : (1 : ℝ) / 8 ≤ 1 / 4 := by norm_num
  have hcube := MarkedBridge.isProfile_cube hl (by norm_num)
  rw [OtherBridge.smoothingModelA_eq, MarkedBridge.smoothingModel_eq_profileModel] at hA
  rw [OtherBridge.smoothingModelB_eq, MarkedBridge.smoothingModel_eq_profileModel] at hB
  obtain ⟨αA', hA', hAi⟩ := exists_agreesInColumn_of_profiles hψ hK (.inl rfl)
    MarkedBridge.isProfile_bendExcess hcube hA
  obtain ⟨αB', hB', hBi⟩ := exists_agreesInColumn_of_profiles hψ hK (.inr rfl)
    MarkedBridge.isProfile_bendExcess hcube hB
  rw [← cubePicture_one (by norm_num)] at hA'
  rw [← cubePicture_two (by norm_num)] at hB'
  rw [← cubePicture_zero (by norm_num : (1 / 4 : ℝ) ≠ 0)] at hα
  obtain ⟨k, hk, hk', h2, h3, hchart⟩ :=
    Bridge.exists_thinRibbonChart (isOrientedBall_cubeChart (c := c) hψ hK.1 hl (by norm_num))
  obtain ⟨β, hβ, hβ', ι, τ, v, hwin⟩ := exists_isWindows hk' h2 h3 hψ.isPlaneChartMap hK hk hα
  obtain ⟨T, hT, hthick⟩ := exists_isSkeinTriple_of_isWindows hk' h2 h3 hψ hK hchart
    (γ := ![β, αA', αB']) (fun j => by
      fin_cases j
      exacts [⟨hβ.trans hα.1, hβ'.trans hα.2⟩, hA', hB']) hwin
  exact ⟨T 0, T 1, T 2, hT, (tangleClassEquiv_mk o (hthick 0)).trans
      (Quotient.sound (Canon.Skein.StatedTangle.isIsotopic_of_statedEnds_eq hβ hβ')),
    (tangleClassEquiv_mk o (hthick 1)).trans (Quotient.sound hAi.symm),
    (tangleClassEquiv_mk o (hthick 2)).trans (Quotient.sound hBi.symm)⟩

end Links5
