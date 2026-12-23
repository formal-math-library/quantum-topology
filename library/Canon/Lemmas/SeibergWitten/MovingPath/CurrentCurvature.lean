/-
The curvatures of two solutions for the same large moving fields, and their limit currents.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.BoundedAt
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentSupport
import Canon.Lemmas.SeibergWitten.MovingPath.CurvatureDifference
import Canon.Lemmas.SeibergWitten.MovingPath.LimitCurrentExists
import Canon.Lemmas.SeibergWitten.MovingPath.LocalVanishing
import Canon.Lemmas.SeibergWitten.MovingPath.NearbyField

/-!
# The curvatures of two solutions and their currents

Solutions for large moving fields have vortices, and the two-forms of their zeros tend to currents.
For two solutions for the same fields the difference of the curvatures tends to a multiple of the
difference of the currents, off the zeros of the limit field.

Near a point where the limit field is not zero this is true in coordinates, since the solutions are
near the vacuum in the mean. Test forms are sums of test forms with small supports.

## Main definition

* `SeibergWitten.MovingPath.curvatureGap`: the difference of the curvatures and of the two-forms.

## Main results

* `SeibergWitten.MovingPath.exists_abs_integral_curvatureGap_le`: in coordinates it is small.
* `SeibergWitten.MovingPath.IsLargeSequence.tendsto_integral_starCurvature_sub`
* `SeibergWitten.MovingPath.IsLargeSequence.tendsto_integral_curvature_sub`: the distances.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {S : Y → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {V : Set (ℂ × ℂ)}
  {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- The determinant of the differential of coordinates is smooth. -/
private theorem contDiffOn_abs_det (hΦ : IsBox S V Φ J) (hV : IsOpen V) :
    ContDiffOn ℝ ∞ (fun p => |(boxMatrix he Φ p).det|) V := by
  have h1 (i : Fin 4) : ContDiffOn ℝ ∞ (fun p => boxForms he Φ p i) V :=
    Fin.cases (contDiffOn_boxComponent he hV hΦ.contMDiffOn none)
      (fun k => contDiffOn_boxComponent he hV hΦ.contMDiffOn (some k)) i
  refine ContDiffOn.norm ℝ (f := fun p => (boxMatrix he Φ p).det) ?_ fun p hp =>
    (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p hp)).ne_zero
  simp only [Matrix.det_apply]
  exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ =>
    (h1 _).clm_apply contDiffOn_const).const_smul _

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The integral of the product of a test form and a two-form in coordinates. -/
theorem exists_integral_coordinates (hΦ : IsBox S V Φ J) (hV : IsOpen V) {θ : PathForm Y}
    (hθ : θ.IsTest) (hs : θ.closedSupport ⊆ Φ '' V) :
    ∃ h : Fin 3 × Fin 4 × Fin 4 → ℂ × ℂ → ℝ,
      (∀ i, ContDiff ℝ ∞ (h i) ∧ HasCompactSupport (h i) ∧ tsupport (h i) ⊆ V) ∧
      ∀ (B : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) (g : ℝ × Y → Fin 3 → ℝ),
        (∀ x y, ContinuousOn (fun p => B p x y) V) → (∀ p ∈ V, ∀ k, g (Φ p) k =
          B p (LargeField.boxFrame he Φ (some (k + 1)) p)
            (LargeField.boxFrame he Φ (some (k + 2)) p)) →
        ∫ q : ℝ × Y, θ.1 q.1 q.2 ⬝ᵥ g q ∂(volume.prod (frameVolume e)) =
          ∑ i, ∫ p, h i p * B p (boxBasis i.2.1) (boxBasis i.2.2) := by
  let φ (k : Fin 3) : ℂ × ℂ → ℝ := V.indicator fun p => θ.1 (Φ p).1 (Φ p).2 k
  set K := hΦ.chart hV '' θ.closedSupport
  have hK : IsCompact K :=
    hθ.isCompact_closedSupport.image_of_continuousOn ((hΦ.chart hV).continuousOn.mono hs)
  have hKV : K ⊆ V := image_subset_iff.2 fun x hx => (hΦ.chart hV).map_source (hs hx)
  have hφ0 k p (hp : p ∉ K) : φ k p = 0 := by
    refine indicator_apply_eq_zero.2 fun hpV => by_contra fun h1 => hp ?_
    refine ⟨Φ p, by_contra fun h2 => h1 ?_, (hΦ.chart hV).right_inv hpV⟩
    rw [(PathForm.eq_zero_of_notMem_closedSupport h2).1]
    rfl
  have hφs k : tsupport (φ k) ⊆ K :=
    closure_minimal (fun p hp => by_contra fun h1 => hp (hφ0 k p h1)) hK.isClosed
  have hφ k : ContDiff ℝ ∞ (φ k) := by
    have h1 : IsSmoothFunctionFamily fun t y => θ.1 t y k := contMDiff_pi_space.1 hθ.smooth_fst k
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ V
    · exact ((contDiffOn_comp_box h1 hΦ.contMDiffOn).contDiffAt
        (hV.mem_nhds hp)).congr_of_eventuallyEq
          (eqOn_indicator.eventuallyEq_of_mem (hV.mem_nhds hp))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 fun h1 =>
        hp (hKV (hφs k h1)))
  let c (a : Fin 4) : ℂ × ℂ →L[ℝ] ℝ := (boxBasis.coord a).toContinuousLinearMap
  let G (i : Fin 3 × Fin 4 × Fin 4) (p : ℂ × ℂ) : ℝ := |(boxMatrix he Φ p).det| *
    (c i.2.1 (LargeField.boxFrame he Φ (some (i.1 + 1)) p) *
      c i.2.2 (LargeField.boxFrame he Φ (some (i.1 + 2)) p))
  have hG i : ContDiffOn ℝ ∞ (G i) V := (contDiffOn_abs_det he hΦ hV).mul
    (((c _).contDiff.comp_contDiffOn (contDiffOn_boxFrame he hΦ hV _)).mul
      ((c _).contDiff.comp_contDiffOn (contDiffOn_boxFrame he hΦ hV _)))
  have hh i : ContDiff ℝ ∞ (fun p => φ i.1 p * G i p) ∧
      HasCompactSupport (fun p => φ i.1 p * G i p) ∧ tsupport (fun p => φ i.1 p * G i p) ⊆ V := by
    have h1 : tsupport (fun p => φ i.1 p * G i p) ⊆ K :=
      (closure_mono (Function.support_mul_subset_left _ _)).trans (hφs i.1)
    exact ⟨contDiff_smul_of_tsupport_subset (hφ i.1) hV ((hφs i.1).trans hKV) (hG i),
      hK.of_isClosed_subset (isClosed_tsupport _) h1, h1.trans hKV⟩
  refine ⟨fun i p => φ i.1 p * G i p, hh, fun B g hB hg => ?_⟩
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℂ × ℂ →L[ℝ] F) (x : ℂ × ℂ) :
      L x = ∑ a, c a x • L (boxBasis a) := by
    conv_lhs => rw [← boxBasis.sum_repr x, map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul L _ _
  have hBx p (x y : ℂ × ℂ) : B p x y =
      ∑ a, ∑ b, c a x * c b y * B p (boxBasis a) (boxBasis b) := by
    rw [hc (B p) x, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.smul_apply, hc (B p (boxBasis a)) y, Finset.smul_sum]
    simp only [smul_eq_mul, mul_assoc]
  have hgc : ContinuousOn g (Φ '' V) := by
    have h1 : ContinuousOn (fun p => g (Φ p)) V := continuousOn_pi.2 fun k => by
      refine ContinuousOn.congr (f := fun p => ∑ a, ∑ b,
        c a (LargeField.boxFrame he Φ (some (k + 1)) p) *
          c b (LargeField.boxFrame he Φ (some (k + 2)) p) * B p (boxBasis a) (boxBasis b)) ?_
        fun p hp => (hg p hp k).trans (hBx p _ _)
      exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
        (((c a).continuous.comp_continuousOn (contDiffOn_boxFrame he hΦ hV _).continuousOn).mul
          ((c b).continuous.comp_continuousOn (contDiffOn_boxFrame he hΦ hV _).continuousOn)).mul
            (hB _ _)
    refine (h1.comp (hΦ.chart hV).continuousOn fun x hx => (hΦ.chart hV).map_source hx).congr ?_
    exact fun x hx => congrArg g ((hΦ.chart hV).left_inv hx).symm
  have h1 : ContinuousOn (fun q : ℝ × Y => θ.1 q.1 q.2 ⬝ᵥ g q) (Φ '' V) :=
    (continuous_fst.dotProduct continuous_snd).comp_continuousOn
      (hθ.smooth_fst.continuous.continuousOn.prodMk hgc)
  have hVm := hV.measurableSet
  have h2 : MeasurableSet (Φ '' V) := (hΦ.chart hV).open_source.measurableSet
  have h3 : ∑ i, ∫ p, φ i.1 p * G i p * B p (boxBasis i.2.1) (boxBasis i.2.2) =
      ∫ p in V, ∑ i, φ i.1 p * G i p * B p (boxBasis i.2.1) (boxBasis i.2.2) := by
    rw [← integral_finsetSum _ fun i _ => integrable_mul_of_tsupport_subset (hh i).1.continuous
      (hh i).2.1 (hh i).2.2 (hB _ _)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp =>
      Finset.sum_eq_zero fun i _ => ?_).symm
    rw [hφ0 i.1 p fun h => hp (hKV h), zero_mul, zero_mul]
  rw [h3, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ '' V) fun x hx => by
      rw [(PathForm.eq_zero_of_notMem_closedSupport fun h => hx (hs h)).1, zero_dotProduct],
    setIntegral_image_eq he hV hΦ.contMDiffOn hVm subset_rfl hΦ.injOn hΦ.injective_boxDeriv
      (h1.aestronglyMeasurable h2)]
  refine setIntegral_congr_fun hVm fun p hp => ?_
  have h4 k : φ k p = θ.1 (Φ p).1 (Φ p).2 k := indicator_of_mem hp _
  have h5 k := (hg p hp k).trans (hBx p _ _)
  simp only [dotProduct, Fintype.sum_prod_type, h4, h5, Finset.mul_sum, smul_eq_mul, G]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
    fun b _ => by ring

variable {he} {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {F : ℕ → ℝ → Y → Fin 3 → ℝ} {F₀ : ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}

/-- The difference of the curvatures of two paths, and of the two-forms of their zeros. -/
def curvatureGap (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y)
    (τ : Fin 2 → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) : Fin 3 → ℝ :=
  (4 * π) • ((PathForm.ofForm e (τ 1)).2 p.1 p.2 - (PathForm.ofForm e (τ 0)).2 p.1 p.2) +
    (starCurvature he u (z 1 p.1).1 p.2 - starCurvature he u (z 0 p.1).1 p.2)

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
/-- The frame in coordinates. -/
theorem boxComponent_boxFrame {p : ℂ × ℂ} (hp : Function.Injective (boxDeriv Φ p))
    (i j : Option (Fin 3)) :
    boxComponent he Φ p j (LargeField.boxFrame he Φ i p) = if j = i then 1 else 0 := by
  rw [← inner_boxQuaternion, LargeField.boxFrame,
    (isInvertible_boxQuaternion he hp).self_apply_inverse, inner_pathUnit]

section Coordinates

variable {D : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {q : ℂ × ℂ → ℍ[ℝ]}
  (hΦ : IsBox S V Φ J) (hV : IsOpen V) (hq : ContDiffOn ℝ ∞ q V)
  (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧
    imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))
  (hlv : ∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2) {p : ℂ × ℂ} (hp : p ∈ V)

include hΦ hV hq hq1 hlv hp in
omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
/-- The two-form of the zeros in coordinates, along the frame. -/
theorem IsZeroForm.windingForm_boxFrame {z : ℝ → MonopoleFloer.Field Y}
    {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : IsZeroForm he u (fun t y => l t y • v t y) z τ) (k : Fin 3) :
    windingForm (fieldCoordinate he u l z Φ q) (lineConnection he u (fun t => (z t).1) Φ q) p
      ![LargeField.boxFrame he Φ (some (k + 1)) p, LargeField.boxFrame he Φ (some (k + 2)) p] =
        (PathForm.ofForm e τ).2 (Φ p).1 (Φ p).2 k := by
  have h1 := boxComponent_boxFrame (he := he) (hΦ.injective_boxDeriv p hp)
  have h2 := hτ Φ q V hV hΦ.contMDiffOn hq (fun p hp => ⟨(hlv p hp).smul_ne_zero, (hq1 p hp).1, by
    rw [(hlv p hp).sqrt_dotProduct_self, ← (hq1 p hp).2, ← imQCLM_apply, map_smul, smul_mul_assoc,
      imQCLM_apply]⟩) p hp
  have h3 : windingForm (fieldCoordinate he u l z Φ q)
      (lineConnection he u (fun t => (z t).1) Φ q) p = boxForm Φ τ p := by
    refine (windingForm_congr ?_ .rfl).trans h2.symm
    filter_upwards [hV.mem_nhds hp] with p hp
    simp only [fieldCoordinate, (hlv p hp).sqrt_dotProduct_self]
  rw [h3, boxForm, comp_apply_pair, ← PathForm.apply_ofForm he]
  have e1 (i j : Fin 3) : (he.toBasisAt (mem_univ (Φ p).2)).equivFun
      (boxDeriv Φ p (LargeField.boxFrame he Φ (some i) p)).2 j = if j = i then 1 else 0 :=
    (h1 (some i) (some j)).trans (by simp)
  have e2 (i : Fin 3) : (boxDeriv Φ p (LargeField.boxFrame he Φ (some i) p)).1 = 0 :=
    h1 (some i) none
  simp only [PathForm.apply, e2, zero_mul, sub_zero, zero_add]
  fin_cases k <;> simp [dotProduct, cross_apply, Fin.sum_univ_three, e1]

end Coordinates

include hdir hn in
omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The difference of the curvatures of two paths in coordinates. -/
theorem starCurvature_sub_eq (hΦ : IsBox S V Φ J) (hV : IsOpen V) {q : ℂ × ℂ → ℍ[ℝ]}
    (hq : ContDiffOn ℝ ∞ q V) (hq1 : ∀ p ∈ V, ‖q p‖ = 1) {a a' : ℝ → Y → Fin 3 → ℝ} {p : ℂ × ℂ}
    (hp : p ∈ V) (ha : IsSmoothFunctionFamily a) (ha' : IsSmoothFunctionFamily a') (k : Fin 3) :
    let x := LargeField.boxFrame he Φ (some (k + 1)) p
    let y := LargeField.boxFrame he Φ (some (k + 2)) p
    starCurvature he u (a (Φ p).1) (Φ p).2 k - starCurvature he u (a' (Φ p).1) (Φ p).2 k =
      2 * (connectionCurvature (lineConnection he u a Φ q) p x y -
        connectionCurvature (lineConnection he u a' Φ q) p x y) := by
  intro x y
  have h1 := boxComponent_boxFrame (he := he) (hΦ.injective_boxDeriv p hp)
  have h2 {a : ℝ → Y → Fin 3 → ℝ} (ha : IsSmoothFunctionFamily a) :
      connectionCurvature (lineConnection he u a Φ q) p x y =
        connectionCurvature (lineConnection he u 0 Φ q) p x y +
          (starCurvature he u (a (Φ p).1) (Φ p).2 k -
            pathCurvature he u 0 (some (k + 1)) (some (k + 2)) (Φ p).1 (Φ p).2) / 2 := by
    refine (connectionCurvature_lineConnection hdir hn ha hV hΦ.contMDiffOn hq hq1 hp x y).trans ?_
    simp only [x, y, h1, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    simp
    rfl
  rw [h2 ha, h2 ha']
  ring

include hdir hn in
omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The difference of the curvatures and the two-forms in coordinates. -/
private theorem curvatureGap_box (hΦ : IsBox S V Φ J) (hV : IsOpen V) {q : ℂ × ℂ → ℍ[ℝ]}
    (hq : ContDiffOn ℝ ∞ q V) (hq1 : ∀ p ∈ V, ‖q p‖ = 1) {z : Fin 2 → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ j, IsSmoothFunctionFamily fun t => (z j t).1)
    (τ : Fin 2 → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) {p : ℂ × ℂ} (hp : p ∈ V)
    (k : Fin 3) :
    let A j := lineConnection he u (fun t => (z j t).1) Φ q
    let a := LargeField.boxFrame he Φ (some (k + 1)) p
    let b := LargeField.boxFrame he Φ (some (k + 2)) p
    curvatureGap he u τ z (Φ p) k =
      2 * (2 * π * (boxForm Φ (τ 1) p ![a, b] - boxForm Φ (τ 0) p ![a, b]) +
        (connectionCurvature (A 1) p a b - connectionCurvature (A 0) p a b)) := by
  intro A a b
  have h1 := boxComponent_boxFrame (he := he) (hΦ.injective_boxDeriv p hp)
  have h2 j : boxForm Φ (τ j) p ![a, b] = (PathForm.ofForm e (τ j)).2 (Φ p).1 (Φ p).2 k := by
    rw [boxForm, comp_apply_pair, ← PathForm.apply_ofForm he]
    have e1 (i j : Fin 3) : (he.toBasisAt (mem_univ (Φ p).2)).equivFun
        (boxDeriv Φ p (LargeField.boxFrame he Φ (some i) p)).2 j = if j = i then 1 else 0 :=
      (h1 (some i) (some j)).trans (by simp)
    have e2 (i : Fin 3) : (boxDeriv Φ p (LargeField.boxFrame he Φ (some i) p)).1 = 0 :=
      h1 (some i) none
    simp only [PathForm.apply, a, b, e2, zero_mul, sub_zero, zero_add]
    fin_cases k <;> simp [dotProduct, cross_apply, Fin.sum_univ_three, e1]
  have h3 := starCurvature_sub_eq hdir hn hΦ hV hq hq1 hp (hz 1) (hz 0) k
  simp only [curvatureGap, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h2, h3]
  ring

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- The two-form of the zeros in coordinates, for a field with the length `l` and the direction
`v`. -/
theorem IsZeroForm.boxForm_eq {D : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y}
    {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsZeroForm he u (fun t y => l t y • v t y) z τ) (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) {q : ℂ × ℂ → ℍ[ℝ]}
    (hq : ContDiffOn ℝ ∞ q V) (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))
    (hv : ∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2) {p : ℂ × ℂ} (hp : p ∈ V) :
    boxForm Φ τ p = windingForm (fieldCoordinate he u l z Φ q)
      (lineConnection he u (fun t => (z t).1) Φ q) p := by
  refine (h Φ q V hV hΦ hq (fun p hp => ⟨(hv p hp).smul_ne_zero, (hq1 p hp).1, by
    rw [(hv p hp).sqrt_dotProduct_self, ← (hq1 p hp).2, ← imQCLM_apply, map_smul,
      smul_mul_assoc, imQCLM_apply]⟩) p hp).trans (windingForm_congr ?_ .rfl)
  filter_upwards [hV.mem_nhds hp] with p hp
  simp only [fieldCoordinate, (hv p hp).sqrt_dotProduct_self]

include hdir hn in
/-- **In coordinates** the curvatures of two paths differ as the two-forms of the zeros do, up to a
small error. One of the paths may be the vacuum. -/
theorem exists_abs_integral_curvatureGap_le (D κ K E : ℝ) (hΦ : IsBox S V Φ J) (hV : IsOpen V)
    (hV2 : V ⊆ ball 0 2) {θ : PathForm Y} (hθ : θ.IsTest) (hs : θ.closedSupport ⊆ Φ '' V) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)
      (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ]) (z : Fin 2 → ℝ → MonopoleFloer.Field Y)
      (τ : Fin 2 → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ),
    IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      ∀ j, HasBoundedSpinorAt he u l v κ r (z j) (Φ p).1 (Φ p).2) →
    (∀ j, IntegrableOn (fun p => r * |defect l (z j) (Φ p).1 (Φ p).2|) V ∧
      ∫ p in V, r * |defect l (z j) (Φ p).1 (Φ p).2| ≤ E) →
    (∀ j, ∀ p ∈ V, boxForm Φ (τ j) p = windingForm (fieldCoordinate he u l (z j) Φ q)
      (lineConnection he u (fun t => (z j t).1) Φ q) p) →
    |∫ p : ℝ × Y, θ.1 p.1 p.2 ⬝ᵥ curvatureGap he u τ z p ∂(volume.prod (frameVolume e))| ≤
      C / r := by
  obtain ⟨C, hC, hdiff⟩ := exists_abs_integral_windingForm_sub_le_div (he := he) hdir hn D κ K E
  obtain ⟨h, hh, hint⟩ := exists_integral_coordinates he hΦ hV hθ hs
  have hM i : ∃ M, ∀ p, ‖h i p‖ + ‖fderiv ℝ (h i) p‖ + ‖fderiv ℝ (fderiv ℝ (h i)) p‖ ≤ M := by
    obtain ⟨h3, h4, -⟩ := hh i
    have h5 := h3.fderiv_right (m := ∞) (by simp)
    obtain ⟨M₀, hM₀⟩ := h3.continuous.bounded_above_of_compact_support h4
    obtain ⟨M₁, hM₁⟩ := h5.continuous.bounded_above_of_compact_support (h4.fderiv ℝ)
    obtain ⟨M₂, hM₂⟩ := (h5.continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((h4.fderiv ℝ).fderiv ℝ)
    exact ⟨M₀ + M₁ + M₂, fun p => by linarith [hM₀ p, hM₁ p, hM₂ p]⟩
  choose M hM using hM
  have hM0 i : 0 ≤ M i := le_trans (by positivity) (hM i 0)
  obtain ⟨P, hP⟩ := exists_pairing (E := ℂ × ℂ)
  have hB0 : 0 ≤ ∑ i : Fin 3 × Fin 4 × Fin 4,
      2 * (C * ‖boxBasis i.2.1‖ * ‖boxBasis i.2.2‖ * M i) :=
    Finset.sum_nonneg fun i _ => by have := hM0 i; positivity
  refine ⟨C + ∑ i : Fin 3 × Fin 4 × Fin 4, 2 * (C * ‖boxBasis i.2.1‖ * ‖boxBasis i.2.2‖ * M i),
    by positivity, fun r hr l v J' q z τ hJ hq hq1 hz hm hτ => ?_⟩
  have hr0 : 0 < r := by linarith
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · have h1 (p : ℝ × Y) : θ.1 p.1 p.2 = 0 := (PathForm.eq_zero_of_notMem_closedSupport
      fun hp => by simpa using hs hp).1
    simp only [h1, zero_dotProduct, integral_zero, abs_zero]
    positivity
  let c k := fieldCoordinate he u l (z k) Φ q
  let L k := lineConnection he u (fun s => (z k s).1) Φ q
  have hZ k : IsSmoothFamily (z k) := ((hz p₀ hp₀).2 k).smooth
  have hc k : ContDiffOn ℝ ∞ (c k) V := contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq
    (hz p₀ hp₀).1.smooth_length (fun p hp => (hz p hp).1.length_bounds.2.1) (hZ k)
  have hL k : ContDiffOn ℝ ∞ (L k) V :=
    contDiffOn_lineConnection hdir hV hΦ.contMDiffOn hq (hZ k).1
  let B (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ :=
    (2 : ℝ) • ((2 * π) • (P (windingForm (c 1) (L 1) p) - P (windingForm (c 0) (L 0) p)) +
      ((fderiv ℝ (L 1) p - (fderiv ℝ (L 1) p).flip) - (fderiv ℝ (L 0) p - (fderiv ℝ (L 0) p).flip)))
  have hB p x y : B p x y = 2 * (2 * π * (windingForm (c 1) (L 1) p ![x, y] -
      windingForm (c 0) (L 0) p ![x, y]) + (connectionCurvature (L 1) p x y -
        connectionCurvature (L 0) p x y)) := by
    simp [B, hP, connectionCurvature, mul_add]
  rw [hint B (curvatureGap he u τ z) (fun x y => ?_) fun p hp k => ?_]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      ((Finset.sum_div _ _ _).symm.trans_le
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC.le) hr0.le)))
    have h6 := hdiff r (by linarith) l v z V Φ J' q (h i) (M i) hV hV2 hJ hq hq1 hz hm
      (hh i).1 (hh i).2.1 (hh i).2.2 (hM i) (boxBasis i.2.1) (boxBasis i.2.2)
    simp only [hB, mul_left_comm _ (2 : ℝ)]
    rw [integral_const_mul, abs_mul, abs_two, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h6 zero_le_two
  · have e1 k : ContinuousOn (fun p => windingForm (c k) (L k) p ![x, y]) V :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).continuous.comp_continuousOn
        (contDiffOn_windingForm hV (hc k) (hL k)).continuousOn
    have e2 k : ContinuousOn (fun p => connectionCurvature (L k) p x y) V := by
      have e3 := (hL k).continuousOn_fderiv_of_isOpen hV (by simp)
      exact ((e3.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
        ((e3.clm_apply continuousOn_const).clm_apply continuousOn_const)
    simp only [hB]
    exact continuousOn_const.mul ((continuousOn_const.mul ((e1 1).sub (e1 0))).add
      ((e2 1).sub (e2 0)))
  · rw [curvatureGap_box hdir hn hΦ hV hq (fun p hp => (hq1 p hp).1) (fun k => (hZ k).1) τ hp k,
      hB, hτ 1 p hp, hτ 0 p hp]

include hdir hn in
/-- **Coordinates near a point** where the limit field is not zero, with bounds for both
solutions. -/
theorem exists_charts {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (H : ∀ j, IsLargeSequence he u F F₀ r (z j)) {x : ℝ × Y} (hx : F₀ x.1 x.2 ≠ 0)
    {O : Set (ℝ × Y)} (hO : ∀ᶠ p in 𝓝 x, p ∈ O) :
    ∃ (D κ K E : ℝ) (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y), IsOpen V ∧ V ⊆ ball 0 2 ∧
      IsBox (fun _ => .id ℝ _) V Φ (fun _ => .id ℝ _) ∧ Φ '' V ∈ 𝓝 x ∧ Φ '' V ⊆ O ∧
      ∀ᶠ n in atTop, ∃ l v J q, F n = (fun t y => l t y • v t y) ∧ IsFieldChart he v K V Φ J ∧
        ContDiffOn ℝ ∞ q V ∧ (∀ p ∈ V, ‖q p‖ = 1 ∧
          imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) ∧
        (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
          ∀ j, IsBoundedAt he u l v κ (r n) (scaledPath (r n) (z j n)) (Φ p).1 (Φ p).2) ∧
        ∀ j, ∫ p in V, r n * |defect l (scaledPath (r n) (z j n)) (Φ p).1 (Φ p).2| ≤ E := by
  have := isFiniteMeasure_frameVolume he
  have hF₀ : Continuous fun p : ℝ × Y => F₀ p.1 p.2 := (H 0).smooth_limit.continuous
  have hx0 : 0 < F₀ x.1 x.2 ⬝ᵥ F₀ x.1 x.2 :=
    (Finset.sum_nonneg fun k _ => mul_self_nonneg (F₀ x.1 x.2 k)).lt_of_ne'
      (dotProduct_self_eq_zero.not.2 hx)
  obtain ⟨w, hw⟩ : ∃ w, w = (√(F₀ x.1 x.2 ⬝ᵥ F₀ x.1 x.2))⁻¹ • F₀ x.1 x.2 := ⟨_, rfl⟩
  have hw1 : w ⬝ᵥ w = 1 := by
    rw [hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hx0.le, inv_mul_cancel₀ hx0.ne']
  have hW : ∀ᶠ p in 𝓝 x, (F₀ p.1 p.2 ≠ 0 ∧ p ∈ O) ∧
      ‖imQ (direction he u p.2) - imQ (direction he u x.2)‖ < 1 / 4 :=
    ((hF₀.continuousAt.eventually_ne hx).and hO).and ((((imQCLM.continuous.comp
      hdir.continuous).comp continuous_snd).sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds (by simp [imQCLM_apply])))
  obtain ⟨K, Φ, J, hΦ, hΦW, hΦ0, hJ0⟩ := exists_isFieldChart_const he (v := fun _ => w)
    contMDiff_const (fun _ => hw1) x hW
  have h12 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  set A := Φ '' closedBall 0 1 with hAdef
  have hA : IsCompact A :=
    (isCompact_closedBall 0 1).image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono h12)
  choose D κ hκ hb using fun j => (H j).exists_isBoundedAt hdir hn hA fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hp
    exact (hΦW (h12 hq)).1.1
  obtain ⟨κ', hκ'⟩ : ∃ κ', ∀ j, κ j ≤ κ' := ⟨max (κ 0) (κ 1), fun j => by fin_cases j <;> simp⟩
  have hK : 0 < K := by
    have h1 := hΦ.norm_le 0 (mem_ball_self two_pos) (1, 0)
    have h2 : ‖((1, 0) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
    rw [h2] at h1
    exact pos_of_mul_pos_left (one_pos.trans_le h1) (norm_nonneg _)
  obtain ⟨C, hC, hmass⟩ := exists_setIntegral_chart_le he K
  obtain ⟨K', hK', -, hnear⟩ := exists_isFieldChart_of_near he (D 0) K
  -- the directions near the point
  have h1 : ContinuousAt (fun a : Fin 3 → ℝ => (√(a ⬝ᵥ a))⁻¹ • a) (F₀ x.1 x.2) :=
    ((Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)).continuousAt.inv₀
      (Real.sqrt_pos.2 hx0).ne').smul continuousAt_id
  obtain ⟨δ, hδ, hδw⟩ := Metric.continuousAt_iff.1 h1 (min (K / K') (1 / 8)) (by positivity)
  have h2 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p ∈ ball (0 : ℂ × ℂ) 1 ∧ ‖J p - J 0‖ < 1 / 16 ∧
      ‖F₀ (Φ p).1 (Φ p).2 - F₀ x.1 x.2‖ < δ / 2 := by
    have h3 : ball (0 : ℂ × ℂ) 2 ∈ 𝓝 0 := ball_mem_nhds 0 two_pos
    refine (eventually_mem_set.2 (ball_mem_nhds 0 one_pos)).and
      (((hΦ.contDiffOn.continuousOn.continuousAt h3).sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simp)) |>.and (((hF₀.continuousAt.comp
          (hΦ.contMDiffOn.continuousOn.continuousAt h3)).sub continuousAt_const).norm.eventually
            (gt_mem_nhds (by simp [hΦ0, hδ]))))
  obtain ⟨t, ht, htJ⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have h0 := mem_ball_self (x := (0 : ℂ × ℂ)) ht
  have hV : ball (0 : ℂ × ℂ) t ⊆ ball 0 1 := fun p hp => (htJ p hp).1
  have hV2 : ball (0 : ℂ × ℂ) t ⊆ ball 0 2 := hV.trans (ball_subset_ball one_le_two)
  have hΦV := hΦ.mono hV2
  refine ⟨D 0, κ', K', C * κ', ball 0 t, Φ, isOpen_ball, hV2, hΦV.isBox, ?_,
    image_subset_iff.2 fun p hp => (hΦW (hV2 hp)).1.2, ?_⟩
  · rw [← hΦ0, ← hΦ.isBox.map_nhds isOpen_ball (mem_ball_self two_pos)]
    exact image_mem_map (ball_mem_nhds 0 ht)
  filter_upwards [hb 0, hb 1, (H 0).tendsto_strength.eventually_gt_atTop 0,
    (H 0).eventually_norm_sub_le hA (half_pos hδ)]
    with n ⟨l, v, hlv, hz, hm⟩ ⟨l', v', hlv', hz', hm'⟩ hr hF
  have hVA {p} (hp : p ∈ ball (0 : ℂ × ℂ) t) : Φ p ∈ A :=
    mem_image_of_mem Φ (ball_subset_closedBall (hV hp))
  have hll {p} (hp : p ∈ A) : l p.1 p.2 = l' p.1 p.2 := (hz p hp).1.trans (hz' p hp).1.symm
  have hvv {p} (hp : p ∈ A) : v p.1 p.2 = v' p.1 p.2 := by
    refine smul_right_injective _ (hlv p.1 p.2).1.ne' ?_
    dsimp only
    rw [(hlv p.1 p.2).2, hll hp, (hlv' p.1 p.2).2]
  have hA0 {p} (hp : p ∈ ball (0 : ℂ × ℂ) t) : ∀ᶠ q in 𝓝 (Φ p), q ∈ A := by
    rw [← hΦ.isBox.map_nhds isOpen_ball (hV2 hp)]
    exact image_mem_map (mem_of_superset (isOpen_ball.mem_nhds (hV hp)) ball_subset_closedBall)
  have hf p (hp : p ∈ ball (0 : ℂ × ℂ) t) : IsFieldAt e (D 0) l v (Φ p).1 (Φ p).2 :=
    (hz _ (hVA hp)).2.1
  have hZ p (hp : p ∈ ball (0 : ℂ × ℂ) t) (k : Fin 2) :
      IsBoundedAt he u l v κ' (r n) (scaledPath (r n) (z k n)) (Φ p).1 (Φ p).2 := by
    fin_cases k
    · exact (hz _ (hVA hp)).2.2.mono (hκ' 0) hr
    · exact ((hz' _ (hVA hp)).2.2.congr ((hA0 hp).mono fun q hq => (hll hq).symm)
        ((hA0 hp).mono fun q hq => (hvv hq).symm)).mono (hκ' 1) hr
  have hvw p (hp : p ∈ ball (0 : ℂ × ℂ) t) :
      ‖v (Φ p).1 (Φ p).2 - w‖ < min (K / K') (1 / 8) := by
    have e1 : v (Φ p).1 (Φ p).2 = (√(F n (Φ p).1 (Φ p).2 ⬝ᵥ F n (Φ p).1 (Φ p).2))⁻¹ •
        F n (Φ p).1 (Φ p).2 := by
      rw [← (hz _ (hVA hp)).1, ← (hlv _ _).2, smul_smul, inv_mul_cancel₀ (hlv _ _).1.ne', one_smul]
    rw [e1, hw, ← dist_eq_norm]
    refine hδw ?_
    rw [dist_eq_norm, ← add_halves δ]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      (add_lt_add_of_le_of_lt (hF _ (hVA hp)) (htJ p hp).2.2)
  have hJt p (hp : p ∈ ball (0 : ℂ × ℂ) t) : (∀ y, ‖J p y - I • y‖ ≤ ‖y‖ / 16) ∧
      K' * ‖v (Φ p).1 (Φ p).2 - w‖ ≤ K := by
    refine ⟨fun y => ?_, ?_⟩
    · rw [← hJ0, ← _root_.sub_apply]
      exact ((J p - J 0).le_of_opNorm_le (htJ p hp).2.1.le y).trans_eq (by ring)
    · rw [← le_div_iff₀' (by positivity)]
      exact (hvw p hp).le.trans (min_le_left _ _)
  obtain ⟨J', hJ', -⟩ := hnear K' l (fun _ _ => w) v (ball 0 t) Φ J le_rfl isOpen_ball
    (convex_ball 0 t) hΦV hJt hf
  obtain ⟨q, hq, hq1⟩ := exists_unit_section hdir hn (hf 0 h0).smooth_direction hΦV.contMDiffOn
    (fun p hp => (hf p hp).eventually_dotProduct_self.self_of_nhds) h0 fun p hp => by
      have e1 := norm_imQ_le_of_abs_le fun k => norm_le_pi_norm
        (v (Φ p).1 (Φ p).2 - v (Φ 0).1 (Φ 0).2) k
      have e2 := norm_sub_le_norm_sub_add_norm_sub (v (Φ p).1 (Φ p).2) w (v (Φ 0).1 (Φ 0).2)
      have e3 := (hvw p hp).trans_le (min_le_right _ _)
      have e4 := (hvw 0 h0).trans_le (min_le_right _ _)
      have e5 := (hΦW (hV2 hp)).2
      rw [norm_sub_rev] at e4
      rw [← imQCLM_apply, ← imQCLM_apply, ← map_sub, imQCLM_apply, hΦ0]
      rw [hΦ0] at e1 e2 e4
      linarith
  refine ⟨l, v, J', q, funext₂ fun t y => (hlv t y).2.symm, hJ', hq, hq1,
    fun p hp => ⟨hf p hp, hZ p hp⟩, fun k => ?_⟩
  -- the mass
  have hsub : Φ '' ball 0 t ⊆ A := image_subset_iff.2 fun p hp => hVA hp
  have e1 : Continuous fun p : ℝ × Y => r n * |defect l (scaledPath (r n) (z k n)) p.1 p.2| :=
    continuous_const.mul (isSmoothFunctionFamily_defect (hf 0 h0).smooth_length
      (hZ 0 h0 k).smooth).continuous.abs
  have e2 := e1.continuousOn.integrableOn_compact (μ := volume.prod (frameVolume e)) hA
  refine (hmass _ _ Φ J isOpen_ball hΦV _ (fun p => by positivity) (e2.mono_set hsub)).trans
    (mul_le_mul_of_nonneg_left ((setIntegral_mono_set e2 (ae_of_all _ fun p => by positivity)
      (.of_forall hsub)).trans ?_) hC.le)
  fin_cases k
  · exact hm.trans (hκ' 0)
  · refine (setIntegral_congr_fun hA.measurableSet fun p hp => ?_).trans_le (hm'.trans (hκ' 1))
    simp only [defect, hll hp]
    rfl

include hdir hn in
/-- Near points where the limit field is not zero, the curvatures differ as the two-forms do. -/
private theorem exists_tendsto_gap {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (H : ∀ j, IsLargeSequence he u F F₀ r (z j))
    {τ : Fin 2 → ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ j n, IsZeroForm he u (fun t => r n • F n t) (z j n) (τ j n)) {x : ℝ × Y}
    (hx : F₀ x.1 x.2 ≠ 0) : ∃ W ∈ 𝓝 x, ∀ θ : PathForm Y, θ.IsTest → θ.closedSupport ⊆ W →
      Tendsto (fun n => ∫ p : ℝ × Y, θ.1 p.1 p.2 ⬝ᵥ curvatureGap he u (τ · n) (z · n) p
        ∂(volume.prod (frameVolume e))) atTop (𝓝 0) := by
  obtain ⟨D, κ, K, E, V, Φ, hV, hV2, hΦ, hΦx, -, hb⟩ :=
    exists_charts hdir hn H hx (O := univ) (.of_forall mem_univ)
  refine ⟨Φ '' V, hΦx, fun θ hθ hs => ?_⟩
  obtain ⟨C, hC, h1⟩ :=
    exists_abs_integral_curvatureGap_le (he := he) hdir hn D κ K E hΦ hV hV2 hθ hs
  refine squeeze_zero_norm' (a := fun n => C / r n) ?_
    (tendsto_const_nhds.div_atTop (H 0).tendsto_strength)
  filter_upwards [hb, (H 0).tendsto_strength.eventually_ge_atTop (1 + C)]
    with n ⟨l, v, J, q, hFn, hJ, hq, hq1, hz, hm⟩ hr
  refine h1 (r n) (by linarith) l v J q (fun j => scaledPath (r n) (z j n)) (τ · n) hJ hq hq1
    (fun p hp => ⟨(hz p hp).1, fun j => ((hz p hp).2 j).hasBoundedSpinorAt⟩)
    (fun j => ⟨integrableOn_defect (by linarith) hV hV2 hΦ.contMDiffOn
      fun p hp => ⟨(hz p hp).1, (hz p hp).2 j⟩, hm j⟩) fun j p hp => ?_
  have e1 : IsZeroForm he u (fun t y => l t y • v t y) (scaledPath (r n) (z j n)) (τ j n) :=
    hFn ▸ (hτ j n).scaledPath (by linarith)
  exact e1.boxForm_eq hV hΦ.contMDiffOn hq hq1 (fun p hp => (hz p hp).1) hp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- The support of a test form that vanishes near the zeros of a field. -/
theorem ne_zero_of_mem_closedSupport (hF₀ : Continuous fun p : ℝ × Y => F₀ p.1 p.2)
    {X : ℝ → Y → Fin 3 → ℝ} (hX0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) {p : ℝ × Y}
    (hp : p ∈ PathForm.closedSupport (X, 0)) : F₀ p.1 p.2 ≠ 0 := fun e1 => by
  obtain ⟨c, hc, hX0⟩ := hX0
  have e2 : ∀ᶠ q in 𝓝 p, F₀ q.1 q.2 ⬝ᵥ F₀ q.1 q.2 < c :=
    (hF₀.dotProduct hF₀).continuousAt.eventually_lt_const (by simpa [e1] using hc)
  exact notMem_tsupport_iff_eventuallyEq.2 (e2.mono fun q hq => by simp [hX0 _ _ hq]) hp

/-- An integral against test forms that vanish near the zeros of a field tends to zero, if this is
true for test forms with small supports. -/
theorem tendsto_integral_of_locally {g : ℕ → ℝ × Y → Fin 3 → ℝ}
    (hF₀ : Continuous fun p : ℝ × Y => F₀ p.1 p.2)
    (hg : ∀ x : ℝ × Y, F₀ x.1 x.2 ≠ 0 → ∃ W ∈ 𝓝 x, ∀ θ : PathForm Y, θ.IsTest →
      θ.closedSupport ⊆ W → Tendsto (fun n => ∫ p : ℝ × Y, θ.1 p.1 p.2 ⬝ᵥ g n p
        ∂(volume.prod (frameVolume e))) atTop (𝓝 0))
    (hi : ∀ X : ℝ → Y → Fin 3 → ℝ, PathForm.IsTest (X, 0) →
      (∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) → ∀ᶠ n in atTop,
        Integrable (fun p : ℝ × Y => X p.1 p.2 ⬝ᵥ g n p) (volume.prod (frameVolume e)))
    {X : ℝ → Y → Fin 3 → ℝ} (hX : PathForm.IsTest (X, 0))
    (hX0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) :
    Tendsto (fun n => ∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ g n p ∂(volume.prod (frameVolume e))) atTop
      (𝓝 0) := by
  have h3 p (hp : p ∈ PathForm.closedSupport (X, 0)) := ne_zero_of_mem_closedSupport hF₀ hX0 hp
  obtain ⟨c, hc, hX0⟩ := hX0
  choose! W hW hWθ using hg
  obtain ⟨s, χ, hs, e1, hχ⟩ := hX.exists_eq_sum fun p hp => hW p (h3 p hp)
  have e2 := tendsto_finsetSum Finset.univ fun (p : s) _ => hWθ p (h3 p (hs p p.2)) _
    (hX.cutOff (hχ p).1) ((hχ p).2.trans inter_subset_right)
  rw [Finset.sum_const_zero] at e2
  refine e2.congr' ?_
  have e3 (p : s) : PathForm.cutOff (χ p) (X, 0) = ((PathForm.cutOff (χ p) (X, 0)).1, 0) := by
    ext <;> simp [PathForm.cutOff]
  have e4 p := hi _ (e3 p ▸ hX.cutOff (hχ p).1)
    ⟨c, hc, fun t y h => by simp [PathForm.cutOff, hX0 t y h]⟩
  filter_upwards [eventually_all.2 e4] with n hn1
  rw [← integral_finsetSum _ fun p _ => hn1 p]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have e5 : X = ∑ p, (PathForm.cutOff (χ p) (X, 0)).1 := (congrArg Prod.fst e1).trans Prod.fst_sum
  conv_rhs => rw [e5]
  simp only [Finset.sum_apply, sum_dotProduct]

include hdir hn in
/-- The integrals of the differences. -/
private theorem eventually_integrable_gap {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (H : ∀ j, IsLargeSequence he u F F₀ r (z j))
    {τ : Fin 2 → ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ j n, IsZeroForm he u (fun t => r n • F n t) (z j n) (τ j n)) {X : ℝ → Y → Fin 3 → ℝ}
    (hX : PathForm.IsTest (X, 0)) (h0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) :
    ∀ᶠ n in atTop, Integrable (fun p : ℝ × Y => X p.1 p.2 ⬝ᵥ curvatureGap he u (τ · n) (z · n) p)
        (volume.prod (frameVolume e)) ∧
      ∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ curvatureGap he u (τ · n) (z · n) p ∂(volume.prod (frameVolume e)) =
        4 * π * (∫ p : ℝ × Y, PathForm.wedge (X, 0) (.ofForm e (τ 1 n)) p.1 p.2
            ∂(volume.prod (frameVolume e)) -
          ∫ p : ℝ × Y, PathForm.wedge (X, 0) (.ofForm e (τ 0 n)) p.1 p.2
            ∂(volume.prod (frameVolume e))) -
        ∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ (starCurvature he u (z 0 n p.1).1 p.2 -
          starCurvature he u (z 1 n p.1).1 p.2) ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨c, hc, h0⟩ := h0
  have h1 j := (H j).eventually_integrable hdir hn (hτ j) hX
    ⟨c, hc, fun t y h => ⟨h0 t y h, rfl⟩⟩
  filter_upwards [h1 0, h1 1] with n h2 h3
  have h4 : Integrable (fun p : ℝ × Y => X p.1 p.2 ⬝ᵥ (starCurvature he u (z 0 n p.1).1 p.2 -
      starCurvature he u (z 1 n p.1).1 p.2)) (volume.prod (frameVolume e)) := by
    have e1 j : Continuous fun p : ℝ × Y => starCurvature he u (z j n p.1).1 p.2 :=
      continuous_pi fun k => (isSmoothFunctionFamily_starCurvature hdir
        (a := fun t => (z j n t).1) ((H j).isFlowOn n).1.1 k).continuous
    refine (hX.smooth_fst.continuous.dotProduct ((e1 0).sub (e1 1))).integrable_of_hasCompactSupport
      (.intro hX.isCompact_closedSupport fun p hp => ?_)
    rw [(PathForm.eq_zero_of_notMem_closedSupport hp).1, zero_dotProduct]
  have h5 (p : ℝ × Y) : X p.1 p.2 ⬝ᵥ curvatureGap he u (τ · n) (z · n) p =
      4 * π * (PathForm.wedge (X, 0) (.ofForm e (τ 1 n)) p.1 p.2 -
        PathForm.wedge (X, 0) (.ofForm e (τ 0 n)) p.1 p.2) - X p.1 p.2 ⬝ᵥ
          (starCurvature he u (z 0 n p.1).1 p.2 - starCurvature he u (z 1 n p.1).1 p.2) := by
    simp [curvatureGap, PathForm.wedge]
    ring
  have h6 : Integrable (fun p : ℝ × Y => 4 * π *
      (PathForm.wedge (X, 0) (.ofForm e (τ 1 n)) p.1 p.2 -
        PathForm.wedge (X, 0) (.ofForm e (τ 0 n)) p.1 p.2)) (volume.prod (frameVolume e)) :=
    (h3.sub h2).const_mul _
  simp only [h5]
  exact ⟨h6.sub h4, by rw [integral_sub h6 h4, integral_const_mul, integral_sub h3 h2]⟩

variable {z z' : ℕ → ℝ → MonopoleFloer.Field Y} (h : IsLargeSequence he u F F₀ r z)
  {τ τ' : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z n) (τ n)) {U : Ultrafilter ℕ}
  (hU : (U : Filter ℕ) ≤ atTop) {T T' : PathForm Y →ₗ[ℝ] ℝ} (hT : TendsToCurrent e F₀ U τ T)
  (h' : IsLargeSequence he u F F₀ r z')
  (hτ' : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z' n) (τ' n))
  (hT' : TendsToCurrent e F₀ U τ' T')

include hdir hn h hτ hU hT h' hτ' hT'

/-- **The curvatures of two solutions** for one field and their limit currents. -/
theorem IsLargeSequence.tendsto_integral_starCurvature_sub {X : ℝ → Y → Fin 3 → ℝ}
    (hX : PathForm.IsTest (X, 0)) (hX0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) :
    Tendsto (fun n => ∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ (starCurvature he u (z n p.1).1 p.2 -
      starCurvature he u (z' n p.1).1 p.2) ∂(volume.prod (frameVolume e))) U
        (𝓝 (4 * π * (T' (X, 0) - T (X, 0)))) := by
  have H : ∀ j, IsLargeSequence he u F F₀ r (![z, z'] j) := Fin.forall_fin_two.2 ⟨h, h'⟩
  have Hτ : ∀ j n, IsZeroForm he u (fun t => r n • F n t) (![z, z'] j n) (![τ, τ'] j n) :=
    Fin.forall_fin_two.2 ⟨hτ, hτ'⟩
  have h1 := eventually_integrable_gap hdir hn H Hτ hX hX0
  have h4 := tendsto_integral_of_locally h.smooth_limit.continuous
    (fun x hx => exists_tendsto_gap hdir hn H Hτ hx)
    (fun X hX hX0 => (eventually_integrable_gap hdir hn H Hτ hX hX0).mono fun n h => h.1) hX hX0
  obtain ⟨c, hc, hX0⟩ := hX0
  have h5 := (((hT' _ hX ⟨c, hc, fun t y h => ⟨hX0 t y h, rfl⟩⟩).sub
    (hT _ hX ⟨c, hc, fun t y h => ⟨hX0 t y h, rfl⟩⟩)).const_mul (4 * π)).sub (h4.mono_left hU)
  rw [sub_zero] at h5
  refine h5.congr' ?_
  filter_upwards [hU h1] with n hn1
  rw [hn1.2]
  exact sub_sub_cancel _ _

/-- The distances of the curvatures of two solutions for one field and their limit currents. -/
theorem IsLargeSequence.tendsto_integral_curvature_sub {X : ℝ → Y → Fin 3 → ℝ}
    (hX : PathForm.IsTest (X, 0)) (hX0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → X t y = 0) :
    Tendsto (fun n => |∫ p : ℝ × Y, X p.1 p.2 ⬝ᵥ (starCurvature he u (z n p.1).1 p.2 -
      starCurvature he u (z' n p.1).1 p.2) ∂(volume.prod (frameVolume e))|) U
        (𝓝 (4 * π * |T (X, 0) - T' (X, 0)|)) := by
  have h1 := (h.tendsto_integral_starCurvature_sub hdir hn hτ hU hT h' hτ' hT' hX hX0).abs
  rwa [abs_mul, abs_of_pos (by positivity : 0 < 4 * π), abs_sub_comm] at h1

end SeibergWitten.MovingPath
