/-
Stokes' formula on a closed three-manifold with a frame, for forms given by their components in
the frame.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Stokes' formula in the components of a frame

Let `e` be a smooth frame of a compact Hausdorff three-manifold without boundary.  A one-form is
given by its components `μ l = μ (e l)`, a two-form by its components
`κ k = κ (e (k + 1), e (k + 2))`, indices modulo three.

* `Manifold.frameCurl he μ k`: the components `(dμ) (e (k + 1), e (k + 2))` of the exterior
  derivative of a one-form.
* `Manifold.integral_sum_mul_frameCurl`: for a closed one-form `η` and a one-form `μ`, both
  smooth, the integral of `η ∧ dμ` vanishes.
* `Manifold.integral_sum_frameDeriv_mul_eq_zero`: for a smooth function `g` and a smooth closed
  two-form `κ`, the integral of `dg ∧ κ` vanishes.
* `Manifold.integral_sum_mul_eq_zero_of_cover`: for a smooth closed one-form `η` and a smooth
  closed two-form `κ`, if the manifold is the union of an open set on which `κ` is exact and of
  an open set on which `η` is exact, then the integral of `η ∧ κ` vanishes.

All three come from the divergence theorem for the frame
(`Manifold.integral_frameDeriv_add_frameDivergence_smul`).

Two auxiliary facts on germs: the exterior derivative at a point depends on the components near
the point only (`Manifold.frameCurl_congr`), and a function which is smooth near a point
coincides near the point with a smooth function on the whole manifold
(`Manifold.exists_contMDiff_eventuallyEq`).
-/

open MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The components in the frame `e` of the exterior derivative of the one-form with the
components `μ l = μ (e l)`: the value `(dμ) (e (k + 1), e (k + 2))`, indices modulo three, which
is `e (k + 1) (μ (k + 2)) - e (k + 2) (μ (k + 1)) - μ ([e (k + 1), e (k + 2)])`. -/
def frameCurl (he : IsLocalFrameOn I E ∞ e univ) (μ : Fin 3 → M → ℝ) (k : Fin 3) (x : M) : ℝ :=
  frameDeriv e (k + 1) (μ (k + 2)) x - frameDeriv e (k + 2) (μ (k + 1)) x
    - ∑ l, structureFunction he (k + 1) (k + 2) l x * μ l x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The structure functions of a frame change sign when the first two indices are exchanged. -/
theorem structureFunction_swap (he : IsLocalFrameOn I E ∞ e univ) (i j k : Fin 3) (x : M) :
    structureFunction he i j k x = -structureFunction he j i k x := by
  unfold structureFunction
  rw [VectorField.mlieBracket_swap_apply, map_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The exterior derivative of a one-form at a point, in the components of the frame, depends
on the components near the point only. -/
theorem frameCurl_congr (he : IsLocalFrameOn I E ∞ e univ)
    {μ μ' : Fin 3 → M → ℝ} {x : M} (h : ∀ l, μ l =ᶠ[𝓝 x] μ' l) (k : Fin 3) :
    frameCurl he μ k x = frameCurl he μ' k x := by
  have hd : ∀ i l, frameDeriv e i (μ l) x = frameDeriv e i (μ' l) x := fun i l =>
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) (h l).mfderiv_eq
  unfold frameCurl
  rw [hd, hd]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [(h l).self_of_nhds])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- The exterior derivative of a finite sum of one-forms with differentiable components, in the
components of the frame, is the sum of the exterior derivatives. -/
theorem frameCurl_finsetSum (he : IsLocalFrameOn I E ∞ e univ) {ι : Type*} (s : Finset ι)
    {μ : ι → Fin 3 → M → ℝ} {x : M} (h : ∀ i ∈ s, ∀ l, MDifferentiableAt I 𝓘(ℝ) (μ i l) x)
    (k : Fin 3) :
    frameCurl he (fun l y => ∑ i ∈ s, μ i l y) k x = ∑ i ∈ s, frameCurl he (μ i) k x := by
  unfold frameCurl
  rw [frameDeriv_finsetSum e _ s (fun i hi => h i hi _),
    frameDeriv_finsetSum e _ s (fun i hi => h i hi _), Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_comm]
  simp only [Finset.mul_sum]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [IsManifold I ∞ M] in
/-- The derivative along a frame field of a difference of two products of real functions. -/
theorem frameDeriv_mul_sub_mul (i : Fin 3) {a b c d : M → ℝ} {x : M}
    (ha : MDifferentiableAt I 𝓘(ℝ) a x) (hb : MDifferentiableAt I 𝓘(ℝ) b x)
    (hc : MDifferentiableAt I 𝓘(ℝ) c x) (hd : MDifferentiableAt I 𝓘(ℝ) d x) :
    frameDeriv e i (fun y => a y * b y - c y * d y) x =
      a x * frameDeriv e i b x + frameDeriv e i a x * b x
        - (c x * frameDeriv e i d x + frameDeriv e i c x * d x) := by
  have h1 := (ha.hasMFDerivAt.mul' hb.hasMFDerivAt).sub (hc.hasMFDerivAt.mul' hd.hasMFDerivAt)
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1.mfderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- **The Leibniz rule for the wedge product of two one-forms, in a frame.**  For one-forms with
differentiable components `η` and `μ`, the function `η ∧ dμ - μ ∧ dη`, evaluated on the frame,
is the divergence `∑ i, (e i (W i) + (div e i) * W i)` of the vector field with the components
`W i = μ (i + 1) * η (i + 2) - μ (i + 2) * η (i + 1)`, the components of `μ ∧ η`. -/
theorem sum_mul_frameCurl_sub (he : IsLocalFrameOn I E ∞ e univ) {η μ : Fin 3 → M → ℝ} {x : M}
    (hη : ∀ l, MDifferentiableAt I 𝓘(ℝ) (η l) x) (hμ : ∀ l, MDifferentiableAt I 𝓘(ℝ) (μ l) x) :
    ∑ k, η k x * frameCurl he μ k x - ∑ k, μ k x * frameCurl he η k x =
      ∑ i : Fin 3, (frameDeriv e i (fun y => μ (i + 1) y * η (i + 2) y
          - μ (i + 2) y * η (i + 1) y) x
        + frameDivergence he i x * (μ (i + 1) x * η (i + 2) x - μ (i + 2) x * η (i + 1) x)) := by
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have hs : ∀ i k, structureFunction he i i k x = 0 := fun i k => by
    have := structureFunction_swap he i i k x
    linarith
  simp only [frameCurl, frameDivergence, Fin.sum_univ_three, e01, e02, e11, e12, e21, e22,
    frameDeriv_mul_sub_mul _ (hμ _) (hη _) (hμ _) (hη _), hs]
  have a10 := fun k => structureFunction_swap he 1 0 k x
  have a20 := fun k => structureFunction_swap he 2 0 k x
  have a21 := fun k => structureFunction_swap he 2 1 k x
  simp only [a10, a20, a21]
  ring

variable [T2Space M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- On a σ-compact Hausdorff manifold, a function which is smooth at the points near `x` coincides
near `x` with a smooth function on the whole manifold: its product with a smooth cut-off which
is `1` near `x`. -/
theorem exists_contMDiff_eventuallyEq [SigmaCompactSpace M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : M → V} {x : M} (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, V) ∞ f y) :
    ∃ g : M → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧ g =ᶠ[𝓝 x] f := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  set W : Set M := {y | ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, V) ∞ f z} with hWdef
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds
  have hxW : x ∈ W := hf
  have hdisj : Disjoint Wᶜ ({x} : Set M) := by
    rw [disjoint_singleton_right]
    exact fun h => h hxW
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I hW.isClosed_compl
    isClosed_singleton hdisj (n := (⊤ : ℕ∞))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  refine ⟨fun y => χ y • f y, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ W
    · exact (χ.contMDiff y).smul hy.self_of_nhds
    · have h0 : (fun z => χ z • f z) =ᶠ[𝓝 y] fun _ => (0 : V) := by
        filter_upwards [hχ0 y hy] with z hz
        simp only [hz, zero_smul]
      exact contMDiffAt_const.congr_of_eventuallyEq h0
  · filter_upwards [hχ1 x rfl] with y hy
    simp only [hy, one_smul]

variable [CompactSpace M]

/-- **Stokes' formula for the product of a closed one-form and an exact two-form.**  On a compact
Hausdorff three-manifold without boundary with a smooth frame, let `η` and `μ` be one-forms with
smooth components in the frame, `η` closed.  Then `η ∧ dμ`, evaluated on the frame, is
integrable for the volume of the frame and its integral vanishes. -/
theorem integral_sum_mul_frameCurl (he : IsLocalFrameOn I E ∞ e univ) {η μ : Fin 3 → M → ℝ}
    (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) (hμ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (μ l))
    (hcl : ∀ k x, frameCurl he η k x = 0) :
    Integrable (fun x => ∑ k, η k x * frameCurl he μ k x) (frameVolume e) ∧
      ∫ x, ∑ k, η k x * frameCurl he μ k x ∂frameVolume e = 0 := by
  have hW : ∀ i : Fin 3, ContMDiff I 𝓘(ℝ) 1
      fun y => μ (i + 1) y * η (i + 2) y - μ (i + 2) y * η (i + 1) y := fun i =>
    ((((hμ _).mul (hη _)).sub ((hμ _).mul (hη _))).of_le (by simp))
  have hpt : (fun x => ∑ k, η k x * frameCurl he μ k x) = fun x =>
      ∑ i : Fin 3, (frameDeriv e i (fun y => μ (i + 1) y * η (i + 2) y
          - μ (i + 2) y * η (i + 1) y) x
        + frameDivergence he i x • (μ (i + 1) x * η (i + 2) x - μ (i + 2) x * η (i + 1) x)) := by
    funext x
    have h := sum_mul_frameCurl_sub he (x := x)
      (fun l => ((hη l) x).mdifferentiableAt (by simp))
      (fun l => ((hμ l) x).mdifferentiableAt (by simp))
    simp only [hcl, mul_zero, Finset.sum_const_zero, sub_zero] at h
    simpa only [smul_eq_mul] using h
  have hint : ∀ i : Fin 3, Integrable (fun x =>
      frameDeriv e i (fun y => μ (i + 1) y * η (i + 2) y - μ (i + 2) y * η (i + 1) y) x
        + frameDivergence he i x • (μ (i + 1) x * η (i + 2) x - μ (i + 2) x * η (i + 1) x))
      (frameVolume e) := fun i =>
    integrable_frameDeriv_add_frameDivergence_smul he i (hW i) (HasCompactSupport.of_compactSpace _)
  rw [hpt]
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_eq_zero fun i _ =>
    integral_frameDeriv_add_frameDivergence_smul he i (hW i) (HasCompactSupport.of_compactSpace _)

/-- **Stokes' formula for the product of an exact one-form and a closed two-form.**  On a
compact Hausdorff three-manifold without boundary with a smooth frame, let `g` be a smooth
function and `κ` a two-form with smooth components `κ k = κ (e (k + 1), e (k + 2))` which is
closed: `∑ i, (e i (κ i) + (div e i) * κ i) = 0`.  Then `dg ∧ κ`, evaluated on the frame, is
integrable for the volume of the frame and its integral vanishes. -/
theorem integral_sum_frameDeriv_mul_eq_zero (he : IsLocalFrameOn I E ∞ e univ) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) {κ : Fin 3 → M → ℝ} (hκ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (κ l))
    (hcl : ∀ x, ∑ i, (frameDeriv e i (κ i) x + frameDivergence he i x * κ i x) = 0) :
    Integrable (fun x => ∑ k, frameDeriv e k g x * κ k x) (frameVolume e) ∧
      ∫ x, ∑ k, frameDeriv e k g x * κ k x ∂frameVolume e = 0 := by
  obtain ⟨h1, h2⟩ := integral_sum_frameDeriv_mul_eq_neg he (c := fun x i => κ i x)
    (fun i => (hκ i).of_le (by simp)) hg (HasCompactSupport.of_compactSpace _)
  refine ⟨h1, ?_⟩
  rw [h2]
  simp [hcl]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] in
/-- The one-form `dg` of a smooth function is closed: the components of its exterior derivative
in the frame vanish, by the commutation rule of the derivatives along the frame. -/
theorem frameCurl_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (k : Fin 3) (x : M) :
    frameCurl he (fun l => frameDeriv e l g) k x = 0 := by
  have h := frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hg x
  unfold frameCurl
  rw [h]
  simp only [smul_eq_mul, sub_self]

/-- **Stokes' formula for a closed one-form and a closed two-form, each exact on one of two
open sets which cover the manifold.**  On a compact Hausdorff three-manifold without boundary
with a smooth frame, let `η` be a closed one-form and `κ` a closed two-form, with smooth
components in the frame.  If the manifold is the union of an open set `U` on which `κ = dμ` for
a one-form `μ` smooth on `U`, and of an open set `V` on which `η = df` for a function `f` smooth
on `V`, then the integral of `η ∧ κ`, evaluated on the frame, vanishes.  With a cut-off `χ`
which is `1` near the complement of `V` and `0` near the complement of `U`, the form `κ` is
`d (χ μ)` plus a closed form supported in `V`, and on the support of that form `η` is the
differential of a smooth function on the whole manifold. -/
theorem integral_sum_mul_eq_zero_of_cover (he : IsLocalFrameOn I E ∞ e univ)
    {η κ : Fin 3 → M → ℝ} (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l))
    (hκ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (κ l)) (hηcl : ∀ k x, frameCurl he η k x = 0)
    (hκcl : ∀ x, ∑ i, (frameDeriv e i (κ i) x + frameDivergence he i x * κ i x) = 0)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {μ : Fin 3 → M → ℝ} (hμ : ∀ l, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ (μ l) x)
    (hκμ : ∀ k, ∀ x ∈ U, κ k x = frameCurl he μ k x)
    {f : M → ℝ} (hf : ∀ x ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (hηf : ∀ l, ∀ x ∈ V, η l x = frameDeriv e l f x) :
    ∫ x, ∑ k, η k x * κ k x ∂frameVolume e = 0 := by
  have hfin := isLocallyFiniteMeasure_frameVolume he
  have hdisj : Disjoint Uᶜ Vᶜ := by
    rw [disjoint_compl_right_iff_subset]
    intro x hx
    have hx' : x ∈ U ∪ V := hUV ▸ mem_univ x
    exact hx'.resolve_left hx
  -- the first cut-off: `0` near the complement of `U`, `1` near the complement of `V`
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I hU.isClosed_compl
    hV.isClosed_compl hdisj (n := (⊤ : ℕ∞))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  set O : Set M := {x | ∀ᶠ y in 𝓝 x, χ y = 1} with hOdef
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hVO : Vᶜ ⊆ O := fun x hx => hχ1 x hx
  have hOU : O ⊆ U := by
    intro x hx
    by_contra hxU
    have h0 : χ x = 0 := (hχ0 x hxU).self_of_nhds
    have h1 : χ x = 1 := hx.self_of_nhds
    rw [h0] at h1
    exact zero_ne_one h1
  -- the second cut-off: `0` near the complement of `O`, `1` near the complement of `V`
  obtain ⟨χ₂, hχ₂0, hχ₂1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I hO.isClosed_compl
    hV.isClosed_compl (disjoint_compl_left_iff_subset.2 hVO) (n := (⊤ : ℕ∞))
  rw [eventually_nhdsSet_iff_forall] at hχ₂0 hχ₂1
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ := χ.contMDiff
  have hχ₂s : ContMDiff I 𝓘(ℝ) ∞ χ₂ := χ₂.contMDiff
  -- the cut-off primitives
  set μ' : Fin 3 → M → ℝ := fun l y => χ y * μ l y with hμ'def
  set f' : M → ℝ := fun y => (1 - χ₂ y) * f y with hf'def
  have hμ's : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (μ' l) := by
    intro l x
    by_cases hx : x ∈ U
    · exact (hχs x).mul (hμ l x hx)
    · have h0 : μ' l =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hχ0 x hx] with y hy
        simp only [hμ'def, hy, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq h0
  have hf's : ContMDiff I 𝓘(ℝ) ∞ f' := by
    intro x
    by_cases hx : x ∈ V
    · exact (contMDiffAt_const.sub (hχ₂s x)).mul (hf x hx)
    · have h0 : f' =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hχ₂1 x hx] with y hy
        simp only [hf'def, hy, sub_self, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq h0
  -- on `O` the two-form is the exterior derivative of the cut-off primitive
  have hκμ' : ∀ x ∈ O, ∀ k, κ k x = frameCurl he μ' k x := by
    intro x hx k
    have hev : ∀ l, μ' l =ᶠ[𝓝 x] μ l := fun l => by
      filter_upwards [hx] with y hy
      simp only [hμ'def, hy, one_mul]
    have hd : ∀ i l, frameDeriv e i (μ' l) x = frameDeriv e i (μ l) x := fun i l =>
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) (hev l).mfderiv_eq
    rw [hκμ k x (hOU hx)]
    unfold frameCurl
    rw [hd, hd]
    exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [(hev l).self_of_nhds])
  -- off `O` the one-form is the differential of the cut-off function
  have hηf' : ∀ x ∉ O, ∀ l, η l x = frameDeriv e l f' x := by
    intro x hx l
    have hxV : x ∈ V := by
      by_contra hxV
      exact hx (hVO hxV)
    have hev : f' =ᶠ[𝓝 x] f := by
      filter_upwards [hχ₂0 x hx] with y hy
      simp only [hf'def, hy, sub_zero, one_mul]
    rw [hηf l x hxV]
    exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e l x)) hev.mfderiv_eq).symm
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  -- the three integrals which vanish
  obtain ⟨hA1, hA2⟩ := integral_sum_mul_frameCurl he hη hμ's hηcl
  obtain ⟨hB1, hB2⟩ := integral_sum_frameDeriv_mul_eq_zero he hf's hκ hκcl
  obtain ⟨hC1, hC2⟩ := integral_sum_mul_frameCurl he (η := fun l => frameDeriv e l f')
    (fun l => contMDiff_frameDeriv (hE l) hf's) hμ's (frameCurl_frameDeriv he hf's)
  have hpt : (fun x => ∑ k, η k x * κ k x) = fun x =>
      ∑ k, η k x * frameCurl he μ' k x + (∑ k, frameDeriv e k f' x * κ k x
        - ∑ k, frameDeriv e k f' x * frameCurl he μ' k x) := by
    funext x
    by_cases hx : x ∈ O
    · simp only [hκμ' x hx, sub_self, add_zero]
    · simp only [hηf' x hx]
      ring
  have hBC : Integrable (fun x => ∑ k, frameDeriv e k f' x * κ k x
      - ∑ k, frameDeriv e k f' x * frameCurl he μ' k x) (frameVolume e) := hB1.sub hC1
  have h1 : ∫ x, (∑ k, η k x * frameCurl he μ' k x + (∑ k, frameDeriv e k f' x * κ k x
      - ∑ k, frameDeriv e k f' x * frameCurl he μ' k x)) ∂frameVolume e
      = ∫ x, ∑ k, η k x * frameCurl he μ' k x ∂frameVolume e
        + ∫ x, (∑ k, frameDeriv e k f' x * κ k x
          - ∑ k, frameDeriv e k f' x * frameCurl he μ' k x) ∂frameVolume e :=
    integral_add hA1 hBC
  have h2 : ∫ x, (∑ k, frameDeriv e k f' x * κ k x
      - ∑ k, frameDeriv e k f' x * frameCurl he μ' k x) ∂frameVolume e
      = ∫ x, ∑ k, frameDeriv e k f' x * κ k x ∂frameVolume e
        - ∫ x, ∑ k, frameDeriv e k f' x * frameCurl he μ' k x ∂frameVolume e :=
    integral_sub hB1 hC1
  rw [hpt, h1, h2, hA2, hB2, hC2]
  simp

end Manifold
