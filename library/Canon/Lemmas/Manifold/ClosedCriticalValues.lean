import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Rescalings with closed sets of fibrewise critical values

Let `p : M → U` be a smooth map with surjective derivatives, `h : M → E` a smooth map to a
finite-dimensional normed space, and suppose that `0` is a fibrewise regular value of `(h, p)`:
where `h` vanishes, the derivative of `(p, h)` is onto. Then for a small enough positive smooth
function `w` the map `w⁻¹ • h` has a closed set of fibrewise critical values, in `E` and in
`E × U`, and still has `0` as a fibrewise regular value. One `w` serves `h` and any finitely
many real functions with the same property
(`exists_pos_isClosed_criticalValues`).

The weight is a sum `∑ cᵢ φᵢ` over a smooth partition of unity with compact supports. On a
compact set only finitely many coefficients matter, and by compactness all small enough ones
leave `h - w • s` fibrewise regular at its zeros there, for all `s` in a given ball. So, with
coefficients chosen along a compact exhaustion, `w⁻¹ • h` is proper on its fibrewise critical
points.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ClosedCriticalValues

variable {m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {U : Type*} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) U] [IsManifold (𝓡 k) ∞ U]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative of a map to a normed space at a point, as a linear map on the model space. -/
abbrev D (m : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) (x : M) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] F :=
  mfderiv (𝓡 m) 𝓘(ℝ, F) f x

/-- The derivative of a map between manifolds at a point, on the model spaces. -/
abbrev DP (m k : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {U : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin k)) U] (p : M → U)
    (x : M) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  mfderiv (𝓡 m) (𝓡 k) p x

/-- Surjective linear maps between finite-dimensional spaces form an open set. -/
theorem eventually_surjective {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {L : A →L[ℝ] B}
    (hL : Surjective L) : ∀ᶠ L' in 𝓝 L, Surjective (L' : A →L[ℝ] B) := by
  have : CompleteSpace B := FiniteDimensional.complete ℝ B
  obtain ⟨R, hR⟩ := (L : A →ₗ[ℝ] B).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hL)
  let R' : B →L[ℝ] A := LinearMap.toContinuousLinearMap R
  have h1 : L.comp R' = 1 := ContinuousLinearMap.ext fun b => LinearMap.congr_fun hR b
  have hc : Continuous fun L' : A →L[ℝ] B => L'.comp R' :=
    continuous_id.clm_comp continuous_const
  have hev := hc.continuousAt.preimage_mem_nhds
    (Units.isOpen.mem_nhds (show L.comp R' ∈ {f : B →L[ℝ] B | IsUnit f} from h1 ▸ isUnit_one))
  filter_upwards [hev] with L' hL' b
  obtain ⟨u, hu⟩ := hL'
  refine ⟨R' ((↑u⁻¹ : B →L[ℝ] B) b), ?_⟩
  have h2 : ((↑u : B →L[ℝ] B) * ↑u⁻¹) b = b := by rw [Units.mul_inv]; rfl
  rw [hu] at h2
  exact h2

omit [FiniteDimensional ℝ E] in
/-- The derivative at `x₀` in fixed coordinates, near `x₀`: the derivative composed with the
derivative of the inverse chart, is continuous at `x₀`. -/
theorem continuousAt_mfderiv_comp {f : M → E} (hf : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ f) (x₀ : M) :
    ContinuousAt (inTangentCoordinates (𝓡 m) 𝓘(ℝ, E) id f (mfderiv (𝓡 m) 𝓘(ℝ, E) f) x₀) x₀ :=
  ((hf x₀).mfderiv_const (m := 0) (by simp)).continuousAt

/-- If the derivative of `(p, h - a • s)` is onto at `x₀` for one value of the parameters, it is
onto for all nearby points and parameters: here the parameters enter linearly through a finite
family of functions. -/
theorem eventually_surjective_prod {J : Type*} [Fintype J] {p : M → U} {h : M → E}
    {φ : J → M → ℝ} (hp : ContMDiff (𝓡 m) (𝓡 k) ∞ p) (hh : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ h)
    (hφ : ∀ j, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ (φ j)) (x₀ : M) (s₀ : E) (c₀ : J → ℝ)
    (h₀ : Surjective fun v =>
      (DP m k p x₀ v, D m h x₀ v - (∑ j, c₀ j * D m (φ j) x₀ v) • s₀)) :
    ∀ᶠ z : (J → ℝ) × (M × E) in 𝓝 (c₀, (x₀, s₀)),
      Surjective fun v =>
        (DP m k p z.2.1 v, D m h z.2.1 v - (∑ j, z.1 j * D m (φ j) z.2.1 v) • z.2.2) := by
  let P : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    inTangentCoordinates (𝓡 m) (𝓡 k) id p (mfderiv (𝓡 m) (𝓡 k) p) x₀
  let H : M → EuclideanSpace ℝ (Fin m) →L[ℝ] E :=
    inTangentCoordinates (𝓡 m) 𝓘(ℝ, E) id h (mfderiv (𝓡 m) 𝓘(ℝ, E) h) x₀
  let W : J → M → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun j =>
    inTangentCoordinates (𝓡 m) 𝓘(ℝ, ℝ) id (φ j) (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) (φ j)) x₀
  let L : (J → ℝ) × (M × E) → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k) × E :=
    fun z => (P z.2.1).prod (H z.2.1 - (∑ j, z.1 j • W j z.2.1).smulRight z.2.2)
  have hLc : ContinuousAt L (c₀, (x₀, s₀)) := by
    have hπ : ContinuousAt (fun z : (J → ℝ) × (M × E) => z.2.1) (c₀, (x₀, s₀)) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have hP : ContinuousAt (fun z : (J → ℝ) × (M × E) => P z.2.1) (c₀, (x₀, s₀)) :=
      (((hp x₀).mfderiv_const (m := 0) (by simp)).continuousAt).comp_of_eq hπ rfl
    have hH : ContinuousAt (fun z : (J → ℝ) × (M × E) => H z.2.1) (c₀, (x₀, s₀)) :=
      (continuousAt_mfderiv_comp hh x₀).comp_of_eq hπ rfl
    have hW : ContinuousAt (fun z : (J → ℝ) × (M × E) => ∑ j, z.1 j • W j z.2.1)
        (c₀, (x₀, s₀)) := by
      refine tendsto_finsetSum _ fun j _ => ?_
      exact ContinuousAt.smul ((continuous_apply j).comp continuous_fst).continuousAt
        ((continuousAt_mfderiv_comp (hφ j) x₀).comp_of_eq hπ rfl)
    have hS := (((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m)) E).continuous
      |>.continuousAt.comp hW).clm_apply
        ((continuous_snd.comp continuous_snd).continuousAt : ContinuousAt
          (fun z : (J → ℝ) × (M × E) => z.2.2) (c₀, (x₀, s₀))))
    exact hP.prodMk_nhds (hH.sub hS) |> fun hc =>
      (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp hc
  have hsrc : ∀ᶠ z : (J → ℝ) × (M × E) in 𝓝 (c₀, (x₀, s₀)),
      z.2.1 ∈ (chartAt (EuclideanSpace ℝ (Fin m)) x₀).source ∧
        p z.2.1 ∈ (chartAt (EuclideanSpace ℝ (Fin k)) (p x₀)).source :=
    ((continuous_fst.comp continuous_snd).continuousAt (x := (c₀, (x₀, s₀)))).eventually
      (Filter.inter_mem (chart_source_mem_nhds (EuclideanSpace ℝ (Fin m)) x₀)
        (hp.continuous.continuousAt (chart_source_mem_nhds (EuclideanSpace ℝ (Fin k)) (p x₀))) :
        ∀ᶠ y in 𝓝 x₀,
        y ∈ (chartAt (EuclideanSpace ℝ (Fin m)) x₀).source ∧
          p y ∈ (chartAt (EuclideanSpace ℝ (Fin k)) (p x₀)).source)
  -- in the coordinates at `x₀`, `L` is the derivative composed with invertible maps
  have key : ∀ z : (J → ℝ) × (M × E), z.2.1 ∈ (chartAt (EuclideanSpace ℝ (Fin m)) x₀).source →
      p z.2.1 ∈ (chartAt (EuclideanSpace ℝ (Fin k)) (p x₀)).source →
      (Surjective (L z) ↔ Surjective fun v =>
        (DP m k p z.2.1 v, D m h z.2.1 v - (∑ j, z.1 j * D m (φ j) z.2.1 v) • z.2.2)) := by
    intro z hx hy
    obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 m) (x := x₀)
      ((extChartAt (𝓡 m) x₀).map_source (x := z.2.1) (by rwa [extChartAt_source]))
    obtain ⟨e', he'⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡 k) (x := p x₀)
      (y := p z.2.1) (by rwa [extChartAt_source])
    have eP : ∀ v, P z.2.1 v = e' (DP m k p z.2.1 (e v)) := fun v => by
      simp only [P]
      rw [inTangentCoordinates_eq_mfderiv_comp (by exact hx) hy]
      simp only [id_eq]
      rw [← he, ← he']
      rfl
    have eH : ∀ v, H z.2.1 v = D m h z.2.1 (e v) := fun v => by
      simp only [H]
      rw [inTangentCoordinates_eq_mfderiv_comp (by exact hx)
        (by rw [chartAt_self_eq]; trivial)]
      simp only [id_eq]
      rw [← he, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
      rfl
    have eW : ∀ j v, W j z.2.1 v = D m (φ j) z.2.1 (e v) := fun j v => by
      simp only [W]
      rw [inTangentCoordinates_eq_mfderiv_comp (by exact hx)
        (by rw [chartAt_self_eq]; trivial)]
      simp only [id_eq]
      rw [← he, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
      rfl
    have eL : ∀ v, L z v = (e' (DP m k p z.2.1 (e v)),
        D m h z.2.1 (e v) -
          (∑ j, z.1 j * D m (φ j) z.2.1 (e v)) • z.2.2) := fun v => by
      simp [L, eP, eH, eW, smul_eq_mul]
      rfl
    constructor
    · intro hs b
      obtain ⟨v, hv⟩ := hs (e' b.1, b.2)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((eL v).symm.trans hv)
      exact ⟨e v, Prod.ext (e'.injective h1) h2⟩
    · intro hs b
      obtain ⟨v, hv⟩ := hs (e'.symm b.1, b.2)
      rw [Prod.ext_iff] at hv
      refine ⟨e.symm v, ?_⟩
      refine (eL _).trans ?_
      have he1 : e (e.symm v) = v := e.apply_symm_apply v
      refine Prod.ext ?_ ?_
      · exact ((congrArg (fun u => e' (DP m k p z.2.1 u)) he1).trans (congrArg e' hv.1)).trans
          (e'.apply_symm_apply _)
      · exact (congrArg (fun u => D m h z.2.1 u -
          (∑ j, z.1 j * D m (φ j) z.2.1 u) • z.2.2) he1).trans hv.2
  have hL₀ := (key (c₀, (x₀, s₀)) (mem_chart_source _ x₀) (mem_chart_source _ (p x₀))).2 h₀
  filter_upwards [hLc.eventually (eventually_surjective hL₀), hsrc] with z hz hzs
  exact (key z hzs.1 hzs.2).1 hz

/-- The fibrewise regular points form an open set: where the derivative of `(p, h)` is onto, it
is onto nearby. -/
theorem isClosed_setOf_not_surjective {p : M → U} {h : M → E}
    (hp : ContMDiff (𝓡 m) (𝓡 k) ∞ p) (hh : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ h) :
    IsClosed {x | ¬ Surjective fun v => (DP m k p x v, D m h x v)} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hx
  have := eventually_surjective_prod (J := Empty) (φ := fun j => j.elim) hp hh (fun j => j.elim)
    x 0 (fun j => j.elim) (by simpa using hx)
  have hcont : Continuous fun y : M => ((fun j : Empty => j.elim : Empty → ℝ), (y, (0 : E))) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  filter_upwards [hcont.continuousAt.eventually this] with y hy
  simpa using hy

/-- On a compact set all small enough coefficients keep `h - w • s` fibrewise regular at its
zeros, for `w` the combination of the given functions and `s` in the ball of radius `N`. -/
theorem exists_bound {p : M → U} {h : M → E} (hp : ContMDiff (𝓡 m) (𝓡 k) ∞ p)
    (hh : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ h)
    (h0 : ∀ x, h x = 0 → Surjective fun v => (DP m k p x v, D m h x v))
    {ι : Type*} {φ : ι → M → ℝ} (hφ : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ (φ i))
    (J : Finset ι) {K : Set M} (hK : IsCompact K) (N : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ c : ι → ℝ, (∀ i ∈ J, |c i| ≤ η) → ∀ x ∈ K, ∀ s : E, ‖s‖ ≤ N →
      h x = (∑ i ∈ J, c i * φ i x) • s →
        Surjective fun v => (DP m k p x v, D m h x v - (∑ i ∈ J, c i * D m (φ i) x v) • s) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hev := (hK.prod (isCompact_closedBall (0 : E) N)).eventually_forall_of_forall_eventually
    (x₀ := (0 : J → ℝ)) (P := fun c y => h y.1 = (∑ j, c j * φ j y.1) • y.2 →
      Surjective fun v => (DP m k p y.1 v, D m h y.1 v - (∑ j, c j * D m (φ j) y.1 v) • y.2)) ?_
  · obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    refine ⟨η / 2, half_pos hη, fun c hc x hx s hs hxs => ?_⟩
    have hmem : (fun j : J => c j) ∈ Metric.ball (0 : J → ℝ) η := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hη]
      intro j
      exact (hc j j.2).trans_lt (half_lt_self hη)
    have h1 : h x = (∑ j : J, c j * φ j x) • s := by
      rw [hxs, ← Finset.sum_coe_sort]
    have h2 := hball _ hmem (x, s) ⟨hx, mem_closedBall_zero_iff.2 hs⟩ h1
    intro b
    obtain ⟨v, hv⟩ := h2 b
    refine ⟨v, Eq.trans ?_ hv⟩
    show (_, _) = (_, _)
    rw [← Finset.sum_coe_sort]
  · rintro ⟨x, s⟩ -
    by_cases hx : h x = 0
    · have hev := eventually_surjective_prod (φ := fun j : J => φ j) hp hh (fun j => hφ j) x s 0
        (by simpa using h0 x hx)
      exact hev.mono fun z hz _ => hz
    · have hc : Continuous fun z : (J → ℝ) × (M × E) =>
          h z.2.1 - (∑ j, z.1 j * φ j z.2.1) • z.2.2 := by
        refine (hh.continuous.comp (continuous_fst.comp continuous_snd)).sub
          ((continuous_finsetSum _ fun j _ => ?_).smul (continuous_snd.comp continuous_snd))
        exact ((continuous_apply j).comp continuous_fst).mul
          ((hφ j).continuous.comp (continuous_fst.comp continuous_snd))
      have hne : h x - (∑ j, (0 : J → ℝ) j * φ j x) • s ≠ 0 := by simpa using hx
      exact (hc.continuousAt.eventually_ne hne).mono fun z hz hz' =>
        absurd (sub_eq_zero.2 hz') hz

omit [IsManifold (𝓡 m) ∞ M] [FiniteDimensional ℝ E] in
/-- The derivative of a product of a real function and a map to a normed space. -/
theorem D_smul {a : M → ℝ} {g : M → E} {x : M} (ha : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) a x)
    (hg : MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) g x) (v : EuclideanSpace ℝ (Fin m)) :
    D m (fun y => a y • g y) x v = a x • D m g x v + D m a x v • g x := by
  have hp := ha.hasMFDerivAt
  have hq := hg.hasMFDerivAt
  have h : HasMFDerivAt (𝓡 m) 𝓘(ℝ, E) (fun y => a y • g y) x
      (a x • D m g x + (D m a x).smulRight (g x)) :=
    ⟨hp.1.smul hq.1, by simpa only [mfld_simps] using! hp.2.smul hq.2⟩
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] E => L v) h.mfderiv).trans rfl

omit [IsManifold (𝓡 m) ∞ M] in
/-- The derivative of a finite combination of real functions. -/
theorem D_sum_mul {ι : Type*} (t : Finset ι) (c : ι → ℝ) {φ : ι → M → ℝ} {x : M}
    (hφ : ∀ i, MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) (φ i) x) (v : EuclideanSpace ℝ (Fin m)) :
    D m (fun y => ∑ i ∈ t, c i * φ i y) x v = ∑ i ∈ t, c i * D m (φ i) x v := by
  have hd : HasMFDerivAt (𝓡 m) 𝓘(ℝ, ℝ) (fun y => ∑ i ∈ t, c i * φ i y) x
      (∑ i ∈ t, c i • D m (φ i) x : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := by
    induction t using Finset.cons_induction with
    | empty => exact hasMFDerivAt_const (I := 𝓡 m) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x
    | cons a t ha ih =>
      have h1 := (((hφ a).hasMFDerivAt.const_smul (c a)).add ih)
      rw [Finset.sum_cons, show (fun y => ∑ i ∈ Finset.cons a t ha, c i * φ i y) =
        c a • φ a + fun y => ∑ i ∈ t, c i * φ i y from funext fun y => by simp [Finset.sum_cons]]
      exact h1
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L v) hd.mfderiv).trans ?_
  simp

omit [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 k) ∞ U] [FiniteDimensional ℝ E] in
/-- A point where `h - w • s` is fibrewise regular is a fibrewise regular point of `w⁻¹ • h`,
for `s` the value of `w⁻¹ • h` there. -/
theorem surjective_inv_smul {p : M → U} {h : M → E} {w : M → ℝ}
    (hh : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ h) (hw : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ w) (hw0 : ∀ x, 0 < w x)
    (x : M)
    (hx : Surjective fun v => (DP m k p x v, D m h x v - D m w x v • ((w x)⁻¹ • h x))) :
    Surjective fun v => (DP m k p x v, D m (fun y => (w y)⁻¹ • h y) x v) := by
  have hu : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ fun y => (w y)⁻¹ • h y :=
    (hw.inv₀ fun y => (hw0 y).ne').smul hh
  have hfun : (fun y => w y • ((w y)⁻¹ • h y)) = h :=
    funext fun y => smul_inv_smul₀ (hw0 y).ne' (h y)
  have hd : ∀ v, D m h x v =
      w x • D m (fun y => (w y)⁻¹ • h y) x v + D m w x v • ((w x)⁻¹ • h x) := fun v => by
    have h1 := D_smul (a := w) (g := fun y => (w y)⁻¹ • h y)
      (hw.mdifferentiableAt (x := x) (by simp)) (hu.mdifferentiableAt (x := x) (by simp)) v
    rw [hfun] at h1
    exact h1
  intro b
  obtain ⟨v, hv⟩ := hx (b.1, w x • b.2)
  obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
  refine ⟨v, Prod.ext hv1 (smul_right_injective E (hw0 x).ne' ?_)⟩
  simp only [hd v, add_sub_cancel_right] at hv2
  exact hv2

omit [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 k) ∞ U] [FiniteDimensional ℝ E] in
/-- Where `0` is a fibrewise regular value of `h`, it is one of `w⁻¹ • h`. -/
theorem inv_smul_ne_zero {p : M → U} {h : M → E} {w : M → ℝ}
    (hh : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ h) (hw : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ w) (hw0 : ∀ x, 0 < w x)
    (h0 : ∀ x, h x = 0 → Surjective fun v => (DP m k p x v, D m h x v)) :
    ∀ x, ¬ (Surjective fun v => (DP m k p x v, D m (fun y => (w y)⁻¹ • h y) x v)) →
      (w x)⁻¹ • h x ≠ 0 := by
  intro x hx h1
  refine hx (surjective_inv_smul hh hw hw0 x ?_)
  simp only [h1, smul_zero, sub_zero]
  exact h0 x ((smul_eq_zero.1 h1).resolve_left (inv_ne_zero (hw0 x).ne'))

/-- The compact piece `L (n + 2)` minus the interior of `L n` of an exhaustion. -/
def shell {X : Type*} [TopologicalSpace X] (L : CompactExhaustion X) (n : ℕ) : Set X :=
  L (n + 2) \ interior (L n)

omit [IsManifold (𝓡 m) ∞ M] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An image is closed when its part in each strip is the image of a compact set. -/
theorem isClosed_image_of_strips {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : M → E}
    {A : Set M} (hA : ∀ N : ℕ, IsCompact (A ∩ g ⁻¹' Metric.closedBall 0 N)) {f : M → Y}
    {r : Y → ℝ} (hf : Continuous f) (hr : Continuous r) (hfr : ∀ x, r (f x) = ‖g x‖) :
    IsClosed (f '' A) := by
  refine closure_subset_iff_isClosed.1 fun y hy => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (r y)
  have hV : r ⁻¹' Iio (N : ℝ) ∈ 𝓝 y := hr.continuousAt.preimage_mem_nhds (Iio_mem_nhds hN)
  have hsub : y ∈ closure (f '' (A ∩ g ⁻¹' Metric.closedBall 0 N)) := by
    rw [mem_closure_iff_nhds] at hy ⊢
    intro t ht
    obtain ⟨z, ⟨hzt, hzV⟩, x, hxA, rfl⟩ := hy _ (inter_mem ht hV)
    refine ⟨f x, hzt, x, ⟨hxA, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    rw [← hfr]
    exact le_of_lt hzV
  rw [((hA N).image hf).isClosed.closure_eq] at hsub
  exact image_mono inter_subset_left hsub

/-- If a map is fibrewise regular on the `n`-th shell wherever its norm is at most `n`, then it is
proper on its fibrewise critical points, so their values form closed sets. -/
theorem isClosed_criticalValues [T2Space M] [T2Space U] {p : M → U} {g : M → E}
    (hp : ContMDiff (𝓡 m) (𝓡 k) ∞ p) (hg : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ g)
    (L : CompactExhaustion M) (hL : ∀ n : ℕ, ∀ x ∈ shell L n, ‖g x‖ ≤ n →
      Surjective fun v => (DP m k p x v, D m g x v)) :
    IsClosed (g '' {x | ¬ Surjective fun v => (DP m k p x v, D m g x v)}) ∧
      IsClosed ((fun x => (g x, p x)) ''
        {x | ¬ Surjective fun v => (DP m k p x v, D m g x v)}) := by
  set A := {x | ¬ Surjective fun v => (DP m k p x v, D m g x v)}
  have hA : ∀ N : ℕ, IsCompact (A ∩ g ⁻¹' Metric.closedBall 0 N) := by
    intro N
    refine (L.isCompact (N + 1)).of_isClosed_subset ((isClosed_setOf_not_surjective hp hg).inter
      (Metric.isClosed_closedBall.preimage hg.continuous)) fun x hx => ?_
    by_contra hxL
    have h1 : ∀ j, j ≤ N + 1 → x ∉ L j := fun j hj hj' => hxL (L.subset hj hj')
    have hfind : N + 1 < L.find x := by
      by_contra hle
      exact h1 _ (not_lt.1 hle) (L.mem_find x)
    refine hx.1 (hL (L.find x - 1) x ⟨L.subset (by omega) (L.mem_find x), fun hi => ?_⟩ ?_)
    · have := L.mem_iff_find_le.1 (interior_subset hi)
      omega
    · exact (mem_closedBall_zero_iff.1 hx.2).trans (by exact_mod_cast (by omega))
  exact ⟨isClosed_image_of_strips hA hg.continuous continuous_norm fun _ => rfl,
    isClosed_image_of_strips hA (hg.continuous.prodMk hp.continuous) (r := fun q => ‖q.1‖)
      continuous_fst.norm fun _ => rfl⟩

/-- For a smooth map `h` with `0` as a fibrewise regular value, and finitely many such real
functions, one positive smooth weight makes all the sets of fibrewise critical values of the
rescaled maps closed. -/
theorem exists_pos_isClosed_criticalValues [T2Space M] [SecondCountableTopology M] [T2Space U]
    {p : M → U} (hp : ContMDiff (𝓡 m) (𝓡 k) ∞ p) {h : M → E}
    (hh : ContMDiff (𝓡 m) 𝓘(ℝ, E) ∞ h)
    (h0 : ∀ x, h x = 0 → Surjective fun v => (DP m k p x v, D m h x v))
    {κ : Type*} [Finite κ] {f : κ → M → ℝ} (hf : ∀ a, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ (f a))
    (hf0 : ∀ a x, f a x = 0 → Surjective fun v => (DP m k p x v, D m (f a) x v)) :
    ∃ w : M → ℝ, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ x, 0 < w x) ∧
      (let g := fun x => (w x)⁻¹ • h x
       let A := {x | ¬ Surjective fun v => (DP m k p x v, D m g x v)}
       (∀ x ∈ A, g x ≠ 0) ∧ IsClosed (g '' A) ∧ IsClosed ((fun x => (g x, p x)) '' A)) ∧
      ∀ a,
        let g := fun x => (w x)⁻¹ • f a x
        let A := {x | ¬ Surjective fun v => (DP m k p x v, D m g x v)}
        (∀ x ∈ A, g x ≠ 0) ∧ IsClosed ((fun x => (g x, p x)) '' A) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) M
  let L : CompactExhaustion M := CompactExhaustion.choice M
  choose C hCc hCn using fun x : M => exists_compact_mem_nhds x
  obtain ⟨φ, hφC⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 m) (isClosed_univ (X := M))
    (fun x => interior (C x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hCn x)⟩)
  have hsupp : ∀ i, ∃ N, tsupport (φ i) ⊆ L N := fun i =>
    L.exists_superset_of_isCompact ((hCc i).of_isClosed_subset (isClosed_tsupport _)
      ((hφC i).trans interior_subset))
  choose N hN using hsupp
  have hJ : ∀ n, {i | (tsupport (φ i) ∩ shell L n).Nonempty}.Finite := fun n =>
    ((φ.locallyFinite.closure).finite_nonempty_inter_compact (L.isCompact (n + 2))).subset
      fun i ⟨x, hx⟩ => ⟨x, hx.1, hx.2.1⟩
  let J : ℕ → Finset M := fun n => (hJ n).toFinset
  have hshell : ∀ n, IsCompact (shell L n) := fun n => (L.isCompact _).diff isOpen_interior
  have hs : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ (φ i : M → ℝ) := fun i => (φ i).contMDiff
  choose η₀ hη₀ hgood₀ using fun n : ℕ => exists_bound hp hh h0 hs (J n) (hshell n) (n : ℝ)
  choose η₁ hη₁ hgood₁ using fun (a : κ) (n : ℕ) =>
    exists_bound hp (hf a) (hf0 a) hs (J n) (hshell n) (n : ℝ)
  obtain ⟨η, hη, hη_le₀, hη_le₁⟩ : ∃ η : ℕ → ℝ, (∀ n, 0 < η n) ∧
      (∀ j n, j ≤ n → η n ≤ η₀ j) ∧ ∀ a j n, j ≤ n → η n ≤ η₁ a j := by
    have hstep : ∀ n, ∃ ε > 0, (∀ j ≤ n, ε ≤ η₀ j) ∧ ∀ a, ∀ j ≤ n, ε ≤ η₁ a j := by
      intro n
      have := Fintype.ofFinite κ
      obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ q : Option κ × Fin (n + 1),
          ε ≤ q.1.elim (η₀ q.2) (fun a => η₁ a q.2) := by
        refine ⟨Finset.univ.inf' Finset.univ_nonempty fun q : Option κ × Fin (n + 1) =>
          q.1.elim (η₀ q.2) (fun a => η₁ a q.2), ?_, fun q => Finset.inf'_le _ (Finset.mem_univ q)⟩
        refine (Finset.lt_inf'_iff _).2 fun q _ => ?_
        cases q.1 with
        | none => exact hη₀ _
        | some a => exact hη₁ a _
      exact ⟨ε, hε, fun j hj => hle (none, ⟨j, by omega⟩),
        fun a j hj => hle (some a, ⟨j, by omega⟩)⟩
    choose η h1 h2 h3 using hstep
    exact ⟨η, h1, fun j n => h2 n j, fun a j n => h3 n a j⟩
  let c : M → ℝ := fun i => η (N i)
  let w : M → ℝ := fun x => ∑ᶠ i, φ i x • c i
  have hw : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ w :=
    φ.contMDiff_finsum_smul fun i x _ => contMDiffAt_const
  have hwpos : ∀ x, 0 < w x := fun x => by
    obtain ⟨i, hi⟩ := φ.exists_pos_of_mem (mem_univ x)
    exact finsum_pos (fun j => smul_nonneg (φ.nonneg j x) (hη _).le)
      ⟨i, smul_pos hi (hη _)⟩
      ((φ.locallyFinite.point_finite x).subset fun j hj => by
        simp only [mem_support, ne_eq, smul_eq_zero, not_or] at hj
        exact hj.1)
  -- on the `n`-th shell `w` is the finite combination over `J n`
  have hlocal : ∀ n, ∀ x ∈ shell L n, w =ᶠ[𝓝 x] fun y => ∑ i ∈ J n, c i * φ i y := by
    intro n x hx
    filter_upwards [φ.eventually_finsupport_subset x] with y hy
    have hsub : support (fun i => φ i y • c i) ⊆ (J n : Set M) := fun i hi => by
      have h1 : i ∈ φ.finsupport y := by
        rw [SmoothPartitionOfUnity.mem_finsupport]
        intro h
        exact hi (show φ i y • c i = 0 by rw [show φ i y = 0 from h, zero_smul])
      exact (hJ n).mem_toFinset.2 ⟨x, (φ.mem_fintsupport_iff x i).1 (hy h1), hx⟩
    simp only [w]
    rw [finsum_eq_sum_of_support_subset _ hsub]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  have hc : ∀ n, ∀ i ∈ J n, 0 ≤ c i ∧ n ≤ N i := by
    intro n i hi
    refine ⟨(hη _).le, ?_⟩
    obtain ⟨x, hx, hxn⟩ := (hJ n).mem_toFinset.1 hi
    by_contra hlt
    exact hxn.2 (interior_mono (L.subset (Nat.succ_le_of_lt (not_le.1 hlt)))
      (L.subset_interior_succ _ (hN i hx)))
  -- the shells are fibrewise regular for every rescaled map
  have hdw : ∀ n, ∀ x ∈ shell L n, ∀ v, D m w x v = ∑ i ∈ J n, c i * D m (φ i) x v := by
    intro n x hx v
    have h1 : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) w x = mfderiv (𝓡 m) 𝓘(ℝ, ℝ)
        (fun y => ∑ i ∈ J n, c i * φ i y) x := (hlocal n x hx).mfderiv_eq
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L v) h1).trans ?_
    exact D_sum_mul _ c (fun i => (hs i).mdifferentiableAt (x := x) (by simp)) v
  have hwx : ∀ n, ∀ x ∈ shell L n, w x = ∑ i ∈ J n, c i * φ i x :=
    fun n x hx => (hlocal n x hx).eq_of_nhds
  refine ⟨w, hw, hwpos, ⟨inv_smul_ne_zero hh hw hwpos h0, ?_⟩,
    fun a => ⟨inv_smul_ne_zero (hf a) hw hwpos (hf0 a), ?_⟩⟩
  · exact isClosed_criticalValues hp ((hw.inv₀ fun y => (hwpos y).ne').smul hh) L
      fun n x hx hxn => surjective_inv_smul hh hw hwpos x <| by
        simpa only [hdw n x hx] using hgood₀ n c
          (fun i hi => (abs_of_nonneg (hc n i hi).1).trans_le (hη_le₀ n _ (hc n i hi).2)) x hx _
          hxn (by rw [← hwx n x hx]; exact (smul_inv_smul₀ (hwpos x).ne' _).symm)
  · exact (isClosed_criticalValues hp ((hw.inv₀ fun y => (hwpos y).ne').smul (hf a)) L
      fun n x hx hxn => surjective_inv_smul (hf a) hw hwpos x <| by
        simpa only [hdw n x hx] using hgood₁ a n c
          (fun i hi => (abs_of_nonneg (hc n i hi).1).trans_le (hη_le₁ a n _ (hc n i hi).2)) x hx ((w x)⁻¹ • f a x)
          hxn (by rw [← hwx n x hx]; exact (smul_inv_smul₀ (hwpos x).ne' _).symm)).2

end ClosedCriticalValues
