/-
The volume of a Riemannian manifold bounds the volumes of disjoint parametrised pieces.
-/
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Riemannian.Isometry
import Canon.Riemannian.Volume
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Parametrised pieces of a Riemannian manifold

A piece of a Riemannian manifold given by an injective parametrisation by a measurable subset of
`ℝⁿ` has as volume the integral of the square root of the Gram determinant of the metric pulled
back by the parametrisation.  Disjoint pieces of this kind have together at most the volume of
the manifold.

* `Riemannian.gramDensity`: the square root of the Gram determinant of a bilinear form on `ℝⁿ`.
* `Riemannian.sum_lintegral_gramDensity_le_volume`: finitely many disjoint parametrised pieces.
* `Riemannian.IsIsometry.volume_eq`: isometric manifolds have the same volume.
-/

open Bundle MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ}

/-- The square root of the Gram determinant of a bilinear form in the standard basis. -/
def gramDensity (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal <| Real.sqrt <| Matrix.det <| Matrix.of fun i j : Fin n =>
    G (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Pulling a bilinear form back by a linear map multiplies the square root of the Gram
determinant by the absolute value of the determinant of the map. -/
theorem gramDensity_bilinearComp
    (G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    gramDensity (G.bilinearComp A A) = ENNReal.ofReal |A.det| * gramDensity G := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    G.toLinearMap₁₂
  have hmat : ∀ C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ,
      Matrix.of (fun i j => C (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        LinearMap.toMatrix₂ b b C := fun C => by
    ext i j
    simp [b, LinearMap.toMatrix₂_apply]
  have h1 := hmat B
  have h2 := hmat (B.compl₁₂ (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) (A : _ →ₗ[ℝ] _))
  rw [LinearMap.toMatrix₂_compl₁₂ b b b b] at h2
  have hdet := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← h1, LinearMap.det_toMatrix] at hdet
  rw [gramDensity, gramDensity, ← ENNReal.ofReal_mul (abs_nonneg _)]
  refine congrArg ENNReal.ofReal ?_
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  refine congrArg Real.sqrt (hdet.trans ?_)
  rw [ContinuousLinearMap.det, pow_two, mul_right_comm]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The density of a chart is the square root of the Gram determinant of the metric in it. -/
theorem chartVolumeDensity_eq (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    chartVolumeDensity g e y = gramDensity (chartMetric g.inner e y) :=
  rfl

variable {g}

/-- A piece that the parametrisation takes into the source of one chart: its integral is the
integral of the density of the chart over its image. -/
theorem lintegral_gramDensity_eq_of_subset
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {φ : EuclideanSpace ℝ (Fin n) → M} (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ W)
    {G : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hG : ∀ y ∈ W, ∀ a b, g.inner (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y a)
      (mfderiv (𝓡 n) (𝓡 n) φ y b) = G y a b)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : MeasurableSet P) (hPW : P ⊆ W)
    (hinj : InjOn φ P) (hPe : MapsTo φ P e.source) :
    MeasurableSet (e ∘ φ '' P) ∧
      ∫⁻ y in P, gramDensity (G y) = ∫⁻ y in e ∘ φ '' P, chartVolumeDensity g e y := by
  set f := e ∘ φ
  have hfinj : InjOn f P := e.injOn.comp hinj hPe
  have hφd : ∀ y ∈ P, MDifferentiableAt (𝓡 n) (𝓡 n) φ y := fun y hy =>
    (hφ.contMDiffAt (hW.mem_nhds (hPW hy))).mdifferentiableAt (by simp)
  have hed : ∀ y ∈ P, MDifferentiableAt (𝓡 n) (𝓡 n) e (φ y) := fun y hy =>
    mdifferentiableAt_atlas he (hPe hy)
  have hfd : ∀ y ∈ P, HasFDerivWithinAt f (fderiv ℝ f y) P y := fun y hy =>
    (mdifferentiableAt_iff_differentiableAt.1
      ((hed y hy).comp y (hφd y hy))).hasFDerivAt.hasFDerivWithinAt
  have hdens : ∀ y ∈ P, gramDensity (G y) =
      ENNReal.ofReal |(fderiv ℝ f y).det| * chartVolumeDensity g e (f y) := fun y hy => by
    rw [chartVolumeDensity_eq, ← gramDensity_bilinearComp]
    congr 1
    ext a b
    rw [← hG y (hPW hy) a b, ← chartMetric_apply_mfderiv g he (hPe hy)]
    have hc : fderiv ℝ f y = (mfderiv (𝓡 n) (𝓡 n) e (φ y)).comp (mfderiv (𝓡 n) (𝓡 n) φ y) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp y (hed y hy) (hφd y hy)
    rw [hc]
    rfl
  refine ⟨hP.image_of_continuousOn_injOn ?_ hfinj, ?_⟩
  · exact e.continuousOn.comp ((hφ.continuousOn).mono hPW) hPe
  · rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hP hfd hfinj]
    exact setLIntegral_congr_fun hP hdens

/-- Disjoint parametrised pieces have together at most the volume of the manifold. -/
theorem sum_lintegral_gramDensity_le_volume {ι : Type*} [Fintype ι]
    {W : ι → Set (EuclideanSpace ℝ (Fin n))} (hW : ∀ i, IsOpen (W i))
    {φ : ι → EuclideanSpace ℝ (Fin n) → M} (hφ : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (φ i) (W i))
    {G : ι → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hG : ∀ i, ∀ y ∈ W i, ∀ a b, g.inner (φ i y) (mfderiv (𝓡 n) (𝓡 n) (φ i) y a)
      (mfderiv (𝓡 n) (𝓡 n) (φ i) y b) = G i y a b)
    {B : ι → Set (EuclideanSpace ℝ (Fin n))} (hB : ∀ i, MeasurableSet (B i))
    (hBW : ∀ i, B i ⊆ W i) (hinj : ∀ i, InjOn (φ i) (B i))
    (hdisj : Pairwise fun i j => Disjoint (φ i '' B i) (φ j '' B j)) :
    ∑ i, ∫⁻ y in B i, gramDensity (G i y) ≤ Riemannian.volume g := by
  classical
  -- countably many charts for each parametrisation
  have hcov : ∀ i, ∃ (e : ℕ → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (V : ℕ → Set (EuclideanSpace ℝ (Fin n))), (∀ k, e k ∈ atlas (EuclideanSpace ℝ (Fin n)) M) ∧
      (∀ k, IsOpen (V k) ∧ MapsTo (φ i) (V k) (e k).source) ∧ W i ⊆ ⋃ k, V k := fun i => by
    rcases (W i).eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
    · rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
      · exact isEmptyElim (φ i 0)
      · exact ⟨fun _ => chartAt _ x, fun _ => ∅, fun _ => chart_mem_atlas _ x,
          fun _ => ⟨isOpen_empty, mapsTo_empty _ _⟩, by simp [h]⟩
    let U : W i → Set (EuclideanSpace ℝ (Fin n)) := fun y =>
      W i ∩ φ i ⁻¹' (chartAt (EuclideanSpace ℝ (Fin n)) (φ i y)).source
    have hU : ∀ y, IsOpen (U y) := fun y =>
      (hφ i).continuousOn.isOpen_inter_preimage (hW i) (chartAt _ (φ i y)).open_source
    obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
    have hsub : W i ⊆ ⋃ y ∈ t, U y := fun y hy => by
      rw [ht]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hy, mem_chart_source _ _⟩
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hsub hy₀)
    obtain ⟨s, rfl⟩ := htc.exists_eq_range ⟨z, hz⟩
    refine ⟨fun k => chartAt _ (φ i (s k)), fun k => U (s k), fun k => chart_mem_atlas _ _,
      fun k => ⟨hU _, fun y hy => hy.2⟩, fun y hy => ?_⟩
    simpa using hsub hy
  choose e V he hV hWV using hcov
  let P : ι → ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i => disjointed fun k => B i ∩ V i k
  have hPB : ∀ i k, P i k ⊆ B i ∩ V i k := fun i k => disjointed_subset _ k
  have hPm : ∀ i k, MeasurableSet (P i k) := fun i k =>
    MeasurableSet.disjointed (fun k => (hB i).inter (hV i k).1.measurableSet) k
  have hPU : ∀ i, ⋃ k, P i k = B i := fun i => by
    rw [iUnion_disjointed, ← inter_iUnion]
    exact inter_eq_left.2 ((hBW i).trans (hWV i))
  have hkey : ∀ i k, MeasurableSet ((e i k ∘ φ i) '' P i k) ∧ ∫⁻ y in P i k, gramDensity (G i y) =
      ∫⁻ y in (e i k ∘ φ i) '' P i k, chartVolumeDensity g (e i k) y := fun i k =>
    lintegral_gramDensity_eq_of_subset (hW i) (hφ i) (hG i) (he i k) (hPm i k)
      ((hPB i k).trans (inter_subset_left.trans (hBW i)))
      ((hinj i).mono ((hPB i k).trans inter_subset_left))
      ((hV i k).2.mono ((hPB i k).trans inter_subset_right) subset_rfl)
  have hsum : ∑ i, ∫⁻ y in B i, gramDensity (G i y) =
      ∑' x : ι × ℕ, ∫⁻ y in P x.1 x.2, gramDensity (G x.1 y) := by
    rw [ENNReal.tsum_prod', tsum_fintype (L := SummationFilter.unconditional _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only
    rw [← lintegral_iUnion (hPm i) (disjoint_disjointed _), hPU]
  rw [hsum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let σ : Fin s.card ≃ s := s.equivFin.symm
  rw [← Finset.sum_coe_sort, ← σ.sum_comp]
  refine le_iSup_of_le s.card (le_iSup_of_le (fun a => e (σ a).1.1 (σ a).1.2) (le_iSup_of_le
    (fun a => (e (σ a).1.1 (σ a).1.2 ∘ φ (σ a).1.1) '' P (σ a).1.1 (σ a).1.2) (le_iSup_of_le
      (fun a => he _ _) (le_iSup_of_le (fun a => ⟨(hkey _ _).1, ?_⟩) (le_iSup_of_le ?_
        (Finset.sum_le_sum fun a _ => (hkey _ _).2.le))))))
  · rintro _ ⟨y, hy, rfl⟩
    exact (e _ _).map_source ((hV _ _).2 (hPB _ _ hy).2)
  · have himg : ∀ x : ι × ℕ,
        (e x.1 x.2).symm '' ((e x.1 x.2 ∘ φ x.1) '' P x.1 x.2) = φ x.1 '' P x.1 x.2 := fun x => by
      rw [image_image]
      exact image_congr fun y hy => (e _ _).left_inv ((hV _ _).2 (hPB _ _ hy).2)
    intro a b hab
    simp only [himg]
    have hne : (σ a).1 ≠ (σ b).1 := fun h => hab (σ.injective (Subtype.ext h))
    by_cases hi : (σ a).1.1 = (σ b).1.1
    · rw [← hi]
      refine Disjoint.image ?_ (hinj _) ((hPB _ _).trans inter_subset_left)
        ((hPB _ _).trans inter_subset_left)
      exact disjoint_disjointed _ fun hk => hne (Prod.ext hi hk)
    · exact (hdisj hi).mono (image_mono ((hPB _ _).trans inter_subset_left))
        (image_mono ((hPB _ _).trans inter_subset_left))

/-- A parametrised piece has at most the volume of the manifold. -/
theorem lintegral_gramDensity_le_volume
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    {φ : EuclideanSpace ℝ (Fin n) → M} (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ W)
    {G : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hG : ∀ y ∈ W, ∀ a b, g.inner (φ y) (mfderiv (𝓡 n) (𝓡 n) φ y a)
      (mfderiv (𝓡 n) (𝓡 n) φ y b) = G y a b)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) (hBW : B ⊆ W)
    (hinj : InjOn φ B) : ∫⁻ y in B, gramDensity (G y) ≤ Riemannian.volume g := by
  simpa using sum_lintegral_gramDensity_le_volume (ι := Fin 1) (fun _ => hW) (fun _ => hφ)
    (fun _ => hG) (fun _ => hB) (fun _ => hBW) (fun _ => hinj)
    fun i j hij => absurd (Subsingleton.elim i j) hij

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}

/-- A smooth injective map that pulls `h` back to `g` does not decrease the volume. -/
theorem volume_le_of_pullback {f : M → N} (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hinj : Function.Injective f)
    (hpull : ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) = g.inner x v w) :
    Riemannian.volume g ≤ Riemannian.volume h := by
  refine iSup_le fun m => iSup_le fun e => iSup_le fun A => iSup_le fun he => iSup_le fun hA =>
    iSup_le fun hd => ?_
  simp only [chartVolumeDensity_eq]
  have hsymm : ∀ i, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (e i).symm (e i).target := fun i =>
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (he i))
  refine sum_lintegral_gramDensity_le_volume (fun i => (e i).open_target)
    (φ := fun i => f ∘ (e i).symm) (fun i => hf.comp_contMDiffOn (hsymm i))
    (fun i y hy a b => ?_) (fun i => (hA i).1) (fun i => (hA i).2)
    (fun i => hinj.injOn.comp ((e i).symm.injOn.mono (hA i).2) (mapsTo_univ _ _))
    fun i j hij => by
      simp only [image_comp]
      exact disjoint_image_of_injective hinj (hd hij)
  rw [mfderiv_comp y (hf.mdifferentiableAt (by simp))
    (((hsymm i).contMDiffAt ((e i).open_target.mem_nhds hy)).mdifferentiableAt (by simp))]
  exact hpull _ _ _

/-- Isometric manifolds have the same volume. -/
theorem IsIsometry.volume_eq {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N}
    (hf : IsIsometry g h f) : Riemannian.volume g = Riemannian.volume h := by
  refine le_antisymm (volume_le_of_pullback f.contMDiff f.injective hf)
    (volume_le_of_pullback f.symm.contMDiff f.symm.injective fun y v w => ?_)
  have hid : ∀ u : TangentSpace (𝓡 n) y, mfderiv (𝓡 n) (𝓡 n) f (f.symm y)
      (mfderiv (𝓡 n) (𝓡 n) f.symm y u) = u := fun u => by
    have hc := mfderiv_comp y (f.contMDiff.mdifferentiableAt (by simp) (x := f.symm y))
      (f.symm.contMDiff.mdifferentiableAt (by simp) (x := y))
    have hfun : (f : M → N) ∘ f.symm = id := funext f.apply_symm_apply
    rw [hfun, mfderiv_id] at hc
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L u)
      hc).symm
  have hpt : ∀ z : N, z = y → ∀ a b : EuclideanSpace ℝ (Fin n),
      h.inner z a b = h.inner y a b := by
    rintro _ rfl a b
    rfl
  rw [← hf (f.symm y)]
  exact (hpt _ (f.apply_symm_apply y) _ _).trans (by rw [hid v, hid w])

end Riemannian
