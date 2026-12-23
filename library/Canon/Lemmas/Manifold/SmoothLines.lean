/-
Lines over a manifold that vary smoothly along maps of vector spaces form a line bundle.
-/
import Canon.Lemmas.Manifold.InteriorChart
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Line bundles from smooth families over vector spaces

Let a line `L x` with a circle of unit vectors be given for each point `x` of a manifold, and for
each smooth map `r : W → M` of a vector space the smooth sections of the lines `L (r w)`. They are
the smooth multiples of a section of unit vectors, and they pull back along smooth maps. Then the
lines form a smooth Hermitian line bundle over the manifold.

## Main result

* `Manifold.SmoothLines.exists_vectorBundle`: the line bundle.
-/

open Set Bundle Topology Filter
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace Manifold.SmoothLines

variable {M : Type*} {L : M → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
  {unit : ∀ x, Set (L x)}
  {smooth : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (r : W → M), (∀ w, L (r w)) → Prop}
  (hu : ∀ x, Module.finrank ℂ (L x) = 1 ∧
    ∃ u : L x, u ≠ 0 ∧ unit x = range fun c : Circle => (c : ℂ) • u)

section Units

variable {x : M} {e : L x} (he : e ∈ unit x)

include hu he

/-- The vectors of norm one of a line are the multiples of one of them by phases. -/
theorem smul_mem_unit_iff (z : ℂ) : z • e ∈ unit x ↔ ‖z‖ = 1 := by
  obtain ⟨-, u, hu, hx⟩ := hu x
  rw [hx] at he ⊢
  obtain ⟨c, rfl⟩ := he
  refine ⟨fun ⟨d, hd⟩ => ?_, fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩ * c, ?_⟩⟩
  · have h1 : (d : ℂ) = z * c := smul_left_injective ℂ hu (hd.trans (smul_smul _ _ _))
    simpa [Circle.norm_coe] using (congrArg (‖·‖) h1).symm
  · exact mul_smul z (c : ℂ) u

/-- Unit vectors are not zero. -/
theorem ne_zero_of_mem_unit : e ≠ 0 := by
  rintro rfl
  have h1 := smul_mem_unit_iff hu he 0
  simp [he] at h1

/-- A unit vector spans the line. -/
theorem exists_smul_eq (v : L x) : ∃ z : ℂ, v = z • e := by
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' e (ne_zero_of_mem_unit hu he)).1 (hu x).1 v
  exact ⟨z, hz.symm⟩

end Units

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  (hf : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (r : W → M),
    ContMDiff 𝓘(ℝ, W) I ∞ r → ∃ e : ∀ w, L (r w), (∀ w, e w ∈ unit (r w)) ∧
      ∀ f : W → ℂ, smooth W r (fun w => f w • e w) ↔ ContDiff ℝ ∞ f)

include hu hf

/-- A smooth section of unit vectors is a frame of the smooth sections. -/
theorem smooth_smul_iff {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {r : W → M} (hr : ContMDiff 𝓘(ℝ, W) I ∞ r) {s : ∀ w, L (r w)} (hs : ∀ w, s w ∈ unit (r w))
    (hss : smooth W r s) (f : W → ℂ) : smooth W r (fun w => f w • s w) ↔ ContDiff ℝ ∞ f := by
  obtain ⟨e, he, hes⟩ := hf W r hr
  choose g hg using fun w => exists_smul_eq hu (he w) (s w)
  obtain rfl : s = fun w => g w • e w := funext hg
  have hg1 (w : W) : g w ≠ 0 := norm_ne_zero_iff.1 (by
    rw [(smul_mem_unit_iff hu (he w) (g w)).1 (hs w)]; exact one_ne_zero)
  have hgs := (hes g).1 hss
  simp only [smul_smul]
  rw [hes]
  refine ⟨fun h => ?_, fun h => h.mul hgs⟩
  have h1 := h.mul (hgs.inv hg1)
  simpa [hg1] using h1

variable
  (hp : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (r : W → M),
    ContMDiff 𝓘(ℝ, W) I ∞ r → ∀ (W' : Type) [NormedAddCommGroup W'] [NormedSpace ℝ W']
      [FiniteDimensional ℝ W'] (q : W' → W), ContDiff ℝ ∞ q → ∀ s : ∀ w, L (r w),
        smooth W r s → smooth W' (fun w => r (q w)) fun w => s (q w))

include hp

/-- A section is smooth if it is smooth near each point. -/
theorem smooth_of_forall_exists {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {r : W → M} (hr : ContMDiff 𝓘(ℝ, W) I ∞ r) {s : ∀ w, L (r w)}
    (h : ∀ w, ∃ O : Set W, IsOpen O ∧ w ∈ O ∧ ∀ (W' : Type) [NormedAddCommGroup W']
      [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] (q : W' → W), ContDiff ℝ ∞ q → (∀ w, q w ∈ O) →
        smooth W' (fun w => r (q w)) fun w => s (q w)) : smooth W r s := by
  obtain ⟨e, he, hes⟩ := hf W r hr
  choose f hfs using fun w => exists_smul_eq hu (he w) (s w)
  obtain rfl : s = fun w => f w • e w := funext hfs
  refine (hes f).2 (contDiff_iff_contDiffAt.2 fun w => ?_)
  obtain ⟨O, hO, hwO, h1⟩ := h w
  obtain ⟨c, hwc, -, hcO, hct, hc, hc', -⟩ := exists_openPartialHomeomorph_of_isInteriorPoint
    (I := 𝓘(ℝ, W)) toEuclidean.symm (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, W)) (x := w))
    (hO.mem_nhds hwO)
  have h2 := (smooth_smul_iff hu hf (hr.comp hc') (fun w => he (c.symm w))
    (hp W r hr _ _ hc'.contDiff e (by simpa using (hes fun _ => 1).2 contDiff_const))
    fun w => f (c.symm w)).1 (h1 _ _ hc'.contDiff fun w => hcO (c.map_target (by simp [hct])))
  refine (h2.contDiffAt.comp w (hc.contMDiffAt (c.open_source.mem_nhds hwc)).contDiffAt
    ).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hwc] with y hy
  simp [c.left_inv hy]

omit hu in
/-- Near each point there is a section of unit vectors that is smooth along all maps. -/
theorem exists_frame [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] (x : M) :
    ∃ (B : Set M) (s : ∀ y, L y), IsOpen B ∧ x ∈ B ∧ (∀ y ∈ B, s y ∈ unit y) ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (r : W → M),
        ContMDiff 𝓘(ℝ, W) I ∞ r → (∀ w, r w ∈ B) → smooth W r fun w => s (r w) := by
  obtain ⟨c, hxc, -, -, hct, hc, hc', -⟩ := exists_openPartialHomeomorph_of_isInteriorPoint
    (I := I) toEuclidean.symm (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) univ_mem
  obtain ⟨e, he, hes⟩ := hf _ _ hc'
  have hs (y : M) : ∃ v : L y, ∀ w (h : c.symm w = y), v = h ▸ e w := by
    by_cases hy : ∃ w, c.symm w = y
    · obtain ⟨w, rfl⟩ := hy
      refine ⟨e w, fun w' h => ?_⟩
      obtain rfl : w' = w := c.symm.injOn (by simp [hct]) (by simp [hct]) h
      rfl
    · exact ⟨0, fun w h => absurd ⟨w, h⟩ hy⟩
  choose s hs using hs
  obtain rfl : (fun w => s (c.symm w)) = e := funext fun w => hs _ w rfl
  refine ⟨c.source, s, c.open_source, hxc, fun y hy => ?_, fun W _ _ _ r hr hrB => ?_⟩
  · have h1 : s (c.symm (c y)) ∈ unit (c.symm (c y)) := he (c y)
    rwa [c.left_inv hy] at h1
  · have h1 := hp _ _ hc' W (fun w => c (r w)) (hc.comp_contMDiff hr hrB).contDiff _
      (by simpa using (hes fun _ => 1).2 contDiff_const)
    have h2 : (fun w => c.symm (c (r w))) = r := funext fun w => c.left_inv (hrB w)
    have key (r' : W → M) (h : r' = r) (h3 : smooth W r' fun w => s (r' w)) :
        smooth W r fun w => s (r w) := by
      subst h
      exact h3
    exact key _ h2 h1

/-- **Lines that vary smoothly along maps of vector spaces form a Hermitian line bundle.** The
isomorphisms `φ x` identify its fibres with the lines so that the vectors of norm one are the given
ones, its metric is smooth, and its smooth sections are those that are smooth along all maps. -/
theorem exists_vectorBundle [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] :
    ∃ (V : M → Type) (_ : TopologicalSpace (TotalSpace ℂ V)) (_ : ∀ x, NormedAddCommGroup (V x))
      (_ : ∀ x, InnerProductSpace ℂ (V x)) (_ : FiberBundle ℂ V) (_ : VectorBundle ℝ ℂ V)
      (_ : ContMDiffVectorBundle ∞ ℂ V I) (φ : ∀ x, V x ≃ₗ[ℂ] L x),
      (∀ x v, φ x v ∈ unit x ↔ ‖v‖ = 1) ∧
      (∀ σ τ : ∀ x, V x, (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) →
        (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (τ x)) →
          ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => ⟪σ x, τ x⟫_ℂ) ∧
      ∀ σ : ∀ x, V x, (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => TotalSpace.mk' ℂ x (σ x)) ↔
        ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (r : W → M),
          ContMDiff 𝓘(ℝ, W) I ∞ r → smooth W r fun w => φ (r w) (σ (r w)) := by
  choose B s hBo hxB hs hss using exists_frame hf hp
  have hg (i j x : M) : ∃ z : ℂ, x ∈ B j → s i x = z • s j x := by
    by_cases hx : x ∈ B j
    · obtain ⟨z, hz⟩ := exists_smul_eq hu (hs j x hx) (s i x)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using hg
  have hg1 {i j x : M} (hi : x ∈ B i) (hj : x ∈ B j) : ‖g i j x‖ = 1 :=
    (smul_mem_unit_iff hu (hs j x hj) _).1 (hg i j x hj ▸ hs i x hi)
  have hinj {j x : M} (hj : x ∈ B j) {a b : ℂ} (h : a • s j x = b • s j x) : a = b :=
    smul_left_injective ℂ (ne_zero_of_mem_unit hu (hs j x hj)) h
  -- the coordinate of a smooth section in a frame
  have hcoord {O : Set M} (hO : IsOpen O) {j : M} (hj : O ⊆ B j) {f : M → ℂ}
      (h : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (r : W → M), ContMDiff 𝓘(ℝ, W) I ∞ r → (∀ w, r w ∈ O) →
          smooth W r fun w => f (r w) • s j (r w)) :
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f O := by
    intro x hx
    obtain ⟨c, hxc, -, hcO, hct, hc, hc', -⟩ := exists_openPartialHomeomorph_of_isInteriorPoint
      (I := I) toEuclidean.symm (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
      (hO.mem_nhds hx)
    have h1 (w) : c.symm w ∈ O := hcO (c.map_target (by simp [hct]))
    have h2 := (smooth_smul_iff hu hf hc' (fun w => hs j _ (hj (h1 w)))
      (hss j _ _ hc' fun w => hj (h1 w)) (fun w => f (c.symm w))).1 (h _ _ hc' h1)
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (h2.contMDiff.contMDiffAt.comp x
      (hc.contMDiffAt (c.open_source.mem_nhds hxc))).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hxc] with y hy
    simp [c.left_inv hy]
  have hgs (i j : M) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (g i j) (B i ∩ B j) := by
    refine hcoord ((hBo i).inter (hBo j)) inter_subset_right fun W _ _ _ r hr hrO => ?_
    have h1 := hss i W r hr fun w => (hrO w).1
    rwa [funext fun w => hg i j (r w) (hrO w).2] at h1
  let Z : VectorBundleCore ℝ M ℂ M := {
    baseSet := B
    isOpen_baseSet := hBo
    indexAt := id
    mem_baseSet_at := hxB
    coordChange := fun i j x => ContinuousLinearMap.mul ℝ ℂ (g i j x)
    coordChange_self := fun i x hx v => by
      have h1 : g i i x = 1 := hinj hx ((hg i i x hx).symm.trans (one_smul ℂ _).symm)
      simp [h1]
    continuousOn_coordChange := fun i j =>
      (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn (hgs i j).continuousOn
    coordChange_comp := fun i j k x hx v => by
      have h1 : g i k x = g i j x * g j k x := hinj hx.2 (by
        rw [← hg i k x hx.2, mul_smul, ← hg j k x hx.2, ← hg i j x hx.1.2])
      simp [h1]
      ring }
  have : Z.IsContMDiff I ∞ := ⟨fun i j => (ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
    (hgs i j)⟩
  have hZ (i : M) : MemTrivializationAtlas (Z.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hsec (σ : M → ℂ) :
      (ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x => (TotalSpace.mk x (σ x) : Z.TotalSpace)) ↔
        ∀ i, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => g x i x * σ x) (B i) := by
    refine ⟨fun h i x hi => ?_, fun h x => ?_⟩
    · exact (((Z.localTriv i).contMDiffAt_section_iff hi).1 (h x)).contMDiffWithinAt
    · exact ((Z.localTriv x).contMDiffAt_section_iff (hxB x)).2
        ((h x).contMDiffAt ((hBo x).mem_nhds (hxB x)))
  refine ⟨Z.Fiber, inferInstance, fun x => inferInstanceAs (NormedAddCommGroup ℂ),
    fun x => inferInstanceAs (InnerProductSpace ℂ ℂ), Z.fiberBundle, Z.vectorBundle,
    VectorBundleCore.instContMDiffVectorBundle Z, ?_, ?_, ?_, ?_⟩
  · exact fun x => LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (L x) (s x x))
      ⟨smul_left_injective ℂ (ne_zero_of_mem_unit hu (hs x x (hxB x))), fun v =>
        (exists_smul_eq hu (hs x x (hxB x)) v).imp fun z hz => hz.symm⟩
  · exact fun x v => smul_mem_unit_iff hu (hs x x (hxB x)) v
  · intro σ τ hσ hτ x
    have h1 := Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn ((hsec σ).1 hσ x)
    have h2 := ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn h1).clm_apply
      ((hsec τ).1 hτ x)
    refine (h2.contMDiffAt ((hBo x).mem_nhds (hxB x))).congr_of_eventuallyEq ?_
    filter_upwards [(hBo x).mem_nhds (hxB x)] with y hy
    let a : ℂ := σ y
    let b : ℂ := τ y
    have h3 : g y x y * conj (g y x y) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg1 (hxB y) hy, one_pow, Complex.ofReal_one]
    change inner ℂ a b = conj (g y x y * a) * (g y x y * b)
    rw [RCLike.inner_apply, map_mul]
    linear_combination (-(conj a * b)) * h3
  · have key (x i : M) (hi : x ∈ B i) (z : ℂ) : (g x i x * z) • s i x = z • s x x := by
      rw [mul_comm, mul_smul, ← hg x i x hi]
    refine fun σ => (hsec σ).trans ⟨fun h W _ _ _ r hr => ?_, fun h i => ?_⟩
    · refine smooth_of_forall_exists hu hf hp hr fun w => ⟨r ⁻¹' B (r w),
        (hBo _).preimage hr.continuous, hxB _, fun W' _ _ _ q hq hqO => ?_⟩
      have hrq := hr.comp hq.contMDiff
      have h1 := (smooth_smul_iff hu hf hrq (fun w' => hs (r w) _ (hqO w')) (hss _ W' _ hrq hqO)
        _).2 ((h (r w)).comp_contMDiff hrq hqO).contDiff
      exact (congrArg (smooth W' fun w' => r (q w')) (funext fun w' =>
        key (r (q w')) (r w) (hqO w') (σ (r (q w'))))).mp h1
    · refine hcoord (hBo i) subset_rfl fun W _ _ _ r hr hrO => ?_
      exact (congrArg (smooth W r) (funext fun w => key (r w) i (hrO w) (σ (r w)))).mpr (h W r hr)

end Manifold.SmoothLines
