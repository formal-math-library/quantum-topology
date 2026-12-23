/-
Solid tori with a warped metric, beyond their boundary torus.
-/
import Canon.Lemmas.Links3.Riemannian.GeodesicUnique
import Canon.Lemmas.Links3.Riemannian.WarpedMetric
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Published3.Riemannian.CuspFilling

/-!
# Solid tori with a warped metric

The cylindrical coordinates of a solid torus with a warped metric continue a little beyond its
boundary torus. There they are periodic too, and different points of a collar have different
coordinates up to these periods.

* `Published3.Riemannian.WarpedTube.isGeodesicAt_radial`: the lines in the direction of the radius
  are geodesics.
* `Published3.Riemannian.WarpedTube.apply_shift`: the coordinates are periodic.
* `Published3.Riemannian.WarpedTube.exists_collar`: they are injective up to the periods.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Published3.Riemannian.WarpedTube

open _root_.Riemannian (IsMetricOn PullsBackNear christoffel christoffelLower_eq
  fderiv_bilin_apply chartMetric_form_mfderiv isMetricOn_chartMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Radial

variable {f h : ℝ → ℝ}

/-- The lines in the direction of the radius are geodesics of a warped metric. -/
theorem isGeodesicOn_radial (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) {J : Set ℝ} (hJ : IsOpen J)
    (h0 : ∀ r ∈ J, f r ≠ 0 ∧ h r ≠ 0) (a b : ℝ) :
    _root_.Riemannian.IsGeodesicOn (warpedMetric f h) {y | f (y 0) ≠ 0 ∧ h (y 0) ≠ 0}
      (fun r => !₂[r, a, b]) J := by
  have hc (r : ℝ) : HasDerivAt (fun r : ℝ => (!₂[r, a, b] : E3)) (EuclideanSpace.single 0 1) r := by
    have e : (fun r : ℝ => (!₂[r, a, b] : E3)) =
        fun r => r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + !₂[0, a, b] := by
      funext r
      ext i
      fin_cases i <;> simp
    rw [e]
    simpa using ((hasDerivAt_id r).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const
      (!₂[0, a, b] : E3)
  have hd : deriv (fun r : ℝ => (!₂[r, a, b] : E3)) = fun _ => EuclideanSpace.single 0 1 :=
    funext fun r => (hc r).deriv
  refine ⟨hJ, fun r hr => by simpa using h0 r hr, fun r _ => by rw [hd]; exact hc r, fun r hr => ?_⟩
  have hm := Warped.isMetricOn hf hh
  have hz : DifferentiableAt ℝ (warpedMetric f h) (!₂[r, a, b] : E3) :=
    (hm.contDiffAt (by simpa using h0 r hr)).differentiableAt (by simp)
  have h1 (w v : E3) :
      fderiv ℝ (warpedMetric f h) (!₂[r, a, b] : E3) w (EuclideanSpace.single 0 1) v = 0 := by
    rw [← fderiv_bilin_apply hz]
    have e : (fun z => warpedMetric f h z (EuclideanSpace.single 0 1) v) = fun _ => v 0 := by
      funext z
      simp [warpedMetric]
    rw [e]
    simp
  have h2 : christoffel (warpedMetric f h) (!₂[r, a, b] : E3) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1) = 0 := by
    rw [christoffel, show _root_.Riemannian.christoffelLower (warpedMetric f h) (!₂[r, a, b] : E3)
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 from ?_, map_zero]
    ext w
    rw [christoffelLower_eq, h1, h1]
    simp
  rw [hd]
  simpa [h2] using hasDerivAt_const r (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

end Radial

section Tube

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : N => TangentSpace (𝓡 3) x)}
  {f h : ℝ → ℝ} {r₀ θ ε : ℝ} {T : E3 → N}

/-- Cylindrical coordinates, read in a chart of the manifold. -/
theorem contDiffAt_and_pullsBackNear (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Ioo r₀ ε})
    (hi : ∀ y, y 0 ∈ Ioo r₀ ε → ∀ u v : E3, g.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u)
      (mfderiv (𝓡 3) (𝓡 3) T y v) = warpedMetric f h y u v)
    {e : OpenPartialHomeomorph N E3} (he : e ∈ atlas E3 N) {y : E3} (hy : y 0 ∈ Ioo r₀ ε)
    (hye : T y ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ T) y ∧
      PullsBackNear (warpedMetric f h) (chartMetric g.inner e) (e ∘ T) y := by
  have ho : IsOpen {y : E3 | y 0 ∈ Ioo r₀ ε} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hT (z : E3) (hz : z 0 ∈ Ioo r₀ ε) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ T z :=
    hs.contMDiffAt (ho.mem_nhds hz)
  have hc (x : N) (hx : x ∈ e.source) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hx
  refine ⟨contMDiffAt_iff_contDiffAt.1 ((hc _ hye).comp y (hT y hy)), ?_⟩
  filter_upwards [ho.mem_nhds hy,
    (hT y hy).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hye)] with z hz hze u v
  have hd : fderiv ℝ (e ∘ T) z = (mfderiv (𝓡 3) (𝓡 3) e (T z) : E3 →L[ℝ] E3).comp
      (mfderiv (𝓡 3) (𝓡 3) T z : E3 →L[ℝ] E3) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z ((hc _ hze).mdifferentiableAt (by simp))
      ((hT z hz).mdifferentiableAt (by simp))]
  rw [hd]
  exact (hi z hz u v).symm.trans (chartMetric_form_mfderiv g.inner he hze _ _).symm

/-- The lines in the direction of the radius are geodesics of the manifold. -/
theorem isGeodesicAt_radial (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (h0 : ∀ r ∈ Ioo r₀ ε, f r ≠ 0 ∧ h r ≠ 0)
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Ioo r₀ ε})
    (hi : ∀ y, y 0 ∈ Ioo r₀ ε → ∀ u v : E3, g.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u)
      (mfderiv (𝓡 3) (𝓡 3) T y v) = warpedMetric f h y u v) (a b : ℝ) {r : ℝ} (hr : r ∈ Ioo r₀ ε) :
    IsGeodesicAt g (fun s => T !₂[s, a, b]) r := by
  have hc : Continuous fun s : ℝ => (!₂[s, a, b] : E3) := by fun_prop
  have hm (s : ℝ) (hs : s ∈ Ioo r₀ ε) : (!₂[s, a, b] : E3) 0 ∈ Ioo r₀ ε := hs
  set e := chartAt E3 (T !₂[r, a, b])
  have he : e ∈ atlas E3 N := chart_mem_atlas E3 _
  set J := Ioo r₀ ε ∩ (fun s => T !₂[s, a, b]) ⁻¹' e.source
  have hJ : IsOpen J :=
    (hs.continuousOn.comp hc.continuousOn hm).isOpen_inter_preimage isOpen_Ioo e.open_source
  refine isGeodesicAt_iff.1 ⟨e, he, J, ⟨hr, mem_chart_source E3 _⟩, fun s hs => hs.2, ?_⟩
  exact ((isGeodesicOn_radial hf hh hJ (fun s hs => h0 s hs.1) a b).comp (Warped.isMetricOn hf hh)
    (isMetricOn_chartMetric g he) (τ := e ∘ T)
    (fun s hs' => (contDiffAt_and_pullsBackNear hs hi he (hm s hs'.1) hs'.2).1.of_le
      (WithTop.coe_le_coe.2 le_top))
    (fun s hs' => e.map_source hs'.2)
    fun s hs' => (contDiffAt_and_pullsBackNear hs hi he (hm s hs'.1) hs'.2).2).1

/-- Cylindrical coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (h0 : ∀ r ∈ Ioo r₀ ε, f r ≠ 0 ∧ h r ≠ 0)
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Ioo r₀ ε})
    (hi : ∀ y, y 0 ∈ Ioo r₀ ε → ∀ u v : E3, g.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u)
      (mfderiv (𝓡 3) (𝓡 3) T y v) = warpedMetric f h y u v) {y : E3} (hy : y 0 ∈ Ioo r₀ ε) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T y := by
  have ho : IsOpen {y : E3 | y 0 ∈ Ioo r₀ ε} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  let A : E3 →ₗ[ℝ] E3 := (mfderiv (𝓡 3) (𝓡 3) T y : E3 →L[ℝ] E3).toLinearMap
  have hinj : Function.Injective A := (injective_iff_map_eq_zero A).2 fun u hu => by
    have h1 := hi y hy u u
    rw [show mfderiv (𝓡 3) (𝓡 3) T y u = 0 from hu] at h1
    simp only [map_zero] at h1
    obtain ⟨hf0, hh0⟩ := h0 _ hy
    have h2 : u 0 * u 0 + f (y 0) ^ 2 * (u 1 * u 1) + h (y 0) ^ 2 * (u 2 * u 2) = 0 := by
      simpa [warpedMetric] using h1.symm
    have h3 := sq_nonneg (u 0)
    have h4 := mul_nonneg (sq_nonneg (f (y 0))) (sq_nonneg (u 1))
    have h5 := mul_nonneg (sq_nonneg (h (y 0))) (sq_nonneg (u 2))
    have h6 : u 0 ^ 2 = 0 := by nlinarith
    have h7 : f (y 0) ^ 2 * u 1 ^ 2 = 0 := by nlinarith
    have h8 : h (y 0) ^ 2 * u 2 ^ 2 = 0 := by nlinarith
    ext i
    fin_cases i
    · simpa using h6
    · simpa [hf0] using h7
    · simpa [hh0] using h8
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (eventually_of_mem (ho.mem_nhds hy) fun z hz =>
      hs.contMDiffAt (ho.mem_nhds hz))
    ⟨hinj, show Function.Surjective A from LinearMap.surjective_of_injective hinj⟩

/-- The point with the cylindrical coordinates of `y`, changed by a period. -/
def shift (θ : ℝ) (m n : ℤ) (y : E3) : E3 := !₂[y 0, y 1 + m + n * θ, y 2 + n]

/-- A change by a period is continuous. -/
theorem continuous_shift (m n : ℤ) : Continuous (shift θ m n) := by
  unfold shift
  fun_prop

/-- The changes by periods form a group. -/
theorem shift_shift_neg (m n : ℤ) (y : E3) : shift θ m n (shift θ (-m) (-n) y) = y := by
  ext i
  fin_cases i <;> simp [shift]
  ring

/-- **The cylindrical coordinates are periodic**, also beyond the boundary torus. -/
theorem apply_shift [T2Space N] (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (h0 : ∀ r ∈ Ioo r₀ ε, f r ≠ 0 ∧ h r ≠ 0) (hr₀ : r₀ < 0) (hε : 0 < ε)
    (hT : ∀ y y' : E3, y 0 ∈ Icc r₀ 0 → y' 0 ∈ Icc r₀ 0 → (T y = T y' ↔ y' 0 = y 0 ∧
      ∃ m n : ℤ, (y 0 = r₀ ∨ y' 1 = y 1 + m + n * θ) ∧ y' 2 = y 2 + n))
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Ioo r₀ ε})
    (hi : ∀ y, y 0 ∈ Ioo r₀ ε → ∀ u v : E3, g.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u)
      (mfderiv (𝓡 3) (𝓡 3) T y v) = warpedMetric f h y u v) (m n : ℤ) {y : E3}
    (hy : y 0 ∈ Ico r₀ ε) : T (shift θ m n y) = T y := by
  have h1 (s : ℝ) (hs : s ∈ Icc r₀ 0) :
      T !₂[s, y 1 + m + n * θ, y 2 + n] = T !₂[s, y 1, y 2] :=
    ((hT !₂[s, y 1, y 2] !₂[s, y 1 + m + n * θ, y 2 + n] hs hs).2
      ⟨rfl, m, n, Or.inr rfl, rfl⟩).symm
  have hy' : (!₂[y 0, y 1, y 2] : E3) = y := by
    ext i
    fin_cases i <;> rfl
  rcases hy.1.eq_or_lt with hr | hr
  · rw [shift, h1 _ ⟨hr.le, hr ▸ hr₀.le⟩, hy']
  · have he : (fun s => T !₂[s, y 1 + m + n * θ, y 2 + n]) =ᶠ[𝓝 (r₀ / 2)]
        fun s => T !₂[s, y 1, y 2] :=
      eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) h1
    have key := IsGeodesicAt.eqOn (isPreconnected_Ioo (a := r₀) (b := ε))
      (fun s hs' => isGeodesicAt_radial hf hh h0 hs hi (y 1 + m + n * θ) (y 2 + n) hs')
      (fun s hs' => isGeodesicAt_radial hf hh h0 hs hi (y 1) (y 2) hs')
      (show r₀ / 2 ∈ Ioo r₀ ε from ⟨by linarith, by linarith⟩) he.self_of_nhds
      (by rw [he.mfderiv_eq]; rfl) ⟨hr, hy.2⟩
    exact key.trans (congrArg T hy')

/-- Every point is moved into the unit square by a period. -/
theorem exists_shift_mem (y : E3) :
    ∃ m n : ℤ, shift θ m n y 1 ∈ Icc (0 : ℝ) 1 ∧ shift θ m n y 2 ∈ Icc (0 : ℝ) 1 := by
  set t := y 1 + (-⌊y 2⌋ : ℤ) * θ
  have h1 : shift θ (-⌊t⌋) (-⌊y 2⌋) y 1 = Int.fract t := by
    rw [← Int.self_sub_floor]
    show y 1 + (-⌊t⌋ : ℤ) + (-⌊y 2⌋ : ℤ) * θ = y 1 + (-⌊y 2⌋ : ℤ) * θ - ⌊t⌋
    push_cast
    ring
  have h2 : shift θ (-⌊t⌋) (-⌊y 2⌋) y 2 = Int.fract (y 2) := by
    rw [← Int.self_sub_floor]
    show y 2 + (-⌊y 2⌋ : ℤ) = y 2 - ⌊y 2⌋
    push_cast
    ring
  refine ⟨-⌊t⌋, -⌊y 2⌋, ?_, ?_⟩
  · rw [h1]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · rw [h2]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- **The collar of the boundary torus.** Two points with the same image, the first of them in a
collar beyond the boundary torus, differ by a period. -/
theorem exists_collar [T2Space N] (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (h0 : ∀ r ∈ Ioo r₀ ε, f r ≠ 0 ∧ h r ≠ 0) (hr₀ : r₀ < 0) (hε : 0 < ε)
    (hc : ContinuousOn T {y | y 0 ∈ Icc r₀ 0})
    (hT : ∀ y y' : E3, y 0 ∈ Icc r₀ 0 → y' 0 ∈ Icc r₀ 0 → (T y = T y' ↔ y' 0 = y 0 ∧
      ∃ m n : ℤ, (y 0 = r₀ ∨ y' 1 = y 1 + m + n * θ) ∧ y' 2 = y 2 + n))
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Ioo r₀ ε})
    (hi : ∀ y, y 0 ∈ Ioo r₀ ε → ∀ u v : E3, g.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u)
      (mfderiv (𝓡 3) (𝓡 3) T y v) = warpedMetric f h y u v) :
    ∃ δ ∈ Ioc 0 ε, ∀ y y' : E3, y 0 ∈ Ico 0 δ → y' 0 ∈ Ico r₀ δ → T y = T y' →
      ∃ m n : ℤ, y' = shift θ m n y := by
  have hper (m n : ℤ) {y : E3} (hy : y 0 ∈ Ico r₀ ε) : T (shift θ m n y) = T y :=
    apply_shift hf hh h0 hr₀ hε hT hs hi m n hy
  have ho : IsOpen {y : E3 | y 0 ∈ Ioo r₀ ε} :=
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  by_contra! H
  -- sequences of such points in the unit square
  have hδ (k : ℕ) : ε / (k + 2) ∈ Ioc 0 ε :=
    ⟨by positivity, div_le_self hε.le (by linarith [k.cast_nonneg (α := ℝ)])⟩
  have H' (k : ℕ) : ∃ q : E3 × E3, (q.1 0 ∈ Ico 0 (ε / (k + 2)) ∧ q.2 0 ∈ Ico r₀ (ε / (k + 2)) ∧
      T q.1 = T q.2 ∧ ∀ m n : ℤ, q.2 ≠ shift θ m n q.1) ∧
      (q.1 1 ∈ Icc (0 : ℝ) 1 ∧ q.1 2 ∈ Icc (0 : ℝ) 1) ∧
        q.2 1 ∈ Icc (0 : ℝ) 1 ∧ q.2 2 ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨y, y', hy, hy', he, hne⟩ := H _ (hδ k)
    obtain ⟨m, n, h1⟩ := exists_shift_mem (θ := θ) y
    obtain ⟨m', n', h1'⟩ := exists_shift_mem (θ := θ) y'
    refine ⟨(shift θ m n y, shift θ m' n' y'), ⟨hy, hy', ?_, fun a b hab => ?_⟩, h1, h1'⟩
    · rw [hper m n ⟨hr₀.le.trans hy.1, hy.2.trans_le (hδ k).2⟩,
        hper m' n' ⟨hy'.1, hy'.2.trans_le (hδ k).2⟩, he]
    · refine hne (a + m - m') (b + n - n') ?_
      have h2 : ∀ i, shift θ m' n' y' i = shift θ a b (shift θ m n y) i := fun i => by rw [← hab]
      have h3 := h2 0
      have h4 := h2 1
      have h5 := h2 2
      simp [shift] at h3 h4 h5
      ext i
      fin_cases i
      · simpa [shift] using h3
      · simp [shift]
        linarith
      · simp [shift]
        linarith
  choose q hq hq1 hq2 using H'
  -- they have limits
  have hK : IsCompact ((fun s : ℝ × ℝ × ℝ => (!₂[s.1, s.2.1, s.2.2] : E3)) ''
      (Icc r₀ ε ×ˢ Icc 0 1 ×ˢ Icc 0 1)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)
  have hmem {y : E3} (hy : y 0 ∈ Icc r₀ ε) (hy' : y 1 ∈ Icc (0 : ℝ) 1 ∧ y 2 ∈ Icc (0 : ℝ) 1) :
      y ∈ (fun s : ℝ × ℝ × ℝ => (!₂[s.1, s.2.1, s.2.2] : E3)) ''
        (Icc r₀ ε ×ˢ Icc 0 1 ×ˢ Icc 0 1) := by
    refine ⟨(y 0, y 1, y 2), ⟨hy, hy'⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  have hlt (k : ℕ) : ε / (k + 2) ≤ ε := (hδ k).2
  obtain ⟨a, -, φ, hφ, hlim⟩ := (hK.prod hK).tendsto_subseq (x := q) fun k =>
    ⟨hmem ⟨hr₀.le.trans (hq k).1.1, (hq k).1.2.le.trans (hlt k)⟩ (hq1 k),
      hmem ⟨(hq k).2.1.1, (hq k).2.1.2.le.trans (hlt k)⟩ (hq2 k)⟩
  have hlim1 : Tendsto (fun k => (q (φ k)).1) atTop (𝓝 a.1) := (continuous_fst.tendsto a).comp hlim
  have hlim2 : Tendsto (fun k => (q (φ k)).2) atTop (𝓝 a.2) := (continuous_snd.tendsto a).comp hlim
  have hsmall : Tendsto (fun k => ε / ((φ k : ℕ) + 2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)).comp hφ.tendsto_atTop
  have hcoord (i : Fin 3) : Continuous fun y : E3 => y i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have ha1 : a.1 0 = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' (((hcoord 0).tendsto _).comp hlim1) hsmall fun k =>
      (hq (φ k)).1.2.le)
    (ge_of_tendsto' (((hcoord 0).tendsto _).comp hlim1) fun k => (hq (φ k)).1.1)
  have ha2 : a.2 0 ∈ Icc r₀ 0 :=
    ⟨ge_of_tendsto' (((hcoord 0).tendsto _).comp hlim2) fun k => (hq (φ k)).2.1.1,
      le_of_tendsto_of_tendsto' (((hcoord 0).tendsto _).comp hlim2) hsmall fun k =>
        (hq (φ k)).2.1.2.le⟩
  -- the limits differ by a period
  have hcT {y : E3} (hy : y 0 ∈ Icc r₀ 0) : ContinuousWithinAt T {y | y 0 ∈ Ico r₀ ε} y := by
    rcases hy.2.lt_or_eq with hlt | hlt
    · exact (hc y hy).mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨{z | z 0 < 0},
        isOpen_lt (hcoord 0) continuous_const, hlt, fun z hz => ⟨hz.2.1, le_of_lt hz.1⟩⟩)
    · exact (hs.contMDiffAt (ho.mem_nhds ⟨hlt ▸ hr₀, hlt ▸ hε⟩)).continuousAt.continuousWithinAt
  have ha0 : a.1 0 ∈ Icc r₀ 0 := ⟨ha1.symm ▸ hr₀.le, ha1.le⟩
  have hTa : T a.1 = T a.2 := by
    refine tendsto_nhds_unique ((hcT ha0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim1,
      .of_forall fun k => ⟨hr₀.le.trans (hq (φ k)).1.1, (hq (φ k)).1.2.trans_le (hlt _)⟩⟩)) ?_
    refine ((hcT ha2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim2,
      .of_forall fun k => ⟨(hq (φ k)).2.1.1, (hq (φ k)).2.1.2.trans_le (hlt _)⟩⟩)).congr fun k => ?_
    exact (hq (φ k)).2.2.1.symm
  obtain ⟨h1, m, n, h2, h3⟩ := (hT a.1 a.2 ha0 ha2).1 hTa
  have ha : a.2 = shift θ m n a.1 := by
    ext i
    fin_cases i
    · exact h1
    · exact h2.resolve_left (by rw [ha1]; exact hr₀.ne')
    · exact h3
  -- near the limit the coordinates are injective
  obtain ⟨Φ, haΦ, hΦ⟩ := isLocalDiffeomorphAt h0 hs hi (y := a.1) ⟨ha1.symm ▸ hr₀, ha1.symm ▸ hε⟩
  have hback : Tendsto (fun k => shift θ (-m) (-n) (q (φ k)).2) atTop (𝓝 a.1) := by
    have := ((continuous_shift (θ := θ) (-m) (-n)).tendsto a.2).comp hlim2
    rwa [ha, show shift θ (-m) (-n) (shift θ m n a.1) = a.1 by
      simpa using shift_shift_neg (θ := θ) (-m) (-n) a.1] at this
  obtain ⟨k, hk1, hk2⟩ := ((hlim1.eventually_mem (Φ.open_source.mem_nhds haΦ)).and
    (hback.eventually_mem (Φ.open_source.mem_nhds haΦ))).exists
  refine (hq (φ k)).2.2.2 m n ?_
  rw [← shift_shift_neg m n (q (φ k)).2]
  refine congrArg _ (Φ.injOn hk2 hk1 ?_)
  rw [← hΦ hk2, ← hΦ hk1, hper _ _ ⟨(hq (φ k)).2.1.1, (hq (φ k)).2.1.2.trans_le (hlt _)⟩]
  exact (hq (φ k)).2.2.1.symm

end Tube

end Published3.Riemannian.WarpedTube
