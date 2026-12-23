/-
Planar regions with corners cut out by lines and circles.
-/
import Canon.Lemmas.Manifold.DomainChart
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.OpenClosedBordism.Corner
import Canon.Lemmas.PlanarDomain.Orientation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Planar regions bounded by arcs of lines and circles

A finite list of functions `z ↦ q ‖z‖² + a re z + b im z + c` cuts out of the complex plane the
region where all of them are nonnegative. If at most two vanish at a point of the region, their
gradients being independent there, the region is a surface with corners, oriented by the plane,
and its corners are among the points where two of the functions vanish.

## Main definitions

* `PlanarDomain.circline k`: the function with coefficients `k = (q, a, b, c)`.
* `PlanarDomain.circlineRegion k`: the region of a family of such functions.
* `PlanarDomain.IsCornered k`: the condition on the family.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace PlanarDomain

/-- The function `z ↦ q ‖z‖² + a re z + b im z + c` of the coefficients `(q, a, b, c)`. -/
def circline (k : ℝ × ℝ × ℝ × ℝ) (z : ℂ) : ℝ :=
  k.1 * (z.re * z.re + z.im * z.im) + k.2.1 * z.re + k.2.2.1 * z.im + k.2.2.2

/-- The partial derivative of `circline k` in the direction of `1`. -/
def circlineDx (k : ℝ × ℝ × ℝ × ℝ) (z : ℂ) : ℝ := 2 * k.1 * z.re + k.2.1

/-- The partial derivative of `circline k` in the direction of `I`. -/
def circlineDy (k : ℝ × ℝ × ℝ × ℝ) (z : ℂ) : ℝ := 2 * k.1 * z.im + k.2.2.1

/-- The differential of `circline k`. -/
theorem hasFDerivAt_circline (k : ℝ × ℝ × ℝ × ℝ) (z : ℂ) :
    HasFDerivAt (circline k) (circlineDx k z • Complex.reCLM + circlineDy k z • Complex.imCLM)
      z := by
  have hr : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  refine (((((hr.mul hr).add (hi.mul hi)).const_mul k.1).add (hr.const_mul k.2.1)).add
    (hi.const_mul k.2.2.1)).add_const k.2.2.2 |>.congr_fderiv ?_
  ext v
  simp [circlineDx, circlineDy]
  ring

/-- The function `circline k` is smooth. -/
theorem contDiff_circline (k : ℝ × ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (circline k) := by
  have hr : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  unfold circline
  fun_prop

/-- The region where all functions of the family are nonnegative. -/
def circlineRegion {ι : Type*} (k : ι → ℝ × ℝ × ℝ × ℝ) : Set ℂ :=
  {z | ∀ i, 0 ≤ circline (k i) z}

/-- At every point of the region at most two functions of the family vanish, and the gradients of
those which vanish are independent. -/
structure IsCornered {ι : Type*} (k : ι → ℝ × ℝ × ℝ × ℝ) : Prop where
  grad_ne : ∀ z ∈ circlineRegion k, ∀ i, circline (k i) z = 0 →
    circlineDx (k i) z ≠ 0 ∨ circlineDy (k i) z ≠ 0
  det_ne : ∀ z ∈ circlineRegion k, ∀ i j, i ≠ j → circline (k i) z = 0 → circline (k j) z = 0 →
    circlineDx (k i) z * circlineDy (k j) z - circlineDy (k i) z * circlineDx (k j) z ≠ 0
  not_triple : ∀ z ∈ circlineRegion k, ∀ i j l, i ≠ j → i ≠ l → j ≠ l → circline (k i) z = 0 →
    circline (k j) z = 0 → circline (k l) z ≠ 0

/-- Two real numbers as a vector of the model space of surfaces with corners. -/
def pairCoord : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  e.prodCongr e

/-- The first quadrant coordinate of a pair is its first member. -/
theorem pairCoord_fst (p : ℝ × ℝ) : (pairCoord p).1 0 = p.1 := rfl

/-- The second quadrant coordinate of a pair is its second member. -/
theorem pairCoord_snd (p : ℝ × ℝ) : (pairCoord p).2 0 = p.2 := rfl

/-- A pair is in the quadrant when both members are nonnegative. -/
theorem pairCoord_mem_range (p : ℝ × ℝ) :
    pairCoord p ∈ range quarterPlane ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 :=
  mem_range_quarterPlane

/-- A pair of real functions with bijective differential at `x` which describes `K` near `x` as
their common nonnegative set gives a chart of `K` at `x`. -/
theorem exists_domainChart {K : Set ℂ} {x : ℂ} {f : ℂ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hx : Function.Bijective (fderiv ℝ f x))
    (hK : ∀ᶠ z in 𝓝 x, z ∈ K ↔ 0 ≤ (f z).1 ∧ 0 ≤ (f z).2) :
    ∃ c : DomainChart quarterPlane K, x ∈ c.source ∧ c.coord x = pairCoord (f x) := by
  let A : ℂ ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hx).toContinuousLinearEquiv
  have hA : (A : ℂ →L[ℝ] ℝ × ℝ) = fderiv ℝ f x := by
    ext v <;> rfl
  have hd : HasFDerivAt f (A : ℂ →L[ℝ] ℝ × ℝ) x := by
    rw [hA]
    exact ((hf.differentiable (by simp)) x).hasFDerivAt
  set φ := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp) with hφ
  have hxφ : x ∈ φ.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hφf : ∀ z, φ z = f z := fun z => rfl
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hK
  have hDo : IsOpen {z : ℂ | fderiv ℝ f z ∈ range ((↑) : (ℂ ≃L[ℝ] ℝ × ℝ) → ℂ →L[ℝ] ℝ × ℝ)} :=
    ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
  let S := φ.source ∩ N ∩
    {z : ℂ | fderiv ℝ f z ∈ range ((↑) : (ℂ ≃L[ℝ] ℝ × ℝ) → ℂ →L[ℝ] ℝ × ℝ)}
  have hSo : IsOpen S := (φ.open_source.inter hNo).inter hDo
  have hSs : S ⊆ φ.source := fun z hz => hz.1.1
  have hT : IsOpen (φ '' S) := φ.isOpen_image_of_subset_source hSo hSs
  have hinv : ∀ w ∈ φ '' S, φ.symm w ∈ S ∧ φ (φ.symm w) = w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [φ.left_inv (hSs hz)]
    exact ⟨hz, rfl⟩
  have hsymm : ContDiffOn ℝ ∞ φ.symm (φ '' S) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨B, hB⟩ := hz.2
    have hz' : φ.symm (φ z) = z := φ.left_inv (hSs hz)
    refine (φ.contDiffAt_symm (f₀' := B) (φ.map_source (hSs hz)) ?_ ?_).contDiffWithinAt
    · rw [hz', hB]
      exact ((hf.differentiable (by simp)) z).hasFDerivAt
    · exact hf.contDiffAt
  refine ⟨⟨S, pairCoord.symm ⁻¹' (φ '' S), fun z => pairCoord (f z),
    fun v => φ.symm (pairCoord.symm v), hSo, hT.preimage pairCoord.symm.continuous,
    (pairCoord.contDiff.comp hf).contDiffOn, hsymm.comp pairCoord.symm.contDiff.contDiffOn
      fun _ hv => hv, ?_, ?_, ?_, ?_⟩, ⟨⟨hxφ, hxN⟩, A, hA⟩, rfl⟩
  · rintro z ⟨hzK, hzS⟩
    refine ⟨?_, (pairCoord_mem_range _).2 ((hN z hzS.1.2).1 hzK)⟩
    rw [mem_preimage, pairCoord.symm_apply_apply]
    exact ⟨z, hzS, rfl⟩
  · rintro v ⟨hv, hvr⟩
    obtain ⟨h1, h2⟩ := hinv _ hv
    refine ⟨(hN _ h1.1.2).2 ?_, h1⟩
    rw [← pairCoord_mem_range, ← hφf, h2, pairCoord.apply_symm_apply]
    exact hvr
  · rintro z ⟨-, hzS⟩
    show φ.symm (pairCoord.symm (pairCoord (f z))) = z
    rw [pairCoord.symm_apply_apply]
    exact φ.left_inv (hSs hzS)
  · rintro v ⟨hv, -⟩
    show pairCoord (f (φ.symm (pairCoord.symm v))) = v
    rw [← hφf, (hinv _ hv).2, pairCoord.apply_symm_apply]

/-- A map `v ↦ (p re v + q im v, r re v + s im v)` with `p s - q r ≠ 0` is bijective. -/
theorem bijective_of_det_ne {p q r s : ℝ} (h : p * s - q * r ≠ 0) :
    Function.Bijective ((p • Complex.reCLM + q • Complex.imCLM).prod
      (r • Complex.reCLM + s • Complex.imCLM)) := by
  let L : ℂ →ₗ[ℝ] ℝ × ℝ := ((p • Complex.reCLM + q • Complex.imCLM).prod
    (r • Complex.reCLM + s • Complex.imCLM)).toLinearMap
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : p * v.re + q * v.im = 0 := by simpa [L] using congrArg Prod.fst hv
    have h2 : r * v.re + s * v.im = 0 := by simpa [L] using congrArg Prod.snd hv
    refine Complex.ext ?_ ?_
    · exact (mul_eq_zero.1 (show (p * s - q * r) * v.re = 0 by linear_combination s * h1 - q * h2)
        ).resolve_left h
    · exact (mul_eq_zero.1 (show (p * s - q * r) * v.im = 0 by linear_combination p * h2 - r * h1)
        ).resolve_left h
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

variable {ι : Type*} [Finite ι] {k : ι → ℝ × ℝ × ℝ × ℝ}

/-- Charts of a cornered region: at every point there is one whose first coordinate vanishes
when some function of the family does, and whose second one is `1` unless two of them do. -/
theorem IsCornered.exists_chart (h : IsCornered k) {x : ℂ} (hx : x ∈ circlineRegion k) :
    ∃ c : DomainChart quarterPlane (circlineRegion k), x ∈ c.source ∧
      ((∀ i, circline (k i) x ≠ 0) → c.coord x = pairCoord (1, 1)) ∧
      (∀ i, circline (k i) x = 0 → (c.coord x).1 0 = 0) ∧
      ((∀ i j, circline (k i) x = 0 → circline (k j) x = 0 → i = j) → (c.coord x).2 0 = 1) := by
  have hcont : ∀ i, Continuous (circline (k i)) := fun i => (contDiff_circline _).continuous
  have hev : ∀ (P : ι → Prop), (∀ i, P i → circline (k i) x ≠ 0) →
      ∀ᶠ z in 𝓝 x, ∀ i, P i → 0 < circline (k i) z := fun P hP =>
    eventually_all.2 fun i => by
      by_cases hi : P i
      · exact ((hcont i).continuousAt.eventually_const_lt
          ((hx i).lt_of_ne' (hP i hi))).mono fun z hz _ => hz
      · exact Eventually.of_forall fun z hz => absurd hz hi
  by_cases h0 : ∀ i, circline (k i) x ≠ 0
  · -- no function vanishes
    let f : ℂ → ℝ × ℝ := fun z => (z.re - x.re + 1, z.im - x.im + 1)
    have hfd : fderiv ℝ f x = (((1 : ℝ) • Complex.reCLM + (0 : ℝ) • Complex.imCLM).prod
        ((0 : ℝ) • Complex.reCLM + (1 : ℝ) • Complex.imCLM)) := by
      have h1 := ((Complex.reCLM.hasFDerivAt (x := x)).sub_const x.re).add_const (1 : ℝ)
      have h2 := ((Complex.imCLM.hasFDerivAt (x := x)).sub_const x.im).add_const (1 : ℝ)
      refine (h1.prodMk h2).fderiv.trans ?_
      simp
    obtain ⟨c, hc, hcx⟩ := exists_domainChart (K := circlineRegion k) (x := x) (f := f)
      (by
        have hr : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
        have hi : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
        fun_prop)
      (hfd ▸ bijective_of_det_ne (by norm_num))
      (by
        have hre : ∀ᶠ z : ℂ in 𝓝 x, 0 < (f z).1 ∧ 0 < (f z).2 := by
          have hcf : Continuous f := by fun_prop
          exact (((continuous_fst.comp hcf).continuousAt.eventually_const_lt
            (by simp [f])).and ((continuous_snd.comp hcf).continuousAt.eventually_const_lt
            (by simp [f])))
        filter_upwards [hre, hev (fun _ => True) fun i _ => h0 i] with z hz hz'
        exact ⟨fun _ => ⟨hz.1.le, hz.2.le⟩, fun _ i => (hz' i trivial).le⟩)
    have hfx : f x = (1, 1) := by simp [f]
    exact ⟨c, hc, fun _ => hcx.trans (by rw [hfx]), fun i hi => absurd hi (h0 i),
      fun _ => by rw [hcx, hfx]; rfl⟩
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  by_cases h1 : ∀ j, circline (k j) x = 0 → j = i
  · -- one function vanishes
    set a := circlineDx (k i) x with ha
    set b := circlineDy (k i) x with hb
    let f : ℂ → ℝ × ℝ :=
      fun z => (circline (k i) z, -b * (z.re - x.re) + a * (z.im - x.im) + 1)
    have hd : a * a - b * -b ≠ 0 := by
      rcases h.grad_ne x hx i hi with h' | h'
      · nlinarith [mul_self_pos.2 h', mul_self_nonneg b]
      · nlinarith [mul_self_pos.2 h', mul_self_nonneg a]
    have hfd : fderiv ℝ f x = ((a • Complex.reCLM + b • Complex.imCLM).prod
        ((-b) • Complex.reCLM + a • Complex.imCLM)) := by
      have h1' := ((((Complex.reCLM.hasFDerivAt (x := x)).sub_const x.re).const_mul (-b)).add
        (((Complex.imCLM.hasFDerivAt (x := x)).sub_const x.im).const_mul a)).add_const (1 : ℝ)
      exact ((hasFDerivAt_circline (k i) x).prodMk h1').fderiv
    obtain ⟨c, hc, hcx⟩ := exists_domainChart (K := circlineRegion k) (x := x) (f := f)
      (by
        have hr : ContDiff ℝ ∞ (fun w : ℂ => w.re) := Complex.reCLM.contDiff
        have hi' : ContDiff ℝ ∞ (fun w : ℂ => w.im) := Complex.imCLM.contDiff
        have hg := contDiff_circline (k i)
        fun_prop)
      (hfd ▸ bijective_of_det_ne hd)
      (by
        have h2 : ∀ᶠ z : ℂ in 𝓝 x, 0 < (f z).2 := by
          have hcf : Continuous fun z : ℂ => (f z).2 := by fun_prop
          exact hcf.continuousAt.eventually_const_lt (by simp [f])
        filter_upwards [h2, hev (· ≠ i) fun j hj hj0 => hj (h1 j hj0)] with z hz hz'
        refine ⟨fun hK => ⟨hK i, hz.le⟩, fun hz0 j => ?_⟩
        by_cases hji : j = i
        · exact hji ▸ hz0.1
        · exact (hz' j hji).le)
    refine ⟨c, hc, fun h' => absurd hi (h' i), fun j hj => ?_, fun _ => ?_⟩
    · rw [hcx, pairCoord_fst]
      exact hi
    · rw [hcx, pairCoord_snd]
      simp [f]
  · -- two functions vanish
    push Not at h1
    obtain ⟨j, hj, hji⟩ := h1
    let f : ℂ → ℝ × ℝ := fun z => (circline (k i) z, circline (k j) z)
    have hfd : fderiv ℝ f x =
        ((circlineDx (k i) x • Complex.reCLM + circlineDy (k i) x • Complex.imCLM).prod
          (circlineDx (k j) x • Complex.reCLM + circlineDy (k j) x • Complex.imCLM)) :=
      ((hasFDerivAt_circline (k i) x).prodMk (hasFDerivAt_circline (k j) x)).fderiv
    obtain ⟨c, hc, hcx⟩ := exists_domainChart (K := circlineRegion k) (x := x) (f := f)
      ((contDiff_circline _).prodMk (contDiff_circline _))
      (hfd ▸ bijective_of_det_ne (h.det_ne x hx i j hji.symm hi hj))
      (by
        filter_upwards [hev (fun l => l ≠ i ∧ l ≠ j) fun l hl =>
          h.not_triple x hx i j l hji.symm hl.1.symm hl.2.symm hi hj] with z hz'
        refine ⟨fun hK => ⟨hK i, hK j⟩, fun hz0 l => ?_⟩
        by_cases hli : l = i
        · exact hli ▸ hz0.1
        by_cases hlj : l = j
        · exact hlj ▸ hz0.2
        exact (hz' l ⟨hli, hlj⟩).le)
    refine ⟨c, hc, fun h' => absurd hi (h' i), fun l _ => ?_, fun h' => ?_⟩
    · rw [hcx, pairCoord_fst]
      exact hi
    · exact absurd (h' j i hj hi) hji

/-- Every point of a cornered region has a chart. -/
theorem IsCornered.exists_mem_source (h : IsCornered k) (x : circlineRegion k) :
    ∃ c : DomainChart quarterPlane (circlineRegion k), (x : ℂ) ∈ c.source :=
  let ⟨c, hc, _⟩ := h.exists_chart x.2
  ⟨c, hc⟩

/-- The smooth structure with corners of a cornered region. -/
@[reducible]
def IsCornered.chartedSpace (h : IsCornered k) :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) (circlineRegion k) :=
  DomainChart.chartedSpace h.exists_mem_source

/-- A cornered region is a manifold with corners. -/
theorem IsCornered.isManifold (h : IsCornered k) :
    letI := h.chartedSpace
    IsManifold quarterPlane ∞ (circlineRegion k) :=
  DomainChart.isManifold h.exists_mem_source

/-- A cornered region is a manifold with corners of class `C¹`. -/
theorem IsCornered.isManifold_one (h : IsCornered k) :
    letI := h.chartedSpace
    IsManifold quarterPlane 1 (circlineRegion k) :=
  letI := h.chartedSpace
  haveI : IsManifold quarterPlane ∞ (circlineRegion k) := h.isManifold
  IsManifold.of_le (n := ∞) (by simp)

/-- A cornered region is a smooth domain of the plane. -/
theorem IsCornered.isSmoothDomain (h : IsCornered k) :
    letI := h.chartedSpace
    IsSmoothDomain quarterPlane (Subtype.val : circlineRegion k → ℂ) :=
  DomainChart.isSmoothDomain h.exists_mem_source

/-- The inclusion of a cornered region has bijective differential. -/
theorem IsCornered.bijective_mfderiv_val (h : IsCornered k) (x : circlineRegion k) :
    letI := h.chartedSpace
    Function.Bijective (mfderiv quarterPlane 𝓘(ℝ, ℂ) (Subtype.val : circlineRegion k → ℂ) x) := by
  let _ := h.chartedSpace
  have hi := DomainChart.injective_mfderiv_val h.exists_mem_source x
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℂ :=
    (mfderiv quarterPlane 𝓘(ℝ, ℂ) (Subtype.val : circlineRegion k → ℂ) x).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (finrank_cylinder.trans Complex.finrank_real_complex.symm)).1 hi⟩

/-- The orientation of a cornered region as part of the oriented plane. -/
def IsCornered.orientation (h : IsCornered k) :
    letI := h.chartedSpace
    haveI := h.isManifold_one
    Manifold.Orientation quarterPlane (circlineRegion k) :=
  letI := h.chartedSpace
  haveI := h.isManifold_one
  planeOrientation.comap Subtype.val
    ((DomainChart.contMDiff_val h.exists_mem_source).of_le (by simp)) h.bijective_mfderiv_val

/-- The inclusion of a cornered region preserves orientation. -/
theorem IsCornered.preserves_val (h : IsCornered k) :
    letI := h.chartedSpace
    haveI := h.isManifold_one
    h.orientation.Preserves planeOrientation (Subtype.val : circlineRegion k → ℂ) :=
  letI := h.chartedSpace
  haveI := h.isManifold_one
  Manifold.Orientation.preserves_comap _ _ _ _

/-- Two functions of the family vanish at a corner of a cornered region. -/
theorem IsCornered.exists_two_of_isCornerPoint (h : IsCornered k) (x : circlineRegion k)
    (hx : letI := h.chartedSpace; IsCornerPoint x) :
    ∃ i j, i ≠ j ∧ circline (k i) x = 0 ∧ circline (k j) x = 0 := by
  let _ := h.chartedSpace
  have : IsManifold quarterPlane ∞ (circlineRegion k) := h.isManifold
  by_contra hne
  push Not at hne
  obtain ⟨c, hc, -, -, hc1⟩ := h.exists_chart x.2
  have hsnd : (c.coord x).2 0 = 1 := hc1 fun i j hi hj => by
    by_contra hij
    exact hne i j hij hi hj
  set v := c.coord x with hv
  set g : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun t => v + t • pairCoord (0, 1) with hg
  have hvx : v ∈ c.domain ∩ range quarterPlane := c.coord_mem x ⟨x.2, hc⟩
  have hg0 : g 0 = v := by simp [hg]
  have hgd : HasDerivAt g (pairCoord (0, 1)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (pairCoord (0, 1))).const_add v
    rwa [one_smul] at this
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ c.domain ∩ range quarterPlane := by
    refine (hgd.continuousAt.eventually_mem
      (c.isOpen_domain.mem_nhds (hg0.symm ▸ hvx.1))).and ?_
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    refine mem_range_quarterPlane.2 ⟨?_, ?_⟩
    · have := (mem_range_quarterPlane.1 hvx.2).1
      simpa [hg, pairCoord_fst] using this
    · have e : (g t).2 0 = v.2 0 + t * 1 := by
        simp only [hg, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          pairCoord_snd]
      rw [e, hsnd]
      linarith [ht.1]
  classical
  let γ : ℝ → circlineRegion k := fun t =>
    if ht : g t ∈ c.domain ∩ range quarterPlane then ⟨c.param (g t), (c.param_mem _ ht).1⟩ else x
  have hγ : (Subtype.val ∘ γ) =ᶠ[𝓝 0] fun t => c.param (g t) :=
    hmem.mono fun t ht => congrArg Subtype.val (dif_pos ht)
  have hγ0 : γ 0 = x := by
    refine Subtype.ext ?_
    rw [show (γ 0 : ℂ) = c.param (g 0) from hγ.self_of_nhds, hg0]
    exact c.param_coord x ⟨x.2, hc⟩
  have hγs : MDifferentiableAt 𝓘(ℝ, ℝ) quarterPlane γ 0 := by
    refine (h.isSmoothDomain.lift 𝓘(ℝ, ℝ) γ 0 ?_).mdifferentiableAt (by simp)
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hγ
    have h1 : ContDiffAt ℝ ∞ c.param (g 0) :=
      c.contDiffOn_param.contDiffAt (c.isOpen_domain.mem_nhds (hg0.symm ▸ hvx.1))
    exact (h1.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contMDiffAt
  have hz := (isCornerPoint_iff_forall_curve x).1 hx γ hγ0 hγs
  set F : circlineRegion k → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    c.coord ∘ Subtype.val with hF
  have hFd : MDifferentiableAt quarterPlane 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1)) F (γ 0) := by
    rw [hγ0]
    exact ((c.contDiffOn_coord.contDiffAt (c.isOpen_source.mem_nhds hc)).differentiableAt
      (by simp)).mdifferentiableAt.comp x
        ((h.isSmoothDomain.contMDiff x).mdifferentiableAt (by simp))
  have heq : F ∘ γ =ᶠ[𝓝 0] g := by
    filter_upwards [hmem] with t ht
    show c.coord (γ t : ℂ) = g t
    simp only [γ, dif_pos ht]
    exact c.coord_param _ ht
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (F ∘ γ) 0 = 0 := by
    rw [mfderiv_comp 0 hFd hγs, hz]
    exact ContinuousLinearMap.comp_zero _
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv, hgd.hasFDerivAt.fderiv] at h1
  have h2 : ((1 : ℝ) • pairCoord (0, 1) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      0 :=
    DFunLike.congr_fun h1 (1 : ℝ)
  rw [one_smul] at h2
  have h3 : ((pairCoord (0, 1)).2 0 : ℝ) = 0 := by rw [h2]; rfl
  rw [pairCoord_snd] at h3
  exact one_ne_zero h3

/-- A point where some function of the family vanishes is a boundary point. -/
theorem IsCornered.mem_boundary_iff (h : IsCornered k) (x : circlineRegion k) :
    letI := h.chartedSpace
    x ∈ quarterPlane.boundary (circlineRegion k) ↔ ∃ i, circline (k i) x = 0 := by
  let _ := h.chartedSpace
  obtain ⟨c, hc, hc0, hc1, -⟩ := h.exists_chart x.2
  show quarterPlane.IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    DomainChart.isInteriorPoint_iff h.exists_mem_source c x hc, ModelWithCorners.range_prod,
    interior_prod_eq, interior_range_modelWithCornersEuclideanHalfSpace]
  constructor
  · intro hint
    by_contra hne
    push Not at hne
    refine hint ?_
    rw [hc0 hne]
    exact ⟨(zero_lt_one : (0 : ℝ) < 1), (zero_lt_one : (0 : ℝ) < 1)⟩
  · rintro ⟨i, hi⟩ ⟨hpos, -⟩
    exact (ne_of_gt (show (0 : ℝ) < (c.coord x).1 0 from hpos)) (hc1 i hi)

end PlanarDomain
