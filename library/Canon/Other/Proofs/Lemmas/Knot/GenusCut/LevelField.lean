import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Chart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A field along the plane sections of a Seifert surface

A Seifert surface is part of the zero set of a smooth function of compact support whose gradient
points along the normal. The first coordinate and this function are constant along one field,
which is nowhere zero where the planes `x = const` cross the surface transversally, and in suitable
coordinates a plane section of the surface is an interval or a half interval.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace Matrix

namespace Canon.SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- A smooth function of compact support vanishing on the surface, with gradient along the
positive normal at each of its points. -/
theorem exists_definingFunction :
    ∃ G : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      ∀ y ∈ F.carrier, G y = 0 ∧ ∃ a : ℝ, 0 < a ∧ ∀ v, fderiv ℝ G y v = a * ⟪F.normal y, v⟫ := by
  classical
  choose! V hVo hxV f h hf _ hcar _ hn _ using fun x (hx : x ∈ F.carrier) =>
    F.exists_adapted_chart hx
  choose! χ hχV hχc hχs hχr hχ1 using fun x (hx : x ∈ F.carrier) =>
    exists_contDiff_tsupport_subset (n := ⊤) ((hVo x hx).mem_nhds (hxV x hx))
  obtain ⟨t, ht, hcov⟩ := F.isCompact.elim_nhds_subcover (fun x => {y | 0 < χ x y}) fun x hx =>
    (hχs x hx).continuous.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show (0 : ℝ) < χ x x by rw [hχ1 x hx]; exact one_pos))
  have hsm : ∀ x ∈ F.carrier, ContDiff ℝ ∞ fun y => χ x y * f x y := fun x hx =>
    contDiff_iff_contDiffAt.2 fun y => by
      by_cases hy : y ∈ tsupport (χ x)
      · exact (hχs x hx).contDiffAt.mul
          ((hf x hx).contDiffAt ((hVo x hx).mem_nhds (hχV x hx hy)))
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          ((notMem_tsupport_iff_eventuallyEq.1 hy).mono fun z (hz : χ x z = 0) => by
            simp only [hz, zero_mul])
  refine ⟨fun y => ∑ x ∈ t, χ x y * f x y, ContDiff.sum fun x hx => hsm x (ht x hx), ?_,
    fun y hy => ?_⟩
  · refine HasCompactSupport.intro (t.isCompact_biUnion fun x hx => (hχc x (ht x hx)).isCompact)
      fun y hy => Finset.sum_eq_zero fun x hx => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h' => hy (mem_biUnion hx h'), zero_mul]
  have h0 : ∀ x ∈ t, χ x y * f x y = 0 ∧ ∃ a : ℝ, 0 ≤ a ∧ (0 < χ x y → 0 < a) ∧
      ∀ v, fderiv ℝ (fun z => χ x z * f x z) y v = a * ⟪F.normal y, v⟫ := fun x hx => by
    by_cases hyV : y ∈ tsupport (χ x)
    · have hyV' := hχV x (ht x hx) hyV
      have hfy : f x y = 0 := ((Set.ext_iff.1 (hcar x (ht x hx)) y).1 ⟨hy, hyV'⟩).2.1
      obtain ⟨hd, hv⟩ := hn x (ht x hx) y ⟨hy, hyV'⟩
      have hpos : 0 ≤ χ x y := (hχr x (ht x hx) ⟨y, rfl⟩).1
      refine ⟨by rw [hfy, mul_zero], χ x y * fderiv ℝ (f x) y (F.normal y),
        mul_nonneg hpos hd.le, fun hp => mul_pos hp hd, fun v => ?_⟩
      rw [((hχs x (ht x hx)).differentiable (by simp) y).hasFDerivAt.fun_mul
        ((((hf x (ht x hx)).contDiffAt ((hVo x (ht x hx)).mem_nhds hyV')).differentiableAt
          (by simp)).hasFDerivAt) |>.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hfy,
        zero_mul, add_zero]
      rw [hv v]; ring
    · have he : (fun z => χ x z * f x z) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        (notMem_tsupport_iff_eventuallyEq.1 hyV).mono fun z (hz : χ x z = 0) => by
          simp only [hz, zero_mul]
      refine ⟨he.eq_of_nhds, 0, le_rfl, fun hp =>
        absurd (image_eq_zero_of_notMem_tsupport hyV) hp.ne', fun v => ?_⟩
      rw [he.fderiv_eq]
      simp
  choose! h00 a ha ha' hv using h0
  refine ⟨Finset.sum_eq_zero h00, ∑ x ∈ t, a x, ?_, fun v => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (hcov hy)
    exact Finset.sum_pos' ha ⟨x, hx, ha' x hx hxy⟩
  · rw [fderiv_fun_sum fun x hx => (hsm x (ht x hx)).differentiable (by simp) y,
      sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => hv x hx v

/-- The field `e₀ × ∇G` of a function `G`: along it the first coordinate and `G` are constant. -/
def sectionField (G : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (-fderiv ℝ G y (EuclideanSpace.single 2 1)) • EuclideanSpace.single 1 1 +
    fderiv ℝ G y (EuclideanSpace.single 1 1) • EuclideanSpace.single 2 1

/-- The field has no component across the planes `x = const`. -/
lemma sectionField_zero (G : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    sectionField G y 0 = 0 := by
  simp [sectionField]

/-- The field is along the level sets of the function. -/
lemma fderiv_sectionField (G : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ G y (sectionField G y) = 0 := by
  simp only [sectionField, map_add, map_smul, smul_eq_mul]
  ring

/-- The field of a smooth function is smooth. -/
lemma contDiff_sectionField {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (sectionField G) := by
  have hd : ∀ v, ContDiff ℝ ∞ fun y => fderiv ℝ G y v := fun v =>
    (hG.fderiv_right (by simp)).clm_apply contDiff_const
  exact (((hd _).neg).smul contDiff_const).add ((hd _).smul contDiff_const)

/-- The field of a function of compact support has compact support. -/
lemma hasCompactSupport_sectionField {G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hG : HasCompactSupport G) : HasCompactSupport (sectionField G) :=
  HasCompactSupport.intro (hG.fderiv (𝕜 := ℝ)).isCompact fun y hy => by
    simp [sectionField, image_eq_zero_of_notMem_tsupport hy]

/-- Where some tangent vector crosses the plane the field of a defining function is not zero. -/
lemma sectionField_ne_zero {G : EuclideanSpace ℝ (Fin 3) → ℝ} {y v : EuclideanSpace ℝ (Fin 3)}
    {a : ℝ} (ha : 0 < a) (hG : ∀ w, fderiv ℝ G y w = a * ⟪F.normal y, w⟫) (hy : y ∈ F.carrier)
    (hv : ⟪F.normal y, v⟫ = (0 : ℝ)) (hv0 : v 0 ≠ 0) : sectionField G y ≠ 0 := fun h => by
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  simp only [sectionField, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, hG,
    EuclideanSpace.inner_single_right] at h1 h2
  simp [ha.ne'] at h1 h2
  have hn := F.inner_normal_self hy
  rw [PiLp.inner_apply] at hn hv
  simp [Fin.sum_univ_three, h1, h2] at hn hv
  rcases hv with h0 | h0
  · exact hv0 h0
  · simp [h0] at hn

/-- A straightening by the first coordinate, a defining function and a third function. -/
lemma exists_sectionChart {G ℓ : EuclideanSpace ℝ (Fin 3) → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ G) (hℓ : ContDiffAt ℝ ∞ ℓ y)
    (hinj : ∀ v : EuclideanSpace ℝ (Fin 3),
      v 0 = 0 → fderiv ℝ G y v = 0 → fderiv ℝ ℓ y v = 0 → v = 0) :
    ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℝ × ℝ × ℝ),
      y ∈ Φ.source ∧ ⇑Φ = fun z => (z 0, G z, ℓ z) := by
  set P := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  set A := P.prod ((fderiv ℝ G y).prod (fderiv ℝ ℓ y)) with hA
  have hAinj : Function.Injective A.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv =>
    hinj v (congrArg Prod.fst hv) (congrArg (Prod.fst ∘ Prod.snd) hv)
      (congrArg (Prod.snd ∘ Prod.snd) hv)
  have hAb : Function.Bijective A.toLinearMap := ⟨hAinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hAinj⟩
  set e := (LinearEquiv.ofBijective A.toLinearMap hAb).toContinuousLinearEquiv
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, G z, ℓ z))
      (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ) y := by
    rw [show (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ) = A from
      ContinuousLinearMap.ext fun v => rfl]
    exact P.hasFDerivAt.prodMk (((hG.differentiable (by simp)) y).hasFDerivAt.prodMk
      (hℓ.differentiableAt (by simp)).hasFDerivAt)
  have hc : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, G z, ℓ z)) y :=
    P.contDiff.contDiffAt.prodMk (hG.contDiffAt.prodMk hℓ)
  exact ⟨hc.toOpenPartialHomeomorph _ hd (by simp),
    hc.mem_toOpenPartialHomeomorph_source hd (by simp), rfl⟩

/-- A vector in the plane `x = const` along a level set is a multiple of the field. -/
lemma exists_eq_smul_sectionField {G : EuclideanSpace ℝ (Fin 3) → ℝ}
    {y v : EuclideanSpace ℝ (Fin 3)} (hX : sectionField G y ≠ 0) (hv0 : v 0 = 0)
    (hv : fderiv ℝ G y v = 0) : ∃ r : ℝ, v = r • sectionField G y := by
  set g₁ := fderiv ℝ G y (EuclideanSpace.single 1 1) with hg₁
  set g₂ := fderiv ℝ G y (EuclideanSpace.single 2 1) with hg₂
  have hne : g₁ ^ 2 + g₂ ^ 2 ≠ 0 := fun h => hX <| by
    have h1 : g₁ = 0 := by nlinarith [sq_nonneg g₁, sq_nonneg g₂]
    have h2 : g₂ = 0 := by nlinarith [sq_nonneg g₁, sq_nonneg g₂]
    simp [sectionField, ← hg₁, ← hg₂, h1, h2]
  have hsum : v = v 1 • EuclideanSpace.single 1 1 + v 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [hv0]
  have hlin : v 1 * g₁ + v 2 * g₂ = 0 := by
    rw [hsum, map_add, map_smul, map_smul] at hv
    simpa using hv
  refine ⟨(v 2 * g₁ - v 1 * g₂) / (g₁ ^ 2 + g₂ ^ 2), ?_⟩
  ext i
  fin_cases i
  · simp [hv0, sectionField_zero]
  · simp [sectionField, ← hg₁, ← hg₂]
    field_simp
    linear_combination g₁ * hlin
  · simp [sectionField, ← hg₁, ← hg₂]
    field_simp
    linear_combination g₂ * hlin

/-- A function changing along the field straightens the section. -/
lemma injective_of_fderiv_sectionField_ne_zero {G ℓ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {y : EuclideanSpace ℝ (Fin 3)} (hℓ : fderiv ℝ ℓ y (sectionField G y) ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) (h0 : v 0 = 0) (h1 : fderiv ℝ G y v = 0)
    (h2 : fderiv ℝ ℓ y v = 0) : v = 0 := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_sectionField (fun h => hℓ (by rw [h, map_zero])) h0 h1
  rw [map_smul, smul_eq_mul, mul_eq_zero] at h2
  rw [h2.resolve_right hℓ, zero_smul]

/-- Where a chart of the surface and a third function straighten a section, the zero set of the
defining function lies in the surface on the side that the chart allows. -/
theorem eventually_mem_carrier {G f h ℓ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ F.carrier)
    (hG : ContDiff ℝ ∞ G) (hG0 : ∀ z ∈ F.carrier, G z = 0) {a : ℝ}
    (hGd : ∀ w, fderiv ℝ G y w = a * ⟪F.normal y, w⟫) (hV : IsOpen V) (hyV : y ∈ V)
    (hf : ContDiffOn ℝ ∞ f V) (hcar : F.carrier ∩ V = {z ∈ V | f z = 0 ∧ 0 ≤ h z})
    (hfd : fderiv ℝ f y (F.normal y) ≠ 0 ∧
      ∀ v, fderiv ℝ f y v = fderiv ℝ f y (F.normal y) * ⟪F.normal y, v⟫)
    (hℓ : ContDiffAt ℝ ∞ ℓ y) (hℓX : fderiv ℝ ℓ y (sectionField G y) ≠ 0)
    (hh : ∀ᶠ z in 𝓝 y, ℓ y ≤ ℓ z → 0 ≤ h z) :
    ∀ᶠ z in 𝓝 y, G z = 0 → ℓ y ≤ ℓ z → z ∈ F.carrier := by
  obtain ⟨Φ, hyΦ, hΦ⟩ := exists_sectionChart hG hℓ (injective_of_fderiv_sectionField_ne_zero hℓX)
  have hfy : f y = 0 := ((Set.ext_iff.1 hcar y).1 ⟨hy, hyV⟩).2.1
  have hfc : ContDiffAt ℝ ∞ f y := hf.contDiffAt (hV.mem_nhds hyV)
  have hinj : ∀ v : EuclideanSpace ℝ (Fin 3),
      v 0 = 0 → fderiv ℝ f y v = 0 → fderiv ℝ ℓ y v = 0 → v = 0 := fun v h0 h1 h2 =>
    injective_of_fderiv_sectionField_ne_zero hℓX v h0 (by
      rw [hfd.2] at h1
      rw [hGd, (mul_eq_zero.1 h1).resolve_left hfd.1, mul_zero]) h2
  set Q := fun z : EuclideanSpace ℝ (Fin 3) => (z 0, f z, ℓ z)
  set P := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  set A := P.prod ((fderiv ℝ f y).prod (fderiv ℝ ℓ y)) with hA
  have hAinj : Function.Injective A.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv =>
    hinj v (congrArg Prod.fst hv) (congrArg (Prod.fst ∘ Prod.snd) hv)
      (congrArg (Prod.snd ∘ Prod.snd) hv)
  have hQd : HasStrictFDerivAt Q A y :=
    P.hasStrictFDerivAt.prodMk ((hfc.hasStrictFDerivAt (by simp)).prodMk
      (hℓ.hasStrictFDerivAt (by simp)))
  have hsurj : A.range = ⊤ := LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hAinj)
  -- near the point every value is taken near the point
  set W : Set (EuclideanSpace ℝ (Fin 3)) := Φ.source ∩ (V ∩ {z | ℓ y ≤ ℓ z → 0 ≤ h z})
  have hW : W ∈ 𝓝 y := inter_mem (Φ.open_source.mem_nhds hyΦ) (inter_mem (hV.mem_nhds hyV) hh)
  have himg : Q '' W ∈ 𝓝 (y 0, (0 : ℝ), ℓ y) := by
    rw [show (y 0, (0 : ℝ), ℓ y) = Q y by simp [Q, hfy], ← hQd.map_nhds_eq_of_surj hsurj]
    exact image_mem_map hW
  have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, (0 : ℝ), ℓ z)) (𝓝 y)
      (𝓝 (y 0, (0 : ℝ), ℓ y)) :=
    P.continuous.continuousAt.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hℓ.continuousAt)
  filter_upwards [ht himg, Φ.open_source.mem_nhds hyΦ]
    with z ⟨w, ⟨hwΦ, hwV, hwh⟩, hw⟩ hzΦ hzG hzl
  simp only [Q, Prod.mk.injEq] at hw
  have hwc : w ∈ F.carrier :=
    ((Set.ext_iff.1 hcar w).2 ⟨hwV, hw.2.1, hwh (hw.2.2 ▸ hzl)⟩).1
  have : Φ w = Φ z := by simp [hΦ, hw.1, hw.2.2, hG0 w hwc, hzG]
  exact Φ.injOn hwΦ hzΦ this ▸ hwc

/-- Coordinates at a transversal point of the surface: a function with non-zero change along the
field such that near the point the surface is the zero set of the defining function, or, at a
point of the link, the half of it where the function is at least its value there, the link being
where it equals that value and meeting the plane of the point there alone. -/
theorem exists_sectionCoordinate {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGF : ∀ z ∈ F.carrier, G z = 0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ v, fderiv ℝ G z v = a * ⟪F.normal z, v⟫)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ F.carrier)
    (htr : ∃ v, ⟪F.normal y, v⟫ = (0 : ℝ) ∧ v 0 ≠ 0)
    (hknot : ∀ i t, L.curve i t = y → deriv (fun s => L.curve i s 0) t ≠ 0) :
    ∃ ℓ : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ ℓ z) ∧
      fderiv ℝ ℓ y (sectionField G y) ≠ 0 ∧
      (y ∉ L.image → ∀ᶠ z in 𝓝 y, G z = 0 → z ∈ F.carrier ∧ z ∉ L.image) ∧
      (y ∈ L.image → ∀ᶠ z in 𝓝 y, G z = 0 → (z ∈ F.carrier ↔ ℓ y ≤ ℓ z) ∧
        (z ∈ L.image ↔ ℓ z = ℓ y) ∧ (z 0 = y 0 → z ∈ L.image → z = y)) := by
  obtain ⟨V, hV, hyV, f, h, hf, hh, hcar, himg, hn, hw⟩ := F.exists_adapted_chart hy
  obtain ⟨hG0, a, ha, hGd⟩ := hGF y hy
  obtain ⟨v, hv, hv0⟩ := htr
  have hX := F.sectionField_ne_zero ha hGd hy hv hv0
  obtain ⟨hfn, hfd⟩ := hn y ⟨hy, hyV⟩
  by_cases hyL : y ∈ L.image
  · obtain ⟨-, hhy⟩ := ((Set.ext_iff.1 himg y).1 ⟨hyL, hyV⟩).2
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hyL
    set γ := L.curve i
    obtain ⟨w, hw1, hw2⟩ := hw _ ⟨hyL, hyV⟩
    have hfc := (hf.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)
    have hhc := (hh.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp)
    have hev : ∀ᶠ s in 𝓝 t, f (γ s) = 0 ∧ h (γ s) = 0 := by
      filter_upwards [(L.smooth i).continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hyV)]
        with s hs
      exact ((Set.ext_iff.1 himg (γ s)).1 ⟨mem_iUnion.2 ⟨i, s, rfl⟩, hs⟩).2
    have hγd : HasDerivAt γ (deriv γ t) t :=
      ((L.smooth i).differentiable (by simp) t).hasDerivAt
    have hfv : fderiv ℝ f (γ t) (deriv γ t) = 0 :=
      (hfc.hasFDerivAt.comp_hasDerivAt t hγd).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun s hs => hs.1))
    have hhv : fderiv ℝ h (γ t) (deriv γ t) = 0 :=
      (hhc.hasFDerivAt.comp_hasDerivAt t hγd).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun s hs => hs.2))
    have hv0' : deriv γ t 0 ≠ 0 := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        hγd).deriv
      intro h0
      exact hknot i t rfl (h1.trans h0)
    have hhX : fderiv ℝ h (γ t) (sectionField G (γ t)) ≠ 0 := fun h0 => hw2.ne' <| by
      obtain ⟨r, hr⟩ := exists_eq_smul_sectionField (v := w - (w 0 / deriv γ t 0) • deriv γ t) hX
        (by simp [hv0']) (by
          have hperp : ∀ u, fderiv ℝ f (γ t) u = 0 → fderiv ℝ G (γ t) u = 0 := fun u hu => by
            rw [hfd] at hu
            rw [hGd, (mul_eq_zero.1 hu).resolve_left hfn.ne', mul_zero]
          rw [map_sub, map_smul, hperp w hw1, hperp _ hfv, smul_zero, sub_zero])
      have := congrArg (fderiv ℝ h (γ t)) hr
      simpa [h0, hhv] using this
    refine ⟨h, eventually_of_mem (hV.mem_nhds hyV) fun z hz => hh.contDiffAt (hV.mem_nhds hz),
      hhX, fun hn' => absurd hyL hn', fun _ => ?_⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ := exists_sectionChart hG (hh.contDiffAt (hV.mem_nhds hyV))
      (injective_of_fderiv_sectionField_ne_zero hhX)
    filter_upwards [hV.mem_nhds hyV, Φ.open_source.mem_nhds hyΦ,
      F.eventually_mem_carrier hy hG (fun z hz => (hGF z hz).1) hGd hV hyV hf hcar
        ⟨hfn.ne', hfd⟩ (hh.contDiffAt (hV.mem_nhds hyV)) hhX
        (Eventually.of_forall fun z hz => hhy ▸ hz)] with z hzV hzΦ hz hz0
    refine ⟨⟨fun hzc => ?_, hz hz0⟩, ⟨fun hzL => ?_, fun he => ?_⟩, fun h0 hzL => ?_⟩
    · rw [hhy]
      exact ((Set.ext_iff.1 hcar z).1 ⟨hzc, hzV⟩).2.2
    · rw [hhy]
      exact ((Set.ext_iff.1 himg z).1 ⟨hzL, hzV⟩).2.2
    · exact ((Set.ext_iff.1 himg z).2 ⟨hzV, ((Set.ext_iff.1 hcar z).1 ⟨hz hz0 he.ge, hzV⟩).2.1,
        he.trans hhy⟩).1
    · refine Φ.injOn hzΦ hyΦ ?_
      simp [hΦ, h0, hz0, hG0, hhy, ((Set.ext_iff.1 himg z).1 ⟨hzL, hzV⟩).2.2]
  · obtain ⟨-, hfy, hhy⟩ := (Set.ext_iff.1 hcar y).1 ⟨hy, hyV⟩
    have hpos : 0 < h y := hhy.lt_of_ne' fun h0 =>
      hyL ((Set.ext_iff.1 himg y).2 ⟨hyV, hfy, h0⟩).1
    set X := sectionField G y
    set V' := V ∩ h ⁻¹' Ioi 0
    have hV' : IsOpen V' := hh.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
    have hd : fderiv ℝ (innerSL ℝ X) y X ≠ 0 := by
      rw [ContinuousLinearMap.fderiv]
      exact real_inner_self_pos.2 hX |>.ne'
    refine ⟨innerSL ℝ X, Eventually.of_forall fun z => (innerSL ℝ X).contDiff.contDiffAt, hd,
      fun _ => ?_, fun h' => absurd h' hyL⟩
    have key := F.eventually_mem_carrier (ℓ := fun z => -(innerSL ℝ X z)) hy hG
      (fun z hz => (hGF z hz).1) hGd hV hyV hf hcar ⟨hfn.ne', hfd⟩
      ((innerSL ℝ X).contDiff.neg.contDiffAt) (by
        rw [show (fun z => -(innerSL ℝ X z)) = -(⇑(innerSL ℝ X)) from rfl, fderiv_neg]
        simpa using hd)
      (eventually_of_mem (hV'.mem_nhds ⟨hyV, hpos⟩) fun z hz _ => (hz.2 : 0 < h z).le)
    filter_upwards [key, F.eventually_mem_carrier hy hG (fun z hz => (hGF z hz).1) hGd hV hyV
        hf hcar ⟨hfn.ne', hfd⟩ (innerSL ℝ X).contDiff.contDiffAt hd
        (eventually_of_mem (hV'.mem_nhds ⟨hyV, hpos⟩) fun z hz _ => (hz.2 : 0 < h z).le),
      L.isCompact_image.isClosed.isOpen_compl.mem_nhds hyL] with z h1 h2 hzL hz0
    refine ⟨?_, hzL⟩
    rcases le_total (innerSL ℝ X y) (innerSL ℝ X z) with hle | hle
    · exact h2 hz0 hle
    · exact h1 hz0 (neg_le_neg hle)

end Canon.SeifertSurface
