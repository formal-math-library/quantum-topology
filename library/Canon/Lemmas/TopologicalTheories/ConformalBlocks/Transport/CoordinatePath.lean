/-
Coordinates at a fixed point along an interpolated path of complex structures.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.StructurePath
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A path of coordinates with given differentials

At a fixed point, two coordinates of two complex structures are joined by a path of functions,
smooth in time and point, holomorphic for the interpolated structures, with prescribed differential
at the point: local isothermal coordinates are normalised there and added by a partition of unity
in time.  On one neighbourhood of the point they are coordinates at every time.

## Main results

* `FarTopology.ConformalBlocks.exists_coordinatePiece`: the normalised local coordinates.
* `FarTopology.ConformalBlocks.exists_coordinatePath`: the path of coordinates.
-/

noncomputable section

open BordismB Set Filter Manifold Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface}

/-- The differential of an affine change of a function. -/
theorem coordinateDifferential_sub_mul {f : S.surface.carrier → ℂ} {y : S.surface.carrier}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f y) (c r : ℂ) (w : TangentSpace (𝓡 2) y) :
    coordinateDifferential (fun x => (f x - c) * r) y w = coordinateDifferential f y w * r := by
  let M : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip r
  have hM : HasFDerivAt (fun z : ℂ => (z - c) * r) M (f y) :=
    M.hasFDerivAt.comp (f y) ((hasFDerivAt_id _).sub_const c)
  exact DFunLike.congr_fun (hM.hasMFDerivAt.comp y hf.hasMFDerivAt).mfderiv w

/-- The differential of a finite combination is the combination of the differentials. -/
theorem hasMFDerivAt_combination {ι : Type*} (F : Finset ι) {f : ι → S.surface.carrier → ℂ}
    {y : S.surface.carrier} (hf : ∀ i ∈ F, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (f i) y) (c : ι → ℂ) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => ∑ i ∈ F, c i * f i x) y ∧ ∀ w,
      coordinateDifferential (fun x => ∑ i ∈ F, c i * f i x) y w =
        ∑ i ∈ F, c i * coordinateDifferential (f i) y w := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const, fun w => by rw [coordinateDifferential, mfderiv_const]; rfl⟩
  | insert i F hi ih =>
    obtain ⟨hd, he⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i F)
    have h1 := ((ContinuousLinearMap.mul ℝ ℂ (c i)).hasFDerivAt (x := f i y)).hasMFDerivAt.comp y
      hfi.hasMFDerivAt
    have h2 := h1.add hd.hasMFDerivAt
    simp only [Finset.sum_insert hi]
    refine ⟨h2.mdifferentiableAt, fun w => ?_⟩
    refine (DFunLike.congr_fun h2.mfderiv w).trans ?_
    rw [← he w]
    rfl

/-- Products of smooth complex functions of time and point are smooth. -/
theorem contMDiffOn_mul_complex {f g : ℝ × S.surface.carrier → ℂ}
    {U : Set (ℝ × S.surface.carrier)}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ f U)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ g U) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q => f q * g q) U :=
  (contDiff_fst.mul contDiff_snd).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)

variable {C₀ C₁ : ComplexStructure S.surface}

/-- A finite combination of functions holomorphic at a point is holomorphic there. -/
theorem mdifferentiableAt_combination {ι : Type*} {C : ComplexStructure S.surface} (F : Finset ι)
    {f : ι → S.surface.carrier → ℂ} {y : S.surface.carrier}
    (hf : ∀ i ∈ F, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (f i) y) (c : ι → ℂ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C.Curve) (fun x => ∑ i ∈ F, c i * f i x) y := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mdifferentiableAt_const
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    have h : DifferentiableAt ℂ (fun z : ℂ => c i * z) (f i y) := differentiableAt_id.const_mul _
    exact MDifferentiableAt.add (M := C.Curve)
      (h.mdifferentiableAt.comp (M := C.Curve) y (hf i (Finset.mem_insert_self i F)))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {x : S.surface.carrier} {κ χ : OpenPartialHomeomorph S.surface.carrier ℂ}
  {v : TangentSpace (𝓡 2) x} {k : ℝ → ℂ} {μ : ℂ}

/-- The prescribed differential at the point: the multiple of the interpolated map with value
`k s` at `v`. -/
def targetDifferential (κ : OpenPartialHomeomorph S.surface.carrier ℂ) (v : TangentSpace (𝓡 2) x)
    (μ : ℂ) (k : ℝ → ℂ) (s : ℝ) (w : TangentSpace (𝓡 2) x) : ℂ :=
  k s * (interpolated (interpolationStep s) μ (coordinateDifferential κ x) w /
    interpolated (interpolationStep s) μ (coordinateDifferential κ x) v)

/-- **Normalised local coordinates**: near every time a holomorphic family vanishes
at the point, has the prescribed differential there, and is the given coordinate at the times
before `0` and after `1`. -/
theorem exists_coordinatePiece
    (hκ : (κ : OpenPartialHomeomorph C₀.Curve ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₀.Curve)
    (hx : x ∈ κ.source) (hκx : κ x = 0)
    (hχ : (χ : OpenPartialHomeomorph C₁.Curve ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₁.Curve)
    (hx' : x ∈ χ.source) (hχx : χ x = 0) (hv : v ≠ 0) (hk : ContDiff ℝ ∞ k)
    (hkl : ∀ s ≤ 1 / 4, k s = coordinateDifferential κ x v)
    (hkr : ∀ s, 3 / 4 ≤ s → k s = coordinateDifferential χ x v)
    (hμ : HasCoefficient (coordinateDifferential κ x) (coordinateDifferential χ x) μ)
    (hline : ∀ (s : ℝ) (g : S.surface.carrier → ℂ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ s).Curve) g x →
        ∃ b : ℂ, ∀ u, coordinateDifferential g x u =
          b * interpolated (interpolationStep s) μ (coordinateDifferential κ x) u) (t : ℝ) :
    ∃ (O : Set ℝ) (U : Set (ℝ × S.surface.carrier)) (f : ℝ → S.surface.carrier → ℂ),
      IsOpen O ∧ t ∈ O ∧ IsOpen U ∧ (∀ s ∈ O, (s, x) ∈ U) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => f q.1 q.2) U ∧
      (∀ q ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ q.1).Curve)
        (f q.1) q.2) ∧
      (∀ s ∈ O, f s x = 0 ∧ ∀ w, coordinateDifferential (f s) x w =
        targetDifferential κ v μ k s w) ∧
      (∀ s ∈ O, s ≤ 0 → f s = κ) ∧ (∀ s ∈ O, 1 ≤ s → f s = χ) := by
  have hκs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ κ κ.source :=
    PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C₀ hκ
  have hχs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ χ χ.source :=
    PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C₁ hχ
  have hκb : Bijective (coordinateDifferential κ x) :=
    bijective_coordinateDifferential_of_preservesAt (C₀.preservesAt_of_mem_maximalAtlas hκ hx
      ((hκs.contMDiffAt (κ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)))
  have hD : coordinateDifferential κ x v ≠ 0 := fun h0 =>
    hv (hκb.1 (h0.trans (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) κ x)).symm))
  by_cases ht : t < 1 / 4
  · refine ⟨Iio (1 / 4), Iio (1 / 4) ×ˢ κ.source, fun _ => κ, isOpen_Iio, ht,
      isOpen_Iio.prod κ.open_source, fun s hs => ⟨hs, hx⟩,
      (hκs.comp contMDiffOn_snd fun q hq => hq.2), fun q hq => ?_, fun s hs => ⟨hκx, fun w => ?_⟩,
      fun _ _ _ => rfl, fun s hs h1 => absurd hs (by simp; linarith)⟩
    · exact C₀.mdifferentiableAt_congr_of_coefficient_eqOn
        (coefficient_structurePath_zero C₀ C₁ (mem_Iio.1 hq.1).le)
        (((contMDiffOn_of_mem_maximalAtlas hκ).contMDiffAt
          (κ.open_source.mem_nhds hq.2)).mdifferentiableAt (by simp))
    · rw [targetDifferential, interpolationStep_eq_zero (mem_Iio.1 hs).le, hkl s (mem_Iio.1 hs).le]
      simp [interpolated, mul_div_cancel₀ _ hD]
  by_cases ht' : 3 / 4 < t
  · refine ⟨Ioi (3 / 4), Ioi (3 / 4) ×ˢ χ.source, fun _ => χ, isOpen_Ioi, ht',
      isOpen_Ioi.prod χ.open_source, fun s hs => ⟨hs, hx'⟩,
      (hχs.comp contMDiffOn_snd fun q hq => hq.2), fun q hq => ?_, fun s hs => ⟨hχx, fun w => ?_⟩,
      fun s hs h1 => absurd hs (by simp; linarith), fun _ _ _ => rfl⟩
    · exact C₀.mdifferentiableAt_congr_of_coefficient_eqOn
        (coefficient_structurePath_one C₀ C₁ (mem_Ioi.1 hq.1).le)
        (((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt
          (χ.open_source.mem_nhds hq.2)).mdifferentiableAt (by simp))
    · rw [targetDifferential, interpolationStep_eq_one (mem_Ioi.1 hs).le, hkr s (mem_Ioi.1 hs).le]
      obtain ⟨a, ha, he⟩ := hμ
      have hne : coordinateDifferential χ x v ≠ 0 := fun h0 =>
        hv ((bijective_coordinateDifferential_of_preservesAt (C₁.preservesAt_of_mem_maximalAtlas hχ
          hx' ((hχs.contMDiffAt (χ.open_source.mem_nhds hx')).mdifferentiableAt (by simp)))).1
            (h0.trans (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ x)).symm))
      have hne' : coordinateDifferential κ x v + μ * conj (coordinateDifferential κ x v) ≠ 0 :=
        fun h => hne (by rw [he v, h, mul_zero])
      simp only [interpolated, Complex.ofReal_one, one_mul, he]
      field_simp [hne']
  obtain ⟨U, z, hU, hmem, hz, hzd⟩ := exists_structureCoordinate C₀ C₁ t x
  have hpair : Continuous fun s : ℝ => (s, x) := continuous_id.prodMk continuous_const
  let O : Set ℝ := Ioo 0 1 ∩ (fun s => (s, x)) ⁻¹' U
  have hO : IsOpen O := isOpen_Ioo.inter (hU.preimage hpair)
  have hzm : ∀ q ∈ U, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z q.1) q.2 := fun q hq =>
    ((hz.contMDiffAt (hU.mem_nhds hq)).comp q.2
      ((contMDiff_const.prodMk contMDiff_id).contMDiffAt (x := q.2))).mdifferentiableAt (by simp)
  let d : ℝ → ℂ := fun s => coordinateDifferential (z s) x v
  have hd0 : ∀ s ∈ O, d s ≠ 0 := fun s hs h0 =>
    hv ((bijective_coordinateDifferential_of_preservesAt (hzd _ hs.2).2).1
      (h0.trans (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z s) x)).symm))
  have hκi : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ κ.symm κ.target :=
    contMDiffOn_symm_of_bijective hκs fun y hy => bijective_coordinateDifferential_of_preservesAt
      (C₀.preservesAt_of_mem_maximalAtlas hκ hy
        ((hκs.contMDiffAt (κ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)))
  have hds : ContDiffOn ℝ ∞ d O := fun s hs => by
    refine ContDiffWithinAt.congr ?_ (fun r hr => coordinateDifferential_slice hU hz hκs hκi hx
      hr.2 v) (coordinateDifferential_slice hU hz hκs hκi hx hs.2 v)
    have h1 := (contDiffAt_readInCoordinate hU hz hκi hx hs.2).fderiv_right (m := ∞) (by simp)
    exact ((h1.comp s (contDiffAt_id.prodMk contDiffAt_const)).clm_apply
      contDiffAt_const).contDiffWithinAt
  refine ⟨O, U ∩ (O ×ˢ univ), fun s y => (z s y - z s x) * (k s / d s), hO,
    ⟨⟨by linarith, by linarith⟩, hmem⟩, hU.inter (hO.prod isOpen_univ),
    fun s hs => ⟨hs.2, hs, mem_univ _⟩, ?_, fun q hq => ?_, fun s hs => ⟨by simp, fun w => ?_⟩,
    fun s hs h => absurd hs.1.1 (by linarith), fun s hs h => absurd hs.1.2 (by linarith)⟩
  · have hfst : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (Prod.fst : ℝ × S.surface.carrier → ℝ) (U ∩ (O ×ˢ univ)) := contMDiffOn_fst
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => z q.1 x) (U ∩ (O ×ˢ univ)) :=
      hz.comp (hfst.prodMk contMDiffOn_const) fun q hq => hq.2.1.2
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => k q.1 / d q.1) (U ∩ (O ×ˢ univ)) :=
      (show ContDiffOn ℝ ∞ (fun s => k s / d s) O from
        (hk.contDiffOn.mul (hds.inv hd0)).congr fun s _ => div_eq_mul_inv _ _).contMDiffOn.comp
          hfst fun q hq => hq.2.1
    exact contMDiffOn_mul_complex ((hz.mono inter_subset_left).sub h1) h2
  · exact ((((differentiableAt_id (𝕜 := ℂ)).sub_const (z q.1 x)).mul_const
      (k q.1 / d q.1)).mdifferentiableAt).comp (M := (structurePath C₀ C₁ q.1).Curve) q.2
        (hzd q hq.1).1
  · obtain ⟨b, hb⟩ := hline s (z s) (hzd _ hs.2).1
    have hd := hd0 s hs
    simp only [d, hb] at hd
    rw [coordinateDifferential_sub_mul (hzm _ hs.2), hb w, targetDifferential]
    simp only [d, hb]
    rw [mul_div_assoc', mul_assoc b, mul_div_mul_left _ _ (left_ne_zero_of_mul hd),
      mul_comm _ (k s), mul_div_assoc']

/-- **The path of coordinates at a point.** -/
theorem exists_coordinatePath
    (hκ : (κ : OpenPartialHomeomorph C₀.Curve ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₀.Curve)
    (hx : x ∈ κ.source) (hκx : κ x = 0)
    (hχ : (χ : OpenPartialHomeomorph C₁.Curve ℂ) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C₁.Curve)
    (hx' : x ∈ χ.source) (hχx : χ x = 0) (hv : v ≠ 0) (hk : ContDiff ℝ ∞ k)
    (hk0 : ∀ s, k s ≠ 0) (hkl : ∀ s ≤ 1 / 4, k s = coordinateDifferential κ x v)
    (hkr : ∀ s, 3 / 4 ≤ s → k s = coordinateDifferential χ x v)
    (hμn : ‖μ‖ < 1)
    (hμ : HasCoefficient (coordinateDifferential κ x) (coordinateDifferential χ x) μ)
    (hline : ∀ (s : ℝ) (g : S.surface.carrier → ℂ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ s).Curve) g x →
        ∃ b : ℂ, ∀ u, coordinateDifferential g x u =
          b * interpolated (interpolationStep s) μ (coordinateDifferential κ x) u) :
    ∃ (e : ℝ → OpenPartialHomeomorph S.surface.carrier ℂ) (W : Set S.surface.carrier),
      IsOpen W ∧ x ∈ W ∧ (∀ s, (e s).source = W) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => e q.1 q.2) (univ ×ˢ W) ∧
      (∀ s, ∀ y ∈ W,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ s).Curve) (e s) y) ∧
      (∀ s, e s x = 0) ∧
      (∀ s, ∀ w, coordinateDifferential (e s) x w = targetDifferential κ v μ k s w) ∧
      (∀ s ≤ 0, (e s : S.surface.carrier → ℂ) = κ) ∧
      ∀ s, 1 ≤ s → (e s : S.surface.carrier → ℂ) = χ := by
  have hκs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ κ κ.source :=
    PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C₀ hκ
  have hχs : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ χ χ.source :=
    PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C₁ hχ
  have hκb : ∀ y ∈ κ.source, Bijective (coordinateDifferential κ y) := fun y hy =>
    bijective_coordinateDifferential_of_preservesAt (C₀.preservesAt_of_mem_maximalAtlas hκ hy
      ((hκs.contMDiffAt (κ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)))
  have hχb : ∀ y ∈ χ.source, Bijective (coordinateDifferential χ y) := fun y hy =>
    bijective_coordinateDifferential_of_preservesAt (C₁.preservesAt_of_mem_maximalAtlas hχ hy
      ((hχs.contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)))
  have hκi : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ κ.symm κ.target :=
    contMDiffOn_symm_of_bijective hκs hκb
  choose O U f hO htO hU hxU hf hfi hfx hfl hfr using fun t =>
    exists_coordinatePiece hκ hx hκx hχ hx' hχx hv hk hkl hkr hμ hline t
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℝ)) (ι := ℝ)
    (s := (univ : Set ℝ)) isClosed_univ O hO fun s _ => mem_iUnion.2 ⟨s, htO s⟩
  have hact : ∀ {s t}, t ∈ ρ.finsupport s → s ∈ O t := fun {s t} h =>
    hρ t (subset_closure ((ρ.mem_finsupport s).1 h))
  let ζ : ℝ → S.surface.carrier → ℂ := fun s y => ∑ t ∈ ρ.finsupport s, (ρ t s : ℂ) * f t s y
  have hsum : ∀ s, ∑ t ∈ ρ.finsupport s, (ρ t s : ℂ) = 1 := fun s => by
    exact_mod_cast ρ.sum_finsupport s (mem_univ s)
  have hζl : ∀ s ≤ 0, ζ s = κ := fun s hs => funext fun y => by
    show ∑ t ∈ ρ.finsupport s, (ρ t s : ℂ) * f t s y = _
    rw [Finset.sum_congr rfl fun t ht => by rw [hfl t s (hact ht) hs], ← Finset.sum_mul, hsum,
      one_mul]
  have hζr : ∀ s, 1 ≤ s → ζ s = χ := fun s hs => funext fun y => by
    show ∑ t ∈ ρ.finsupport s, (ρ t s : ℂ) * f t s y = _
    rw [Finset.sum_congr rfl fun t ht => by rw [hfr t s (hact ht) hs], ← Finset.sum_mul, hsum,
      one_mul]
  have hfm : ∀ t, ∀ q ∈ U t, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (f t q.1) q.2 := fun t q hq =>
    (((hf t).contMDiffAt ((hU t).mem_nhds hq)).comp q.2
      ((contMDiff_const.prodMk contMDiff_id).contMDiffAt (x := q.2))).mdifferentiableAt (by simp)
  -- near each time the combination is finite
  have hloc : ∀ s₀, ∃ V : Set (ℝ × S.surface.carrier), IsOpen V ∧ (s₀, x) ∈ V ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        (fun q : ℝ × S.surface.carrier => ζ q.1 q.2) V ∧
      ∀ q ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ q.1).Curve)
        (ζ q.1) q.2 := by
    intro s₀
    let F := ρ.fintsupport s₀
    obtain ⟨I, hI, hIo, hsI⟩ := eventually_nhds_iff.1 (ρ.eventually_finsupport_subset s₀)
    have hmem : ∀ t ∈ F, (s₀, x) ∈ U t := fun t ht =>
      hxU t s₀ (hρ t ((ρ.mem_fintsupport_iff s₀ t).1 ht))
    let V : Set (ℝ × S.surface.carrier) := (I ×ˢ univ) ∩ ⋂ t ∈ F, U t
    have hVo : IsOpen V :=
      (hIo.prod isOpen_univ).inter (isOpen_biInter_finset fun t _ => hU t)
    have heq : ∀ q ∈ V, ∀ y, ζ q.1 y = ∑ t ∈ F, (ρ t q.1 : ℂ) * f t q.1 y := fun q hq y => by
      refine Finset.sum_subset (hI _ hq.1.1) fun t _ ht => ?_
      rw [ρ.mem_finsupport, notMem_support] at ht
      rw [ht, Complex.ofReal_zero, zero_mul]
    refine ⟨V, hVo, ⟨⟨hsI, mem_univ _⟩, mem_iInter₂.2 hmem⟩, ?_, fun q hq => ?_⟩
    · refine ContMDiffOn.congr (contMDiffOn_finsetSum fun t ht => ?_) fun q hq => heq q hq q.2
      exact contMDiffOn_mul_complex ((Complex.ofRealCLM.contDiff.contMDiff.comp
        ((ρ t).contMDiff.comp contMDiff_fst)).contMDiffOn)
          ((hf t).mono fun q hq => mem_iInter₂.1 hq.2 t ht)
    · have hq' := mem_iInter₂.1 hq.2
      rw [funext (heq q hq)]
      exact mdifferentiableAt_combination F (fun t ht => hfi t q (hq' t ht))
        fun t => (ρ t q.1 : ℂ)
  have hζx : ∀ s, ζ s x = 0 := fun s =>
    Finset.sum_eq_zero fun t ht => by rw [(hfx t s (hact ht)).1, mul_zero]
  have hζd : ∀ s, ∀ w, coordinateDifferential (ζ s) x w = targetDifferential κ v μ k s w := by
    intro s w
    obtain ⟨-, he⟩ := hasMFDerivAt_combination (ρ.finsupport s) (f := fun t => f t s) (y := x)
      (fun t ht => hfm t (s, x) (hxU t s (hact ht))) fun t => (ρ t s : ℂ)
    rw [he w, Finset.sum_congr rfl fun t ht => by rw [(hfx t s (hact ht)).2 w], ← Finset.sum_mul,
      hsum, one_mul]
  -- near each time the coordinates are injective with invertible differentials
  choose V hV hxV hζV hiV using hloc
  let G : ℝ × ℂ → ℂ := fun a => ζ a.1 (κ.symm a.2)
  have hG : ∀ s₀, ContDiffAt ℝ ∞ G (s₀, 0) := fun s₀ =>
    hκx ▸ contDiffAt_readInCoordinate (hV s₀) (hζV s₀) hκi hx (hxV s₀)
  have hinj : ∀ s₀, Injective fun w : ℂ => fderiv ℝ G (s₀, 0) (0, w) := fun s₀ => by
    let M : ℂ →L[ℝ] ℂ := (fderiv ℝ G (s₀, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
    refine (injective_iff_map_eq_zero M).2 fun w hw => ?_
    obtain ⟨u, rfl⟩ := (hκb x hx).2 w
    have h1 := coordinateDifferential_slice (hV s₀) (hζV s₀) hκs hκi hx (hxV s₀) u
    rw [hκx] at h1
    have h2 : targetDifferential κ v μ k s₀ u = 0 := by rw [← hζd]; exact h1.trans hw
    have hωv := interpolated_ne_zero (D := coordinateDifferential κ x) (v := v)
      (abs_interpolationStep_le s₀) hμn fun h0 =>
        hv ((hκb x hx).1 (h0.trans (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) κ x)).symm))
    by_contra h
    rw [targetDifferential, mul_eq_zero, div_eq_zero_iff] at h2
    exact h2.elim (hk0 s₀) fun h3 => h3.elim
      (interpolated_ne_zero (abs_interpolationStep_le s₀) hμn h) hωv
  have hgood : ∀ s₀, ∃ (I : Set ℝ) (r : ℝ), IsOpen I ∧ s₀ ∈ I ∧ 0 < r ∧
      (∀ s ∈ I, ∀ y ∈ κ.source, ‖κ y‖ < r → (s, y) ∈ V s₀ ∧
        Injective fun w : ℂ => fderiv ℝ G (s, κ y) (0, w)) ∧
      ∀ s ∈ I, InjOn (fun w => G (s, w)) (Metric.ball 0 r) := by
    intro s₀
    let Φ : ℝ × ℂ → ℝ × ℂ := fun a => (a.1, G a)
    have hΦs : ContDiffAt ℝ ∞ Φ (s₀, 0) := contDiffAt_fst.prodMk (hG s₀)
    let L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
      (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (fderiv ℝ G (s₀, 0))
    have hLinj : Injective L := (injective_iff_map_eq_zero L).2 fun ⟨r, w⟩ h => by
      obtain rfl : r = 0 := congrArg Prod.fst h
      have hw : fderiv ℝ G (s₀, 0) (0, w) = 0 := congrArg Prod.snd h
      exact Prod.ext rfl (hinj s₀ (hw.trans (map_zero (fderiv ℝ G (s₀, 0))).symm))
    let T : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
      (LinearEquiv.ofBijective (L : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
        ⟨hLinj, LinearMap.injective_iff_surjective.1 hLinj⟩).toContinuousLinearEquiv
    have hT : HasFDerivAt Φ (T : ℝ × ℂ →L[ℝ] ℝ × ℂ) (s₀, 0) :=
      hasFDerivAt_fst.prodMk ((hG s₀).differentiableAt (by simp)).hasFDerivAt
    let E := hΦs.toOpenPartialHomeomorph Φ hT (by simp)
    have hE : (s₀, (0 : ℂ)) ∈ E.source :=
      ContDiffAt.mem_toOpenPartialHomeomorph_source hΦs hT (by simp)
    have hDc : ∀ᶠ a in 𝓝 (s₀, (0 : ℂ)), Injective fun w : ℂ => fderiv ℝ G a (0, w) := by
      let P : ℝ × ℂ → ℂ →L[ℝ] ℂ := fun a =>
        (fderiv ℝ G a).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
      have hc : ContinuousAt P (s₀, 0) :=
        ((hG s₀).fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp continuousAt_const
      let T' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (P (s₀, 0) : ℂ →ₗ[ℝ] ℂ)
        ⟨hinj s₀, LinearMap.injective_iff_surjective.1 (hinj s₀)⟩).toContinuousLinearEquiv
      filter_upwards [hc.preimage_mem_nhds (ContinuousLinearEquiv.nhds T')] with a ha
      obtain ⟨e, he⟩ := ha
      have h : ∀ w, e w = fderiv ℝ G a (0, w) := fun w => DFunLike.congr_fun he w
      exact fun w w' hw => e.injective ((h w).trans (hw.trans (h w').symm))
    have hVev : ∀ᶠ a in 𝓝 (s₀, (0 : ℂ)), (a.1, κ.symm a.2) ∈ V s₀ := by
      have hc : ContinuousAt (fun a : ℝ × ℂ => (a.1, κ.symm a.2)) (s₀, 0) :=
        continuousAt_fst.prodMk ((κ.continuousAt_symm (hκx ▸ κ.map_source hx)).comp
          continuousAt_snd)
      refine hc.preimage_mem_nhds ((hV s₀).mem_nhds ?_)
      rw [show κ.symm 0 = x by rw [← hκx, κ.left_inv hx]]
      exact hxV s₀
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (inter_mem (inter_mem (E.open_source.mem_nhds hE) hDc) hVev)
    rw [← ball_prod_same] at hball
    refine ⟨Metric.ball s₀ δ, δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, hδ,
      fun s hs y hy hyr => ?_, fun s hs w hw w' hw' h => ?_⟩
    · have hmem := hball (show (s, κ y) ∈ _ from ⟨hs, mem_ball_zero_iff.2 hyr⟩)
      exact ⟨by simpa [κ.left_inv hy] using hmem.2, hmem.1.2⟩
    · exact congrArg Prod.snd (E.injOn (hball (show (s, w) ∈ _ from ⟨hs, hw⟩)).1.1
        (hball (show (s, w') ∈ _ from ⟨hs, hw'⟩)).1.1 (Prod.ext rfl h))
  choose I r hI hsI hr hgI hinjI using hgood
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover I hI
    fun s _ => mem_iUnion.2 ⟨s, hsI s⟩
  obtain ⟨R, hR, hRle⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i ∈ F, R ≤ r i := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨F.inf' hne r, (Finset.lt_inf'_iff hne).2 fun i _ => hr i,
        fun i hi => Finset.inf'_le r hi⟩
  have hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ i ∈ F, s ∈ I i := fun s hs => by
    simpa using hF hs
  let W : Set S.surface.carrier := (κ.source ∩ κ ⁻¹' Metric.ball 0 R) ∩ χ.source
  have hWo : IsOpen W := (κ.isOpen_inter_preimage Metric.isOpen_ball).inter χ.open_source
  have hxW : x ∈ W := ⟨⟨hx, by simp [hκx, hR]⟩, hx'⟩
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ∃ i, (s, y) ∈ V i ∧
      Injective fun w : ℂ => fderiv ℝ G (s, κ y) (0, w) := fun s hs y hy => by
    obtain ⟨i, hi, hsi⟩ := hcov s hs
    exact ⟨i, hgI i s hsi y hy.1.1 ((mem_ball_zero_iff.1 hy.1.2).trans_le (hRle i hi))⟩
  have hsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × S.surface.carrier => ζ q.1 q.2) (univ ×ˢ W) := by
    rintro ⟨s, y⟩ ⟨-, hy⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases lt_or_ge s 0 with hs | hs
    · refine (ContMDiffAt.comp (I' := 𝓡 2) (g := κ) (f := Prod.snd) (s, y)
        (hκs.contMDiffAt (κ.open_source.mem_nhds hy.1.1)) contMDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds
        (show (s, y) ∈ Iio (0 : ℝ) ×ˢ (univ : Set S.surface.carrier) from ⟨hs, mem_univ _⟩)]
        with q hq
      exact congrFun (hζl _ (mem_Iio.1 hq.1).le) q.2
    rcases lt_or_ge 1 s with hs' | hs'
    · refine (ContMDiffAt.comp (I' := 𝓡 2) (g := χ) (f := Prod.snd) (s, y)
        (hχs.contMDiffAt (χ.open_source.mem_nhds hy.2)) contMDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (s, y) ∈ Ioi (1 : ℝ) ×ˢ (univ : Set S.surface.carrier) from ⟨hs', mem_univ _⟩)]
        with q hq
      exact congrFun (hζr _ (mem_Ioi.1 hq.1).le) q.2
    obtain ⟨i, hi, -⟩ := hin s ⟨hs, hs'⟩ y hy
    exact (hζV i).contMDiffAt ((hV i).mem_nhds hi)
  have hint : ∀ s, ∀ y ∈ W,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (structurePath C₀ C₁ s).Curve) (ζ s) y := fun s y hy => by
    rcases lt_or_ge s 0 with hs | hs
    · rw [hζl s hs.le]
      exact C₀.mdifferentiableAt_congr_of_coefficient_eqOn
        (coefficient_structurePath_zero C₀ C₁ (by linarith))
        (((contMDiffOn_of_mem_maximalAtlas hκ).contMDiffAt
          (κ.open_source.mem_nhds hy.1.1)).mdifferentiableAt (by simp))
    rcases lt_or_ge 1 s with hs' | hs'
    · rw [hζr s hs'.le]
      exact C₀.mdifferentiableAt_congr_of_coefficient_eqOn
        (coefficient_structurePath_one C₀ C₁ (by linarith))
        (((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt
          (χ.open_source.mem_nhds hy.2)).mdifferentiableAt (by simp))
    obtain ⟨i, hi, -⟩ := hin s ⟨hs, hs'⟩ y hy
    exact hiV i _ hi
  have hbij : ∀ s, ∀ y ∈ W, Bijective (coordinateDifferential (ζ s) y) := fun s y hy => by
    rcases lt_or_ge s 0 with hs | hs
    · rw [hζl s hs.le]
      exact hκb y hy.1.1
    rcases lt_or_ge 1 s with hs' | hs'
    · rw [hζr s hs'.le]
      exact hχb y hy.2
    obtain ⟨i, hi, hj⟩ := hin s ⟨hs, hs'⟩ y hy
    let M : ℂ →L[ℝ] ℂ := (fderiv ℝ G (s, κ y)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
    have hM : Bijective M :=
      ⟨hj, LinearMap.injective_iff_surjective.1 (show Injective (M : ℂ →ₗ[ℝ] ℂ) from hj)⟩
    have he : (coordinateDifferential (ζ s) y : _ → ℂ) = M ∘ coordinateDifferential κ y :=
      funext fun u => coordinateDifferential_slice (hV i) (hζV i) hκs hκi hy.1.1 hi u
    rw [he]
    exact hM.comp (hκb y hy.1.1)
  have hinjW : ∀ s, InjOn (ζ s) W := fun s y hy y' hy' h => by
    rcases lt_or_ge s 0 with hs | hs
    · rw [hζl s hs.le] at h
      exact κ.injOn hy.1.1 hy'.1.1 h
    rcases lt_or_ge 1 s with hs' | hs'
    · rw [hζr s hs'.le] at h
      exact χ.injOn hy.2 hy'.2 h
    obtain ⟨i, hi, hsi⟩ := hcov s ⟨hs, hs'⟩
    refine κ.injOn hy.1.1 hy'.1.1 (hinjI i s hsi
      (Metric.ball_subset_ball (hRle i hi) hy.1.2) (Metric.ball_subset_ball (hRle i hi) hy'.1.2) ?_)
    show ζ s (κ.symm (κ y)) = ζ s (κ.symm (κ y'))
    rwa [κ.left_inv hy.1.1, κ.left_inv hy'.1.1]
  have hζs : ∀ s, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (ζ s) W := fun s =>
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy => ⟨mem_univ _, hy⟩
  have hopen : ∀ s, IsOpenMap (W.domRestrict (ζ s)) := fun s A hA => by
    have hA' : IsOpen ((Subtype.val : W → S.surface.carrier) '' A) :=
      hWo.isOpenMap_subtype_val A hA
    rw [show W.domRestrict (ζ s) '' A = ζ s '' ((Subtype.val : W → S.surface.carrier) '' A) by
      rw [image_image]; rfl]
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨_, ⟨⟨y, hy⟩, hyA, rfl⟩, rfl⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (ζ s) y :=
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        ((hWo.eventually_mem hy).mono fun z hz => (hζs s).contMDiffAt (hWo.mem_nhds hz))
        (hbij s y hy)
    refine ⟨ζ s '' (Φ.source ∩ Subtype.val '' A), image_mono inter_subset_right, ?_,
      mem_image_of_mem _ ⟨hyΦ, mem_image_of_mem _ hyA⟩⟩
    rw [(hΦ.mono inter_subset_left).image_eq]
    exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hA')
      inter_subset_left
  have : Nonempty S.surface.carrier := ⟨x⟩
  exact ⟨fun s => OpenPartialHomeomorph.ofContinuousOpenRestrict (hinjW s).toPartialEquiv
      (hζs s).continuousOn (hopen s) hWo, W, hWo, hxW, fun _ => rfl, hsmooth, hint, hζx, hζd,
    hζl, hζr⟩

end FarTopology.ConformalBlocks

end
