import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.EndCoordinate
import Canon.Other.Proofs.Lemmas.Topology.LocallyInjective
import Canon.Other.Proofs.Lemmas.Topology.SectionCovering

/-!
# The slices in the bent coordinate

The bent coordinate is a bijection of the plane on each slice, its modulus `T` is not real, and
the height of the bent model over a fixed value of it falls strictly as the depth grows: it cannot
take a value twice, and it falls at the regular pair.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsEndCoordinate.bijective`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsEndCoordinate.endHeight_lt`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt LatticeCusp
open scoped QuadraticAlgebra

/-- The height above which the bend reaches the scaled developed slice point. -/
def endHeight (Q : ℝ → Parameters) (u : ℝ → ℂ) (K : ℝ × ℝ × ℂ → ℂ) (x : ℝ × ℝ × ℂ) : ℝ :=
  ‖endScale (u x.1)‖ * (sliceImage Q x.1 x.2.1 x.2.2).height / Real.exp (u x.1 * K x).re

/-- The horizontal coordinates of the longitude and the meridian span the plane with a compact
fundamental domain. -/
theorem exists_compact_fundamental :
    ∃ B : Set ℂ, IsCompact B ∧ ∀ z : ℂ, ∃ y ∈ B, ∃ n j : ℤ,
      z = y + (n * 1 + j * toComplex longitude) := by
  refine ⟨(fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * toComplex longitude) '' (Icc 0 1 ×ˢ Icc 0 1),
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop), fun z => ?_⟩
  set b := z.im / (2 * √3)
  refine ⟨_, ⟨(Int.fract z.re, Int.fract b), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ⌊z.re⌋, ⌊b⌋, ?_⟩
  have hb : z.im = (Int.fract b + ⌊b⌋) * (2 * √3) := by
    rw [Int.fract_add_floor]; simp only [b]; field_simp
  apply Complex.ext <;> simp [toComplex_longitude]
  linear_combination hb

namespace IsEndPath

variable {Q : ℝ → Parameters} {u w : ℝ → ℂ} (hQ : IsEndPath Q u w)
include hQ

/-- The scale is not zero. -/
theorem endScale_ne_zero (t : ℝ) : endScale (u t) ≠ 0 := by
  rcases lt_or_ge 0 t with ht | ht
  · intro h
    refine hQ.eigen_sub_inv_ne_zero ht ?_
    rw [hQ.eigen_eq, ← Complex.exp_neg, ← neg_div, ← mul_endScale, h, mul_zero]
  · rw [(hQ.of_nonpos t ht).2.1, endScale_zero]
    exact one_ne_zero

end IsEndPath

namespace IsEndCoordinate

variable {Q : ℝ → Parameters} {u w : ℝ → ℂ} {K : ℝ × ℝ × ℂ → ℂ} {T : ℝ → ℂ}
  (hQ : IsEndPath Q u w) (hK : IsEndCoordinate Q u w K T)
include hQ hK

omit hQ in
/-- The coordinate of one slice is continuous. -/
theorem continuous_slice (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) :
    Continuous fun z => K (t, e, z) :=
  hK.continuousOn.comp_continuous (f := fun z : ℂ => (t, e, z)) (by fun_prop)
    fun _ => ⟨trivial, he, trivial⟩

omit hQ in
/-- The coordinate moves with the cusp shifts. -/
theorem add_lattice (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) (n j : ℤ) :
    K (t, e, z + (n * 1 + j * toComplex longitude)) = K (t, e, z) + (n * 1 + j * T t) := by
  have key : ∀ a b : ℂ, (∀ y, K (t, e, y + a) = K (t, e, y) + b) →
      ∀ (k : ℤ) (y : ℂ), K (t, e, y + k * a) = K (t, e, y) + k * b := by
    intro a b hab k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro y
      rw [show y + ((k + 1 : ℤ) : ℂ) * a = y + (k : ℤ) * a + a by push_cast; ring, hab, ih]
      push_cast
      ring
    | pred k ih =>
      intro y
      have h := hab (y + ((-k - 1 : ℤ) : ℂ) * a)
      rw [show y + ((-k - 1 : ℤ) : ℂ) * a + a = y + (-k : ℤ) * a by push_cast; ring, ih] at h
      push_cast at h ⊢
      linear_combination -h
  rw [← add_assoc, key _ _ (hK.add_longitude t e he), key _ _ (hK.add_one t e he), add_assoc]

/-- The coordinate is locally injective on each slice. -/
theorem exists_nhds_injOn (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) :
    ∃ V ∈ 𝓝 z, InjOn (fun y => K (t, e, y)) V := by
  obtain ⟨V, hVo, hzV, hinj⟩ := hQ.exists_nhds_injOn he z
  refine ⟨V, hVo.mem_nhds hzV, fun a ha b hb hab => hinj t ha hb ?_⟩
  have h := congrArg (bendBase (u t)) hab
  simp only [hK.bendBase_eq t e he] at h
  exact mul_left_cancel₀ (hQ.endScale_ne_zero t) h

/-- The coordinate of each slice is a local homeomorphism of the plane. -/
theorem isLocalHomeomorph_slice (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) :
    IsLocalHomeomorph fun z => K (t, e, z) :=
  isLocalHomeomorph_of_locallyInjective (E := ℂ) IsOpenEmbedding.id IsOpenEmbedding.id
    (hK.continuous_slice t he) (hK.exists_nhds_injOn hQ t he)

/-- The modulus is not real. -/
theorem im_modulus_ne_zero (t : ℝ) : (T t).im ≠ 0 := by
  intro h0
  have he : sliceBound / 2 ∈ Ioo 0 sliceBound := by norm_num [sliceBound]
  obtain ⟨B, hB, hcov⟩ := exists_compact_fundamental
  set f := fun z => K (t, sliceBound / 2, z)
  obtain ⟨y₀, hy₀, -⟩ := hcov 0
  obtain ⟨m, hm, hmax⟩ := hB.exists_isMaxOn ⟨y₀, hy₀⟩
    (Complex.continuous_im.comp (hK.continuous_slice t he)).continuousOn
  have hle : ∀ z, (f z).im ≤ (f m).im := fun z => by
    obtain ⟨y, hy, n, j, rfl⟩ := hcov z
    simp only [f, hK.add_lattice t he]
    simpa [h0] using hmax hy
  have hmem := ((hK.isLocalHomeomorph_slice hQ t he).isOpenMap.isOpen_range).mem_nhds
    (mem_range_self m)
  have hev := ContinuousAt.preimage_mem_nhds (x := (0 : ℝ))
    (f := fun s : ℝ => f m + s * Complex.I) (by fun_prop) (by simpa using hmem)
  obtain ⟨s, ⟨z, hz⟩, hs⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (nhdsWithin_le_nhds hev) (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))
  have h := hle z
  simp only [f] at h hz ⊢
  rw [hz] at h
  simp at h
  exact absurd h (not_le.2 hs)

/-- The coordinate is a bijection of the plane on each slice. -/
theorem bijective (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) :
    Function.Bijective fun z => K (t, e, z) := by
  set f := fun z => K (t, e, z) with hf
  have hloc : IsLocalHomeomorph f := hK.isLocalHomeomorph_slice hQ t he
  obtain ⟨B, hB, hcov⟩ := exists_compact_fundamental
  obtain ⟨r, hr, hball⟩ := hloc.exists_ball_subset_image hB
  refine IsCoveringMap.bijective_of_simplyConnected
    (hloc.isCoveringMap_of_ball_subset_image (T2Space.isSeparatedMap f) hr fun x => ?_)
  obtain ⟨y, hy, n, j, rfl⟩ := hcov x
  set a := (n : ℂ) * 1 + j * toComplex longitude
  set b := (n : ℂ) * 1 + j * T t
  have hfa : ∀ z, f (z + a) = f z + b := fun z => hK.add_lattice t he z n j
  obtain ⟨W, hWo, hyW, hinj, hW⟩ := hball y hy
  refine ⟨(· + a) '' W, (Homeomorph.addRight a).isOpenMap _ hWo, ⟨y, hyW, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    simp only [hfa, add_left_inj] at hpq
    rw [hinj hp hq hpq]
  · intro v hv
    obtain ⟨p, hp, hpv⟩ := hW (show v - b ∈ Metric.ball (f y) r by
      rw [hfa] at hv
      rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
      rwa [show v - b - f y = v - (f y + b) by ring])
    exact ⟨p + a, ⟨p, hp, rfl⟩, by rw [hfa, hpv, sub_add_cancel]⟩

omit hK in
/-- The height is continuous. -/
theorem continuousOn_endHeight (hKc : ContinuousOn K endDomain) :
    ContinuousOn (endHeight Q u K) endDomain := by
  have hu : Continuous fun x : ℝ × ℝ × ℂ => u x.1 := hQ.continuous_length.comp continuous_fst
  exact ((continuous_endScale.comp hu).norm.continuousOn.mul
    (continuous_height.comp_continuousOn hQ.continuousOn_sliceImage)).div
      (Real.continuous_exp.comp_continuousOn
        (Complex.continuous_re.comp_continuousOn (hu.continuousOn.mul hKc)))
      fun x _ => (Real.exp_pos _).ne'

omit hK in
/-- The height is positive. -/
theorem endHeight_pos (x : ℝ × ℝ × ℂ) : 0 < endHeight Q u K x :=
  div_pos (mul_pos (norm_pos_iff.2 (hQ.endScale_ne_zero _)) (UpperHalfSpace3.height_pos _))
    (Real.exp_pos _)

/-- Two slice points of one parameter with one coordinate and one height have one developed
point. -/
theorem sliceImage_eq {t e e' : ℝ} (he : e ∈ Ioo 0 sliceBound) (he' : e' ∈ Ioo 0 sliceBound)
    {z z' : ℂ} (h : K (t, e, z) = K (t, e', z'))
    (hh : endHeight Q u K (t, e, z) = endHeight Q u K (t, e', z')) :
    sliceImage Q t e z = sliceImage Q t e' z' := by
  have hb := congrArg (bendBase (u t)) h
  rw [hK.bendBase_eq t e he, hK.bendBase_eq t e' he'] at hb
  refine UpperHalfSpace3.ext (mul_left_cancel₀ (hQ.endScale_ne_zero t) hb) ?_
  simp only [endHeight, h] at hh
  have h1 : ‖endScale (u t)‖ ≠ 0 := norm_ne_zero_iff.2 (hQ.endScale_ne_zero t)
  field_simp at hh
  exact hh

/-- The height is invariant under the cusp shifts. -/
theorem endHeight_add (t : ℝ) {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) :
    endHeight Q u K (t, e, z + 1) = endHeight Q u K (t, e, z) ∧
      endHeight Q u K (t, e, z + toComplex longitude) = endHeight Q u K (t, e, z) := by
  obtain ⟨-, h1, -, h2⟩ := hQ.endFactor_sliceImage_add t he z
  have hexp : ∀ a b : ℂ, Real.exp (a + b).re = Real.exp a.re * Real.exp b.re := fun a b => by
    rw [Complex.add_re, Real.exp_add]
  simp only [endHeight, hK.add_one t e he, hK.add_longitude t e he, mul_add, mul_one,
    hK.mul_modulus, hexp, h1, h2]
  constructor <;> field_simp

/-- The inverse of the coordinate is continuous in parameter, depth and value. -/
theorem exists_inverse : ∃ Z : ℝ × ℝ × ℂ → ℂ, ContinuousOn Z endDomain ∧
    ∀ t, ∀ e ∈ Ioo 0 sliceBound, ∀ ζ, K (t, e, Z (t, e, ζ)) = ζ := by
  choose! Z hZ using fun x : ℝ × ℝ × ℂ => fun hx : x ∈ endDomain =>
    (hK.bijective hQ x.1 hx.2.1).2 x.2.2
  refine ⟨Z, ?_, fun t e he ζ => hZ (t, e, ζ) ⟨trivial, he, trivial⟩⟩
  have hopen : IsOpen endDomain := isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)
  set G : ℝ × ℝ × ℂ → ℝ × ℝ × ℂ := fun x => (x.1, x.2.1, K x)
  have hGc : ContinuousOn G endDomain :=
    continuousOn_fst.prodMk ((continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)).prodMk
      hK.continuousOn)
  have hGinj : InjOn G endDomain := fun a ha b hb hab => by
    simp only [G, Prod.mk.injEq] at hab
    obtain ⟨h1, h2, h3⟩ := hab
    refine Prod.ext h1 (Prod.ext h2 ((hK.bijective hQ a.1 ha.2.1).1 ?_))
    show K (a.1, a.2.1, a.2.2) = K (a.1, a.2.1, b.2.2)
    rw [show (a.1, a.2.1, b.2.2) = b by rw [h1, h2]]
    exact h3
  refine continuousOn_iff'.2 fun O hO => ⟨G '' (endDomain ∩ (fun x => x.2.2) ⁻¹' O),
    isOpen_image_of_continuousOn_injOn (hopen.inter (hO.preimage (by fun_prop)))
      (hGc.mono inter_subset_left) (hGinj.mono inter_subset_left), ?_⟩
  ext x
  constructor
  · rintro ⟨hxO, hx⟩
    exact ⟨⟨(x.1, x.2.1, Z x), ⟨⟨trivial, hx.2.1, trivial⟩, hxO⟩, by simp [G, hZ x hx]⟩, hx⟩
  · rintro ⟨⟨y, ⟨hy, hyO⟩, rfl⟩, hx⟩
    refine ⟨?_, hx⟩
    have hy' : G (y.1, y.2.1, Z (G y)) = G y := Prod.ext rfl (Prod.ext rfl (hZ (G y) hx))
    have hmem : ((y.1, y.2.1, Z (G y)) : ℝ × ℝ × ℂ) ∈ endDomain := ⟨trivial, hy.2.1, trivial⟩
    have h : (y.1, y.2.1, Z (G y)) = y := hGinj hmem hy hy'
    have hz : Z (G y) = y.2.2 := congrArg (fun x => x.2.2) h
    rw [mem_preimage, hz]
    exact hyO

/-- Over one value of the coordinate the height falls strictly as the depth grows. -/
theorem endHeight_lt (t : ℝ) {e e' : ℝ} (he : e ∈ Ioo 0 sliceBound)
    (he' : e' ∈ Ioo 0 sliceBound) (hee : e < e') {z z' : ℂ} (h : K (t, e, z) = K (t, e', z')) :
    endHeight Q u K (t, e', z') < endHeight Q u K (t, e, z) := by
  obtain ⟨Z, hZc, hZ⟩ := hK.exists_inverse hQ
  have hopen : IsOpen endDomain := isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)
  set ζ := K (t, e', z')
  have hzc : ∀ {s e}, e ∈ Ioo 0 sliceBound → ∀ y, K (s, e, y) = ζ → Z (s, e, ζ) = y :=
    fun hs y hy => (hK.bijective hQ _ hs).1 ((hZ _ _ hs ζ).trans hy.symm)
  set φ := fun (s d : ℝ) => endHeight Q u K (s, d, Z (s, d, ζ))
  have hφ : ∀ s, InjOn (φ s) (Ioo 0 sliceBound) := fun s => by
    have hmk : ContinuousOn (fun d : ℝ => (s, d, Z (s, d, ζ))) (Ioo 0 sliceBound) :=
      continuousOn_const.prodMk (continuousOn_id.prodMk
        (hZc.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
          fun d hd => ⟨trivial, hd, trivial⟩))
    refine injOn_of_locallyInjOn_real ((continuousOn_endHeight hQ hK.continuousOn).comp hmk
      fun d hd => ⟨trivial, hd, trivial⟩) fun d hd => ?_
    -- the developing map is injective near the slice point
    obtain ⟨N, hN, hNemb⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1
      (hQ.isPositive s).isLocalHomeomorph_developing (slicePoint d (Z (s, d, ζ)))
    have hat : ContinuousAt (fun r : ℝ => slicePoint r (Z (s, r, ζ))) d :=
      (continuousOn_slicePoint.comp (continuousOn_id.prodMk ((continuous_snd.comp
        continuous_snd).comp_continuousOn hmk)) fun r hr => ⟨hr, trivial⟩).continuousAt
        (Ioo_mem_nhds hd.1 hd.2)
    refine ⟨_, hat hN, fun a ha b hb hab => ?_⟩
    have hs := hK.sliceImage_eq hQ ha.1 hb.1 ((hZ s a ha.1 ζ).trans (hZ s b hb.1 ζ).symm) hab
    have hp : (⟨_, ha.2⟩ : N) = ⟨_, hb.2⟩ := hNemb.injective hs
    have hd' := congrArg depth (congrArg Subtype.val hp)
    rwa [(slicePoint_spec ha.1 _).2.2, (slicePoint_spec hb.1 _).2.2] at hd'
  have hc : ∀ {d}, d ∈ Ioo 0 sliceBound → Continuous fun s => φ s d := fun hd =>
    (continuousOn_endHeight hQ hK.continuousOn).comp_continuous (continuous_id.prodMk
      (continuous_const.prodMk (hZc.comp_continuous (f := fun s : ℝ => (s, _, ζ)) (by fun_prop)
        fun _ => ⟨trivial, hd, trivial⟩))) fun _ => ⟨trivial, hd, trivial⟩
  -- at the regular pair it falls
  have h0 : φ 0 e' < φ 0 e := by
    have hz : ∀ {d}, d ∈ Ioo 0 sliceBound → Z (0, d, ζ) = ζ := fun hd =>
      hzc hd ζ ((hK.of_nonpos 0 le_rfl).2 _ hd ζ)
    have hval : ∀ {d}, d ∈ Ioo 0 sliceBound → φ 0 d = (slicePoint d ζ).height := fun hd => by
      simp [φ, endHeight, hz hd, hQ.sliceImage_of_nonpos le_rfl, (hQ.of_nonpos 0 le_rfl).2.1,
        endScale_zero]
    rw [hval he, hval he']
    obtain ⟨h1, h2, h3⟩ := slicePoint_spec he ζ
    obtain ⟨h1', h2', h3'⟩ := slicePoint_spec he' ζ
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with heq | hlt
    · exact hee.ne (h3 ▸ h3' ▸ congrArg depth (UpperHalfSpace3.ext (h2.trans h2'.symm) heq))
    · have := strictAnti_depth (by linarith) hlt (h2.trans h2'.symm)
      linarith
  have ht : φ t e' < φ t e := by
    by_contra hle
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value₂ (trivial : (0 : ℝ) ∈ univ)
      (trivial : t ∈ univ) (hc he').continuousOn (hc he).continuousOn h0.le (not_lt.1 hle)
    exact hee.ne (hφ s he he' hs.symm)
  simpa only [φ, hzc he z h, hzc he' z' rfl] using ht

end IsEndCoordinate

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
