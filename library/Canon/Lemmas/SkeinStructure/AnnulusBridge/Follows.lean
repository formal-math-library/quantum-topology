/-
Framed curves of bands which are upright in a cube and follow given bands outside it.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.ChartField
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Bands that follow given bands outside a set

A family `b` follows `bp` outside a set `K` if near every point of its centre lines it is upright
over `K` or is `bp` run forward affinely with the same side across.  One field, made of the
normal of the bands and the upward field, frames all such families, and outside `K` they show
the framed points of `bp`.

## Main results

* `SkeinStructure.BandBridge.exists_bump`: the cut-off of the upward field.
* `SkeinStructure.BandBridge.bandClass_eq_mixField`: the class of such a family.
* `SkeinStructure.BandBridge.agreeOff_of_follows`, `showsPicture_of_arcs`: the framed points.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein SelfLinkingOrder Filter Topology
open Knot (cross contDiff_cross)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ} {F : Set ℂ} {J : R3 → R3} {K : Set R3} {χ : R3 → ℝ}
  {bp : Fin n → ℝ × ℝ → R3} {b : Fin m → ℝ × ℝ → R3}

/-- The horizontal area of a band seen through `J` at a point of its centre line. -/
def area (J : R3 → R3) (b : Fin m → ℝ × ℝ → R3) (i : Fin m) (s : ℝ) : ℝ :=
  flatArea J (b i (s, 0)) (deriv (level b 0 i) s) (side b 0 i s)

/-- The bands are upright over `K`: their horizontal area is positive there. -/
def StandsUp (J : R3 → R3) (K : Set R3) (b : Fin m → ℝ × ℝ → R3) : Prop :=
  ∀ i s, b i (s, 0) ∈ K → 0 < area J b i s

/-- The bands follow `bp` outside `K`: near each point of a centre line they are upright over `K`
or are `bp` run forward affinely. -/
def Follows (J : R3 → R3) (K : Set R3) (bp : Fin n → ℝ × ℝ → R3) (b : Fin m → ℝ × ℝ → R3) :
    Prop :=
  ∀ i s, (b i (s, 0) ∈ K ∧ 0 < area J b i s) ∨ ∃ (j : Fin n) (a w : ℝ), 0 < w ∧
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b i q = bp j (a + w * q.1, q.2)

/-- The normal of the bands mixed with the upward field. -/
def mixField (χ : R3 → ℝ) (J : R3 → R3) (b : Fin m → ℝ × ℝ → R3) (i : Fin m) (s : ℝ) : R3 :=
  (1 - χ (b i (s, 0))) • unitNormal (deriv (level b 0 i) s) (side b 0 i s) +
    χ (b i (s, 0)) • upField J (b i (s, 0))

/-- Derivatives of a band which is another one run affinely in both directions. -/
theorem deriv_of_eventually_eq_affine (hp : IsBandsIn F bp) (hb : IsBandsIn F b) {i : Fin m}
    {s : ℝ} {j : Fin n} {a w e : ℝ}
    (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b i q = bp j (a + w * q.1, e * q.2)) :
    b i (s, 0) = bp j (a + w * s, 0) ∧
      deriv (level b 0 i) s = w • deriv (level bp 0 j) (a + w * s) ∧
      side b 0 i s = e • side bp 0 j (a + w * s) := by
  have hA : HasFDerivAt (fun q : ℝ × ℝ => ((a + w * q.1, e * q.2) : ℝ × ℝ))
      ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
    ((hasFDerivAt_fst.const_mul w).const_add a).prodMk (hasFDerivAt_snd.const_mul e)
  have hd : fderiv ℝ (b i) (s, 0) = (fderiv ℝ (bp j) (a + w * s, e * 0)).comp
      ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      (f := fun q : ℝ × ℝ => bp j (a + w * q.1, e * q.2)) h]
    exact (((hp.contDiff j).differentiable (by simp)
      (a + w * s, e * 0)).hasFDerivAt.comp (s, 0) hA).fderiv
  rw [mul_zero] at hd
  refine ⟨by simpa using h.self_of_nhds, ?_, ?_⟩
  · rw [hb.deriv_level, hp.deriv_level, hd, ← map_smul]
    simp
  · rw [side, side, hd, ← map_smul]
    simp

/-- Derivatives of a band which is another one run affinely along. -/
theorem deriv_of_eventually_eq (hp : IsBandsIn F bp) (hb : IsBandsIn F b) {i : Fin m} {s : ℝ}
    {j : Fin n} {a w : ℝ} (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b i q = bp j (a + w * q.1, q.2)) :
    b i (s, 0) = bp j (a + w * s, 0) ∧
      deriv (level b 0 i) s = w • deriv (level bp 0 j) (a + w * s) ∧
      side b 0 i s = side bp 0 j (a + w * s) := by
  simpa using deriv_of_eventually_eq_affine hp hb (e := 1) (by simpa using h)

/-- The area of a band which is another one run forward affinely. -/
theorem area_of_eventually_eq (hp : IsBandsIn F bp) (hb : IsBandsIn F b) {i : Fin m} {s : ℝ}
    {j : Fin n} {a w : ℝ} (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b i q = bp j (a + w * q.1, q.2)) :
    area J b i s = w * area J bp j (a + w * s) := by
  obtain ⟨e1, e2, e3⟩ := deriv_of_eventually_eq hp hb h
  rw [area, area, e1, e2, e3]
  have := flatArea_smul J (bp j (a + w * s, 0)) (deriv (level bp 0 j) (a + w * s))
    (side bp 0 j (a + w * s)) w 1
  simpa using this

/-- A band family follows itself. -/
theorem follows_self : Follows J K bp bp := fun i s =>
  Or.inr ⟨i, 0, 1, one_pos, Eventually.of_forall fun q => by simp⟩

/-- The area is continuous and periodic. -/
theorem continuous_area (hJ : ContDiff ℝ ∞ J) (hb : IsBandsIn F b) (i : Fin m) :
    Continuous (area J b i) ∧ Periodic (area J b i) 1 := by
  have h0 := hb.isCurvesIn_level abs_zero_le_one
  have hd : Continuous (fderiv ℝ J) := hJ.continuous_fderiv (by simp)
  have hf : Continuous fun s => fderiv ℝ J (b i (s, 0)) :=
    hd.comp ((hb.contDiff i).continuous.comp (Continuous.prodMk_left 0))
  have hT := (h0.1.contDiff i).continuous_deriv (by simp)
  have hS := (h0.1.contDiff_field i).continuous
  refine ⟨?_, fun s => ?_⟩
  · exact (((PiLp.continuous_apply 2 _ 0).comp (hf.clm_apply hT)).mul
      ((PiLp.continuous_apply 2 _ 1).comp (hf.clm_apply hS))).sub
      (((PiLp.continuous_apply 2 _ 1).comp (hf.clm_apply hT)).mul
        ((PiLp.continuous_apply 2 _ 0).comp (hf.clm_apply hS)))
  · simp only [area, h0.1.periodic_deriv i s, h0.1.periodic_field i s, hb.1.2.1 i s 0]

/-- **The cut-off.**  Bands upright over a closed set `K` are upright wherever a suitable cut-off
of `K` does not vanish. -/
theorem exists_bump (hJ : ContDiff ℝ ∞ J) (hp : IsBandsIn F bp) (hK : IsClosed K)
    (hs : StandsUp J K bp) :
    ∃ χ : R3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ K, χ x = 1) ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      ∀ j s, χ (bp j (s, 0)) ≠ 0 → 0 < area J bp j s := by
  set B : Set R3 := ⋃ j, (fun s => bp j (s, 0)) '' (Icc 0 1 ∩ {s | area J bp j s ≤ 0}) with hB
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.inter_right (isClosed_le (continuous_area hJ hp j).1 continuous_const)).image
      ((hp.contDiff j).continuous.comp (Continuous.prodMk_left 0))).isClosed
  have hd : Disjoint B K := by
    rw [disjoint_left]
    intro x hx hxK
    obtain ⟨j, s, ⟨-, hle⟩, rfl⟩ := mem_iUnion.1 hx
    exact absurd (hs j s hxK) (not_lt.2 hle)
  obtain ⟨f, hf0, hf1, hfI⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, R3) (n := (⊤ : ℕ∞)) hBc hK hd
  refine ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, fun x hx => hf1 hx, hfI, fun j s hne => ?_⟩
  by_contra hle
  refine hne (hf0 (mem_iUnion.2 ⟨j, Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
    ?_⟩, ?_⟩))
  · show area J bp j (Int.fract s) ≤ 0
    rw [Int.fract, ← mul_one (⌊s⌋ : ℝ), (continuous_area hJ hp j).2.sub_int_mul_eq]
    exact not_lt.1 hle
  · show bp j (Int.fract s, 0) = bp j (s, 0)
    rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, hp.1.apply_add_int]

/-- A cut-off of `K` for the bands `bp`. -/
def IsBump (J : R3 → R3) (K : Set R3) (bp : Fin n → ℝ × ℝ → R3) (χ : R3 → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x ∈ K, χ x = 1) ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
    ∀ j s, χ (bp j (s, 0)) ≠ 0 → 0 < area J bp j s

/-- The mixed field is transverse to a family that follows. -/
theorem det_mixField_pos (hp : IsBandsIn F bp) (hb : IsBandsIn F b) (hχ : IsBump J K bp χ)
    (h : Follows J K bp b) (i : Fin m) (s : ℝ) :
    0 < det3E (deriv (level b 0 i) s) (side b 0 i s) (mixField χ J b i s) := by
  rw [mixField, det3E_combo, det3E_upField]
  set c := χ (b i (s, 0)) with hc
  obtain ⟨hc0, hc1⟩ := hχ.2.2.1 (b i (s, 0))
  have hN : 0 < det3E (deriv (level b 0 i) s) (side b 0 i s)
      (unitNormal (deriv (level b 0 i) s) (side b 0 i s)) := by
    have hne := cross_ne_zero_of_indep (hb.indep_side i s abs_zero_le_one)
    have := det3E_combo (deriv (level b 0 i) s) (side b 0 i s)
      (cross (deriv (level b 0 i) s) (side b 0 i s)) 0
      ‖cross (deriv (level b 0 i) s) (side b 0 i s)‖⁻¹ 0
    simp only [smul_zero, add_zero, zero_mul] at this
    rw [unitNormal, this, det3E_cross]
    positivity
  rcases eq_or_ne c 0 with h0 | h0
  · simp [h0, hN]
  have hA : 0 < area J b i s := by
    rcases h i s with hK' | ⟨j, a, w, hw, hev⟩
    · exact hK'.2
    · rw [area_of_eventually_eq hp hb hev]
      exact mul_pos hw (hχ.2.2.2 j _ ((deriv_of_eventually_eq hp hb hev).1 ▸ h0))
  have : 0 < c * area J b i s := mul_pos (lt_of_le_of_ne hc0 (Ne.symm h0)) hA
  show 0 < _ + c * area J b i s
  nlinarith

/-- The mixed field is smooth and periodic. -/
theorem mixField_regular (hJ : ContDiff ℝ ∞ J) (hb : IsBandsIn F b) (hχ : IsBump J K bp χ)
    (i : Fin m) : ContDiff ℝ ∞ (mixField χ J b i) ∧ Periodic (mixField χ J b i) 1 := by
  have h0 := hb.isCurvesIn_level abs_zero_le_one
  have hT : ContDiff ℝ ∞ (deriv (level b 0 i)) := (h0.1.contDiff i).deriv'
  have hX : ContDiff ℝ ∞ fun s => cross (deriv (level b 0 i) s) (side b 0 i s) :=
    contDiff_cross hT (h0.1.contDiff_field i)
  have hne : ∀ s, cross (deriv (level b 0 i) s) (side b 0 i s) ≠ 0 := fun s =>
    cross_ne_zero_of_indep (hb.indep_side i s abs_zero_le_one)
  have hN : ContDiff ℝ ∞ fun s => unitNormal (deriv (level b 0 i) s) (side b 0 i s) :=
    ((hX.norm ℝ hne).inv fun s => norm_ne_zero_iff.2 (hne s)).smul hX
  have hc : ContDiff ℝ ∞ fun s : ℝ => b i (s, 0) :=
    (hb.contDiff i).comp (contDiff_id.prodMk contDiff_const)
  refine ⟨((contDiff_const.sub (hχ.1.comp hc)).smul hN).add
    ((hχ.1.comp hc).smul ((contDiff_upField hJ).comp hc)), fun s => ?_⟩
  simp only [mixField, h0.1.periodic_deriv i s, h0.1.periodic_field i s, hb.1.2.1 i s 0]

/-- The centre lines with the mixed field. -/
theorem isCurvesIn_mixField (hJ : ContDiff ℝ ∞ J) (hp : IsBandsIn F bp) (hb : IsBandsIn F b)
    (hχ : IsBump J K bp χ) (h : Follows J K bp b) :
    IsCurvesIn F (level b 0) (mixField χ J b) :=
  hb.isCurvesIn_transverse (fun i => (mixField_regular hJ hb hχ i).1)
    (fun i => (mixField_regular hJ hb hχ i).2) fun i s => (det_mixField_pos hp hb hχ h i s).ne'

/-- The mixed field gives the class of the bands. -/
theorem bandClass_eq_mixField (hJ : ContDiff ℝ ∞ J) (hp : IsBandsIn F bp) (hb : IsBandsIn F b)
    (hχ : IsBump J K bp χ) (h : Follows J K bp b) :
    bandClass F b hb =
      curveClass F (level b 0) (mixField χ J b) (isCurvesIn_mixField hJ hp hb hχ h) :=
  bandClass_eq_of_transverse hb (fun i => (mixField_regular hJ hb hχ i).1)
    (fun i => (mixField_regular hJ hb hχ i).2) fun i s => (det_mixField_pos hp hb hχ h i s).ne'

/-- The framed points of the centre lines with the mixed field. -/
def mixPoints (χ : R3 → ℝ) (J : R3 → R3) (b : Fin m → ℝ × ℝ → R3) : Set (R3 × R3 × R3) :=
  (closedCurves (level b 0) (mixField χ J b)).points

/-- A framed point of the centre lines. -/
theorem mem_mixPoints {q : R3 × R3 × R3} :
    q ∈ mixPoints χ J b ↔ ∃ i s, ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧
      q = (b i (s, 0), x • deriv (level b 0 i) s,
        y • mixField χ J b i s + z • deriv (level b 0 i) s) := by
  simp [mixPoints, points_closedCurves, framedPointsOn, level]

/-- **Outside `K`** a family that follows `bp` and has the same centre lines there has the framed
points of `bp`. -/
theorem agreeOff_of_follows (hp : IsBandsIn F bp) (hb : IsBandsIn F b) (h : Follows J K bp b)
    (hcore : ∀ j s, bp j (s, 0) ∉ K → ∃ i u, b i (u, 0) = bp j (s, 0)) :
    mixPoints χ J bp \ Prod.fst ⁻¹' K = mixPoints χ J b \ Prod.fst ⁻¹' K := by
  have hkey : ∀ i u, b i (u, 0) ∉ K → ∃ (j : Fin n) (x w : ℝ), 0 < w ∧
      b i (u, 0) = bp j (x, 0) ∧ deriv (level b 0 i) u = w • deriv (level bp 0 j) x ∧
      mixField χ J b i u = mixField χ J bp j x := by
    intro i u hu
    rcases h i u with hK' | ⟨j, a, w, hw, hev⟩
    · exact absurd hK'.1 hu
    obtain ⟨e1, e2, e3⟩ := deriv_of_eventually_eq hp hb hev
    refine ⟨j, _, w, hw, e1, e2, ?_⟩
    have hn := unitNormal_smul (deriv (level bp 0 j) (a + w * u)) (side bp 0 j (a + w * u)) hw
      one_pos 0
    simp only [one_smul, zero_smul, add_zero] at hn
    rw [mixField, mixField, e1, e2, e3, hn]
  have hperT := fun j => (hp.isCurvesIn_level abs_zero_le_one).1.periodic_deriv j
  have hperW : ∀ j, Periodic (mixField χ J bp j) 1 := fun j s => by
    simp only [mixField, hperT j s,
      (hp.isCurvesIn_level abs_zero_le_one).1.periodic_field j s, hp.1.2.1 j s 0]
  ext q
  simp only [Set.mem_sdiff, mem_mixPoints, mem_preimage]
  constructor
  · rintro ⟨⟨j, s, x, y, z, hx, hy, rfl⟩, hq⟩
    obtain ⟨i, u, hiu⟩ := hcore j s hq
    obtain ⟨j', x', w, hw, e1, e2, e3⟩ := hkey i u (hiu ▸ hq)
    obtain ⟨rfl, -, k, hk⟩ := hp.1.2.2.2.1 j j' s 0 x' 0 (by simp) (by simp) (hiu.symm.trans e1)
    have eT : deriv (level bp 0 j) x' = deriv (level bp 0 j) s := by
      rw [hk]; simpa using (hperT j).int_mul k s
    have eW : mixField χ J bp j x' = mixField χ J bp j s := by
      rw [hk]; simpa using (hperW j).int_mul k s
    refine ⟨⟨i, u, x / w, y, z / w, div_pos hx hw, hy, ?_⟩, hq⟩
    simp only [hiu, e2, e3, eT, eW, smul_smul, div_mul_cancel₀ _ hw.ne']
  · rintro ⟨⟨i, u, x, y, z, hx, hy, rfl⟩, hq⟩
    obtain ⟨j, x', w, hw, e1, e2, e3⟩ := hkey i u hq
    refine ⟨⟨j, x', x * w, y, z * w, mul_pos hx hw, hy, ?_⟩, hq⟩
    simp only [e1, e2, e3, smul_smul]

/-- **The picture in the cube.**  Centre lines which are two given arcs in the cube, run forward,
show those arcs with the vertical field. -/
theorem showsPicture_of_arcs {φ : R3 → R3} {α : Fin 2 → ℝ → R3} (hinj : InjOn φ standardBall)
    (hJ : ∀ x, 0 < (fderiv ℝ J x).det)
    (hd : ∀ x ∈ standardBall, ∀ w, fderiv ℝ J (φ x) (fderiv ℝ φ x w) = w)
    (hK : ∀ x ∈ φ '' standardBall, χ x = 1) (hα : Injective fun p : Fin 2 × ℝ => α p.1 p.2)
    (hon : ∀ i s, b i (s, 0) ∈ φ '' standardBall → ∃ r x, α r x ∈ standardBall ∧
      b i (s, 0) = φ (α r x) ∧ ∃ l : ℝ, 0 < l ∧
        deriv (level b 0 i) s = l • fderiv ℝ φ (α r x) (deriv (α r) x))
    (hall : ∀ r x, α r x ∈ standardBall → ∃ i s, b i (s, 0) = φ (α r x)) :
    ShowsPicture φ
      (framedPointsOn (α 0) (fun _ => vertical) univ ∪ framedPointsOn (α 1) (fun _ => vertical)
          univ)
      (closedCurves (level b 0) (mixField χ J b)) := by
  rw [ShowsPicture]
  ext q
  constructor
  · rintro ⟨hq, hqK⟩
    obtain ⟨i, s, x', y, z, hx', hy, rfl⟩ := mem_mixPoints.1 hq
    obtain ⟨r, x, hxb, e, l, hl, hT⟩ := hon i s hqK
    obtain ⟨μ, hμ, hμe⟩ := exists_upField_eq hJ hd hxb
    refine ⟨(α r x, (x' * l) • deriv (α r) x, (y * μ) • vertical + (z * l) • deriv (α r) x),
      ⟨?_, hxb⟩, ?_⟩
    · have hm : (α r x, (x' * l) • deriv (α r) x, (y * μ) • vertical + (z * l) • deriv (α r) x) ∈
          framedPointsOn (α r) (fun _ => vertical) univ :=
        ⟨x, mem_univ _, _, _, _, mul_pos hx' hl, mul_pos hy hμ, rfl⟩
      fin_cases r
      · exact Or.inl hm
      · exact Or.inr hm
    · simp only [mixField, hK _ (mem_image_of_mem φ hxb), sub_self, zero_smul, zero_add, one_mul, e,
          hμe, hT, map_add,
        map_smul, smul_smul]
  · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
    obtain ⟨r, x, a, y, z, ha, hy, rfl⟩ : ∃ r x, ∃ a y z : ℝ, 0 < a ∧ 0 < y ∧
        p = (α r x, a • deriv (α r) x, y • vertical + z • deriv (α r) x) := by
      rcases hp with ⟨x, -, a, y, z, ha, hy, rfl⟩ | ⟨x, -, a, y, z, ha, hy, rfl⟩
      · exact ⟨0, x, a, y, z, ha, hy, rfl⟩
      · exact ⟨1, x, a, y, z, ha, hy, rfl⟩
    obtain ⟨i, s, e⟩ := hall r x hpb
    have hsK : b i (s, 0) ∈ φ '' standardBall := e ▸ mem_image_of_mem φ hpb
    obtain ⟨r', x', hxb, e', l, hl, hT⟩ := hon i s hsK
    obtain ⟨rfl, rfl⟩ : r' = r ∧ x' = x := by
      have := @hα (r', x') (r, x) (hinj hxb hpb (e'.symm.trans e))
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    obtain ⟨μ, hμ, hμe⟩ := exists_upField_eq hJ hd hxb
    refine ⟨mem_mixPoints.2 ⟨i, s, a / l, y / μ, z / l, div_pos ha hl, div_pos hy hμ, ?_⟩,
      mem_image_of_mem φ hpb⟩
    simp only [mixField, hK _ (mem_image_of_mem φ hxb), sub_self, zero_smul, zero_add, one_mul, e,
        hμe, hT, map_add,
      map_smul, smul_smul, div_mul_cancel₀ _ hl.ne', div_mul_cancel₀ _ hμ.ne']

end SkeinStructure.BandBridge
