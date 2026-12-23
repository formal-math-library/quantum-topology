/-
Collars of tori in lattice coordinates.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Collars of tori in lattice coordinates

A collar of a torus of half-width `ℓ` is a map `Φ` of the slab `|y 2| < ℓ` of three-space to a
manifold which is a local diffeomorphism and injective up to a lattice of horizontal periods with
bounded fundamental domain.  Periodic functions of the slab push forward to its image, and extend
to the manifold when they agree near the edges with a given function.

## Main definitions

* `SeibergWitten.Cylinder.slab`, `SeibergWitten.Cylinder.IsTorusCollar`: slabs and collars.
* `SeibergWitten.Cylinder.collarExtend`: the push-forward of a periodic function.
* `SeibergWitten.Cylinder.collarMatrix`: the coordinate fields in a frame.

## Main results

* `SeibergWitten.Cylinder.IsTorusCollar.collarExtend_apply`: the value on the collar.
* `SeibergWitten.Cylinder.IsTorusCollar.contMDiff_collarExtend`: smoothness.
* `SeibergWitten.Cylinder.IsTorusCollar.contDiffAt_collarMatrix`: smoothness of the matrix.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- The slab of half-width `ℓ`. -/
def slab (ℓ : ℝ) : Set (Fin 3 → ℝ) := {y | |y 2| < ℓ}

theorem isOpen_slab (ℓ : ℝ) : IsOpen (slab ℓ) :=
  isOpen_Iio.preimage (continuous_apply 2).abs

theorem mem_slab {ℓ : ℝ} {y : Fin 3 → ℝ} : y ∈ slab ℓ ↔ |y 2| < ℓ := Iff.rfl

/-- Near a point of the slab the identity is a smooth map of three-space into the slab. -/
theorem exists_clamp {ℓ : ℝ} {y₀ : Fin 3 → ℝ} (hy₀ : y₀ ∈ slab ℓ) :
    ∃ σ : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ ∞ σ ∧ (∀ y, σ y ∈ slab ℓ) ∧ σ =ᶠ[𝓝 y₀] id := by
  rw [mem_slab] at hy₀
  obtain ⟨c, hc, hcℓ⟩ := exists_between hy₀
  obtain ⟨a, ha, hac⟩ := exists_between hc
  have ha0 : 0 < a := (abs_nonneg _).trans_lt ha
  let b : ContDiffBump (0 : ℝ) := ⟨a, c, ha0, hac⟩
  refine ⟨fun y => Function.update y 2 (b (y 2) * y 2), ?_, fun y => ?_, ?_⟩
  · refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = 2
    · subst hi
      simpa using (b.contDiff.comp (contDiff_apply ℝ ℝ 2)).mul (contDiff_apply ℝ ℝ 2)
    · simpa [Function.update_of_ne hi] using contDiff_apply ℝ ℝ i
  · simp only [mem_slab, Function.update_self]
    rw [abs_mul, abs_of_nonneg b.nonneg]
    by_cases h : |y 2| < c
    · exact ((mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans h.le).trans_lt hcℓ
    · rw [b.zero_of_le_dist (le_of_le_of_eq (not_lt.1 h) (by simp)), zero_mul]
      linarith
  · have hev : {y : Fin 3 → ℝ | |y 2| < a} ∈ 𝓝 y₀ := (isOpen_slab a).mem_nhds ha
    filter_upwards [hev] with y hy
    have h1 : b (y 2) = 1 := b.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy.le)
    simp [h1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A collar of a torus in lattice coordinates. -/
structure IsTorusCollar (I : ModelWithCorners ℝ E H) (Φ : (Fin 3 → ℝ) → M)
    (L : AddSubgroup (Fin 3 → ℝ)) (ℓ : ℝ) : Prop where
  /-- It is smooth on the slab. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ (slab ℓ)
  /-- Its differential is bijective there. -/
  bijective_mfderiv : ∀ y ∈ slab ℓ, Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y)
  /-- The periods are horizontal. -/
  horizontal : ∀ l ∈ L, l 2 = 0
  /-- It is injective up to the periods. -/
  eq_iff : ∀ y ∈ slab ℓ, ∀ z ∈ slab ℓ, Φ y = Φ z ↔ z - y ∈ L
  /-- The periods are the integer combinations of two independent ones. -/
  exists_basis : ∃ b : Fin 2 → Fin 3 → ℝ, b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0 ∧
    ∀ l, l ∈ L ↔ ∃ n : Fin 2 → ℤ, l = (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1

variable {W : Type*}

open Classical in
/-- A periodic function of the slab pushed to the manifold, continued by `d`. -/
def collarExtend (Φ : (Fin 3 → ℝ) → M) (ℓ : ℝ) (d : M → W) (f : (Fin 3 → ℝ) → W) (x : M) : W :=
  if h : x ∈ Φ '' slab ℓ then f h.choose else d x

omit [TopologicalSpace M] in
/-- Off the collar the continuation is the given function. -/
theorem collarExtend_of_notMem {Φ : (Fin 3 → ℝ) → M} {ℓ : ℝ} (d : M → W) (f : (Fin 3 → ℝ) → W)
    {x : M} (hx : x ∉ Φ '' slab ℓ) : collarExtend Φ ℓ d f x = d x :=
  dif_neg hx

variable {I : ModelWithCorners ℝ E H}

/-- The vectors of the coordinate fields of a collar in a frame. -/
def collarMatrix [IsManifold I ∞ M] {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (Φ : (Fin 3 → ℝ) → M) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => he.coeff k (Φ y) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single j 1))

namespace IsTorusCollar

variable {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)} {ℓ : ℝ} (hΦ : IsTorusCollar I Φ L ℓ)
include hΦ

theorem contMDiffAt {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) : ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ y :=
  hΦ.contMDiffOn.contMDiffAt ((isOpen_slab ℓ).mem_nhds hy)

theorem add_mem_slab {l : Fin 3 → ℝ} (hl : l ∈ L) {w : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ slab w) :
    y + l ∈ slab w := by
  simpa [mem_slab, hΦ.horizontal l hl] using hy

theorem apply_add {l : Fin 3 → ℝ} (hl : l ∈ L) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) :
    Φ (y + l) = Φ y :=
  ((hΦ.eq_iff y hy _ (hΦ.add_mem_slab hl hy)).2 (by simpa using hl)).symm

/-- The periods have a bounded fundamental domain. -/
theorem exists_box : ∃ R : ℝ, ∀ y : Fin 3 → ℝ, ∃ l ∈ L, |(y + l) 0| ≤ R ∧ |(y + l) 1| ≤ R := by
  obtain ⟨b, hb, hL⟩ := hΦ.exists_basis
  set D := b 0 0 * b 1 1 - b 0 1 * b 1 0 with hD
  refine ⟨|b 0 0| + |b 1 0| + |b 0 1| + |b 1 1|, fun y => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (y 0 * b 1 1 - y 1 * b 1 0) / D := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (b 0 0 * y 1 - b 0 1 * y 0) / D := ⟨_, rfl⟩
  have h0 : y 0 = s * b 0 0 + t * b 1 0 := by rw [hs, ht]; field_simp; rw [hD]; ring
  have h1 : y 1 = s * b 0 1 + t * b 1 1 := by rw [hs, ht]; field_simp; rw [hD]; ring
  refine ⟨_, (hL _).2 ⟨![-⌊s⌋, -⌊t⌋], rfl⟩, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, h0, h1]
  have key : ∀ p q : ℝ, |s * p + t * q + (-(⌊s⌋ : ℝ) * p + -(⌊t⌋ : ℝ) * q)| ≤ |p| + |q| :=
    fun p q => by
      rw [show s * p + t * q + (-(⌊s⌋ : ℝ) * p + -(⌊t⌋ : ℝ) * q) =
        Int.fract s * p + Int.fract t * q by rw [Int.fract, Int.fract]; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)] <;>
        exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
  constructor
  · exact (key _ _).trans (by linarith [abs_nonneg (b 0 1), abs_nonneg (b 1 1)])
  · exact (key _ _).trans (by linarith [abs_nonneg (b 0 0), abs_nonneg (b 1 0)])

/-- **The value of the push-forward on the collar.** -/
theorem collarExtend_apply {d : M → W} {f : (Fin 3 → ℝ) → W}
    (hf : ∀ y ∈ slab ℓ, ∀ l ∈ L, f (y + l) = f y) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) :
    collarExtend Φ ℓ d f (Φ y) = f y := by
  have h : Φ y ∈ Φ '' slab ℓ := mem_image_of_mem Φ hy
  rw [collarExtend, dif_pos h]
  obtain ⟨hc, hc'⟩ := h.choose_spec
  have hl := (hΦ.eq_iff y hy _ hc).1 hc'.symm
  conv_lhs => rw [← add_sub_cancel y h.choose]
  exact hf y hy _ hl

/-- The image of a closed thinner slab is compact. -/
theorem isCompact_core {ℓ' : ℝ} (hℓ : ℓ' < ℓ) : IsCompact (Φ '' {y | |y 2| ≤ ℓ'}) := by
  obtain ⟨R, hR⟩ := hΦ.exists_box
  set K : Set (Fin 3 → ℝ) := univ.pi ![Icc (-R) R, Icc (-R) R, Icc (-ℓ') ℓ']
  have hK : IsCompact K := isCompact_univ_pi fun i => by
    fin_cases i <;> exact isCompact_Icc
  have hKs : K ⊆ slab ℓ := fun y hy => by
    have h2 := hy 2 (mem_univ 2)
    rw [mem_slab]
    exact lt_of_le_of_lt (abs_le.2 (by simpa using h2)) hℓ
  have himage : Φ '' {y | |y 2| ≤ ℓ'} = Φ '' K := by
    refine Subset.antisymm ?_ (image_mono fun y hy => abs_le.2 (by simpa using hy 2 (mem_univ 2)))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨l, hl, h0, h1⟩ := hR y
    refine ⟨y + l, fun i _ => ?_, hΦ.apply_add hl (mem_slab.2 (lt_of_le_of_lt hy hℓ))⟩
    have h2 : |(y + l) 2| ≤ ℓ' := by simpa [hΦ.horizontal l hl] using hy
    fin_cases i
    · exact abs_le.1 h0
    · exact abs_le.1 h1
    · exact abs_le.1 h2
  rw [himage]
  exact hK.image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono hKs)

/-- The image of a closed thinner slab is closed. -/
theorem isClosed_core [T2Space M] {ℓ' : ℝ} (hℓ : ℓ' < ℓ) : IsClosed (Φ '' {y | |y 2| ≤ ℓ'}) :=
  (hΦ.isCompact_core hℓ).isClosed

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- A collar is a local diffeomorphism on its slab. -/
theorem isLocalDiffeomorphAt {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ y :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (by filter_upwards [(isOpen_slab ℓ).mem_nhds hy] with z hz using hΦ.contMDiffAt hz)
    (hΦ.bijective_mfderiv y hy)

/-- Every point near a point of the collar has a preimage near that of the point. -/
theorem exists_localInverse {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) :
    ∃ g : M → Fin 3 → ℝ, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ g (Φ y) ∧
      g (Φ y) = y ∧ ∀ᶠ x in 𝓝 (Φ y), g x ∈ slab ℓ ∧ Φ (g x) = x := by
  have hl := hΦ.isLocalDiffeomorphAt hy
  have hsrc : hl.localInverse.source ∈ 𝓝 (Φ y) :=
    hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
  have h0 : hl.localInverse (Φ y) = y := hl.localInverse_left_inv hl.localInverse_mem_target
  have hc := hl.contmdiffOn_localInverse.contMDiffAt hsrc
  refine ⟨hl.localInverse, hc, h0, ?_⟩
  filter_upwards [hsrc, hc.continuousAt.preimage_mem_nhds
    ((isOpen_slab ℓ).mem_nhds (h0.symm ▸ hy))] with x hx hx'
  exact ⟨hx', hl.localInverse_right_inv hx⟩

/-- The collar is open. -/
theorem isOpen_image : IsOpen (Φ '' slab ℓ) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨g, -, -, hg⟩ := hΦ.exists_localInverse hy
  filter_upwards [hg] with x hx using ⟨g x, hx⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : M → V}
  {f : (Fin 3 → ℝ) → V}

/-- The push-forward is smooth on the collar. -/
theorem contMDiffAt_collarExtend (hf : ∀ y ∈ slab ℓ, ∀ l ∈ L, f (y + l) = f y)
    (hfs : ∀ y ∈ slab ℓ, ContDiffAt ℝ ∞ f y) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (collarExtend Φ ℓ d f) (Φ y) := by
  obtain ⟨g, hg, hgy, hgev⟩ := hΦ.exists_localInverse hy
  have h1 : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun x => f (g x)) (Φ y) :=
    ContDiffAt.comp_contMDiffAt (g := f) (f := g) (x := Φ y) (by rw [hgy]; exact hfs y hy) hg
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hgev] with x hx
  conv_lhs => rw [← hx.2]
  exact hΦ.collarExtend_apply hf hx.1

/-- **The push-forward is smooth** when it agrees with the given function near the edges. -/
theorem contMDiff_collarExtend [T2Space M] (hd : ContMDiff I 𝓘(ℝ, V) ∞ d)
    (hf : ∀ y ∈ slab ℓ, ∀ l ∈ L, f (y + l) = f y) (hfs : ∀ y ∈ slab ℓ, ContDiffAt ℝ ∞ f y)
    {ℓ' : ℝ} (hℓ : ℓ' < ℓ) (hedge : ∀ y ∈ slab ℓ, ℓ' < |y 2| → f y = d (Φ y)) :
    ContMDiff I 𝓘(ℝ, V) ∞ (collarExtend Φ ℓ d f) := fun x => by
  by_cases hx : x ∈ Φ '' slab ℓ
  · obtain ⟨y, hy, rfl⟩ := hx
    exact hΦ.contMDiffAt_collarExtend hf hfs hy
  · refine (hd x).congr_of_eventuallyEq ?_
    have hxK : x ∉ Φ '' {y | |y 2| ≤ ℓ'} := fun ⟨y, hy, hyx⟩ =>
      hx ⟨y, lt_of_le_of_lt hy hℓ, hyx⟩
    filter_upwards [(hΦ.isClosed_core hℓ).isOpen_compl.mem_nhds hxK] with z hz
    by_cases hzU : z ∈ Φ '' slab ℓ
    · obtain ⟨y, hy, rfl⟩ := hzU
      rw [hΦ.collarExtend_apply hf hy]
      exact hedge y hy (not_le.1 fun h => hz ⟨y, h, rfl⟩)
    · exact collarExtend_of_notMem d f hzU

omit hΦ [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- Equal points have equal coefficients. -/
theorem _root_.SeibergWitten.Cylinder.coeff_congr {e : Fin 3 → (x : M) → TangentSpace I x}
    [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) {x x' : M} (h : x = x') (k : Fin 3)
    (v : E) : he.coeff k x v = he.coeff k x' v := by
  subst h
  rfl

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The differential is periodic. -/
theorem mfderiv_add {l : Fin 3 → ℝ} (hl : l ∈ L) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ)
    (v : Fin 3 → ℝ) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (y + l) v : E) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y v := by
  have hev : (fun z => Φ (z + l)) =ᶠ[𝓝 y] Φ := by
    filter_upwards [(isOpen_slab ℓ).mem_nhds hy] with z hz using hΦ.apply_add hl hz
  have ht : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun z : Fin 3 → ℝ => z + l) y
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y).add_const l)
  have h := (((hΦ.contMDiffAt (hΦ.add_mem_slab hl hy)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp y ht).congr_of_eventuallyEq hev.symm
  rw [h.mfderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The matrix is periodic. -/
theorem collarMatrix_add {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {l : Fin 3 → ℝ} (hl : l ∈ L) {y : Fin 3 → ℝ}
    (hy : y ∈ slab ℓ) : collarMatrix he Φ (y + l) = collarMatrix he Φ y := by
  ext j k
  exact (coeff_congr he (hΦ.apply_add hl hy) k _).trans
    (congrArg (he.coeff k (Φ y)) (hΦ.mfderiv_add hl hy _))

/-- **The matrix is smooth.** -/
theorem contDiffAt_collarMatrix [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {y₀ : Fin 3 → ℝ} (hy₀ : y₀ ∈ slab ℓ) (j k : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => collarMatrix he Φ y j k) y₀ := by
  obtain ⟨σ, hσ, hσs, hσe⟩ := exists_clamp hy₀
  have hg : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) I ∞ (Φ ∘ σ) := fun y =>
    (hΦ.contMDiffAt (hσs y)).comp y (hσ.contMDiff y)
  refine (Manifold.contDiff_coeff_mfderiv he hg k (Pi.single j 1)).contDiffAt.congr_of_eventuallyEq
    ?_
  filter_upwards [hσe.eventuallyEq_nhds] with y hy
  have h1 : (Φ ∘ σ) =ᶠ[𝓝 y] Φ := by
    filter_upwards [hy] with z hz
    simp [hz]
  have h0 : (Φ ∘ σ) y = Φ y := h1.self_of_nhds
  exact (congrArg (he.coeff k (Φ y)) (congrArg
    (fun D : (Fin 3 → ℝ) →L[ℝ] E => D (Pi.single j 1)) h1.mfderiv_eq)).symm.trans
    (coeff_congr he h0.symm k _)

omit hΦ [FiniteDimensional ℝ E] in
/-- The coordinate fields in the frame. -/
theorem sum_collarMatrix_smul {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (y : Fin 3 → ℝ) (j : Fin 3) :
    ∑ k, collarMatrix he Φ y j k • e k (Φ y) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single j 1) := by
  conv_rhs => rw [← (he.toBasisAt (mem_univ (Φ y))).sum_repr
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single j 1))]
  simp [collarMatrix, IsLocalFrameOn.coeff]

omit [FiniteDimensional ℝ E] in
/-- The matrix is invertible. -/
theorem det_collarMatrix_ne_zero {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {y : Fin 3 → ℝ} (hy : y ∈ slab ℓ) :
    (collarMatrix he Φ y).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  set D : (Fin 3 → ℝ) →L[ℝ] TangentSpace I (Φ y) := mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y with hD
  have hDj : ∀ j, D (Pi.single j 1) = ∑ k, collarMatrix he Φ y j k • e k (Φ y) := fun j =>
    (sum_collarMatrix_smul he y j).symm
  have h1 : D c = 0 := by
    conv_lhs => rw [pi_eq_sum_univ' c]
    simp only [map_sum, map_smul, hDj, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show ∑ j, c j * collarMatrix he Φ y j k = 0 from congrFun hc0 k, zero_smul]
  exact hc ((hΦ.bijective_mfderiv y hy).1 (h1.trans (map_zero _).symm))

end IsTorusCollar

end SeibergWitten.Cylinder
