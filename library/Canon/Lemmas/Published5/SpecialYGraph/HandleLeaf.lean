/-
A Y-clasper in the complement of a handcuff graph, one of whose leaves runs around a knot of genus
one.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Clasper.NullExample
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Knot.HandcuffGenus
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Published5.SpecialYGraph.TwistedLeaf
import Canon.Lemmas.StatementNotions.NullType.LeafLoop

/-!
# A leaf around a knot of genus one

The unit circle of the plane, in the complement of the handcuff graph in Euclidean 3-space, bounds a
torus with one hole and no disc.  The Y-clasper with twisted leaves is placed in this complement so
that one leaf runs once around the circle.

* `Published5.SpecialLeaf.handleY`: the clasper.
* `Published5.SpecialLeaf.exists_handleTube`: the ribbon of framing `1` in its leaf, and the torus
  with one hole, which meets the clasper in this leaf only.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SpecialLeaf

open Clasper FiniteTypeFoundations

/-- The map of `ℝ × ℂ` which carries the twisted circle of radius `2` to the round circle of radius
`2` at height `0`, by moving the half planes about the axis in themselves. -/
def unroll (q : ℝ × ℂ) : ℝ × ℂ :=
  (q.1 - leafHeight (planeDirection q.2), ((2 / leafRadius (planeDirection q.2) : ℝ) : ℂ) * q.2)

/-- The values of `unroll` in polar coordinates. -/
theorem unroll_polar (h : ℝ) {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    unroll (h, (r : ℂ) * e) = (h - leafHeight e, ((2 / leafRadius e * r : ℝ) : ℂ) * e) := by
  simp only [unroll, planeDirection_mul he hr]
  refine Prod.ext rfl ?_
  push_cast
  ring

/-- Every point off the axis has polar coordinates. -/
theorem exists_polar {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    ∃ (e : ℂ) (r : ℝ), ‖e‖ = 1 ∧ 0 < r ∧ q = (q.1, (r : ℂ) * e) :=
  ⟨planeDirection q.2, ‖q.2‖, norm_planeDirection hq, norm_pos_iff.2 hq,
    Prod.ext rfl (norm_mul_planeDirection hq).symm⟩

/-- The map `unroll` is smooth off the axis. -/
theorem contDiffAt_unroll {q : ℝ × ℂ} (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ unroll q := by
  have he := norm_planeDirection hq
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => planeDirection q.2) q :=
    (contDiffAt_planeDirection hq).comp q contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => leafRadius (planeDirection q.2)) q :=
    ContDiffAt.comp (g := leafRadius) q (contDiffAt_leafRadius he) h1
  exact (contDiffAt_fst.sub ((contDiffAt_leafHeight he).comp q h1)).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q (contDiffAt_const.div h2
      (by linarith [(leafRadius_mem he).1]))).mul contDiffAt_snd)

/-- The inverse of `unroll`. -/
def roll (q : ℝ × ℂ) : ℝ × ℂ :=
  (q.1 + leafHeight (planeDirection q.2), ((leafRadius (planeDirection q.2) / 2 : ℝ) : ℂ) * q.2)

/-- The map `roll` is smooth off the axis. -/
theorem contDiffAt_roll {q : ℝ × ℂ} (hq : q.2 ≠ 0) : ContDiffAt ℝ ∞ roll q := by
  have he := norm_planeDirection hq
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => planeDirection q.2) q :=
    (contDiffAt_planeDirection hq).comp q contDiffAt_snd
  exact (contDiffAt_fst.add ((contDiffAt_leafHeight he).comp q h1)).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q (((contDiffAt_leafRadius he).comp q
      h1).div_const 2)).mul contDiffAt_snd)

/-- Off the axis `roll` is inverse to `unroll`. -/
theorem roll_unroll {q : ℝ × ℂ} (hq : q.2 ≠ 0) : roll (unroll q) = q := by
  obtain ⟨e, r, he, hr, h⟩ := exists_polar hq
  have hR : 0 < leafRadius e := by linarith [(leafRadius_mem he).1]
  rw [h, unroll_polar _ he hr, roll]
  simp only [planeDirection_mul he (by positivity : 0 < 2 / leafRadius e * r), sub_add_cancel]
  refine Prod.ext rfl ?_
  have hR0 : (leafRadius e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  push_cast
  field_simp

/-- The points off the axis stay off the axis. -/
theorem unroll_ne_zero {q : ℝ × ℂ} (hq : q.2 ≠ 0) : (unroll q).2 ≠ 0 := fun h => by
  have h1 := congrArg Prod.snd (roll_unroll hq)
  rw [roll, h, mul_zero] at h1
  exact hq h1.symm

/-- Near the half plane through the point `1` the twisted circle is round. -/
theorem unroll_of_re_nonneg {q : ℝ × ℂ} (hq : q.2 ≠ 0) (h : 0 ≤ q.2.re) : unroll q = q := by
  obtain ⟨e, r, he, hr, hqe⟩ := exists_polar hq
  have h1 : 0 ≤ e.re := by
    rw [hqe, Complex.re_ofReal_mul] at h
    exact nonneg_of_mul_nonneg_right h hr
  rw [hqe, unroll_polar _ he hr, leafRadius_of_re_nonneg he h1, leafHeight,
    leafTwist_of_re_nonneg (by simpa using h1)]
  norm_num

/-- The map `unroll` preserves orientation. -/
theorem preservesAt_unroll {q : ℝ × ℂ} (hq : q.2 ≠ 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      unroll q := by
  have hopen : IsOpen {q : ℝ × ℂ | q.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hpre : IsPreconnected {q : ℝ × ℂ | q.2 ≠ 0} := by
    have h : {q : ℝ × ℂ | q.2 ≠ 0} = univ ×ˢ {0}ᶜ := by ext; simp
    rw [h]
    exact isPreconnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  refine Manifold.Orientation.PreservesAt.of_isPreconnected hpre
    (fun x hx => ((contDiffAt_unroll hx).contMDiffAt.of_le (by simp))) (fun x hx => ?_)
    (show ((0 : ℝ), (1 : ℂ)) ∈ {q : ℝ × ℂ | q.2 ≠ 0} from one_ne_zero) ?_ hq
  · rw [mfderiv_eq_fderiv]
    have h1 := ((contDiffAt_roll (unroll_ne_zero hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      ((contDiffAt_unroll hx).differentiableAt (by simp)).hasFDerivAt
    have h2 : roll ∘ unroll =ᶠ[𝓝 x] id := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact roll_unroll hy
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_id x)
    have h4 : Function.Injective (fderiv ℝ unroll x) := fun v w h => by
      have h5 := DFunLike.congr_fun h3 v
      have h6 := DFunLike.congr_fun h3 w
      rw [ContinuousLinearMap.comp_apply] at h5 h6
      rw [← ContinuousLinearMap.id_apply (R₁ := ℝ) v, ← h5, h, h6]
      rfl
    exact ⟨h4, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ unroll x).toLinearMap)).1 h4⟩
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    have h1 : unroll =ᶠ[𝓝 ((0 : ℝ), (1 : ℂ))] id := by
      have h2 : {q : ℝ × ℂ | 0 < q.2.re} ∈ 𝓝 ((0 : ℝ), (1 : ℂ)) :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).mem_nhds (by simp)
      filter_upwards [h2] with y hy
      exact unroll_of_re_nonneg (fun h => by simp [h] at hy) (le_of_lt hy)
    rw [h1.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]

/-! ### The complement of the handcuff graph -/

/-- The linear coordinates `(h, ζ) ↦ (Re ζ / 2, Im ζ / 2, h / 20)` of Euclidean space, before the
identification of `ℝ × ℂ` with it. -/
def tip : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  ((1 / 2 : ℝ) • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (1 / 2 : ℂ) +
      (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (Complex.I / 20))

/-- The linear coordinates `(h, ζ) ↦ (Re ζ / 2, Im ζ / 2, h / 20)`, which carry the horizontal
circle of radius `2` to the unit circle of the plane. -/
def flatten (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := modelToEuclidean (tip p)

/-- The values of the linear coordinates. -/
theorem flatten_eq (p : ℝ × ℂ) : flatten p = !₂[p.2.re / 2, p.2.im / 2, p.1 / 20] := by
  rw [flatten, modelToEuclidean_eq]
  congr 2
  · simp [tip]; ring
  · congr 1
    · simp [tip]; ring
    · simp [tip]; ring

/-- The linear coordinates are smooth. -/
theorem contDiff_flatten : ContDiff ℝ ∞ flatten := modelToEuclidean.contDiff.comp tip.contDiff

/-- The linear coordinates are injective. -/
theorem injective_flatten : Function.Injective flatten := fun p q h => by
  rw [flatten_eq, flatten_eq] at h
  have h0 : p.2.re / 2 = q.2.re / 2 := congrArg (fun x => x.ofLp 0) h
  have h1 : p.2.im / 2 = q.2.im / 2 := congrArg (fun x => x.ofLp 1) h
  have h2 : p.1 / 20 = q.1 / 20 := congrArg (fun x => x.ofLp 2) h
  exact Prod.ext (by linarith) (Complex.ext (by linarith) (by linarith))

/-- The linear coordinates preserve orientation. -/
theorem preserves_flatten :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.euclidean 3) flatten := fun p => by
  refine Manifold.Orientation.PreservesAt.comp (preserves_modelToEuclidean _) (f := tip) ?_
    (modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (tip.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix Manifold3.realComplexBasis, Matrix.det_fin_three]
  simp [tip, LinearMap.toMatrix_apply, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
    Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two]

/-- Near the plane the two functions which describe the handcuff graph have positive real part. -/
theorem re_angle_flatten_pos {p : ℝ × ℂ} (h : |p.1| ≤ 2) :
    0 < (Knot.Handcuff.angleA (flatten p)).re ∧ 0 < (Knot.Handcuff.angleB (flatten p)).re := by
  have h1 := abs_le.1 h
  rw [flatten_eq]
  constructor
  · show 0 < 8 * (1 + p.1 / 20) ^ 2 + (p.2.re / 2) ^ 2 - 5
    nlinarith [sq_nonneg (p.2.re / 2), sq_nonneg (p.1 / 20 + 1 / 10)]
  · show 0 < 1 + p.1 / 20
    linarith

/-- The imaginary parts of the two functions which describe the handcuff graph. -/
theorem im_angle_flatten (p : ℝ × ℂ) : (Knot.Handcuff.angleA (flatten p)).im = p.2.im / 2 ∧
    (Knot.Handcuff.angleB (flatten p)).im = p.2.re / 2 := by
  rw [flatten_eq]
  exact ⟨rfl, rfl⟩

/-- The points near the plane and off the vertical axis lie in the complement of the handcuff
graph. -/
theorem flatten_mem_compl {p : ℝ × ℂ} (hp : p.2 ≠ 0) (h : |p.1| ≤ 2) :
    flatten p ∈ Knot.Handcuff.compl := by
  obtain ⟨hA, hB⟩ := re_angle_flatten_pos h
  refine Knot.Handcuff.mem_compl.2 ⟨fun h0 => by simp [h0] at hA, fun h0 => by simp [h0] at hB, ?_⟩
  rw [(im_angle_flatten p).1, (im_angle_flatten p).2]
  by_contra hcon
  simp only [not_or, not_not] at hcon
  exact hp (Complex.ext (by simpa using hcon.2.2.1) (by simpa using hcon.1))

/-! ### The clasper -/

/-- The place of the leaf at slot `0` is the image of its own place. -/
theorem leafPlace_leafPlace (q : ℝ × ℂ) : leafPlace 0 (leafPlace 0 q) = q := by
  simp [leafPlace_zero]

/-- The points of a twisted leaf in its chart. -/
theorem leafTwist_bounds {a : ℝ × ℂ} (ha : a ∈ stdAnnulus) :
    |(leafTwist a).1| < 1 ∧ ‖(leafTwist a).2‖ < 3 ∧ (leafTwist a).2 ≠ 0 ∧
      (0 ≤ (leafTwist a).2.re → (leafTwist a).1 = 0) := by
  have hd := stdAnnulus_union_stdBand_subset_leafDomain (Or.inl ha)
  obtain ⟨h1, h2⟩ := leafTwist_mem hd
  have h3 := snd_ne_zero_of_mem_leafDomain h1
  rcases lt_or_ge a.2.re 0 with hre | hre
  · have h4 := h2.2 hre
    rcases h1.1 with h5 | h5
    · exact ⟨h5.1, h5.2, h3, fun h => absurd h (not_le.2 h4)⟩
    · exact absurd h5.2.1 (not_lt.2 h4.le)
  · rw [leafTwist_of_re_nonneg hre] at h3 ⊢
    rw [ha.1.1, abs_zero]
    exact ⟨one_pos, by linarith [ha.1.2.1], h3, fun _ => rfl⟩

/-- The twisted Y-clasper about the leaf at slot `0`. -/
theorem bounds_of_mem_pieces_leafTwist {q : ℝ × ℂ} (h : leafPlace 0 q ∈ pieces leafTwist) :
    |q.1| < 1 ∧ q.2 ≠ 0 ∧ (q.1 = 0 ∨ q.2.re < 0 ∨ 3 < q.2.re) := by
  have h0 : (leafPlace 0 q).1 = q.1 := by rw [leafPlace_zero]
  have h2 : q.2 ≠ 0 := fun h2 => by
    obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := mem_leaf_of_mem_pieces (fun p hp => (leafTwist_mem
      (stdAnnulus_union_stdBand_subset_leafDomain (Or.inl hp))).1)
      (leafTwist_of_re_nonneg (by norm_num)) (by simp [h2]) (fun h => by simp [h2] at h) h
    exact (leafTwist_bounds ha).2.2.1 (injective_leafPlace 0 e ▸ h2)
  have key : q.1 = 0 → |q.1| < 1 ∧ q.2 ≠ 0 ∧ (q.1 = 0 ∨ q.2.re < 0 ∨ 3 < q.2.re) := fun h =>
    ⟨by rw [h, abs_zero]; exact one_pos, h2, Or.inl h⟩
  rcases h with (h | h) | h
  · obtain ⟨k, _, ⟨a, ha, rfl⟩, hk⟩ := mem_iUnion.1 h
    obtain ⟨b1, b2, -, b4⟩ := leafTwist_bounds ha
    have h1 : (leafTwist a).1 = q.1 := by
      rw [← h0, ← hk]
      simp [leafPlace, slotRot, stdFlip]
    refine ⟨h1 ▸ b1, h2, ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain rfl := injective_leafPlace 0 hk
      rcases lt_or_ge (leafTwist a).2.re 0 with hre | hre
      exacts [Or.inr (Or.inl hre), Or.inl (b4 hre)]
    · have h3 : slotDir 0 * (26 / 5 - q.2) =
          slotDir k * (((26 / 5 : ℝ) : ℂ) + -(leafTwist a).2) := by
        have := congrArg Prod.snd hk
        simp only [leafPlace, slotRot, stdFlip, Bool.false_eq_true, if_false] at this
        rw [← this]
        push_cast
        ring
      have h4 := re_le_of_slotDir_mul_eq hk0.symm h3
      rw [norm_neg] at h4
      have h5 : ((26 / 5 : ℂ) - q.2).re = 26 / 5 - q.2.re := by norm_num
      exact Or.inr (Or.inr (by linarith))
  · exact key (h0 ▸ h.1)
  · obtain ⟨k, y, hy, hk⟩ := mem_iUnion.1 h
    exact key (by rw [← h0, ← hk]; exact hy.1)

/-- The map of the model space into Euclidean space which carries the twisted circle of the leaf at
slot `0` to the unit circle of the plane. -/
def handleMap (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := flatten (unroll (leafPlace 0 x))

/-- The domain of `handleMap`: the points near the plane and off the axis of the leaf. -/
def handleDomain : Set (ℝ × ℂ) := {x | |x.1| < 1 ∧ (leafPlace 0 x).2 ≠ 0}

/-- The clasper lies in the domain. -/
theorem pieces_subset_handleDomain : pieces leafTwist ⊆ handleDomain := fun x hx => by
  have h := bounds_of_mem_pieces_leafTwist (q := leafPlace 0 x) (by rwa [leafPlace_leafPlace])
  exact ⟨by simpa [leafPlace_zero] using h.1, h.2.1⟩

/-- The domain is open. -/
theorem isOpen_handleDomain : IsOpen handleDomain :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    (isOpen_ne_fun (continuous_snd.comp (contDiff_leafPlace 0).continuous) continuous_const)

/-- The map `handleMap` takes its values in the complement of the handcuff graph. -/
theorem handleMap_mem_compl {x : ℝ × ℂ} (hx : x ∈ handleDomain) :
    handleMap x ∈ Knot.Handcuff.compl := by
  refine flatten_mem_compl (unroll_ne_zero hx.2) ?_
  have h1 := (leafRadius_mem (norm_planeDirection hx.2)).2.2
  have h2 := hx.1
  show |(leafPlace 0 x).1 - leafHeight _| ≤ 2
  refine (abs_sub _ _).trans ?_
  have h3 : (leafPlace 0 x).1 = x.1 := by rw [leafPlace_zero]
  rw [h3]
  linarith

/-- The map `handleMap` is smooth on its domain. -/
theorem contDiffAt_handleMap {x : ℝ × ℂ} (hx : x ∈ handleDomain) : ContDiffAt ℝ ∞ handleMap x :=
  contDiff_flatten.contDiffAt.comp x
    ((contDiffAt_unroll hx.2).comp x (contDiff_leafPlace 0).contDiffAt)

/-- The map `handleMap` is injective on its domain. -/
theorem injOn_handleMap : InjOn handleMap handleDomain := fun x hx y hy h => by
  have h1 := congrArg roll (injective_flatten h)
  rw [roll_unroll hx.2, roll_unroll hy.2] at h1
  exact injective_leafPlace 0 h1

/-- The map `handleMap` preserves orientation on its domain. -/
theorem preservesAt_handleMap {x : ℝ × ℂ} (hx : x ∈ handleDomain) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.euclidean 3) handleMap x := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (leafPlace 0) x :=
    (contDiff_leafPlace 0).contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) unroll (leafPlace 0 x) :=
    (contDiffAt_unroll hx.2).contMDiffAt.mdifferentiableAt (by simp)
  exact (preserves_flatten _).comp
    ((preservesAt_unroll hx.2).comp (preservesAt_leafPlace 0 x) h2 h1)
    (contDiff_flatten.contMDiff.mdifferentiableAt (by simp)) (h2.comp x h1)

/-- The image of the twisted Y-clasper has an atlas in the complement of the handcuff graph. -/
theorem exists_isAtlas_handleMap : ∃ χ : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → ℝ × ℂ → EuclideanSpace ℝ (Fin 3),
    IsAtlas (Manifold.Orientation.euclidean 3) ∅ (fun l => handleMap '' twistedYModel.leaf l)
      (fun d => handleMap '' twistedYModel.diskLeaf d) (fun v => handleMap '' twistedYModel.node v)
      (fun e => handleMap '' twistedYModel.edge e) flatYEnds (fun _ => false) χ ∧
    ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ Knot.Handcuff.compl := by
  obtain ⟨χ, h, hχ⟩ := isAtlas_twistedYChart.exists_isAtlas_subset isOpen_handleDomain
    (carrier_twistedYModel.trans_subset pieces_subset_handleDomain)
  have hV : ∀ c, ∀ p ∈ chartDomain c, χ c p ∈ handleDomain := fun c p hp => (hχ c ⟨p, hp, rfl⟩).1
  have hopen : ∀ c : Fin 3 ⊕ Fin 0 ⊕ Fin 1, IsOpen (chartDomain c) := by
    first
      | exact fun c => isOpen_chartDomain c
      | exact fun c => isOpen_chartDomain
      | (rintro (l | d | v)
         exacts [isOpen_leafDomain, d.elim0, isOpen_nodeDomain])
      | (rintro (l | d | v) <;>
          simp only [chartDomain, leafDomain, diskLeafDomain, nodeDomain, setOf_and, setOf_or] <;>
          repeat' first
            | exact isOpen_lt (by fun_prop) (by fun_prop)
            | exact isOpen_ne_fun (by fun_prop) (by fun_prop)
            | apply IsOpen.inter
            | apply IsOpen.union
            | refine isOpen_iUnion fun _ => ?_)
  obtain ⟨h1, h2, h3, -, h5, h6, h7, -, -, -⟩ := h
  refine ⟨fun c => handleMap ∘ χ c, ⟨fun c p hp =>
      (contDiffAt_handleMap (hV c p hp)).contMDiffAt.comp_contMDiffWithinAt p (h1 c p hp),
    fun c p hp => ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, ?_⟩,
    fun l => (congrArg (image handleMap) (h3 l)).trans (image_comp handleMap _ _).symm,
    fun d => d.elim0,
    fun v => (congrArg (image handleMap) (h5 v)).trans (image_comp handleMap _ _).symm,
    fun x => (congrArg (image handleMap) (h6 x)).trans (image_comp handleMap _ _).symm,
    fun c c' p p' hp hp' =>
      (injOn_handleMap.eq_iff (hV c p hp) (hV c' p' hp')).trans (h7 c c' p p' hp hp'),
    fun _ _ _ => notMem_empty _, fun _ _ _ => notMem_empty _, fun d => d.elim0⟩,
    fun c p hp => handleMap_mem_compl (hV c p hp)⟩
  exact Manifold.Orientation.PreservesAt.comp (preservesAt_handleMap (hV c p hp)) (h2 c p hp).2
    ((contDiffAt_handleMap (hV c p hp)).contMDiffAt.mdifferentiableAt (by simp))
    (((h1 c).contMDiffAt ((hopen c).mem_nhds hp)).mdifferentiableAt (by simp))

instance : Nonempty Knot.Handcuff.compl := ⟨⟨_, Knot.Handcuff.unknot_mem_compl 0 0⟩⟩

/-- The twisted Y-clasper in the complement of the handcuff graph: its leaf at slot `0` runs around
the unit circle of the plane. -/
def handleY : GraphClasper ((Manifold.Orientation.euclidean 3).restrictOpens Knot.Handcuff.compl)
    (∅ : Set Knot.Handcuff.compl) where
  numLeaves := 3
  numDiskLeaves := 0
  numNodes := 1
  numEdges := 3
  leaf l := Subtype.val ⁻¹' (handleMap '' twistedYModel.leaf l)
  diskLeaf d := Subtype.val ⁻¹' (handleMap '' twistedYModel.diskLeaf d)
  node v := Subtype.val ⁻¹' (handleMap '' twistedYModel.node v)
  edge e := Subtype.val ⁻¹' (handleMap '' twistedYModel.edge e)
  exists_atlas' :=
    let ⟨_, h, hχ⟩ := exists_isAtlas_handleMap
    ⟨_, _, _, h.restrictOpens Knot.Handcuff.compl hχ⟩

/-- The surface of the clasper. -/
theorem carrier_handleY : handleY.carrier = Subtype.val ⁻¹' (handleMap '' pieces leafTwist) := by
  rw [← carrier_twistedYModel]
  simp only [GraphClasper.carrier, image_union, image_iUnion, preimage_union, preimage_iUnion]
  rfl

/-! ### The core of the leaf -/

/-- The torus with one hole, shrunk a little towards the origin, misses the handcuff graph. -/
theorem smul_mem_compl {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Knot.handleSurface) :
    (31 / 32 : ℝ) • q ∈ Knot.Handcuff.compl := by
  obtain ⟨h, hz⟩ := hq
  unfold Knot.handleFun at h
  set s := 8 * (1 + q 2) ^ 2 + q 0 ^ 2 with hs
  have h0 : 0 ≤ (9 - s) * (s - 1) := by nlinarith [mul_nonneg (sq_nonneg (q 1)) (sq_nonneg (q 0))]
  have h1 : 1 ≤ s := by nlinarith
  have h9 : s ≤ 9 := by nlinarith
  have hz2 : -(21 / 10) ≤ q 2 := by nlinarith [sq_nonneg (q 0)]
  have hA : (Knot.Handcuff.angleA ((31 / 32 : ℝ) • q)).re =
      (31 / 32) ^ 2 * s + 1 / 4 * (63 / 32 + 31 / 16 * q 2) - 5 := by
    show 8 * (1 + 31 / 32 * q 2) ^ 2 + (31 / 32 * q 0) ^ 2 - 5 = _
    rw [hs]
    ring
  have hA' : (Knot.Handcuff.angleA ((31 / 32 : ℝ) • q)).im = 31 / 32 * q 1 := rfl
  have hB : (Knot.Handcuff.angleB ((31 / 32 : ℝ) • q)).re = 1 + 31 / 32 * q 2 := rfl
  have hB' : (Knot.Handcuff.angleB ((31 / 32 : ℝ) • q)).im = 31 / 32 * q 0 := rfl
  have key : q 1 = 0 → s = 1 ∨ s = 9 := fun hy => by
    rw [hy] at h
    rcases mul_eq_zero.1 (by linarith : (9 - s) * (s - 1) = 0) with h2 | h2
    exacts [Or.inr (by linarith), Or.inl (by linarith)]
  refine Knot.Handcuff.mem_compl.2 ⟨fun hcon => ?_, fun hcon => ?_, ?_⟩
  · have e1 := congrArg Complex.re hcon
    have e2 := congrArg Complex.im hcon
    rw [hA, Complex.zero_re] at e1
    rw [hA', Complex.zero_im] at e2
    rcases key (by linarith) with h2 | h2 <;> rw [h2] at e1 <;> linarith
  · have e1 := congrArg Complex.re hcon
    have e2 := congrArg Complex.im hcon
    rw [hB, Complex.zero_re] at e1
    rw [hB', Complex.zero_im] at e2
    have e3 : q 0 = 0 := by linarith
    have e4 : q 2 = -(32 / 31) := by linarith
    rw [e3, e4] at hs
    norm_num at hs
    linarith
  · by_contra hcon
    simp only [not_or, not_not, not_lt] at hcon
    rw [hA, hA', hB, hB'] at hcon
    obtain ⟨e1, e2, e3, e4⟩ := hcon
    have e5 : q 0 = 0 := by linarith
    rcases key (by linarith) with h2 | h2
    · rw [h2] at e2
      linarith
    · rw [h2, e5] at hs
      nlinarith

/-- The points of the unit circle in the linear coordinates. -/
theorem flatten_circle (t : ℝ) :
    flatten (0, 2 * Complex.exp (t * Complex.I)) = Knot.unknotCurve t := by
  rw [flatten_eq]
  simp [Knot.unknotCurve, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The points of a thin solid torus about the unit circle, other than those of the circle, lie in
its complement in the complement of the handcuff graph. -/
theorem exists_flatten_roundTube_eq {t : ℝ} {w : ℂ} (hw : ‖w‖ < 1) (hw0 : w ≠ 0) :
    ∃ x : ↥(range (Knot.Handcuff.knot 0))ᶜ,
      ((x : Knot.Handcuff.compl) : EuclideanSpace ℝ (Fin 3)) = flatten (roundTube (t, w)) := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw.le)
  have h2 : 0 < 2 + w.re := by linarith
  refine ⟨⟨⟨_, flatten_mem_compl (p := roundTube (t, w)) ?_ ?_⟩, ?_⟩, rfl⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 h2.ne') (Complex.exp_ne_zero _)
  · show |-w.im| ≤ 2
    rw [abs_neg]
    linarith [(Complex.abs_im_le_norm w).trans hw.le]
  · rintro ⟨u, hu⟩
    have h3 : flatten (0, 2 * Complex.exp (u * Complex.I)) = flatten (roundTube (t, w)) :=
      (flatten_circle u).trans (congrArg Subtype.val hu)
    have h4 : roundTube (u, 0) = roundTube (t, w) := by
      rw [← injective_flatten h3]
      simp [roundTube]
    exact hw0 (roundTube_inj (by simp) hw h4).1.symm

/-- The shrunk torus with one hole misses the unit circle. -/
theorem smul_notMem_range {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Knot.handleSurface) :
    (⟨(31 / 32 : ℝ) • q, smul_mem_compl hq⟩ : Knot.Handcuff.compl) ∉
      range (Knot.Handcuff.knot 0) := by
  rintro ⟨t, ht⟩
  have h : Knot.unknotCurve t = (31 / 32 : ℝ) • q := congrArg Subtype.val ht
  have h0 : Real.cos t = 31 / 32 * q 0 := congrArg (fun x => x.ofLp 0) h
  have h1 : Real.sin t = 31 / 32 * q 1 := congrArg (fun x => x.ofLp 1) h
  have h2 : 0 = 31 / 32 * q 2 := congrArg (fun x => x.ofLp 2) h
  have h3 := (Knot.handleFun_eq_zero_and_iff.1 ⟨hq.1, by linarith⟩).1
  have h4 := Real.cos_sq_add_sin_sq t
  rw [h0, h1] at h4
  linarith

open FundamentalGroup unitInterval in
/-- The ribbon about the unit circle which turns once has framing `1` in the complement of the
handcuff graph, because the parallel without turns bounds the shrunk torus with one hole. -/
theorem hasFraming_handcuff {T : Knot.Tube Knot.Handcuff.knot}
    (hT : ∀ p, (T 0 p : EuclideanSpace ℝ (Fin 3)) = flatten (ribbonTube leafRibbon p)) :
    T.HasFraming 0 1 := by
  suffices h : (T.twist fun _ => -1).HasFraming 0 (1 + -1) from
    (T.hasFraming_twist_iff (fun _ => -1) 0 1).1 h
  rw [add_neg_cancel, Knot.Tube.HasFraming, zpow_zero]
  refine (QuotientGroup.eq_one_iff _).2 ?_
  -- the knot as a loop of the torus with one hole
  have hF := Knot.Handcuff.isSeifertSurface_knot
  have hmem (t : ℝ) : Knot.Handcuff.knot 0 t ∈ (Subtype.val ⁻¹' Knot.handleSurface :
      Set Knot.Handcuff.compl) := hF.carrier_subset (mem_iUnion.2 ⟨0, t, rfl⟩)
  let p : Path (⟨_, hmem 0⟩ : (Subtype.val ⁻¹' Knot.handleSurface : Set Knot.Handcuff.compl))
      ⟨_, hmem 0⟩ :=
    { toFun := fun s => ⟨_, hmem (2 * Real.pi * s)⟩
      continuous_toFun := ((Knot.Handcuff.knot.contMDiff 0).continuous.comp
        (by fun_prop)).subtype_mk _
      source' := by simp
      target' := by simpa using Knot.Handcuff.knot.periodic 0 0 }
  have hp := hF.abelianization_eq_one p fun s => mem_iUnion.2 ⟨0, _, rfl⟩
  -- the shrinking of the torus
  let e : C((Subtype.val ⁻¹' Knot.handleSurface : Set Knot.Handcuff.compl),
      ↥(range (Knot.Handcuff.knot 0))ᶜ) :=
    ⟨fun x => ⟨⟨(31 / 32 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)), smul_mem_compl x.2⟩,
      smul_notMem_range x.2⟩, by fun_prop⟩
  obtain ⟨c₁, hc₁⟩ := exists_circleMap (p.map e.continuous)
  obtain ⟨c₀, hc₀⟩ := exists_circleMap ((T.twist fun _ => -1).parallelLoop 0)
  have hg := representsLoop_fromPath _ _ hc₀
  refine StatementNotions.NullType.mem_commutator_of_representsLoop e hp hc₁ (hg.of_homotopic ?_)
  -- the parallel is pushed to the shrunk circle along the discs of the solid torus
  let y : ℝ → ℂ := fun t => leafRibbon (Complex.exp (t * Complex.I)) *
    Complex.exp (t * Complex.I) ^ (-((1 : ℤˣ) : ℤ))
  have hyc : Continuous y := (contDiff_comp_exp fun e he => contDiffAt_leafRibbon he).continuous.mul
    (Continuous.zpow₀ (by fun_prop) _ fun t => Or.inl (Complex.exp_ne_zero _))
  have hy (t : ℝ) : ‖y t‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_zpow, Complex.norm_exp_ofReal_mul_I, one_zpow, mul_one]
    exact norm_leafRibbon_le (Complex.norm_exp_ofReal_mul_I t)
  have hy2 : y (2 * Real.pi) = y 0 := by simp [y, Complex.exp_two_pi_mul_I]
  let w : I × I → ℂ := fun x => ((1 - x.1 : ℝ) : ℂ) * y (2 * Real.pi * x.2) - ((x.1 / 16 : ℝ) : ℂ)
  have hw (x : I × I) : ‖w x‖ < 1 := by
    have h0 := x.1.2.1
    have h1 := x.1.2.2
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by positivity)]
    nlinarith [hy (2 * Real.pi * x.2), norm_nonneg (y (2 * Real.pi * x.2))]
  have hw0 (x : I × I) : w x ≠ 0 := fun h => by
    have h0 := x.1.2.1
    have h1 := x.1.2.2
    have h2 := congrArg Complex.re h
    have h3 := congrArg Complex.im h
    simp only [w, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im, sub_zero] at h2 h3
    have h4 := leafRibbon_mul_mem (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x.2))
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im] at h4
    rcases mul_eq_zero.1 h3 with h5 | h5
    · rw [h5] at h2
      linarith
    · have h6 := h4.resolve_right fun h => h (neg_eq_zero.2 h5)
      have h7 : (1 - (x.1 : ℝ)) * -(y (2 * Real.pi * x.2)).re ≥ 0 := mul_nonneg (by linarith) h6.le
      have h8 : (x.1 : ℝ) = 0 := by linarith
      rw [h8] at h2
      have h9 : (y (2 * Real.pi * x.2)).re = 0 := by linarith
      exact h6.ne' (neg_eq_zero.2 h9)
  choose G hG using fun x : I × I =>
    exists_flatten_roundTube_eq (t := 2 * Real.pi * x.2) (hw x) (hw0 x)
  have hwc : Continuous w := by fun_prop
  have hGc : Continuous G := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    refine (contDiff_flatten.continuous.comp (contDiff_roundTube.continuous.comp
      ((by fun_prop : Continuous fun x : I × I => 2 * Real.pi * (x.2 : ℝ)).prodMk hwc))).congr ?_
    exact fun x => (hG x).symm
  refine homotopic_of_square ⟨G, hGc⟩ (fun s => ?_) (fun t => ?_) fun t => ?_
  · refine Subtype.ext (Subtype.ext ?_)
    show ((G (s, 0) : Knot.Handcuff.compl) : EuclideanSpace ℝ (Fin 3)) = (G (s, 1)).1.1
    rw [hG, hG]
    simp [w, hy2, roundTube, Complex.exp_two_pi_mul_I]
  · rw [hc₀]
    refine Subtype.ext (Subtype.ext ?_)
    show ((T.twist fun _ => -1) 0 (2 * Real.pi * t, 1) : EuclideanSpace ℝ (Fin 3)) = (G (0, t)).1.1
    have h1 : Complex.exp (((-1 : ℤ) : ℂ) * ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) * 1 =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ^ (-((1 : ℤˣ) : ℤ)) := by
      rw [mul_one, mul_assoc, Complex.exp_int_mul, Units.val_one]
    have h2 : ‖Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ^ (-((1 : ℤˣ) : ℤ))‖ ≤ 1 := by
      rw [norm_zpow, Complex.norm_exp_ofReal_mul_I, one_zpow]
    rw [hG, Knot.Tube.twist_apply, hT, h1, ribbonTube_of_norm_le_one _ _ h2]
    simp [w, y]
  · rw [hc₁]
    refine Subtype.ext (Subtype.ext ?_)
    show (31 / 32 : ℝ) • Knot.unknotCurve (2 * Real.pi * t) = (G (1, t)).1.1
    rw [hG, ← flatten_circle, flatten, flatten, ← map_smul, ← map_smul]
    refine congrArg (fun p => modelToEuclidean (tip p)) (Prod.ext ?_ ?_)
    · simp [w, roundTube]
    · simp [w, roundTube]
      ring

/-- The map `unroll` is inverse to the coordinates in which the twisted circle is round. -/
theorem unroll_starMap (h : ℝ) {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 1 ≤ r) :
    unroll (starMap (2 / 5) leafHeight leafRadius (h, (r : ℂ) * e)) = (h, (r : ℂ) * e) := by
  have hR : 0 < leafRadius e := by linarith [(leafRadius_mem he).1]
  rw [starMap_of_one_le _ _ _ _ he hr, unroll_polar _ he (by positivity), add_sub_cancel_right]
  refine Prod.ext rfl (congrArg (fun x : ℝ => (x : ℂ) * e) ?_)
  field_simp

/-- The torus with one hole meets the clasper only in the leaf at slot `0`. -/
theorem mem_leaf_of_mem_handleSurface {y : ℝ × ℂ} (hy : y ∈ pieces leafTwist)
    (h : handleMap y ∈ Knot.handleSurface) : y ∈ leafPlace 0 '' (leafTwist '' stdAnnulus) := by
  obtain ⟨q, rfl⟩ : ∃ q, leafPlace 0 q = y := ⟨_, leafPlace_leafPlace y⟩
  obtain ⟨h1, h2, h3⟩ := bounds_of_mem_pieces_leafTwist hy
  have key : 2 ≤ q.2.re → q = (0, 2) := fun hre => by
    rw [handleMap, leafPlace_leafPlace, unroll_of_re_nonneg h2 (by linarith), flatten_eq] at h
    obtain ⟨h4, h5 : q.1 / 20 ≤ 0⟩ := h
    have h6 := abs_lt.1 h1
    rcases h3 with h3 | h3 | h3
    · have h7 : (q.2.re / 2) ^ 2 + (q.2.im / 2) ^ 2 = 1 :=
        (Knot.handleFun_eq_zero_and_iff.1 ⟨h4, show q.1 / 20 = 0 by rw [h3, zero_div]⟩).1
      have h8 : q.2.im = 0 := by nlinarith
      exact Prod.ext h3 (Complex.ext (by rw [h8] at h7; norm_num; nlinarith) h8)
    · linarith
    · have h7 : (q.2.im / 2) ^ 2 * (7 + (q.2.re / 2) ^ 2) -
        (9 - (8 * (1 + q.1 / 20) ^ 2 + (q.2.re / 2) ^ 2)) *
          (8 * (1 + q.1 / 20) ^ 2 + (q.2.re / 2) ^ 2 - 1) = 0 := h4
      have h8 : 9 < 8 * (1 + q.1 / 20) ^ 2 + (q.2.re / 2) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg (q.2.im / 2)) (by positivity : 0 ≤ 7 + (q.2.re / 2) ^ 2)]
  refine mem_leaf_of_mem_pieces (fun p hp => (leafTwist_mem
    (stdAnnulus_union_stdBand_subset_leafDomain (Or.inl hp))).1)
    (leafTwist_of_re_nonneg (by norm_num)) ?_ (fun hre => key hre.ge) hy
  by_contra hcon
  have h4 := key (not_le.1 hcon).le
  rw [h4] at hcon
  norm_num at hcon

/-- The ribbon of the twisted leaf stays away from the axis. -/
theorem one_le_two_add_leafRibbon_re {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    1 ≤ 2 + (leafRibbon (Complex.exp (t * Complex.I)) * s).re := by
  have h1 : ‖leafRibbon (Complex.exp (t * Complex.I)) * s‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    nlinarith [norm_leafRibbon_le (Complex.norm_exp_ofReal_mul_I t), hs.1, hs.2,
      norm_nonneg (leafRibbon (Complex.exp (t * Complex.I)))]
  linarith [abs_le.1 ((Complex.abs_re_le_norm _).trans h1)]

/-- **A leaf around a knot of genus one.**  The leaf of the clasper at slot `0` contains a ribbon of
framing `1` about the unit circle, which touches the end of the edge and bounds a torus with one
hole that meets the clasper in this leaf only. -/
theorem exists_handleTube : ∃ T : Knot.Tube Knot.Handcuff.knot,
    (∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, T 0 (t, (s : ℂ)) ∈ handleY.leaf (0 : Fin 3)) ∧
    Knot.Handcuff.knot 0 0 ∈ handleY.edge (0 : Fin 3) ∧
    T.PreservesOrientation ((Manifold.Orientation.euclidean 3).restrictOpens Knot.Handcuff.compl) ∧
    T.HasFraming 0 1 ∧
    (Subtype.val ⁻¹' Knot.handleSurface : Set Knot.Handcuff.compl) ∩ handleY.carrier ⊆
      handleY.leaf (0 : Fin 3) := by
  obtain ⟨K₀, T₀, hT₀, ho⟩ := exists_tube (F := flatten) contDiff_flatten.contMDiff
    injective_flatten preserves_flatten (V := leafRibbon) (fun e he => contDiffAt_leafRibbon he)
    (fun e he => leafRibbon_ne_zero he) fun e he => norm_leafRibbon_le he
  have hK (i : Fin 1) (t : ℝ) : Knot.unknot i t = K₀ i t := by
    rw [Subsingleton.elim i 0, ← T₀.core, hT₀, ribbonTube_zero, flatten_circle]
    rfl
  have hmem (i : Fin 1) (p : ℝ × ℂ) : T₀.copy Knot.unknot hK i p ∈ Knot.Handcuff.compl := by
    rw [Knot.Tube.copy_apply, Subsingleton.elim i 0, hT₀]
    have h1 := norm_turnDisc_lt (V := leafRibbon) (fun e he => norm_leafRibbon_le he) p
    have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans h1.le)
    refine flatten_mem_compl (mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (Complex.exp_ne_zero _)) ?_
    · linarith
    · refine (abs_neg _).trans_le ?_
      linarith [(Complex.abs_im_le_norm _).trans h1.le]
  refine ⟨(T₀.copy Knot.unknot hK).restrict Knot.Handcuff.compl Knot.Handcuff.unknot_mem_compl hmem,
    fun t s hs => ?_, ?_, fun i p => ?_, hasFraming_handcuff hT₀, ?_⟩
  · have h1 := one_le_two_add_leafRibbon_re hs t
    refine ⟨leafPlace 0 (leafTwist (0, ((2 - s / 32 : ℝ) : ℂ) * Complex.exp (t * Complex.I))),
      ⟨_, ⟨_, mem_stdAnnulus_ray (Complex.norm_exp_ofReal_mul_I t)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, rfl⟩, ?_⟩
    rw [handleMap, leafPlace_leafPlace, ← starMap_leafRibbon hs, roundTube,
      unroll_starMap _ (Complex.norm_exp_ofReal_mul_I t) h1]
    refine Eq.trans ?_ (hT₀ _).symm
    have h2 : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
      exact hs.2
    rw [ribbonTube_of_norm_le_one _ _ h2]
    rfl
  · refine ⟨(0, 16 / 5), ⟨(0, 16 / 5), ⟨rfl, by norm_num, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
    · simp [slotRot, slotDir]
    · rw [handleMap, leafPlace_zero, unroll_of_re_nonneg (by norm_num) (by norm_num)]
      refine Eq.trans ?_ (flatten_circle 0)
      norm_num
  · exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _ _)
      (ho i p) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((Knot.Tube.contMDiff_self _ i p).mdifferentiableAt (by simp))
  · rintro x ⟨hx, hx'⟩
    rw [carrier_handleY] at hx'
    obtain ⟨y, hy, hyx⟩ := hx'
    exact ⟨y, mem_leaf_of_mem_handleSurface hy (hyx ▸ hx), hyx⟩

end Published5.SpecialLeaf
