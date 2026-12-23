/-
The two boundary edges of the half-plane without the origin, and the charts at its puncture.
-/
import Canon.Lemmas.Skein.PuncturedHalfPlane
import Canon.Lemmas.Skein.EndWeightBoundary

/-!
# The two boundary edges of the half-plane without the origin

The boundary of the half-plane without the origin has two connected components, the open
half-lines `x₀ = 0`, `x₁ > 0` and `x₀ = 0`, `x₁ < 0`: its two boundary edges.  A map from the
half-plane to the half-plane without the origin which is a closed embedding of the standard
half-disc without its centre, and which sends exactly the boundary points to boundary points,
sends the two half-lines of the boundary line to two different edges: both run into the same end
of the surface, and an edge runs into each of the two ends, the origin and the point at infinity,
only once.

## Main statements

* `Skein.PuncturedHalfPlane.connectedComponentIn_eq_iff`: two boundary points lie on the same
  component of the boundary exactly when their second coordinates have the same sign.
* `Skein.PuncturedHalfPlane.exists_forall_size_lt_or_lt`: the two half-lines of the boundary
  line run into the same end.
* `Skein.PuncturedHalfPlane.not_pos_iff_pos_of_isClosedEmbedding`: the images of the boundary
  points `(0, 1)` and `(0, -1)` lie on different edges.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace PuncturedHalfPlane

/-- The second coordinate of a boundary point of the half-plane without the origin is not
zero. -/
theorem val_one_ne_zero_of_mem_boundary {y : puncturedHalfPlane}
    (hy : y ∈ (𝓡∂ 2).boundary puncturedHalfPlane) : (y : EuclideanHalfSpace 2).val 1 ≠ 0 :=
  fun h1 => y.2 (ext_val ((mem_boundary_iff y).1 hy) h1)

/-- The point `(0, s)` of the boundary line is not the origin when `s ≠ 0`. -/
theorem bd_ne_zero {s : ℝ} (hs : s ≠ 0) : bd s ≠ 0 :=
  ne_zero_of_val (Or.inr (by rw [bd, pt_val_one]; exact hs))

/-- A boundary point of the half-plane without the origin is the point `(0, s)` for its second
coordinate `s`. -/
theorem eq_incl_bd {y : puncturedHalfPlane} (hy : y ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    y = incl (bd ((y : EuclideanHalfSpace 2).val 1)) := by
  have h : (y : EuclideanHalfSpace 2) = bd ((y : EuclideanHalfSpace 2).val 1) :=
    ext_val (by rw [(mem_boundary_iff y).1 hy, bd, pt_val_zero]) (by rw [bd, pt_val_one])
  rw [← h]
  exact (incl_coe y).symm

/-- The points `(0, s)` with `s` in a preconnected set of non-zero numbers form a preconnected
set of boundary points of the half-plane without the origin. -/
theorem isPreconnected_image_bd {Z : Set ℝ} (hZ : IsPreconnected Z) (h0 : (0 : ℝ) ∉ Z) :
    IsPreconnected ((fun s => incl (bd s)) '' Z) ∧
      (fun s => incl (bd s)) '' Z ⊆ (𝓡∂ 2).boundary puncturedHalfPlane := by
  have hne : ∀ s ∈ Z, bd s ≠ 0 := fun s hs => bd_ne_zero fun h => h0 (h ▸ hs)
  refine ⟨hZ.image _ (contMDiffOn_incl.continuousOn.comp continuous_bd.continuousOn hne), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [incl_mem_boundary_iff (hne s hs), bd, pt_val_zero]

/-- **The two boundary edges.**  Two boundary points of the half-plane without the origin lie on
the same connected component of the boundary exactly when their second coordinates have the
same sign. -/
theorem connectedComponentIn_eq_iff {x y : puncturedHalfPlane}
    (hx : x ∈ (𝓡∂ 2).boundary puncturedHalfPlane) (hy : y ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) x =
        connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) y ↔
      (0 < (x : EuclideanHalfSpace 2).val 1 ↔ 0 < (y : EuclideanHalfSpace 2).val 1) := by
  have hf : Continuous fun z : puncturedHalfPlane => (z : EuclideanHalfSpace 2).val 1 :=
    continuous_val_one.comp continuous_subtype_val
  constructor
  · intro h
    have hmem : y ∈ connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) x := by
      rw [h]
      exact mem_connectedComponentIn hy
    have himg := (isPreconnected_connectedComponentIn
      (F := (𝓡∂ 2).boundary puncturedHalfPlane) (x := x)).image _ hf.continuousOn
    have hno : ∀ a b : puncturedHalfPlane,
        a ∈ connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) x →
        b ∈ connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) x →
        0 < (a : EuclideanHalfSpace 2).val 1 → 0 < (b : EuclideanHalfSpace 2).val 1 := by
      intro a b ha hb hpos
      by_contra hneg
      obtain ⟨z, hz, e⟩ := himg.Icc_subset ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
        (⟨not_lt.1 hneg, hpos.le⟩ : (0 : ℝ) ∈ Icc _ _)
      exact val_one_ne_zero_of_mem_boundary (connectedComponentIn_subset _ _ hz) e
    exact ⟨hno x y (mem_connectedComponentIn hx) hmem, hno y x hmem (mem_connectedComponentIn hx)⟩
  · intro h
    have key : ∀ Z : Set ℝ, IsPreconnected Z → (0 : ℝ) ∉ Z →
        (x : EuclideanHalfSpace 2).val 1 ∈ Z → (y : EuclideanHalfSpace 2).val 1 ∈ Z →
        connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) x =
          connectedComponentIn ((𝓡∂ 2).boundary puncturedHalfPlane) y := by
      intro Z hZ h0 hxZ hyZ
      obtain ⟨hpre, hsub⟩ := isPreconnected_image_bd hZ h0
      have hxA : x ∈ (fun s => incl (bd s)) '' Z := ⟨_, hxZ, (eq_incl_bd hx).symm⟩
      have hyA : y ∈ (fun s => incl (bd s)) '' Z := ⟨_, hyZ, (eq_incl_bd hy).symm⟩
      exact connectedComponentIn_eq (hpre.subset_connectedComponentIn hxA hsub hyA)
    by_cases hpos : 0 < (x : EuclideanHalfSpace 2).val 1
    · exact key (Ioi 0) isPreconnected_Ioi (fun h0 => lt_irrefl (0 : ℝ) h0) hpos (h.1 hpos)
    · have hxn : (x : EuclideanHalfSpace 2).val 1 < 0 :=
        lt_of_le_of_ne (not_lt.1 hpos) (val_one_ne_zero_of_mem_boundary hx)
      have hyn : (y : EuclideanHalfSpace 2).val 1 < 0 :=
        lt_of_le_of_ne (not_lt.1 fun hy' => hpos (h.2 hy')) (val_one_ne_zero_of_mem_boundary hy)
      exact key (Iio 0) isPreconnected_Iio (fun h0 => lt_irrefl (0 : ℝ) h0) hxn hyn

/-! ### The two ends of the half-plane without the origin -/

/-- The size `x₀ + |x₁|` of a point of the half-plane. -/
def size (x : EuclideanHalfSpace 2) : ℝ :=
  x.val 0 + |x.val 1|

/-- The size of a point depends continuously on the point. -/
theorem continuous_size : Continuous size :=
  ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).add
    continuous_val_one.abs

/-- The size of the origin is `0`. -/
theorem size_zero : size 0 = 0 := by
  change (0 : ℝ) + |(0 : ℝ)| = 0
  rw [abs_zero, add_zero]

/-- The size of a boundary point is the absolute value of its second coordinate. -/
theorem size_of_mem_boundary {y : puncturedHalfPlane}
    (hy : y ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    size y = |(y : EuclideanHalfSpace 2).val 1| := by
  rw [size, (mem_boundary_iff y).1 hy, zero_add]

/-- The points whose size lies between `M⁻¹` and `M` form a compact part of the half-plane
without the origin. -/
theorem isCompact_shell {M : ℝ} (hM : 0 < M) :
    IsCompact {y : puncturedHalfPlane | M⁻¹ ≤ size y ∧ size y ≤ M} := by
  have hC : IsCompact ((fun q : ℝ × ℝ => halfPlanePt q.1 q.2) ''
      (Icc (0 : ℝ) M ×ˢ Icc (-M) M)) :=
    (isCompact_Icc.prod isCompact_Icc).image continuous_halfPlanePt
  have hK : IsCompact {x : EuclideanHalfSpace 2 | M⁻¹ ≤ size x ∧ size x ≤ M} := by
    refine hC.of_isClosed_subset ((isClosed_le continuous_const continuous_size).inter
      (isClosed_le continuous_size continuous_const)) ?_
    rintro x ⟨-, hx⟩
    have h0 : 0 ≤ x.val 0 := x.2
    have h1 := abs_nonneg (x.val 1)
    have hx' : x.val 0 + |x.val 1| ≤ M := hx
    refine ⟨(x.val 0, x.val 1), ⟨⟨h0, by linarith⟩, abs_le.1 (by linarith)⟩, ?_⟩
    exact halfPlane_ext (by rw [halfPlanePt_val_zero, max_eq_left h0]) (halfPlanePt_val_one _ _)
  refine Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK ?_
  intro x hx
  refine ⟨⟨x, ?_⟩, rfl⟩
  rintro rfl
  have h1 : M⁻¹ ≤ size 0 := hx.1
  rw [size_zero] at h1
  exact absurd (inv_pos.2 hM) (not_lt.2 h1)

/-- The point `(t (1 - s²), t s)` of the arc that joins the boundary points `(0, -t)` and
`(0, t)` around the origin, for `0 < t < 1` and `s` in `[-1, 1]`: it lies in the standard
half-disc and is not the origin. -/
theorem halfPlanePt_mem_diff {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    halfPlanePt (t * (1 - s ^ 2)) (t * s) ∈ standardHalfDisc \ {0} := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have h0 : 0 ≤ t * (1 - s ^ 2) := mul_nonneg ht.1.le (by linarith)
  refine ⟨halfPlanePt_mem_standardHalfDisc ?_ ?_, ?_⟩
  · nlinarith [ht.1, ht.2, sq_nonneg s]
  · rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
  · intro h
    have h1 : (halfPlanePt (t * (1 - s ^ 2)) (t * s)).val 0 = 0 := by
      rw [mem_singleton_iff.1 h]
      rfl
    have h2 : (halfPlanePt (t * (1 - s ^ 2)) (t * s)).val 1 = 0 := by
      rw [mem_singleton_iff.1 h]
      rfl
    rw [halfPlanePt_val_zero, max_eq_left h0] at h1
    rw [halfPlanePt_val_one] at h2
    have hs0 : s = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h ht.1.ne'
      · exact h
    rw [hs0] at h1
    norm_num at h1
    exact ht.1.ne' h1

/-- **A point that tends to the origin leaves every compact part.**  Let `ψ` be a map from the
half-plane to the half-plane without the origin which is a closed embedding of the standard
half-disc without its centre.  For every `M > 0`, the images of the points of the small arcs
around the origin do not have a size between `M⁻¹` and `M`. -/
theorem exists_forall_size_notMem {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane}
    (hcl : Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ)) {M : ℝ}
    (hM : 0 < M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      size (ψ (halfPlanePt (t * (1 - s ^ 2)) (t * s))) ∉ Icc M⁻¹ M := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  set K : Set puncturedHalfPlane := {y | M⁻¹ ≤ size y ∧ size y ≤ M} with hKdef
  have hA : IsCompact (Subtype.val '' ((standardHalfDisc \ {0}).domRestrict ψ ⁻¹' K)) :=
    (hcl.isCompact_preimage (isCompact_shell hM)).image continuous_subtype_val
  have h0A : (0 : EuclideanHalfSpace 2) ∉
      Subtype.val '' ((standardHalfDisc \ {0}).domRestrict ψ ⁻¹' K) := by
    rintro ⟨z, -, hz⟩
    exact z.2.2 hz
  have hΓ : Continuous fun q : ℝ × ℝ => halfPlanePt (q.1 * (1 - q.2 ^ 2)) (q.1 * q.2) :=
    continuous_halfPlanePt.comp ((continuous_fst.mul (continuous_const.sub
      (continuous_snd.pow 2))).prodMk (continuous_fst.mul continuous_snd))
  have hopen : IsOpen ((fun q : ℝ × ℝ => halfPlanePt (q.1 * (1 - q.2 ^ 2)) (q.1 * q.2)) ⁻¹'
      (Subtype.val '' ((standardHalfDisc \ {0}).domRestrict ψ ⁻¹' K))ᶜ) :=
    hA.isClosed.isOpen_compl.preimage hΓ
  have hsub : ({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆
      (fun q : ℝ × ℝ => halfPlanePt (q.1 * (1 - q.2 ^ 2)) (q.1 * q.2)) ⁻¹'
      (Subtype.val '' ((standardHalfDisc \ {0}).domRestrict ψ ⁻¹' K))ᶜ := by
    rintro ⟨t, s⟩ ⟨ht, -⟩
    have ht0 : t = 0 := ht
    have e : halfPlanePt (t * (1 - s ^ 2)) (t * s) = 0 := by
      refine halfPlane_ext ?_ ?_
      · rw [halfPlanePt_val_zero, ht0, zero_mul, max_self]
        rfl
      · rw [halfPlanePt_val_one, ht0, zero_mul]
        rfl
    rw [mem_preimage, e]
    exact h0A
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun t ht s hs hmem => ?_⟩
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have htu : t ∈ u := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left _ _)
  have hn := huv (mk_mem_prod htu (hv hs))
  exact hn ⟨⟨_, halfPlanePt_mem_diff ht1 hs⟩, hmem, rfl⟩

/-- **The two half-lines of the boundary line run into the same end.**  Let `ψ` be a map from
the half-plane to the half-plane without the origin which is a closed embedding of the standard
half-disc without its centre.  For every `M ≥ 1`, the images of the boundary points `(0, t)` and
`(0, -t)` with `t > 0` small both have a size below `M⁻¹`, or both have a size above `M`. -/
theorem exists_forall_size_lt_or_lt {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane}
    (hcl : Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ)) {M : ℝ}
    (hM : 1 ≤ M) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) δ,
      (size (ψ (bd t)) < M⁻¹ ∧ size (ψ (bd (-t))) < M⁻¹) ∨
        (M < size (ψ (bd t)) ∧ M < size (ψ (bd (-t)))) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hMi : M⁻¹ ≤ M := (inv_le_one_of_one_le₀ hM).trans hM
  obtain ⟨δ, hδ, hav⟩ := exists_forall_size_notMem hcl hM0
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le hδ.2⟩
  have hψ : ContinuousOn ψ (standardHalfDisc \ {0}) :=
    continuousOn_iff_continuous_domRestrict.2 hcl.continuous
  have hγ : Continuous fun s : ℝ => halfPlanePt (t * (1 - s ^ 2)) (t * s) :=
    continuous_halfPlanePt.comp ((continuous_const.mul (continuous_const.sub
      (continuous_id.pow 2))).prodMk (continuous_const.mul continuous_id))
  have hf : ContinuousOn (fun s : ℝ => size (ψ (halfPlanePt (t * (1 - s ^ 2)) (t * s))))
      (Icc (-1 : ℝ) 1) :=
    (continuous_size.comp continuous_subtype_val).comp_continuousOn
      (hψ.comp hγ.continuousOn fun s hs => halfPlanePt_mem_diff ht1 hs)
  have hpre := (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1)).image _ hf
  have e1 : halfPlanePt (t * (1 - (1 : ℝ) ^ 2)) (t * 1) = bd t := by
    refine halfPlane_ext ?_ ?_
    · rw [halfPlanePt_val_zero, bd, pt_val_zero]
      norm_num
    · rw [halfPlanePt_val_one, bd, pt_val_one, mul_one]
  have e2 : halfPlanePt (t * (1 - (-1 : ℝ) ^ 2)) (t * -1) = bd (-t) := by
    refine halfPlane_ext ?_ ?_
    · rw [halfPlanePt_val_zero, bd, pt_val_zero]
      norm_num
    · rw [halfPlanePt_val_one, bd, pt_val_one, mul_neg_one]
  have h1 : size (ψ (bd t)) ∈ (fun s : ℝ => size (ψ (halfPlanePt (t * (1 - s ^ 2)) (t * s)))) ''
      Icc (-1 : ℝ) 1 := ⟨1, ⟨by norm_num, le_rfl⟩, congrArg (fun x => size (ψ x)) e1⟩
  have h2 : size (ψ (bd (-t))) ∈
      (fun s : ℝ => size (ψ (halfPlanePt (t * (1 - s ^ 2)) (t * s)))) '' Icc (-1 : ℝ) 1 :=
    ⟨-1, ⟨le_rfl, by norm_num⟩, congrArg (fun x => size (ψ x)) e2⟩
  have hno : ∀ c ∈ (fun s : ℝ => size (ψ (halfPlanePt (t * (1 - s ^ 2)) (t * s)))) ''
      Icc (-1 : ℝ) 1, c < M⁻¹ ∨ M < c := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hav t ht s hs hc
  have hcross : ∀ a ∈ (fun s : ℝ => size (ψ (halfPlanePt (t * (1 - s ^ 2)) (t * s)))) ''
      Icc (-1 : ℝ) 1, ∀ b ∈ (fun s : ℝ => size (ψ (halfPlanePt (t * (1 - s ^ 2)) (t * s)))) ''
      Icc (-1 : ℝ) 1, a < M⁻¹ → ¬M < b := by
    intro a ha b hb hlt hgt
    have hmem := hpre.Icc_subset ha hb ⟨hlt.le, hMi.trans hgt.le⟩
    rcases hno _ hmem with h | h
    · exact lt_irrefl _ h
    · exact absurd h (not_lt.2 hMi)
  rcases hno _ h1 with ha | ha
  · rcases hno _ h2 with hb | hb
    · exact Or.inl ⟨ha, hb⟩
    · exact absurd hb (hcross _ h1 _ h2 ha)
  · rcases hno _ h2 with hb | hb
    · exact absurd ha (hcross _ h2 _ h1 hb)
    · exact Or.inr ⟨ha, hb⟩

/-- Two continuous functions on an interval with no common value cannot both cross the same
level. -/
theorem false_of_continuousOn_of_lt {F₁ F₂ : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (h₁ : ContinuousOn F₁ (Icc u v)) (h₂ : ContinuousOn F₂ (Icc u v))
    (hne : ∀ t ∈ Icc u v, ∀ t' ∈ Icc u v, F₁ t ≠ F₂ t')
    (h1 : F₁ u < c) (h2 : F₂ u < c) (h3 : c < F₁ v) (h4 : c < F₂ v) : False := by
  rcases le_total (F₁ v) (F₂ v) with hle | hle
  · obtain ⟨t', ht', e⟩ := intermediate_value_Icc huv h₂ ⟨(h2.trans h3).le, hle⟩
    exact hne v (right_mem_Icc.2 huv) t' ht' e.symm
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc huv h₁ ⟨(h1.trans h4).le, hle⟩
    exact hne t ht v (right_mem_Icc.2 huv) e

/-- A continuous function without zeros on a preconnected set of real numbers has a constant
sign. -/
theorem pos_iff_pos_of_continuousOn {g : ℝ → ℝ} {Z : Set ℝ} (hZ : IsPreconnected Z)
    (hg : ContinuousOn g Z) (hne : ∀ t ∈ Z, g t ≠ 0) {a b : ℝ} (ha : a ∈ Z) (hb : b ∈ Z) :
    0 < g a ↔ 0 < g b := by
  have himg := hZ.image g hg
  have key : ∀ a ∈ Z, ∀ b ∈ Z, 0 < g a → 0 < g b := by
    intro a ha b hb hpos
    by_contra hneg
    obtain ⟨z, hz, e⟩ := himg.Icc_subset ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      (⟨not_lt.1 hneg, hpos.le⟩ : (0 : ℝ) ∈ Icc _ _)
    exact hne z hz e
  exact ⟨key a ha b hb, key b hb a ha⟩

/-- **A chart at a puncture joins two different boundary edges.**  Let `ψ` be a map from the
half-plane to the half-plane without the origin which is a closed embedding of the standard
half-disc without its centre and which, away from the origin, sends exactly the points of the
boundary line to boundary points.  Then the images of the boundary points `(0, 1)` and `(0, -1)`
lie on different boundary edges: their second coordinates have different signs. -/
theorem not_pos_iff_pos_of_isClosedEmbedding {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane}
    (hcl : Topology.IsClosedEmbedding ((standardHalfDisc \ {0}).domRestrict ψ))
    (hb : ∀ x ≠ 0, (ψ x ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ x.val 0 = 0)) :
    ¬(0 < (ψ (bd 1) : EuclideanHalfSpace 2).val 1 ↔
      0 < (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1) := by
  intro hsame
  have hψ : ContinuousOn ψ (standardHalfDisc \ {0}) :=
    continuousOn_iff_continuous_domRestrict.2 hcl.continuous
  -- the points `(0, t)` with `0 < |t| ≤ 3` lie in the standard half-disc without its centre
  have hD : ∀ t : ℝ, t ≠ 0 → |t| ≤ 3 → bd t ∈ standardHalfDisc \ {0} := by
    intro t ht0 ht3
    refine ⟨fun k => ?_, bd_ne_zero ht0⟩
    fin_cases k
    · change |(bd t).val 0| ≤ 3
      rw [bd, pt_val_zero, abs_zero]
      norm_num
    · change |(bd t).val 1| ≤ 3
      rw [bd, pt_val_one]
      exact ht3
  have hbd : ∀ t : ℝ, t ≠ 0 → ψ (bd t) ∈ (𝓡∂ 2).boundary puncturedHalfPlane := fun t ht0 =>
    (hb _ (bd_ne_zero ht0)).2 (by rw [bd, pt_val_zero])
  -- the second coordinates along the two half-lines
  have hcont : ∀ e : ℝ, e ≠ 0 → |e| = 1 → ContinuousOn
      (fun t : ℝ => (ψ (bd (e * t)) : EuclideanHalfSpace 2).val 1) (Ioc (0 : ℝ) 3) := by
    intro e he0 he1
    refine (continuous_val_one.comp continuous_subtype_val).comp_continuousOn
      (hψ.comp (continuous_bd.comp (continuous_const.mul continuous_id)).continuousOn
        fun t ht => hD _ (mul_ne_zero he0 ht.1.ne') ?_)
    rw [abs_mul, he1, one_mul, abs_of_pos ht.1]
    exact ht.2
  have hne : ∀ e : ℝ, e ≠ 0 → ∀ t ∈ Ioc (0 : ℝ) 3,
      (ψ (bd (e * t)) : EuclideanHalfSpace 2).val 1 ≠ 0 := fun e he0 t ht =>
    val_one_ne_zero_of_mem_boundary (hbd _ (mul_ne_zero he0 ht.1.ne'))
  have h1mem : (1 : ℝ) ∈ Ioc (0 : ℝ) 3 := ⟨one_pos, by norm_num⟩
  have hsign : ∀ t ∈ Ioc (0 : ℝ) 3, ∀ t' ∈ Ioc (0 : ℝ) 3,
      (0 < (ψ (bd (1 * t)) : EuclideanHalfSpace 2).val 1 ↔
        0 < (ψ (bd (-1 * t')) : EuclideanHalfSpace 2).val 1) := by
    intro t ht t' ht'
    have e1 := pos_iff_pos_of_continuousOn isPreconnected_Ioc (hcont 1 one_ne_zero abs_one)
      (hne 1 one_ne_zero) ht h1mem
    have e2 := pos_iff_pos_of_continuousOn isPreconnected_Ioc
      (hcont (-1) (neg_ne_zero.2 one_ne_zero) (by rw [abs_neg, abs_one]))
      (hne (-1) (neg_ne_zero.2 one_ne_zero)) h1mem ht'
    rw [mul_one] at e1
    rw [mul_one] at e2
    exact (e1.trans hsame).trans e2
  -- the sizes along the two half-lines have no common value
  have hsz : ∀ e : ℝ, e ≠ 0 → ∀ t ∈ Ioc (0 : ℝ) 3,
      size (ψ (bd (e * t))) = |(ψ (bd (e * t)) : EuclideanHalfSpace 2).val 1| :=
    fun e he0 t ht => size_of_mem_boundary (hbd _ (mul_ne_zero he0 ht.1.ne'))
  have hinj : ∀ t ∈ Ioc (0 : ℝ) 3, ∀ t' ∈ Ioc (0 : ℝ) 3,
      size (ψ (bd (1 * t))) ≠ size (ψ (bd (-1 * t'))) := by
    intro t ht t' ht' e
    rw [hsz 1 one_ne_zero t ht, hsz (-1) (neg_ne_zero.2 one_ne_zero) t' ht'] at e
    have hs := hsign t ht t' ht'
    have hn1 := hne 1 one_ne_zero t ht
    have hn2 := hne (-1) (neg_ne_zero.2 one_ne_zero) t' ht'
    have hval : (ψ (bd (1 * t)) : EuclideanHalfSpace 2).val 1 =
        (ψ (bd (-1 * t')) : EuclideanHalfSpace 2).val 1 := by
      rcases abs_eq_abs.1 e with h | h
      · exact h
      · exfalso
        by_cases hp : 0 < (ψ (bd (1 * t)) : EuclideanHalfSpace 2).val 1
        · have := hs.1 hp
          linarith
        · have hq : ¬0 < (ψ (bd (-1 * t')) : EuclideanHalfSpace 2).val 1 := fun hq => hp (hs.2 hq)
          have h3 := lt_of_le_of_ne (not_lt.1 hp) hn1
          have h4 := lt_of_le_of_ne (not_lt.1 hq) hn2
          linarith
    have hpt : ψ (bd (1 * t)) = ψ (bd (-1 * t')) := by
      refine Subtype.ext (ext_val ?_ hval)
      rw [(mem_boundary_iff _).1 (hbd _ (mul_ne_zero one_ne_zero ht.1.ne')),
        (mem_boundary_iff _).1 (hbd _ (mul_ne_zero (neg_ne_zero.2 one_ne_zero) ht'.1.ne'))]
    have hDt : bd (1 * t) ∈ standardHalfDisc \ {0} :=
      hD _ (mul_ne_zero one_ne_zero ht.1.ne') (by rw [one_mul, abs_of_pos ht.1]; exact ht.2)
    have hDt' : bd (-1 * t') ∈ standardHalfDisc \ {0} :=
      hD _ (mul_ne_zero (neg_ne_zero.2 one_ne_zero) ht'.1.ne')
        (by rw [neg_one_mul, abs_neg, abs_of_pos ht'.1]; exact ht'.2)
    have hpt' := congrArg Subtype.val
      (hcl.injective (a₁ := ⟨_, hDt⟩) (a₂ := ⟨_, hDt'⟩) hpt)
    have hc := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) hpt'
    simp only [bd, pt_val_one] at hc
    linarith [ht.1, ht'.1]
  -- a level that both sizes cross
  have h3mem : (3 : ℝ) ∈ Ioc (0 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have ha : 0 < size (ψ (bd (1 * 3))) := by
    rw [hsz 1 one_ne_zero 3 h3mem]
    exact abs_pos.2 (hne 1 one_ne_zero 3 h3mem)
  have hb' : 0 < size (ψ (bd (-1 * 3))) := by
    rw [hsz (-1) (neg_ne_zero.2 one_ne_zero) 3 h3mem]
    exact abs_pos.2 (hne (-1) (neg_ne_zero.2 one_ne_zero) 3 h3mem)
  set a := size (ψ (bd (1 * 3))) with hadef
  set b := size (ψ (bd (-1 * 3))) with hbdef
  have hai := inv_pos.2 ha
  have hbi := inv_pos.2 hb'
  have hM1 : 1 ≤ a + b + a⁻¹ + b⁻¹ + 1 := by linarith
  have hM0 : 0 < a + b + a⁻¹ + b⁻¹ + 1 := by linarith
  have hMa : (a + b + a⁻¹ + b⁻¹ + 1)⁻¹ < a := by
    rw [inv_lt_comm₀ hM0 ha]
    linarith
  have hMb : (a + b + a⁻¹ + b⁻¹ + 1)⁻¹ < b := by
    rw [inv_lt_comm₀ hM0 hb']
    linarith
  obtain ⟨δ, hδ, hend⟩ := exists_forall_size_lt_or_lt hcl hM1
  have ht₀ : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
  have hle : δ / 2 ≤ 3 := by linarith [hδ.2, hδ.1]
  have hIcc : Icc (δ / 2) 3 ⊆ Ioc (0 : ℝ) 3 := fun t ht => ⟨ht₀.1.trans_le ht.1, ht.2⟩
  have hF : ∀ e : ℝ, e ≠ 0 → |e| = 1 →
      ContinuousOn (fun t : ℝ => size (ψ (bd (e * t)))) (Icc (δ / 2) 3) := by
    intro e he0 he1
    refine (continuous_size.comp continuous_subtype_val).comp_continuousOn
      (hψ.comp (continuous_bd.comp (continuous_const.mul continuous_id)).continuousOn
        fun t ht => hD _ (mul_ne_zero he0 (hIcc ht).1.ne') ?_)
    rw [abs_mul, he1, one_mul, abs_of_pos (hIcc ht).1]
    exact ht.2
  have hF₁ := hF 1 one_ne_zero abs_one
  have hF₂ := hF (-1) (neg_ne_zero.2 one_ne_zero) (by rw [abs_neg, abs_one])
  have hne' : ∀ t ∈ Icc (δ / 2) 3, ∀ t' ∈ Icc (δ / 2) 3,
      size (ψ (bd (1 * t))) ≠ size (ψ (bd (-1 * t'))) := fun t ht t' ht' =>
    hinj t (hIcc ht) t' (hIcc ht')
  rcases hend (δ / 2) ht₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine false_of_continuousOn_of_lt hle hF₁ hF₂ hne' ?_ ?_ hMa hMb
    · rw [one_mul]
      exact h1
    · rw [neg_one_mul]
      exact h2
  · refine false_of_continuousOn_of_lt (F₁ := fun t => -size (ψ (bd (1 * t))))
      (F₂ := fun t => -size (ψ (bd (-1 * t)))) (c := -(a + b + a⁻¹ + b⁻¹ + 1)) hle hF₁.neg hF₂.neg
      (fun t ht t' ht' e => hne' t ht t' ht' (neg_injective e)) ?_ ?_ ?_ ?_
    · rw [one_mul]
      exact neg_lt_neg h1
    · rw [neg_one_mul]
      exact neg_lt_neg h2
    · change -(a + b + a⁻¹ + b⁻¹ + 1) < -a
      linarith
    · change -(a + b + a⁻¹ + b⁻¹ + 1) < -b
      linarith

end PuncturedHalfPlane

end Skein
