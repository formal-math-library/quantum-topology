/-
A corner curve of an embedded diagram belongs to one marked point of the surface.
-/
import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Lemmas.QuantumTrace.BadArc.CornerCusp
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerArc
import Canon.Skein.MullerBasis

/-!
# Corner curves are parallel to a marked point

A topological chart at a boundary puncture of the punctured surface leaves every compact set near
the origin, so in the closed surface it tends to one marked point of the boundary.  An arc over the
standard curve of such a chart shrinks towards the puncture, its ends in the boundary, until it lies
in a smooth chart at this marked point.  There the two boundary rays of the first chart are on
different sides of the marked point, so the arc moves to the half-circle about it.

## Main statements

* `Links5.CornerCurve.exists_tendsto`: a chart at a boundary puncture tends to a marked point.
* `Links5.CornerCurve.isParallelToCorner_of_image_eq`: an arc over the standard curve of the chart
  is parallel to this marked point.
* `Links5.exists_forall_isParallelToCorner`: the corner curves at one puncture are parallel to one
  marked point.
-/

open Set Filter Topology
open Skein Skein.PuncturedHalfPlane Skein.HalfPlaneBoundary
open scoped Manifold ContDiff

noncomputable section

namespace Links5

namespace CornerCurve

/-- The closed half-plane is a Hausdorff space. -/
theorem t2Space_halfPlane : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

attribute [local instance] t2Space_halfPlane

/-- A property of the points of the half-plane near the origin holds on a half-square. -/
theorem exists_pos_forall_of_eventually {P : EuclideanHalfSpace 2 → Prop}
    (h : ∀ᶠ x in 𝓝[≠] 0, P x) :
    ∃ δ > 0, ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ → P x := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨U, hU, hUP⟩ := (mem_nhds_induced Subtype.val _ _).1 h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, half_pos hε, fun x hx h0 h1 => hUP (hball ?_) hx⟩
  rw [Metric.mem_ball, show (0 : EuclideanHalfSpace 2).val = 0 from rfl, dist_zero_right,
    EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt (by positivity) hε.le]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [x.2, abs_lt.1 h1, sq_abs (x.1 1), abs_nonneg (x.1 1)]

/-- The half-squares are neighbourhoods of the origin. -/
theorem eventually_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 (0 : EuclideanHalfSpace 2), x.1 0 < δ ∧ |x.1 1| < δ := by
  have hk : ∀ k : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  exact (((hk 0).tendsto 0).eventually_lt_const hδ).and
    (((hk 1).abs.tendsto 0).eventually_lt_const (abs_zero.trans_lt hδ))

/-- The points of a half-square of side at most `3` are in the standard half-disc. -/
theorem mem_standardHalfDisc {x : EuclideanHalfSpace 2} (h0 : x.1 0 ≤ 3) (h1 : |x.1 1| ≤ 3) :
    x ∈ standardHalfDisc := by
  intro k
  fin_cases k
  · exact (abs_of_nonneg x.2).trans_le h0
  · exact h1

/-- Two homotopies of arcs run one after the other. -/
theorem exists_homotopy_trans {X : Type*} [TopologicalSpace X] {A B : ℝ × ℝ → X}
    (hA : ContinuousOn A (Icc 0 1 ×ˢ Icc 0 1)) (hB : ContinuousOn B (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, A (1, t) = B (0, t)) :
    ∃ H : ℝ × ℝ → X, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ t, H (0, t) = A (0, t)) ∧
      (∀ t, H (1, t) = B (1, t)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1,
        (∀ t, H (s, t) = A (u, t)) ∨ ∀ t, H (s, t) = B (u, t) := by
  have hl : ∀ s ∈ Icc (0 : ℝ) (1 / 2), 2 * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hr : ∀ s ∈ Icc (1 / 2 : ℝ) 1, 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun q => if q.1 ≤ 1 / 2 then A (2 * q.1, q.2) else B (2 * q.1 - 1, q.2), ?_,
    fun t => by norm_num, fun t => by norm_num, fun s hs => ?_⟩
  · have hsq : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 =
        Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1 ∪ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hsq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · refine (hA.comp (f := fun q : ℝ × ℝ => (2 * q.1, q.2)) (by fun_prop)
        fun q hq => ⟨hl _ hq.1, hq.2⟩).congr fun q hq => if_pos hq.1.2
    · refine (hB.comp (f := fun q : ℝ × ℝ => (2 * q.1 - 1, q.2)) (by fun_prop)
        fun q hq => ⟨hr _ hq.1, hq.2⟩).congr fun q hq => ?_
      obtain ⟨s, t⟩ := q
      rcases eq_or_lt_of_le hq.1.1 with rfl | h'
      · simpa using h t hq.2
      · exact if_neg h'.not_ge
  · rcases le_or_gt s (1 / 2) with h' | h'
    · exact ⟨2 * s, hl s ⟨hs.1, h'⟩, Or.inl fun t => if_pos h'⟩
    · exact ⟨2 * s - 1, hr s ⟨h'.le, hs.2⟩, Or.inr fun t => if_neg h'.not_ge⟩

/-- **An arc about the origin moves to the half-circle**, run in one of its directions, with its
ends in the boundary line. -/
theorem exists_homotopy_halfCircle {δ : ℝ → EuclideanHalfSpace 2} (hδ : ContinuousOn δ (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, δ t ≠ 0) (h0 : (δ 0).1 0 = 0) (h1 : (δ 1).1 0 = 0)
    (hsign : (δ 0).1 1 * (δ 1).1 1 < 0) :
    ∃ (r : Bool) (B : ℝ × ℝ → EuclideanHalfSpace 2), ContinuousOn B (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, B q ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, B (0, t) = δ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        B (1, t) = (Canon.Skein.cornerBand (if r then 1 - t else t)).proj.1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (B (s, 0)).1 0 = 0 ∧ (B (s, 1)).1 0 = 0 := by
  set σ : ℝ := if 0 < (δ 0).1 1 then 1 else -1 with hσ
  have hk : ∀ k : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  have hsin : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Real.pi * t) := fun t ht =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [ht.2, Real.pi_pos])
  set x : ℝ × ℝ → ℝ := fun q => (1 - q.1) * (δ q.2).1 0 + q.1 * (Real.sin (Real.pi * q.2) / 2)
    with hx
  set y : ℝ × ℝ → ℝ := fun q =>
    (1 - q.1) * (δ q.2).1 1 + q.1 * (σ * Real.cos (Real.pi * q.2) / 2) with hy
  have hx0 : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 ≤ x q := fun q hq =>
    add_nonneg (mul_nonneg (sub_nonneg.2 hq.1.2) (δ q.2).2)
      (mul_nonneg hq.1.1 (div_nonneg (hsin _ hq.2) zero_le_two))
  have hδ' : ∀ k : Fin 2, ContinuousOn (fun q : ℝ × ℝ => (δ q.2).1 k) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun k => (hk k).comp_continuousOn (hδ.comp continuousOn_snd fun q hq => hq.2)
  have hneg : ¬0 < (δ 0).1 1 → (δ 0).1 1 < 0 := fun h =>
    lt_of_le_of_ne (not_lt.1 h) (left_ne_zero_of_mul hsign.ne)
  refine ⟨decide (0 < (δ 0).1 1), fun q => pt (max (x q) 0) (y q) (le_max_right _ _), ?_,
    fun q hq => ?_, fun t ht => ?_, fun t ht => ?_, fun s hs => ?_⟩
  · refine (TwoPunctures.continuous_pt (f := fun q : ℝ × ℝ => max q.1 0) (g := fun q => q.2)
      (by fun_prop) (by fun_prop) fun q => le_max_right _ _).comp_continuousOn
      (f := fun q => (x q, y q)) (ContinuousOn.prodMk ?_ ?_)
    · exact ((continuous_const.sub continuous_fst).continuousOn.mul (hδ' 0)).add
        (by fun_prop)
    · exact ((continuous_const.sub continuous_fst).continuousOn.mul (hδ' 1)).add
        (by fun_prop)
  · obtain ⟨s, t⟩ := q
    have hs : s ∈ Icc (0 : ℝ) 1 := hq.1
    have ht : t ∈ Icc (0 : ℝ) 1 := hq.2
    have hor : x (s, t) ≠ 0 ∨ y (s, t) ≠ 0 := by
      have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      have hpos : ∀ a : ℝ, 0 < a → 0 < (1 - s) * a + s * (1 / 2) := fun a ha => by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simpa
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hs1 ha.le) (by positivity)
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · right
        simp only [hy, mul_zero, Real.cos_zero, hσ]
        split_ifs with h
        · linarith [hpos _ h]
        · linarith [hpos (-(δ 0).1 1) (neg_pos.2 (hneg h))]
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · right
        simp only [hy, mul_one, Real.cos_pi, hσ]
        split_ifs with h
        · linarith [hpos (-(δ 1).1 1) (by nlinarith)]
        · linarith [hpos ((δ 1).1 1) (by nlinarith [hneg h])]
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa [hx, hy] using val_ne_zero_of_ne (hne t ht)
      · have h2 : 0 < Real.sin (Real.pi * t) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos])
        have h3 := mul_nonneg hs1 (δ t).2
        exact Or.inl (add_pos_of_nonneg_of_pos h3 (mul_pos hs0 (half_pos h2))).ne'
    exact ne_zero_of_val (by rwa [pt_val_zero, pt_val_one, max_eq_left (hx0 _ hq)])
  · exact ext_val (by simp [hx, (δ t).2]) (by simp [hy])
  · have hπ : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
    by_cases h : 0 < (δ 0).1 1
    · refine ext_val ?_ ?_ <;>
        simp [hx, hy, hσ, h, hπ, Canon.Skein.cornerBand, Canon.Skein.verticalPoint,
          Canon.Skein.halfPlanePoint]
    · refine ext_val ?_ ?_ <;>
        simp [hx, hy, hσ, h, Canon.Skein.cornerBand, Canon.Skein.verticalPoint,
          Canon.Skein.halfPlanePoint]
  · exact ⟨by simp [hx, h0], by simp [hx, h1]⟩

section Puncture

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {ψ ψ' : EuclideanHalfSpace 2 → F}

/-- A chart at a boundary puncture leaves every compact set near the origin. -/
theorem eventually_notMem (hψ : IsCornerChart (𝓡∂ 2) ψ) {K : Set F} (hK : IsCompact K) :
    ∀ᶠ x in 𝓝[≠] 0, ψ x ∉ K := by
  have hP := (hψ.2.1.isCompact_preimage hK).image continuous_subtype_val
  have h0 : (Subtype.val '' ((standardHalfDisc \ {0}).domRestrict ψ ⁻¹' K))ᶜ ∈
      𝓝 (0 : EuclideanHalfSpace 2) :=
    hP.isClosed.isOpen_compl.mem_nhds (by rintro ⟨y, -, hy⟩; exact y.2.2 hy)
  filter_upwards [nhdsWithin_le_nhds h0, nhdsWithin_le_nhds standardHalfDisc_mem_nhds_zero,
    self_mem_nhdsWithin] with x hx hxD hx0 hxK
  exact hx ⟨⟨x, hxD, hx0⟩, hxK, rfl⟩

/-- The standard curve lies in the standard half-disc without the origin. -/
theorem cornerCurve_subset : cornerCurve ⊆ standardHalfDisc \ {0} := by
  intro x hx
  have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
  have h0 := x.2
  have h1 : |x.1 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
  refine ⟨mem_standardHalfDisc (by nlinarith [sq_nonneg (x.1 1)]) (h1.trans (by norm_num)), ?_⟩
  rintro rfl
  have : (4 : ℝ) * 0 = 1 - 0 ^ 2 := hx'
  norm_num at this

/-- **An arc over a corner curve runs along the standard curve**, from one of its ends to the
other one. -/
theorem exists_lift (hψ : IsCornerChart (𝓡∂ 2) ψ) {α : ℝ → F} (hα : ContinuousOn α (Icc 0 1))
    (hinj : InjOn α (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1)
    (h : ψ '' cornerCurve = α '' Icc 0 1) :
    ∃ W : ℝ → EuclideanHalfSpace 2, ContinuousOn W (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, W t ∈ cornerCurve ∧ ψ (W t) = α t) ∧
      ((W 0).1 1 = 1 ∧ (W 1).1 1 = -1 ∨ (W 0).1 1 = -1 ∧ (W 1).1 1 = 1) := by
  set W := Function.invFunOn ψ cornerCurve ∘ α with hWdef
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, W t ∈ cornerCurve ∧ ψ (W t) = α t := fun t ht => by
    have hm : α t ∈ ψ '' cornerCurve := h ▸ mem_image_of_mem α ht
    exact ⟨Function.invFunOn_mem hm, Function.invFunOn_eq hm⟩
  refine ⟨W, ?_, hW, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hw : Continuous fun t : Icc (0 : ℝ) 1 =>
        (⟨W t, cornerCurve_subset (hW t t.2).1⟩ : ↥(standardHalfDisc \ {0})) :=
      hψ.2.1.isInducing.continuous_iff.2
        ((continuousOn_iff_continuous_domRestrict.1 hα).congr fun t => (hW t t.2).2.symm)
    exact continuous_subtype_val.comp hw
  · have he : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → (W t).1 0 = 0 ∧ (W t).1 1 ^ 2 = 1 := by
      intro t ht h01
      have h1 : 4 * (W t).1 0 = 1 - (W t).1 1 ^ 2 := (hW t ht).1
      have h2 : (W t).1 0 = 0 := (hψ.2.2 _ (cornerCurve_subset (hW t ht).1).2).1
        ((hW t ht).2 ▸ (hb t ht).2 h01)
      exact ⟨h2, by linarith⟩
    have h0 := he 0 (by simp) (Or.inl rfl)
    have h1 := he 1 (by simp) (Or.inr rfl)
    have hne : (W 0).1 1 ≠ (W 1).1 1 := fun h' => by
      have h2 := congrArg ψ (ext_val (h0.1.trans h1.1.symm) h')
      rw [(hW 0 (by simp)).2, (hW 1 (by simp)).2] at h2
      exact zero_ne_one (hinj (by simp) (by simp) h2)
    rcases eq_or_eq_neg_of_sq_eq_sq _ 1 (h0.2.trans (one_pow 2).symm) with h2 | h2 <;>
      rcases eq_or_eq_neg_of_sq_eq_sq _ 1 (h1.2.trans (one_pow 2).symm) with h3 | h3
    · exact absurd (h2.trans h3.symm) hne
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inr ⟨h2, h3⟩
    · exact absurd (h2.trans h3.symm) hne

end Puncture

variable {S : Canon.MarkedSurface} {ψ ψ' : EuclideanHalfSpace 2 → S.punctured} {p : S.carrier}

/-- A closed part of the surface without marked points is compact in the punctured surface. -/
theorem isCompact_preimage_val {C : Set S.carrier} (hC : IsClosed C)
    (h : Disjoint C S.marked) : IsCompact (Subtype.val ⁻¹' C : Set S.punctured) :=
  Topology.IsInducing.subtypeVal.isCompact_preimage' hC.isCompact fun x hx =>
    ⟨⟨x, disjoint_left.1 h hx⟩, rfl⟩

/-- **A chart at a boundary puncture tends to a marked point.** -/
theorem exists_tendsto (hψ : IsCornerChart (𝓡∂ 2) ψ) :
    ∃ p ∈ S.marked, Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p) := by
  classical
  obtain ⟨U, hU, hdisj⟩ := S.marked.finite_toSet.t2_separation
  -- near the origin the chart is in the neighbourhoods of the marked points
  have hnear : ∀ V : S.carrier → Set S.carrier, (∀ q ∈ S.marked, q ∈ V q ∧ IsOpen (V q)) →
      ∀ᶠ x in 𝓝[≠] 0, ∃ q ∈ S.marked, (ψ x : S.carrier) ∈ V q := by
    intro V hV
    have hC : IsClosed (⋃ q ∈ S.marked, V q)ᶜ :=
      (isOpen_biUnion fun q hq => (hV q hq).2).isClosed_compl
    filter_upwards [eventually_notMem hψ (isCompact_preimage_val hC
      (disjoint_left.2 fun q hq hm => hq (mem_iUnion₂.2 ⟨q, hm, (hV q hm).1⟩)))] with x hx
    simpa using hx
  obtain ⟨δ, hδ, hD⟩ := exists_pos_forall_of_eventually (hnear U fun q _ => hU q)
  set D : Set (EuclideanHalfSpace 2) := {x | x ≠ 0 ∧ x.1 0 < δ ∧ |x.1 1| < δ} with hDdef
  have hb : bpt (δ / 2) ∈ D := ⟨ne_zero_of_val (Or.inr (by rw [bpt_val_one]; positivity)),
    by rwa [bpt_val_zero], by rw [bpt_val_one, abs_of_pos (by positivity)]; linarith⟩
  obtain ⟨p, hp, hbp⟩ := hD _ hb.1 hb.2.1 hb.2.2
  have hpre : IsPreconnected ((fun x => (ψ x : S.carrier)) '' D) :=
    (isPreconnected_setOf_ne_zero_and_lt hδ).image _
      (continuous_subtype_val.comp_continuousOn (hψ.1.mono fun x hx => hx.1))
  have hsub : (fun x => (ψ x : S.carrier)) '' D ⊆ U p := by
    refine hpre.subset_left_of_subset_union (hU p).2
      (v := ⋃ q ∈ (S.marked : Set S.carrier) \ {p}, U q) (isOpen_biUnion fun q _ => (hU q).2)
      ?_ ?_ ⟨_, ⟨_, hb, rfl⟩, hbp⟩
    · refine disjoint_iUnion₂_right.2 fun q hq => hdisj hp hq.1 (Ne.symm hq.2)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, hq, hxq⟩ := hD x hx.1 hx.2.1 hx.2.2
      by_cases h : q = p
      · exact Or.inl (h ▸ hxq)
      · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, h⟩, hxq⟩)
  refine ⟨p, hp, fun W hW => mem_map.2 ?_⟩
  have hV : ∀ q ∈ S.marked, q ∈ (if q = p then interior W else U q) ∧
      IsOpen (if q = p then interior W else U q) := by
    intro q _
    split_ifs with h
    · exact ⟨h ▸ mem_interior_iff_mem_nhds.2 hW, isOpen_interior⟩
    · exact hU q
  filter_upwards [hnear _ hV, nhdsWithin_le_nhds (eventually_lt hδ), self_mem_nhdsWithin]
    with x ⟨q, hq, hxq⟩ hxδ hx0
  split_ifs at hxq with h
  · exact interior_subset (s := W) hxq
  · exact absurd hxq (disjoint_left.1 (hdisj hp hq (Ne.symm h))
      (hsub ⟨x, ⟨hx0, hxδ.1, hxδ.2⟩, rfl⟩))

/-- **Charts at one boundary puncture tend to one marked point.** -/
theorem tendsto_of_eventually_mem (hψ : IsCornerChart (𝓡∂ 2) ψ) (hψ' : IsCornerChart (𝓡∂ 2) ψ')
    (h : ∀ᶠ x in 𝓝[≠] 0, ψ' x ∈ ψ '' (standardHalfDisc \ {0}))
    (hp : Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p)) :
    Tendsto (fun x => (ψ' x : S.carrier)) (𝓝[≠] 0) (𝓝 p) := by
  intro W hW
  obtain ⟨V, hVW, hV, hV0⟩ := mem_nhds_iff.1 (mem_nhdsWithin_iff_eventually.1 (hp hW))
  have hK : IsCompact (ψ '' (standardHalfDisc \ V)) :=
    (TwoPunctures.isCompact_standardHalfDisc.diff hV).image_of_continuousOn
      (hψ.1.mono fun x hx h0 => hx.2 (by rwa [mem_singleton_iff.1 h0]))
  rw [mem_map]
  filter_upwards [h, eventually_notMem hψ' hK] with x ⟨y, hy, hyx⟩ hx
  have hyV : y ∈ V := by_contra fun hn => hx ⟨y, ⟨hy.1, hn⟩, hyx⟩
  have := hVW hyV hy.2
  simpa [hyx] using this

/-- The limit of a chart at a boundary puncture is on the boundary. -/
theorem mem_boundary_of_tendsto (hψ : IsCornerChart (𝓡∂ 2) ψ)
    (hp : Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p)) : p ∈ S.boundary := by
  have hlim : Tendsto bpt (𝓝[≠] 0) (𝓝[≠] (0 : EuclideanHalfSpace 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_bpt.tendsto' 0 0 ?_).mono_left
      nhdsWithin_le_nhds, ?_⟩
    · exact ext_val (bpt_val_zero 0) (bpt_val_one 0)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ne_zero_of_val (Or.inr (by rwa [bpt_val_one]))
  refine ((𝓡∂ 2).isClosed_boundary (M := S.carrier) (n := ∞) (by simp)).mem_of_tendsto
    (hp.comp hlim) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : bpt s ≠ 0 := ne_zero_of_val (Or.inr (by rwa [bpt_val_one]))
  exact ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val).1 ((hψ.2.2 _ hs0).2 (bpt_val_zero s))

/-- A smooth chart about a marked point sends the origin to it. -/
theorem chart_zero {χ : EuclideanHalfSpace 2 → S.carrier} (hχ : Canon.Skein.IsCornerChart S p χ) :
    χ 0 = p := by
  rw [← hχ.origin]
  exact congrArg χ (ext_val (by simp [Canon.Skein.halfPlanePoint]; rfl)
    (by simp [Canon.Skein.halfPlanePoint]; rfl))

/-- **A chart at a boundary puncture in a smooth chart at its limit.**  Near the origin the chart
`ψ` is `χ ∘ g` for a continuous map `g` that sends the two boundary rays to different sides. -/
theorem exists_coordinates (hψ : IsCornerChart (𝓡∂ 2) ψ)
    (hp : Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p))
    {χ : EuclideanHalfSpace 2 → S.carrier} (hχ : Canon.Skein.IsCornerChart S p χ) :
    ∃ (c : ℝ) (g : EuclideanHalfSpace 2 → EuclideanHalfSpace 2), 0 < c ∧ c ≤ 1 ∧
      ContinuousOn g {x | x.1 0 ≤ c ∧ |x.1 1| ≤ c} ∧
      (∀ x ≠ 0, x.1 0 ≤ c → |x.1 1| ≤ c → χ (g x) = ψ x) ∧
      (g (bpt (-c))).1 1 * (g (bpt c)).1 1 < 0 := by
  classical
  have hχ0 := chart_zero hχ
  have hpψ : ∀ x, p ≠ ψ x := fun x h => (ψ x).2 (h ▸ hχ.mem)
  obtain ⟨δ, hδ, hrange⟩ := exists_pos_forall_of_eventually
    (hp.eventually (hχ.chart.1.isOpen_range.mem_nhds ⟨0, hχ0⟩))
  have hc : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  set c := min (δ / 2) 1 with hcdef
  have hcδ : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  -- the chart extended to the origin
  set Ψ : EuclideanHalfSpace 2 → S.carrier := Function.update (fun x => (ψ x : S.carrier)) 0 p
    with hΨdef
  have hΨ0 : Ψ 0 = p := Function.update_self ..
  have hΨ1 : ∀ x ≠ 0, Ψ x = ψ x := fun x hx => Function.update_of_ne hx ..
  have hΨ : Continuous Ψ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x = 0
    · rw [hx]
      exact continuousAt_update_same.2 hp
    · exact (continuousAt_update_of_ne hx).2 (continuous_subtype_val.continuousAt.comp
        ((hψ.1 x hx).continuousAt (isOpen_compl_singleton.mem_nhds hx)))
  have hinj : InjOn Ψ standardHalfDisc := by
    intro x hx y hy h
    by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
    · rw [hx0, hy0]
    · rw [hx0, hΨ0, hΨ1 y hy0] at h
      exact absurd h (hpψ y)
    · rw [hy0, hΨ0, hΨ1 x hx0] at h
      exact absurd h.symm (hpψ x)
    · rw [hΨ1 x hx0, hΨ1 y hy0] at h
      exact Subtype.ext_iff.1 (hψ.2.1.injective (a₁ := ⟨x, hx, hx0⟩) (a₂ := ⟨y, hy, hy0⟩)
        (Subtype.ext h))
  set g := Function.invFun χ ∘ Ψ with hgdef
  have hg : ∀ x : EuclideanHalfSpace 2, x.1 0 ≤ c → |x.1 1| ≤ c → χ (g x) = Ψ x := by
    intro x h0 h1
    refine Function.invFun_eq ?_
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, hχ0, hΨ0]⟩
    · rw [hΨ1 x hx]
      exact hrange x hx (h0.trans_lt hcδ) (h1.trans_lt hcδ)
  have hgc : ContinuousOn g {x | x.1 0 ≤ c ∧ |x.1 1| ≤ c} :=
    hχ.chart.1.isInducing.continuousOn_iff.2 (hΨ.continuousOn.congr fun x hx => hg x hx.1 hx.2)
  refine ⟨c, g, hc, min_le_right _ _, hgc, fun x hx h0 h1 => (hg x h0 h1).trans (hΨ1 x hx), ?_⟩
  -- the second coordinate along the boundary
  have hmem : ∀ s ∈ Icc (-c) c, (bpt s).1 0 ≤ c ∧ |(bpt s).1 1| ≤ c := fun s hs =>
    ⟨by rw [bpt_val_zero]; exact hc.le, by rw [bpt_val_one]; exact abs_le.2 hs⟩
  have hg0 : g 0 = 0 := hχ.chart.1.injective (by
    rw [hg 0 hc.le (abs_zero.trans_le hc.le), hΨ0, hχ0])
  have hb0 : bpt 0 = 0 := ext_val (bpt_val_zero 0) (bpt_val_one 0)
  have hedge : ∀ s ∈ Icc (-c) c, (g (bpt s)).1 0 = 0 := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | h
    · rw [hb0, hg0]
      rfl
    · have hs0 : bpt s ≠ 0 := ne_zero_of_val (Or.inr (by rwa [bpt_val_one]))
      refine (Canon.Skein.isBoundaryPoint_halfPlane _).1 (hχ.chart.isBoundaryPoint_iff.1 ?_)
      rw [hg _ (hmem s hs).1 (hmem s hs).2, hΨ1 _ hs0]
      exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 ((hψ.2.2 _ hs0).2 (bpt_val_zero s))
  have hcont : ContinuousOn (fun s => (g (bpt s)).1 1) (Icc (-c) c) :=
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).comp_continuousOn
      (hgc.comp continuous_bpt.continuousOn hmem)
  have hc3 : c ≤ 3 := (min_le_right _ _).trans (by norm_num)
  have hinj' : InjOn (fun s => (g (bpt s)).1 1) (Icc (-c) c) := by
    intro s hs t ht h
    have h1 : g (bpt s) = g (bpt t) := ext_val ((hedge s hs).trans (hedge t ht).symm) h
    have h2 := congrArg χ h1
    rw [hg _ (hmem s hs).1 (hmem s hs).2, hg _ (hmem t ht).1 (hmem t ht).2] at h2
    have h3 := hinj (mem_standardHalfDisc ((hmem s hs).1.trans hc3) ((hmem s hs).2.trans hc3))
      (mem_standardHalfDisc ((hmem t ht).1.trans hc3) ((hmem t ht).2.trans hc3)) h2
    simpa only [bpt_val_one] using congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h3
  have h0 : (g (bpt 0)).1 1 = 0 := by
    rw [hb0, hg0]
    rfl
  have hl : -c ∈ Icc (-c) c := left_mem_Icc.2 (by linarith)
  have hm : (0 : ℝ) ∈ Icc (-c) c := ⟨by linarith, hc.le⟩
  have hr : c ∈ Icc (-c) c := right_mem_Icc.2 (by linarith)
  rcases hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinj' with h | h
  · have h1 := h hl hm (by linarith)
    have h2 := h hm hr hc
    simp only [h0] at h1 h2
    exact mul_neg_of_neg_of_pos h1 h2
  · have h1 := h hl hm (by linarith)
    have h2 := h hm hr hc
    simp only [h0] at h1 h2
    exact mul_neg_of_pos_of_neg h1 h2

/-- **An arc over a corner curve is parallel to the marked point at the puncture.**  The arc
shrinks towards the puncture, its ends in the boundary, until it lies in a smooth chart at the
marked point; there it moves to the half-circle. -/
theorem isParallelToCorner_of_image_eq (hψ : IsCornerChart (𝓡∂ 2) ψ)
    (hp : Tendsto (fun x => (ψ x : S.carrier)) (𝓝[≠] 0) (𝓝 p)) (hpm : p ∈ S.marked)
    {T : Canon.Skein.Tangle S.punctured} (hT : T.IsEmbeddedDiagram) {i : Fin T.numArcs}
    (h : ψ '' cornerCurve = Export.arcShadow T i '' Icc 0 1) : T.IsParallelToCorner i p := by
  classical
  obtain ⟨χ, hχ⟩ := Canon.Skein.exists_isCornerChart hpm (mem_boundary_of_tendsto hψ hp)
  obtain ⟨c, g, hc, hc1, hg, hgχ, hsign⟩ := exists_coordinates hψ hp hχ
  have hS := Export.isLoopArcSystem_shadow hT
  obtain ⟨W, hWc, hW, hends⟩ := exists_lift hψ (hS.contMDiffOn i).continuousOn
    (fun t ht t' ht' e => (hS.eq_imp i i t ht t' ht' e).2) (hS.mem_boundary_iff i) h
  have hk : ∀ k : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  -- the arc shrinks towards the puncture
  set Q : ℝ × ℝ → EuclideanHalfSpace 2 := fun q =>
    pt (max (q.1 * (W q.2).1 0) 0) (q.1 * (W q.2).1 1) (le_max_right _ _) with hQdef
  have hQc : ContinuousOn Q (univ ×ˢ Icc 0 1) := by
    have hWk : ∀ k : Fin 2, ContinuousOn (fun q : ℝ × ℝ => q.1 * (W q.2).1 k)
        (univ ×ˢ Icc (0 : ℝ) 1) := fun k =>
      continuousOn_fst.mul ((hk k).comp_continuousOn (hWc.comp continuousOn_snd fun q hq => hq.2))
    exact (TwoPunctures.continuous_pt (f := fun q : ℝ × ℝ => max q.1 0) (g := fun q => q.2)
      (by fun_prop) (by fun_prop) fun q => le_max_right _ _).comp_continuousOn
      ((hWk 0).prodMk (hWk 1))
  have hQ0 : ∀ r, 0 < r → ∀ t, (Q (r, t)).1 0 = r * (W t).1 0 := fun r hr t => by
    rw [hQdef, pt_val_zero, max_eq_left (mul_nonneg hr.le (W t).2)]
  have hQ1 : ∀ r t, (Q (r, t)).1 1 = r * (W t).1 1 := fun r t => pt_val_one _ _ _
  have hQne : ∀ r, 0 < r → ∀ t ∈ Icc (0 : ℝ) 1, Q (r, t) ≠ 0 := fun r hr t ht => by
    refine ne_zero_of_val ?_
    rw [hQ0 r hr, hQ1]
    exact (val_ne_zero_of_ne (cornerCurve_subset (hW t ht).1).2).imp (mul_ne_zero hr.ne')
      (mul_ne_zero hr.ne')
  -- the shrunk arc in the smooth chart
  have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, (Q (c, t)).1 0 ≤ c ∧ |(Q (c, t)).1 1| ≤ c := fun t ht => by
    have h1 : 4 * (W t).1 0 = 1 - (W t).1 1 ^ 2 := (hW t ht).1
    have h2 : |(W t).1 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith [(W t).2])
    rw [hQ0 c hc, hQ1, abs_mul, abs_of_pos hc]
    exact ⟨by nlinarith [sq_nonneg ((W t).1 1)], by nlinarith⟩
  set δ : ℝ → EuclideanHalfSpace 2 := fun t => g (Q (c, t)) with hδdef
  have hδ : ContinuousOn δ (Icc 0 1) :=
    hg.comp (hQc.comp (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩) hsmall
  have hδχ : ∀ t ∈ Icc (0 : ℝ) 1, χ (δ t) = ψ (Q (c, t)) := fun t ht =>
    hgχ _ (hQne c hc t ht) (hsmall t ht).1 (hsmall t ht).2
  have hχm : ∀ x ≠ 0, χ x ∈ S.punctured := fun x hx hm =>
    hx (hχ.chart.1.injective ((hχ.isolated x hm).trans (chart_zero hχ).symm))
  have hδne : ∀ t ∈ Icc (0 : ℝ) 1, δ t ≠ 0 := fun t ht h0 => (ψ (Q (c, t))).2 (by
    rw [← hδχ t ht, h0, chart_zero hχ]
    exact hpm)
  have hW0 : ∀ t ∈ Icc (0 : ℝ) 1, (W t).1 1 ^ 2 = 1 → (W t).1 0 = 0 := fun t ht h1 => by
    have h2 : 4 * (W t).1 0 = 1 - (W t).1 1 ^ 2 := (hW t ht).1
    linarith
  have hψb : ∀ r, 0 < r → ∀ t ∈ Icc (0 : ℝ) 1, (W t).1 0 = 0 →
      ψ (Q (r, t)) ∈ (𝓡∂ 2).boundary S.punctured := fun r hr t ht h0 =>
    (hψ.2.2 _ (hQne r hr t ht)).2 (by rw [hQ0 r hr, h0, mul_zero])
  have hδe : ∀ t ∈ Icc (0 : ℝ) 1, (W t).1 0 = 0 → (δ t).1 0 = 0 := fun t ht h0 => by
    refine (Canon.Skein.isBoundaryPoint_halfPlane _).1 (hχ.chart.isBoundaryPoint_iff.1 ?_)
    rw [hδχ t ht]
    exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (hψb c hc t ht h0)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hw0 : (W 0).1 0 = 0 := hW0 0 h01 (by rcases hends with h | h <;> rw [h.1] <;> norm_num)
  have hw1 : (W 1).1 0 = 0 := hW0 1 h11 (by rcases hends with h | h <;> rw [h.2] <;> norm_num)
  have hQb : ∀ t, (W t).1 0 = 0 → Q (c, t) = bpt (c * (W t).1 1) := fun t h0 =>
    ext_val (by rw [hQ0 c hc, h0, mul_zero, bpt_val_zero]) (by rw [hQ1, bpt_val_one])
  have hδs : (δ 0).1 1 * (δ 1).1 1 < 0 := by
    simp only [hδdef, hQb 0 hw0, hQb 1 hw1]
    rcases hends with h | h
    · rwa [h.1, h.2, mul_one, mul_neg_one, mul_comm]
    · rwa [h.1, h.2, mul_one, mul_neg_one]
  obtain ⟨r, B, hBc, hB0, hBδ, hB1, hBe⟩ :=
    exists_homotopy_halfCircle hδ hδne (hδe 0 h01 hw0) (hδe 1 h11 hw1) hδs
  -- the two homotopies one after the other
  set χ' : EuclideanHalfSpace 2 → S.punctured := fun x =>
    if hx : χ x ∈ S.punctured then ⟨χ x, hx⟩ else ψ 0 with hχdef
  have hχ' : ∀ x ≠ 0, (χ' x : S.carrier) = χ x := fun x hx => by
    simp only [hχdef, dif_pos (hχm x hx)]
  have hR : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s * (1 - c) := fun s hs => by nlinarith [hs.1, hs.2]
  have hA : ContinuousOn (fun q : ℝ × ℝ => ψ (Q (1 - q.1 * (1 - c), q.2)))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    hψ.1.comp (hQc.comp (f := fun q : ℝ × ℝ => (1 - q.1 * (1 - c), q.2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hq.2⟩) fun q hq => hQne _ (hR _ hq.1) _ hq.2
  have hB : ContinuousOn (fun q => χ' (B q)) (Icc 0 1 ×ˢ Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((hχ.chart.1.continuous.comp_continuousOn hBc).congr fun q hq => hχ' _ (hB0 q hq))
  obtain ⟨H, hHc, hH0, hH1, hHe⟩ := exists_homotopy_trans hA hB fun t ht => Subtype.ext (by
    rw [hχ' _ (hB0 _ ⟨h01, ht⟩), hBδ t ht, hδχ t ht]
    simp)
  refine ⟨1, 1, hχ.cornerArc 1 1, (0 : Fin 1), hχ.isCornerArc 1 1, r, H, hHc, fun t ht => ?_,
    fun t ht => ?_, fun b s hs => ?_⟩
  · have hQW : Q (1 - 0 * (1 - c), t) = W t := by
      rw [zero_mul, sub_zero]
      exact ext_val (by rw [hQ0 1 one_pos, one_mul]) (by rw [hQ1, one_mul])
    rw [hH0, hQW]
    exact (hW t ht).2
  · refine Subtype.ext ?_
    rw [hH1, hχ' _ (hB0 _ ⟨h11, ht⟩), hB1 t ht]
    have hτ : (if r then 1 - t else t) ∈ Icc (0 : ℝ) 1 := by
      split_ifs
      · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      · exact ht
    change _ = (Canon.Skein.insertPoint χ (1 / 2) (1 / 2)
      (Canon.Skein.cornerBand (projIcc 0 1 zero_le_one (if r then 1 - t else t)))).proj.1
    rw [projIcc_of_mem _ hτ]
    rfl
  · have hend : ∀ t ∈ Icc (0 : ℝ) 1, (W t).1 0 = 0 → (∀ u ∈ Icc (0 : ℝ) 1, (B (u, t)).1 0 = 0) →
        (𝓡∂ 2).IsBoundaryPoint (H (s, t)) := by
      intro t ht h0 hBt
      obtain ⟨u, hu, hu' | hu'⟩ := hHe s hs
      · rw [hu']
        exact hψb _ (hR u hu) t ht h0
      · rw [hu', (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val, hχ' _ (hB0 _ ⟨hu, ht⟩)]
        exact hχ.chart.isBoundaryPoint_iff.2
          ((Canon.Skein.isBoundaryPoint_halfPlane _).2 (hBt u hu))
    cases b
    · exact hend 0 h01 hw0 fun u hu => (hBe u hu).1
    · exact hend 1 h11 hw1 fun u hu => (hBe u hu).2

end CornerCurve

open CornerCurve in
/-- **Corner curves are parallel to a marked point.**  To a chart `ψ` at a boundary puncture of the
punctured surface belongs a marked point `p`: an arc of an embedded diagram that is a corner curve
at the puncture of `ψ` is homotopic to the corner arcs at `p`, with its ends in the boundary. -/
theorem exists_forall_isParallelToCorner {S : Canon.MarkedSurface}
    {ψ : EuclideanHalfSpace 2 → S.punctured} (hψ : IsCornerChart (𝓡∂ 2) ψ) :
    ∃ p ∈ S.marked, ∀ (T : Canon.Skein.Tangle S.punctured) (i : Fin T.numArcs),
      T.IsEmbeddedDiagram → IsCornerCurveAt (𝓡∂ 2) ψ (Export.arcShadow T i '' Icc 0 1) →
        T.IsParallelToCorner i p := by
  obtain ⟨p, hpm, hp⟩ := exists_tendsto hψ
  exact ⟨p, hpm, fun T i hT ⟨_, hψ', hnear, h⟩ => isParallelToCorner_of_image_eq hψ'
    (tendsto_of_eventually_mem hψ hψ' hnear hp) hpm hT h⟩

end Links5
