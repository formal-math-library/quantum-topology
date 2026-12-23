/-
The two sides of an edge of a graph in the sphere.
-/
import Canon.Lemmas.Surface.EmbeddedSphereGraph.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two sides of an edge

Pushing an edge to its left along the normal in the sphere gives a path off the graph, which near
each end lies in the sector on that side, as the coordinate discs keep the orientation.  So the
face beside a dart is the face beside the next dart along its boundary.

## Main results

* `Surface.EmbeddedSphereGraph.face_faceStep`: tracing a boundary keeps the face.
-/

noncomputable section

open Set Filter Metric Function Complex
open scoped Topology Real RealInnerProductSpace

namespace Surface.EmbeddedSphereGraph

/-- Space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The determinant of three vectors of space. -/
def frame (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ := Matrix.det (Matrix.of ![⇑a, ⇑b, ⇑c])

/-- The vector orthogonal to two given ones, by the cross product. -/
def normal (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

theorem inner_normal (a b c : EuclideanSpace ℝ (Fin 3)) : ⟪normal a b, c⟫ = frame a b c := by
  simp [normal, frame, Matrix.det_fin_three, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_normal_left (a b : EuclideanSpace ℝ (Fin 3)) : ⟪a, normal a b⟫ = 0 := by
  rw [real_inner_comm, inner_normal]; simp [frame, Matrix.det_fin_three]; ring

theorem inner_normal_right (a b : EuclideanSpace ℝ (Fin 3)) : ⟪b, normal a b⟫ = 0 := by
  rw [real_inner_comm, inner_normal]; simp [frame, Matrix.det_fin_three]; ring

/-- Lagrange's identity for the normal. -/
theorem inner_normal_self (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪normal a b, normal a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [normal, cross_apply, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  simp
  ring

variable {V D : Type*} (G : EmbeddedSphereGraph V D)

/-- An edge read in space. -/
def spaceArc (d : D) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := (G.arc d t : Space)

theorem inner_spaceArc_self (d : D) (t : ℝ) : ⟪G.spaceArc d t, G.spaceArc d t⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, spaceArc, mem_sphere_zero_iff_norm.1 (G.arc d t).2, one_pow]

/-- The direction across an edge, to the left. -/
def across (d : D) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  normal (G.spaceArc d t) (deriv (G.spaceArc d) t)

theorem hasDerivAt_spaceArc {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (G.spaceArc d) (deriv (G.spaceArc d) t) t :=
  (((G.contDiffOn_arc d).differentiableOn one_ne_zero).differentiableAt
    (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt

theorem inner_arc_deriv {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ⟪G.spaceArc d t, deriv (G.spaceArc d) t⟫ = 0 := by
  have h := (G.hasDerivAt_spaceArc (d := d) ht).inner ℝ (G.hasDerivAt_spaceArc (d := d) ht)
  have h2 : HasDerivAt (fun s => ⟪G.spaceArc d s, G.spaceArc d s⟫) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq <|
      Eventually.of_forall (G.inner_spaceArc_self d)
  linarith [h.unique h2, real_inner_comm (G.spaceArc d t) (deriv (G.spaceArc d) t)]

theorem inner_across_self_pos {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < ⟪G.across d t, G.across d t⟫ := by
  rw [across, inner_normal_self, G.inner_spaceArc_self, G.inner_arc_deriv ht]
  simpa using real_inner_self_pos.2 (show deriv (G.spaceArc d) t ≠ 0 from
    G.deriv_arc_ne_zero d t ht)

/-- The edge moved by `s` times the normal to its left and put back on the sphere. -/
def pushed (d : D) (t s : ℝ) : SphereArcs.S2 :=
  ⟨(‖G.spaceArc d t + s • G.across d t‖)⁻¹ • (G.spaceArc d t + s • G.across d t), by
    have hne : G.spaceArc d t + s • G.across d t ≠ 0 := fun h0 => by
      have := congrArg (fun x => ⟪G.spaceArc d t, x⟫) h0
      simp only [inner_add_right, inner_smul_right, across, inner_normal_left, inner_zero_right,
        mul_zero, add_zero, G.inner_spaceArc_self] at this
      norm_num at this
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]⟩

theorem pushed_zero (d : D) (t : ℝ) : G.pushed d t 0 = G.arc d t := by
  refine Subtype.ext ?_
  have h : ‖G.spaceArc d t‖ = 1 := mem_sphere_zero_iff_norm.1 (G.arc d t).2
  simp [pushed, h]
  rfl

theorem pushed_inner {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    ⟪(G.pushed d t s : Space), deriv (G.spaceArc d) t⟫ = 0 ∧
      (0 < s → 0 < ⟪(G.pushed d t s : Space), G.across d t⟫) ∧
      (s < 0 → ⟪(G.pushed d t s : Space), G.across d t⟫ < 0) := by
  set γ := G.spaceArc d t
  set γ' := deriv (G.spaceArc d) t
  have h1 : ⟪G.across d t, γ'⟫ = 0 := by rw [real_inner_comm]; exact inner_normal_right _ _
  have h2 : ⟪γ, G.across d t⟫ = 0 := inner_normal_left _ _
  have hpos := G.inner_across_self_pos (d := d) ht
  have hn : 0 < ‖γ + s • G.across d t‖ := norm_pos_iff.2 fun h => by
    have := congrArg (fun x => ⟪γ, x⟫) h
    simp only [inner_add_right, inner_smul_right, h2, inner_zero_right, mul_zero, add_zero, γ,
      G.inner_spaceArc_self] at this
    norm_num at this
  have hv : ⟪(G.pushed d t s : Space), G.across d t⟫ =
      ‖γ + s • G.across d t‖⁻¹ * (s * ⟪G.across d t, G.across d t⟫) := by
    show ⟪_ • (γ + s • G.across d t), _⟫ = _
    rw [inner_smul_left, inner_add_left, inner_smul_left, h2]
    simp [γ]
  refine ⟨?_, fun hs => hv ▸ by positivity, fun hs => hv ▸ ?_⟩
  · show ⟪_ • (γ + s • G.across d t), _⟫ = _
    rw [inner_smul_left, inner_add_left, inner_smul_left, G.inner_arc_deriv ht, h1]
    simp
  · exact mul_neg_of_pos_of_neg (inv_pos.2 hn) (mul_neg_of_neg_of_pos hs hpos)

theorem continuousOn_pushed (d : D) :
    ContinuousOn (fun p : ℝ × ℝ => G.pushed d p.1 p.2) (Ioo 0 1 ×ˢ univ) := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  have h1 : ContinuousOn (G.spaceArc d) (Ioo 0 1) := (G.contDiffOn_arc d).continuousOn
  have h2 : ContinuousOn (deriv (G.spaceArc d)) (Ioo 0 1) :=
    (G.contDiffOn_arc d).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have ha : ContinuousOn (fun p : ℝ × ℝ => G.spaceArc d p.1) (Ioo 0 1 ×ˢ univ) :=
    h1.comp continuous_fst.continuousOn fun p hp => hp.1
  have hb : ContinuousOn (fun p : ℝ × ℝ => deriv (G.spaceArc d) p.1) (Ioo 0 1 ×ˢ univ) :=
    h2.comp continuous_fst.continuousOn fun p hp => hp.1
  have hc : ContinuousOn (fun p : ℝ × ℝ => G.spaceArc d p.1 + p.2 • G.across d p.1)
      (Ioo 0 1 ×ˢ univ) := by
    refine ha.add (continuous_snd.continuousOn.smul ?_)
    have hn : Continuous fun q : Space × Space => normal q.1 q.2 := by
      simp only [normal, cross_apply]
      fun_prop
    exact hn.comp_continuousOn (ha.prodMk hb)
  refine (hc.norm.inv₀ fun p hp h => ?_).smul hc
  have := G.pushed d p.1 p.2 |>.2
  simp [pushed, norm_eq_zero.1 h] at this

/-- Near the middle of an edge the points pushed to either side are off the graph. -/
theorem exists_pushed_notMem [Finite V] [Finite D] (d : D) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ s, s ≠ 0 → |s| < δ → G.pushed d t s ∉ G.carrier := by
  by_contra! hne
  have hne' : ∀ n : ℕ, ∃ t ∈ Icc a b, ∃ s, s ≠ 0 ∧ |s| < 1 / ((n : ℝ) + 1) ∧
      G.pushed d t s ∈ G.carrier := fun n => hne _ (by positivity)
  choose t ht s hs0 hs hmem using hne'
  obtain ⟨t₀, ht₀, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq ht
  have ht₀' : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht₀.1, ht₀.2.trans_lt hb⟩
  have hslim : Tendsto (fun n => s (φ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hs (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hplim : Tendsto (fun n => G.pushed d (t (φ n)) (s (φ n))) atTop (𝓝 (G.arc d t₀)) := by
    have hc := ((G.continuousOn_pushed d).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t₀, (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨ht₀', trivial⟩))).tendsto.comp
      (hlim.prodMk_nhds hslim)
    simpa [comp_def, G.pushed_zero] using hc
  -- only this edge comes near
  set F := range (fun v => G.chart v 0) ∪
    ⋃ e ∈ {e | e ≠ d ∧ e ≠ G.flip d}, G.arc e '' Icc 0 1
  have hF : IsClosed F := (Set.finite_range _).isClosed.union
    ((Set.toFinite _).isClosed_biUnion fun e _ =>
      (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc e)).isClosed)
  have hmemF : G.arc d t₀ ∉ F := by
    rintro (⟨v, hv⟩ | h)
    · exact G.arc_ne_vertex ht₀' v hv.symm
    · obtain ⟨e, he, u, hu, h⟩ := mem_iUnion₂.1 h
      rcases G.eq_of_arc_mem ht₀' hu h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [he.1 h, he.2 h]
  have hon : ∀ᶠ n in atTop, ∃ u ∈ Icc (0 : ℝ) 1,
      G.arc d u = G.pushed d (t (φ n)) (s (φ n)) := by
    filter_upwards [hplim.eventually (hF.isOpen_compl.mem_nhds hmemF)] with n hn
    rcases G.carrier_eq ▸ hmem (φ n) with h | h
    · exact absurd (Or.inl h) hn
    · obtain ⟨e, u, hu, h⟩ := mem_iUnion.1 h
      by_cases h1 : e = d
      · exact ⟨u, hu, h1 ▸ h⟩
      by_cases h2 : e = G.flip d
      · rw [h2, G.arc_flip d u hu] at h
        exact ⟨1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, h⟩
      · exact absurd (Or.inr (mem_biUnion (s := {e | e ≠ d ∧ e ≠ G.flip d}) (x := e)
          (t := fun e => G.arc e '' Icc 0 1) ⟨h1, h2⟩ ⟨u, hu, h⟩)) hn
  -- and it is crossed only once
  have h2c : ContinuousOn (deriv (G.spaceArc d)) (Ioo 0 1) :=
    (G.contDiffOn_arc d).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨η, hη, hηpos⟩ : ∃ η > 0, ∀ u ∈ ball t₀ η, ∀ v ∈ ball t₀ η, u ∈ Ioo (0 : ℝ) 1 ∧
      0 < ⟪deriv (G.spaceArc d) u, deriv (G.spaceArc d) v⟫ := by
    have hat := h2c.continuousAt (isOpen_Ioo.mem_nhds ht₀')
    have hc : ContinuousAt (fun p : ℝ × ℝ =>
        ⟪deriv (G.spaceArc d) p.1, deriv (G.spaceArc d) p.2⟫) (t₀, t₀) :=
      ContinuousAt.inner (𝕜 := ℝ) (hat.comp_of_eq continuous_fst.continuousAt rfl)
        (hat.comp_of_eq continuous_snd.continuousAt rfl)
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 <| Filter.inter_mem
      (prod_mem_nhds (isOpen_Ioo.mem_nhds ht₀') (isOpen_Ioo.mem_nhds ht₀'))
      (hc.preimage_mem_nhds (Ioi_mem_nhds
        (real_inner_self_pos.2 (G.deriv_arc_ne_zero d t₀ ht₀'))))
    refine ⟨η, hη, fun u hu v hv => ?_⟩
    have hm := h (show (u, v) ∈ ball (t₀, t₀) η by
      rw [← ball_prod_same]; exact ⟨hu, hv⟩)
    exact ⟨hm.1.1, hm.2⟩
  set Z := G.arc d '' (Icc 0 1 \ ball t₀ η)
  have hZ : IsClosed Z := ((isCompact_Icc.diff isOpen_ball).image_of_continuousOn
    ((G.continuousOn_arc d).mono sdiff_subset)).isClosed
  have hZ' : G.arc d t₀ ∉ Z := by
    rintro ⟨u, hu, e⟩
    rcases G.eq_of_arc_mem ht₀' hu.1 e with ⟨-, h⟩ | ⟨h, -⟩
    · exact hu.2 (h ▸ mem_ball_self hη)
    · exact G.flip_ne d h.symm
  obtain ⟨n, ⟨u, hu, hue⟩, hnZ, hnt⟩ := (hon.and ((hplim.eventually
    (hZ.isOpen_compl.mem_nhds hZ')).and (hlim.eventually (ball_mem_nhds t₀ hη)))).exists
  have hu' : u ∈ ball t₀ η := by_contra fun h => hnZ ⟨u, ⟨hu, h⟩, hue⟩
  set τ := t (φ n)
  obtain ⟨hτI, -⟩ := hηpos τ hnt τ hnt
  obtain ⟨h0, hp, hm⟩ := G.pushed_inner hτI (s (φ n))
  have hderiv : ∀ x ∈ ball t₀ η, HasDerivAt
      (fun y => ⟪G.spaceArc d y, deriv (G.spaceArc d) τ⟫)
      ⟪deriv (G.spaceArc d) x, deriv (G.spaceArc d) τ⟫ x := fun x hx => by
    simpa using (G.hasDerivAt_spaceArc (hηpos x hx x hx).1).inner ℝ
      (hasDerivAt_const x (deriv (G.spaceArc d) τ))
  have hmono : StrictMonoOn (fun x => ⟪G.spaceArc d x, deriv (G.spaceArc d) τ⟫)
      (ball t₀ η) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_eq_iff_isOpen.2 isOpen_ball] at hx
    rw [(hderiv x hx).deriv]
    exact (hηpos x hx τ hnt).2
  have hue' : G.spaceArc d u = (G.pushed d τ (s (φ n)) : Space) := congrArg Subtype.val hue
  have huτ : u = τ := hmono.injOn hu' hnt <| by
    show ⟪G.spaceArc d u, _⟫ = ⟪G.spaceArc d τ, _⟫
    rw [hue', h0, G.inner_arc_deriv hτI]
  rw [← hue', huτ, across, inner_normal_left] at hp hm
  rcases (hs0 (φ n)).lt_or_gt with h | h
  · linarith [hm h]
  · linarith [hp h]

/-- Near its start the velocity of an edge points out along its radius. -/
theorem exists_velocity (d : D) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 δ,
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ c > (0 : ℝ), G.arc d t = G.chart (G.base d) (r * G.point d) ∧
      deriv (G.spaceArc d) t =
        c • fderiv ℝ (fun z => (G.chart (G.base d) z : Space)) (r * G.point d) (G.point d) := by
  obtain ⟨s₀, hs₀, hrad⟩ := G.exists_radius d
  set C := G.chart (G.base d)
  set p := G.point d
  set δ := s₀ / 2
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hs₀.1, by simp only [δ]; linarith [hs₀.2]⟩
  set R : ℝ → ℝ := fun τ => ‖invFunOn C (ball 0 1) (G.arc d τ)‖
  have hR : ∀ τ ∈ Icc 0 δ, R τ ∈ Ico (0 : ℝ) 1 ∧ G.arc d τ = C (R τ * p) := by
    intro τ hτ
    obtain ⟨r, hr, hτr⟩ : ∃ r ∈ Ico (0 : ℝ) 1, G.arc d τ = C (r * p) := by
      rcases eq_or_lt_of_le hτ.1 with rfl | h
      · exact ⟨0, by norm_num, by rw [ofReal_zero, zero_mul]; exact G.arc_zero d⟩
      · obtain ⟨r, hr, h'⟩ : G.arc d τ ∈ (fun r : ℝ => C (r * p)) '' Ioo 0 1 :=
          hrad ▸ mem_image_of_mem _ ⟨h, by simp only [δ] at hτ; linarith [hτ.2]⟩
        exact ⟨r, Ioo_subset_Ico_self hr, h'.symm⟩
    have : R τ = r := by
      simp only [R]
      rw [hτr, (G.injOn_chart _).leftInvOn_invFunOn (G.mul_point_mem_ball d hr),
        G.norm_mul_point d hr.1]
    exact this.symm ▸ ⟨hr, hτr⟩
  have hRc : ContinuousOn R (Icc 0 δ) :=
    ((G.continuousOn_invFunOn_chart (G.base d)).comp
      ((G.continuousOn_arc d).mono (Icc_subset_Icc_right hδ.2.le))
      fun τ hτ => ⟨_, G.mul_point_mem_ball d (hR τ hτ).1, (hR τ hτ).2.symm⟩).norm
  have hδI : Icc 0 δ ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt hδ.2⟩
  have hR0 : R 0 = 0 := by
    simp only [R]
    rw [G.arc_zero, (G.injOn_chart _).leftInvOn_invFunOn (mem_ball_self one_pos), norm_zero]
  have hRmono : StrictMonoOn R (Icc 0 δ) := by
    refine hRc.strictMonoOn_of_injOn_Icc hδ.1.le ?_ fun a ha b hb e => ?_
    · rw [hR0]; exact (hR δ ⟨hδ.1.le, le_rfl⟩).1.1
    · exact G.injOn_arc d (hδI ha) (hδI hb) (by rw [(hR a ha).2, (hR b hb).2, e])
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have htI := Ioo_subset_Icc_self ht
  set r₀ := R t
  set L := fderiv ℝ (fun z => (C z : Space)) (r₀ * p)
  have hr₀ : r₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hR0 ▸ hRmono ⟨le_rfl, hδ.1.le⟩ htI ht.1, (hR t htI).1.2⟩
  have hk : HasDerivAt (fun r : ℝ => (C (r * p) : Space)) (L p) r₀ := by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * p) p r₀ := by
      simpa using (hasDerivAt_id r₀).ofReal_comp.mul_const p
    exact ((G.differentiableAt_chart _
      (G.mul_point_mem_ball d (Ioo_subset_Ico_self hr₀))).hasFDerivAt).comp_hasDerivAt r₀ h1
  have hdet : 0 < frame (C (r₀ * p) : Space) (L 1) (L I) :=
    G.tripleProduct_pos (G.base d) _ (G.mul_point_mem_ball d (Ioo_subset_Ico_self hr₀))
  have hLp : L p ≠ 0 := fun h => by
    -- a positive chart has injective derivative
    have hp : p = (p.re : ℝ) • (1 : ℂ) + (p.im : ℝ) • I := by simp
    rw [hp, map_add, map_smul, map_smul] at h
    have e1 : frame (C (r₀ * p) : Space) (p.re • L 1 + p.im • L I) (L I) =
        p.re * frame (C (r₀ * p) : Space) (L 1) (L I) := by
      simp [frame, Matrix.det_fin_three]; ring
    have e2 : frame (C (r₀ * p) : Space) (L 1) (p.re • L 1 + p.im • L I) =
        p.im * frame (C (r₀ * p) : Space) (L 1) (L I) := by
      simp [frame, Matrix.det_fin_three]; ring
    rw [h] at e1 e2
    have z1 : p.re = 0 :=
      (mul_eq_zero.1 (e1.symm.trans (by simp [frame, Matrix.det_fin_three]))).resolve_right hdet.ne'
    have z2 : p.im = 0 :=
      (mul_eq_zero.1 (e2.symm.trans (by simp [frame, Matrix.det_fin_three]))).resolve_right hdet.ne'
    exact G.point_ne_zero d (Complex.ext z1 z2)
  have hRt : Tendsto R (𝓝[≠] t) (𝓝[≠] r₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((hRc.continuousAt (Icc_mem_nhds ht.1 ht.2)).tendsto).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with τ hne hτ
    exact fun e => hne (hRmono.injOn hτ htI e)
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hδ.2⟩
  have hslope := (G.hasDerivAt_spaceArc (d := d) ht').tendsto_slope
  have hks := hk.tendsto_slope.comp hRt
  have hev : slope (G.spaceArc d) t =ᶠ[𝓝[≠] t]
      fun τ => slope R t τ • slope (fun r : ℝ => (C (r * p) : Space)) r₀ (R τ) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with τ hne hτ
    have hne' : R τ - r₀ ≠ 0 := sub_ne_zero.2 fun e => hne (hRmono.injOn hτ htI e)
    simp only [slope_def_module, smul_smul, spaceArc]
    rw [(hR τ hτ).2, (hR t htI).2]
    congr 1
    rw [smul_eq_mul]
    show (τ - t)⁻¹ = (τ - t)⁻¹ * (R τ - r₀) * (R τ - r₀)⁻¹
    field_simp
  have hLL : (0 : ℝ) < ⟪L p, L p⟫ := real_inner_self_pos.2 hLp
  set c := ⟪deriv (G.spaceArc d) t, L p⟫ / ⟪L p, L p⟫
  have hcl : Tendsto (slope R t) (𝓝[≠] t) (𝓝 c) := by
    refine ((hslope.inner (tendsto_const_nhds (x := L p))).div
      (hks.inner (tendsto_const_nhds (x := L p))) hLL.ne').congr' ?_
    filter_upwards [hev, (hks.inner (tendsto_const_nhds (x := L p))).eventually
      (isOpen_ne.mem_nhds hLL.ne')] with τ he hn
    simp only [he, inner_smul_left, comp_apply, conj_trivial, Pi.div_apply]
    exact mul_div_cancel_right₀ _ hn
  have heq : deriv (G.spaceArc d) t = c • L p :=
    tendsto_nhds_unique hslope ((hcl.smul hks).congr' hev.symm)
  have hc0 : 0 ≤ c := by
    refine ge_of_tendsto hcl ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] with τ hne hτ
    rw [slope_def_field]
    rcases (Ne.lt_or_gt hne) with h | h
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (hRmono hτ htI h).le) (by linarith)
    · exact div_nonneg (sub_nonneg.2 (hRmono htI hτ h).le) (by linarith)
  refine ⟨r₀, hr₀, c, lt_of_le_of_ne hc0 fun h => ?_, (hR t htI).2, heq⟩
  exact G.deriv_arc_ne_zero d t ht' (heq.trans (by rw [← h, zero_smul]))

/-- To first order a point of the level of `x` is to the left of the ray exactly when it is
positive on `n`, if `x` increases along the ray and `n` across it. -/
private theorem eventually_side {C : ℂ → Space} {L : ℂ →L[ℝ] Space} {p : ℂ} {r : ℝ} (hp : ‖p‖ = 1)
    (hC : HasFDerivAt C L (r * p)) {x n : Space} (hx : ⟪C (r * p), x⟫ = 0)
    (hn : ⟪C (r * p), n⟫ = 0) (hgp : ⟪L p, n⟫ = 0) (hkp : 0 < ⟪L p, x⟫)
    (hg : 0 < ⟪L (I * p), n⟫) :
    ∀ᶠ w in 𝓝 ((r : ℂ) * p), ⟪C w, x⟫ = 0 →
      (0 < ⟪C w, n⟫ → 0 < (w / p).im) ∧ (⟪C w, n⟫ < 0 → (w / p).im < 0) := by
  set w₀ := (r : ℂ) * p
  set k := ⟪L p, x⟫
  set k' := ⟪L (I * p), x⟫
  set g := ⟪L (I * p), n⟫
  set C' := 2 * |k'| / k + 1
  have hC' : 0 < C' := by positivity
  set B := max ‖n‖ ‖x‖ + 1
  have hB : 0 < B := by positivity
  set ε := min (k / 2) (g / (2 * (1 + C')))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  filter_upwards [hC.isLittleO.def (div_pos hε hB)] with w hlin hK
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  set a := (w / p).re - r
  set b := (w / p).im
  have hwsub : w - w₀ = a • p + b • (I * p) := by
    have e : w / p * p = w := div_mul_cancel₀ _ hp0
    have hq : w / p = ((w / p).re : ℂ) + ((w / p).im : ℂ) * I := (re_add_im _).symm
    rw [hq] at e
    simp only [Complex.real_smul, a, b, ofReal_sub, w₀]
    linear_combination (-1 : ℂ) * e
  have hh : ‖w - w₀‖ ≤ |a| + |b| := by
    rw [hwsub]
    refine (norm_add_le _ _).trans ?_
    simp [hp]
  set ρ := C w - C w₀ - L (w - w₀)
  have hres : ∀ y : Space, ‖y‖ ≤ B → |⟪ρ, y⟫| ≤ ε * (|a| + |b|) := fun y hy => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖ρ‖ * ‖y‖ ≤ ε / B * ‖w - w₀‖ * B := mul_le_mul hlin hy (norm_nonneg _) (by positivity)
      _ = ε * ‖w - w₀‖ := by field_simp
      _ ≤ _ := by gcongr
  have hexp : ∀ y : Space, ⟪C w₀, y⟫ = 0 →
      ⟪C w, y⟫ = a * ⟪L p, y⟫ + b * ⟪L (I * p), y⟫ + ⟪ρ, y⟫ := fun y hy => by
    have : C w = C w₀ + (a • L p + b • L (I * p)) + ρ := by
      simp only [ρ, hwsub, map_add, map_smul]; abel
    rw [this]
    simp [inner_add_left, inner_smul_left, hy]
  have hKe := hexp x hx
  have hJe := hexp n hn
  rw [hK] at hKe
  rw [hgp, mul_zero, zero_add] at hJe
  have h1 := hres x ((le_max_right ‖n‖ ‖x‖).trans (by simp [B]))
  have h2 := hres n ((le_max_left ‖n‖ ‖x‖).trans (by simp [B]))
  have hε1 : ε ≤ k / 2 := min_le_left _ _
  have hε2 : ε * (1 + C') ≤ g / 2 := by
    calc ε * (1 + C') ≤ g / (2 * (1 + C')) * (1 + C') := by gcongr; exact min_le_right _ _
      _ = g / 2 := by field_simp
  have hab : |a| ≤ C' * |b| := by
    have e1 : |a * k| ≤ |b * k'| + |⟪ρ, x⟫| := by
      rw [show a * k = -(b * k') - ⟪ρ, x⟫ by simp only [k, k']; linarith]
      exact (abs_sub _ _).trans (by rw [abs_neg])
    rw [abs_mul, abs_of_pos hkp, abs_mul] at e1
    have e2 : |a| * k ≤ (2 * |k'| + k) * |b| := by
      nlinarith [abs_nonneg a, abs_nonneg b, mul_le_mul_of_nonneg_right hε1 (abs_nonneg a),
        mul_le_mul_of_nonneg_right hε1 (abs_nonneg b)]
    rw [show C' * |b| = (2 * |k'| + k) * |b| / k by simp only [C']; field_simp,
      le_div_iff₀ hkp]
    exact e2
  have hJb : |⟪C w, n⟫ - b * g| ≤ g / 2 * |b| := by
    rw [hJe, add_sub_cancel_left]
    refine h2.trans ?_
    calc ε * (|a| + |b|) ≤ ε * ((1 + C') * |b|) := by gcongr; linarith
      _ ≤ g / 2 * |b| := by rw [← mul_assoc]; gcongr
  obtain ⟨l1, l2⟩ := abs_le.1 hJb
  constructor <;> intro hs'
  · by_contra hcon
    rw [abs_of_nonpos (not_lt.1 hcon)] at l1 l2
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hg.le]
  · by_contra hcon
    rw [abs_of_nonneg (not_lt.1 hcon)] at l1 l2
    linarith [mul_nonneg (not_lt.1 hcon) hg.le]

/-- The products with the vector across a curve running out along a ray. -/
private theorem inner_across_ray (L : ℂ →L[ℝ] Space) {p : ℂ} (hp : ‖p‖ = 1) (γ : Space) (c : ℝ) :
    ⟪L (I * p), normal γ (c • L p)⟫ = c * frame γ (L 1) (L I) ∧
      ⟪L p, normal γ (c • L p)⟫ = 0 ∧ ⟪γ, normal γ (c • L p)⟫ = 0 := by
  have hLp : L p = p.re • L 1 + p.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; simp
  have hLip : L (I * p) = (-p.im) • L 1 + p.re • L I := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply Complex.ext <;> simp
  have hnormsq : p.re ^ 2 + p.im ^ 2 = 1 := by
    rw [← sq_norm_sub_sq_re p, hp]; ring
  refine ⟨?_, ?_, ?_⟩ <;> rw [real_inner_comm, inner_normal]
  · rw [hLip, hLp, show c * frame γ (L 1) (L I) =
      c * (p.re ^ 2 + p.im ^ 2) * frame γ (L 1) (L I) by rw [hnormsq, mul_one]]
    simp [frame, Matrix.det_fin_three]; ring
  · simp [frame, Matrix.det_fin_three]; ring
  · simp [frame, Matrix.det_fin_three]; ring


/-- Near its start an edge, pushed to the left, is in the face beside its dart and, pushed to the
right, in the face beside the dart before. -/
theorem exists_pushed_mem_face (d : D) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 δ, ∃ σ > (0 : ℝ),
    ∀ s, |s| < σ → (0 < s → G.pushed d t s ∈ G.face d) ∧
      (s < 0 → G.pushed d t s ∈ G.face (G.rotation.symm d)) := by
  obtain ⟨δ, hδ, hvel⟩ := G.exists_velocity d
  refine ⟨δ, hδ, fun t ht => ?_⟩
  obtain ⟨r, hr, c, hc, harc, hder⟩ := hvel t ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hδ.2⟩
  set C := G.chart (G.base d)
  set p := G.point d with hp
  set w₀ := (r : ℂ) * p
  have hw₀ : w₀ ∈ ball (0 : ℂ) 1 := G.mul_point_mem_ball d (Ioo_subset_Ico_self hr)
  set L := fderiv ℝ (fun z => (C z : Space)) w₀
  set γ := G.spaceArc d t
  set γ' := deriv (G.spaceArc d) t
  set n := G.across d t
  have hn : n = normal γ (c • L p) := by rw [← hder]; rfl
  have hγ : (C w₀ : Space) = γ := by simp only [γ, spaceArc, harc, w₀]
  have hdet : 0 < frame γ (L 1) (L I) := hγ ▸ G.tripleProduct_pos _ _ hw₀
  -- the two derivatives at the point
  obtain ⟨hg', hgp, hγn⟩ := inner_across_ray L (G.norm_point d) γ c
  rw [← hn] at hg' hgp hγn
  have hg : 0 < ⟪L (I * p), n⟫ := by rw [hg']; positivity
  have hkp : 0 < ⟪L p, γ'⟫ := by
    have hne : L p ≠ 0 := fun h =>
      G.deriv_arc_ne_zero d t ht' (hder.trans (by rw [h, smul_zero]))
    rw [show γ' = c • L p from hder, inner_smul_right]
    exact mul_pos hc (real_inner_self_pos.2 hne)
  have hside := eventually_side (G.norm_point d)
    (G.differentiableAt_chart (G.base d) hw₀).hasFDerivAt
    (x := γ') (n := n) (by
      show ⟪(C w₀ : Space), γ'⟫ = 0
      rw [hγ]; exact G.inner_arc_deriv ht')
    (by show ⟪(C w₀ : Space), n⟫ = 0
        rw [hγ]; exact hγn)
    hgp hkp hg
  obtain ⟨U, hUsub, hUo, hw₀U⟩ := _root_.mem_nhds_iff.1 <| Filter.inter_mem hside <|
    Filter.inter_mem (isOpen_ball.mem_nhds hw₀) <| Filter.inter_mem
      (G.eventually_mem_wedge_after d hr) (G.eventually_mem_wedge_before d hr)
  have hcont : ContinuousAt (fun s => G.pushed d t s) 0 :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => G.pushed d q.1 q.2) (f := fun s : ℝ => (t, s))
      ((G.continuousOn_pushed d).continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t, (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨ht', trivial⟩)))
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨σ, hσ, hσU⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds
    ((G.isOpen_image_chart _ hUo fun w hw => (hUsub hw).2.1).mem_nhds
      (by rw [G.pushed_zero]; exact ⟨w₀, hw₀U, harc.symm⟩)))
  refine ⟨σ, hσ, fun s hs => ?_⟩
  obtain ⟨w, hwU, hw⟩ := hσU (show s ∈ ball (0 : ℝ) σ by simpa using hs)
  obtain ⟨hsd, -, hafter, hbefore⟩ := hUsub hwU
  obtain ⟨hK0, hJpos, hJneg⟩ := G.pushed_inner ht' s
  replace hw : C w = G.pushed d t s := hw
  rw [← hw] at hK0 hJpos hJneg
  rw [← hw]
  refine ⟨fun hs' => G.chart_wedge_subset_face d
    (mem_image_of_mem _ (hafter ((hsd hK0).1 (hJpos hs')))), fun hs' => ?_⟩
  have := G.chart_wedge_subset_face (G.rotation.symm d)
    (mem_image_of_mem _ (hbefore ((hsd hK0).2 (hJneg hs'))))
  rwa [G.base_symm] at this

theorem pushed_flip {d : D} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    G.pushed (G.flip d) t s = G.pushed d (1 - t) (-s) := by
  have he : G.spaceArc (G.flip d) =ᶠ[𝓝 t] fun u => G.spaceArc d (1 - u) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    simp only [spaceArc, G.arc_flip d u (Ioo_subset_Icc_self hu)]
  have hd : deriv (G.spaceArc (G.flip d)) t = -deriv (G.spaceArc d) (1 - t) := by
    rw [he.deriv_eq]
    exact deriv_comp_const_sub (f := G.spaceArc d) 1 t
  have ha : G.across (G.flip d) t = -G.across d (1 - t) := by
    simp only [across, hd, he.eq_of_nhds, normal]
    rw [WithLp.ofLp_neg, map_neg, WithLp.toLp_neg]
  simp only [pushed, ha, he.eq_of_nhds, smul_neg, neg_smul]

/-- **The two ends of a side**: tracing the boundary keeps the face. -/
theorem face_faceStep [Finite V] [Finite D] (d : D) : G.face (G.faceStep d) = G.face d := by
  show G.face (G.rotation.symm (G.flip d)) = G.face d
  obtain ⟨δ₁, hδ₁, h₁⟩ := G.exists_pushed_mem_face d
  obtain ⟨δ₂, hδ₂, h₂⟩ := G.exists_pushed_mem_face (G.flip d)
  set a := min δ₁ δ₂ / 3
  have ha : 0 < a := by have := hδ₁.1; have := hδ₂.1; positivity
  have ha' : a < δ₁ ∧ a < δ₂ ∧ a < 1 - a := by
    have := min_le_left δ₁ δ₂; have := min_le_right δ₁ δ₂
    refine ⟨?_, ?_, ?_⟩ <;> simp only [a] <;> linarith [hδ₁.1, hδ₁.2, hδ₂.1]
  obtain ⟨σ₁, hσ₁, k₁⟩ := h₁ a ⟨ha, ha'.1⟩
  obtain ⟨σ₂, hσ₂, k₂⟩ := h₂ a ⟨ha, ha'.2.1⟩
  obtain ⟨δ, hδ, hoff⟩ := G.exists_pushed_notMem d ha (by linarith : (1 - a) < 1)
  set s := min (min σ₁ σ₂) δ / 2
  have hs : 0 < s := by positivity
  have hs' : s < σ₁ ∧ s < σ₂ ∧ s < δ := by
    have := min_le_left (min σ₁ σ₂) δ; have := min_le_right (min σ₁ σ₂) δ
    have := min_le_left σ₁ σ₂; have := min_le_right σ₁ σ₂
    refine ⟨?_, ?_, ?_⟩ <;> simp only [s] <;> linarith
  have hpre : IsPreconnected ((fun u => G.pushed d u s) '' Icc a (1 - a)) :=
    isPreconnected_Icc.image _ (ContinuousOn.comp (g := fun q : ℝ × ℝ => G.pushed d q.1 q.2)
      (f := fun u : ℝ => (u, s)) (G.continuousOn_pushed d) (by fun_prop)
      fun u hu => ⟨⟨ha.trans_le hu.1, by linarith [hu.2]⟩, trivial⟩)
  have hsub := hpre.subset_connectedComponentIn (mem_image_of_mem _ ⟨le_rfl, ha'.2.2.le⟩)
    (F := G.carrierᶜ) (by
      rintro _ ⟨u, hu, rfl⟩
      exact hoff u hu s hs.ne' (by rw [abs_of_pos hs]; exact hs'.2.2))
  have e₁ := (k₁ s (by rw [abs_of_pos hs]; exact hs'.1)).1 hs
  have e₂ := (k₂ (-s) (by rw [abs_neg, abs_of_pos hs]; exact hs'.2.1)).2 (neg_neg_iff_pos.2 hs)
  rw [G.pushed_flip ⟨ha, by linarith [ha'.2.2]⟩, neg_neg] at e₂
  rw [G.face_eq_of_mem e₁, G.face_eq_of_mem e₂]
  exact (connectedComponentIn_eq (hsub (mem_image_of_mem _ ⟨ha'.2.2.le, le_rfl⟩))).symm

end Surface.EmbeddedSphereGraph

end
