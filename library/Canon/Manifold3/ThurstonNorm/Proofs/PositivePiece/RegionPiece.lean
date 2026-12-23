/-
A region of a fibre between crossings is, pushed off them, a piece of the cut fibre.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.MarkedBox
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Regions of a fibre as pieces

Let a compact connected region of the fibre of `f` meet the crossing in one connected set, be
relatively open off it and lie on one side of it at some point. Pushed off the crossing in the box
it is a component of the fibre cut at small width, homeomorphic to the region, and its cut is
homeomorphic to the crossing in it.

## Main results

* `Circle.re_le_cos_iff`, `Circle.re_eq_cos_iff`
* `Circle.IsTransversePair.exists_region_piece`
-/

noncomputable section

open scoped Topology Manifold ContDiff Real
open Set Metric Filter Function

namespace Circle

/-- The real part is at most the cosine of a small turn when the turn is at least that far. -/
theorem re_le_cos_iff (z : Circle) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 2) :
    (z : ℂ).re ≤ Real.cos (2 * π * w) ↔ w ≤ |Complex.arg z / (2 * π)| := by
  have hπ := Real.pi_pos
  have hre : (z : ℂ).re = Real.cos |Complex.arg (z : ℂ)| := by
    rw [Real.cos_abs, Complex.cos_arg (coe_ne_zero z), Circle.norm_coe, div_one]
  rw [hre, abs_div, abs_of_pos Real.two_pi_pos, le_div_iff₀ Real.two_pi_pos, mul_comm w]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
    ⟨by positivity, by nlinarith⟩

/-- The real part is the cosine of a small turn when the turn is that far. -/
theorem re_eq_cos_iff (z : Circle) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 2) :
    (z : ℂ).re = Real.cos (2 * π * w) ↔ |Complex.arg z / (2 * π)| = w := by
  have hπ := Real.pi_pos
  have hre : (z : ℂ).re = Real.cos |Complex.arg (z : ℂ)| := by
    rw [Real.cos_abs, Complex.cos_arg (coe_ne_zero z), Circle.norm_coe, div_one]
  rw [hre, abs_div, abs_of_pos Real.two_pi_pos, div_eq_iff Real.two_pi_pos.ne', mul_comm w]
  exact Real.injOn_cos.eq_iff ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
    ⟨by positivity, by nlinarith⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {f g : C(N, Circle)}

/-- **A region is a piece.** -/
theorem IsTransversePair.exists_region_piece (h : IsTransversePair f g)
    {v : (x : N) → TangentSpace (𝓡∂ 3) x}
    (hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0)
    (hfv : ∀ x, 0 < angularSpeed (𝓡∂ 3) f x (v x))
    {D : Set N} (hD : IsCompact D) (hDp : IsPreconnected D) (hDF : ∀ y ∈ D, f y = 1)
    {O : Set N} (hO : IsOpen O)
    (hDO : O ∩ {y | f y = 1} = D \ {y | f y = 1 ∧ g y = 1})
    (hne : (D \ {y | f y = 1 ∧ g y = 1}).Nonempty)
    (hKp : IsPreconnected (D ∩ {y | f y = 1 ∧ g y = 1})) {q : N}
    (hq : q ∈ D ∩ {y | f y = 1 ∧ g y = 1}) (hqD : D ∉ 𝓝[{y | f y = 1}] q) :
    ∃ r > (0 : ℝ), ∀ w ∈ Ioo 0 r, ∃ x,
      let P := connectedComponentIn {y | f y = 1 ∧ (g y : ℂ).re ≤ Real.cos (2 * π * w)} x
      (P ∩ {y | (g y : ℂ).re = Real.cos (2 * π * w)}).Nonempty ∧ Nonempty (P ≃ₜ D) ∧
        Nonempty (↥(P ∩ {y | (g y : ℂ).re = Real.cos (2 * π * w)}) ≃ₜ
          ↥(D ∩ {y | f y = 1 ∧ g y = 1})) := by
  classical
  set C := {y : N | f y = 1 ∧ g y = 1}
  obtain ⟨r, hr, hr4, hUo, e, he, hefix, -⟩ := h.exists_marked_box hv htan hfv
  let U := {y : N | ‖(Complex.arg (g y) / (2 * π), -Complex.arg (f y) / (2 * π))‖ < r}
  let F := {y : N | f y = 1}
  let t : N → ℝ := fun y => Complex.arg (g y) / (2 * π)
  have hUF : ∀ y ∈ F, y ∈ U ↔ |t y| < r := fun y (hy : f y = 1) => by
    simp only [U, t, mem_ofPred_eq, hy, Prod.norm_def, Real.norm_eq_abs, Circle.coe_one,
      Complex.arg_one, neg_zero, zero_div, abs_zero]
    rw [max_eq_left (abs_nonneg _)]
  have ht0 : ∀ y, t y = 0 ↔ g y = 1 := fun y => by
    simp only [t, div_eq_zero_iff, Real.two_pi_pos.ne', or_false]
    exact ⟨fun h0 => by rw [← exp_arg (g y), h0, exp_zero], fun h0 => by simp [h0]⟩
  have htc : ContinuousOn t U := fun y hy => by
    refine ContinuousAt.continuousWithinAt ?_
    have hlt : |Complex.arg (g y)| < π := by
      have h1 : ‖(Complex.arg (g y) / (2 * π), -Complex.arg (f y) / (2 * π))‖ < r := hy
      rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_div, abs_of_pos Real.two_pi_pos,
        div_lt_iff₀ Real.two_pi_pos] at h1
      nlinarith [Real.pi_pos, h1.1]
    exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
      ⟨(abs_lt.1 hlt).2.ne, coe_ne_zero _⟩)).comp_of_eq
      (continuous_subtype_val.comp g.continuous).continuousAt rfl).div_const _
  -- the points of the band of the fibre
  have hball : ∀ {s : ℝ}, |s| < r → (s, (0 : ℝ)) ∈ ball (0 : ℝ × ℝ) r := fun {s} hs => by
    simp [Prod.norm_def, hs]
  let pt : C → ℝ → N := fun c s => if hs : |s| < r then e.symm (c, ⟨(s, 0), hball hs⟩) else c
  have hpt : ∀ (c : C) s, |s| < r →
      pt c s ∈ U ∧ f (pt c s) = 1 ∧ t (pt c s) = s ∧
        ∀ hu : pt c s ∈ U, (e ⟨pt c s, hu⟩).1 = c := fun c s hs => by
    have heq : pt c s = (e.symm (c, ⟨(s, 0), hball hs⟩) : U) := dif_pos hs
    have h2 := he (e.symm (c, ⟨(s, 0), hball hs⟩))
    rw [e.apply_symm_apply] at h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    refine ⟨heq ▸ Subtype.prop _, ?_, by rw [heq]; exact h3.symm, fun hu => ?_⟩
    · rw [heq, ← exp_arg (f _)]
      rw [eq_comm, div_eq_zero_iff, neg_eq_zero, or_iff_left Real.two_pi_pos.ne'] at h4
      rw [h4, exp_zero]
    · rw [show (⟨pt c s, hu⟩ : U) = e.symm (c, ⟨(s, 0), hball hs⟩) from Subtype.ext heq,
        e.apply_symm_apply]
  have hback : ∀ (y : N) (hy : y ∈ U), f y = 1 → pt (e ⟨y, hy⟩).1 (t y) = y := fun y hy hf => by
    have hty : |t y| < r := (hUF y hf).1 hy
    have h2 : (e ⟨y, hy⟩).2 = ⟨(t y, 0), hball hty⟩ := Subtype.ext ((he _).trans (by simp [t, hf]))
    show (if hs : |t y| < r then _ else _) = y
    rw [dif_pos hty, ← h2, Prod.mk.eta, e.symm_apply_apply]
  have hpt0 : ∀ c : C, pt c 0 = c := fun c => by
    have hcU : (c : N) ∈ U := (hUF c c.2.1).2 (by simpa [(ht0 _).2 c.2.2] using hr)
    have h1 : (e ⟨c, hcU⟩).1 = c := Subtype.ext (hefix ⟨c, hcU⟩ c.2)
    have h2 := hback c hcU c.2.1
    rwa [h1, (ht0 _).2 c.2.2] at h2
  have hptc : ContinuousOn (fun p : C × ℝ => pt p.1 p.2) (univ ×ˢ Ioo (-r) r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hs : ∀ p : ↥((univ : Set C) ×ˢ Ioo (-r) r), |p.1.2| < r := fun p => abs_lt.2 p.2.2
    refine (continuous_subtype_val.comp (e.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (by fun_prop : Continuous fun p : ↥((univ : Set C) ×ˢ Ioo (-r) r) =>
          (p.1.2, (0 : ℝ))) fun p => hball (hs p))))).congr fun p => ?_
    show ((e.symm (p.1.1, ⟨(p.1.2, 0), hball (hs p)⟩) : U) : N) = pt p.1.1 p.1.2
    simp only [pt, dif_pos (hs p)]
  -- the region lies over the crossing in it, on one side
  have hDC : IsClosed D := hD.isClosed
  have hside : ∀ c : C, ∀ σ : ℝ, |σ| = 1 → ∀ a b, 0 < a → a < r → 0 < b → b < r →
      pt c (σ * a) ∈ D → pt c (σ * b) ∈ D := by
    intro c σ hσ a b ha har hb hbr haD
    by_contra hbD
    have habs : ∀ x ∈ Ioo 0 r, |σ * x| < r ∧ σ * x ≠ 0 := fun x hx => by
      rw [abs_mul, hσ, one_mul, abs_of_pos hx.1]
      exact ⟨hx.2, mul_ne_zero (fun h0 => by simp [h0] at hσ) hx.1.ne'⟩
    have hS : IsPreconnected ((fun x => pt c (σ * x)) '' Ioo 0 r) :=
      isPreconnected_Ioo.image _ (hptc.comp
        (continuous_const.prodMk (continuous_const.mul continuous_id)).continuousOn
        fun x hx => ⟨mem_univ _, abs_lt.1 (habs x hx).1⟩)
    have hout : ∀ z ∈ (fun x => pt c (σ * x)) '' Ioo 0 r, z ∈ F ∧ z ∉ C := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := habs x hx
      exact ⟨(hpt c _ h1).2.1, fun hC => h2 ((hpt c _ h1).2.2.1 ▸ (ht0 _).2 hC.2)⟩
    obtain ⟨z, hz, hzO, hzD⟩ := hS O Dᶜ hO hDC.isOpen_compl
      (fun z hz => (em (z ∈ D)).imp (fun hzD => (hDO.ge ⟨hzD, (hout z hz).2⟩).1) id)
      ⟨_, mem_image_of_mem _ ⟨ha, har⟩, (hDO.ge ⟨haD, (hout _ (mem_image_of_mem _ ⟨ha, har⟩)).2⟩).1⟩
      ⟨_, mem_image_of_mem _ ⟨hb, hbr⟩, hbD⟩
    exact hzD (hDO.le ⟨hzO, (hout z hz).1⟩).1
  have hover : ∀ c : C, ∀ σ : ℝ, |σ| = 1 → ∀ a, 0 < a → a < r → pt c (σ * a) ∈ D →
      (c : N) ∈ D := fun c σ hσ a ha har haD => by
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), pt c (σ * x) ∈ D := by
      filter_upwards [Ioo_mem_nhdsGT hr] with x hx
      exact hside c σ hσ a x ha har hx.1 hx.2 haD
    have hlim : Tendsto (fun x => pt c (σ * x)) (𝓝[>] 0) (𝓝 (c : N)) := by
      have h0 : ContinuousAt (fun x => pt c (σ * x)) 0 := by
        have h1 := hptc.continuousAt (x := (c, σ * 0))
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by simp [hr]⟩)
        exact h1.comp (f := fun x : ℝ => (c, σ * x)) (by fun_prop)
      have h2 := h0.tendsto
      rw [mul_zero, hpt0] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact hDC.mem_of_tendsto hlim hev
  set K := D ∩ C
  let S : ℝ → Set C := fun σ => {c | pt c (σ * (r / 2)) ∈ D}
  have hr2 : 0 < r / 2 ∧ r / 2 < r := ⟨by linarith, by linarith⟩
  have hSclopen : ∀ σ, |σ| = 1 → IsClopen (S σ) := fun σ hσ => by
    have hlt : |σ * (r / 2)| < r := by rw [abs_mul, hσ, one_mul, abs_of_pos hr2.1]; exact hr2.2
    have hc : Continuous fun c : C => pt c (σ * (r / 2)) := hptc.comp_continuous
      (by fun_prop : Continuous fun c : C => (c, σ * (r / 2)))
      fun c => ⟨mem_univ _, abs_lt.1 hlt⟩
    refine ⟨hDC.preimage hc, ?_⟩
    have : S σ = (fun c : C => pt c (σ * (r / 2))) ⁻¹' O := by
      ext c
      refine ⟨fun hc => (hDO.ge ⟨hc, fun hC => ?_⟩).1,
        fun hc => (hDO.le ⟨hc, (hpt c _ hlt).2.1⟩).1⟩
      have := (hpt c _ hlt).2.2.1 ▸ (ht0 _).2 hC.2
      exact mul_ne_zero (fun h0 => by simp [h0] at hσ) hr2.1.ne' this
    rw [this]
    exact hO.preimage hc
  have hKsub : ∀ σ, |σ| = 1 → (∀ c ∈ S σ, (c : N) ∈ K) ∧
      (∀ c : C, (c : N) ∈ K → c ∈ S σ → ∀ d : C, (d : N) ∈ K → d ∈ S σ) := fun σ hσ => by
    refine ⟨fun c hc => ⟨hover c σ hσ _ hr2.1 hr2.2 hc, c.2⟩, fun c hcK hc d hd => ?_⟩
    have hKp' : IsPreconnected (Subtype.val ⁻¹' K : Set C) := by
      rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm, Subtype.image_preimage_coe,
        inter_eq_right.2 inter_subset_right]
      exact hKp
    exact hKp'.subset_isClopen (hSclopen σ hσ) ⟨c, hcK, hc⟩ hd
  -- on each side all points or none
  have hq' : (⟨q, hq.2⟩ : C) ∈ S 1 ∨ (⟨q, hq.2⟩ : C) ∈ S (-1) := by
    by_contra hcon
    push Not at hcon
    have hnone : ∀ c : C, ∀ σ : ℝ, |σ| = 1 → (σ = 1 ∨ σ = -1) → c ∉ S σ := fun c σ hσ hσ' hc =>
      (hσ'.elim (fun e => e ▸ hcon.1) fun e => e ▸ hcon.2)
        ((hKsub σ hσ).2 c ((hKsub σ hσ).1 c hc) hc _ hq)
    have hDU : ∀ y ∈ D, y ∈ U → y ∈ C := fun y hy hyU => by
      have hf := hDF y hy
      by_contra hyC
      have hne0 : t y ≠ 0 := fun h0 => hyC ⟨hf, (ht0 y).1 h0⟩
      have hlt := (hUF y hf).1 hyU
      have hy' : pt (e ⟨y, hyU⟩).1 (t y) ∈ D := by rw [hback y hyU hf]; exact hy
      rcases hne0.lt_or_gt with h0 | h0
      · refine hnone (e ⟨y, hyU⟩).1 (-1) (by simp) (.inr rfl)
          (hside _ (-1) (by simp) (-t y) (r / 2) (by linarith)
          (by linarith [(abs_lt.1 hlt).1]) hr2.1 hr2.2 ?_)
        rwa [neg_one_mul, neg_neg]
      · refine hnone (e ⟨y, hyU⟩).1 1 (by simp) (.inl rfl) (hside _ 1 (by simp) (t y) (r / 2) h0
          (abs_lt.1 hlt).2 hr2.1 hr2.2 ?_)
        rwa [one_mul]
    obtain ⟨z, hz, hzU, hzC⟩ := hDp U Cᶜ hUo
      ((isClosed_eq f.continuous continuous_const).inter
        (isClosed_eq g.continuous continuous_const)).isOpen_compl
      (fun z hz => (em (z ∈ C)).imp (fun hC => (hUF z hC.1).2 (by
        rw [(ht0 z).2 hC.2, abs_zero]; exact hr)) id)
      ⟨q, hq.1, (hUF q hq.2.1).2 (by rw [(ht0 q).2 hq.2.2, abs_zero]; exact hr)⟩
      (hne.imp fun z hz => hz)
    exact hzC (hDU z hz hzU)
  obtain ⟨σ, hσ, hqσ, hnot⟩ : ∃ σ : ℝ, |σ| = 1 ∧ (∀ c : C, c ∈ S σ ↔ (c : N) ∈ K) ∧
      ∀ c, c ∉ S (-σ) := by
    have hboth : ¬ ((⟨q, hq.2⟩ : C) ∈ S 1 ∧ (⟨q, hq.2⟩ : C) ∈ S (-1)) := fun ⟨h1, h2⟩ => by
      refine hqD (mem_nhdsWithin.2 ?_)
      obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 ((hSclopen 1 (by simp)).isOpen.inter
        (hSclopen (-1) (by simp)).isOpen)
      obtain ⟨W, hW, hWe⟩ : ∃ W, IsOpen W ∧
          W ∩ U = {y | ∃ hy : y ∈ U, ((e ⟨y, hy⟩).1 : N) ∈ V} := by
        refine ⟨Subtype.val '' ((fun y : U => ((e y).1 : N)) ⁻¹' V), hUo.isOpenMap_subtype_val _
          (hV.preimage (by fun_prop)), ?_⟩
        ext y
        exact ⟨fun ⟨⟨y', hy', hye⟩, hy⟩ => ⟨hy, by subst hye; exact hy'⟩,
          fun ⟨hy, hy'⟩ => ⟨⟨⟨y, hy⟩, hy', rfl⟩, hy⟩⟩
      refine ⟨W ∩ U, hW.inter hUo, ?_, fun y ⟨hy, (hf : f y = 1)⟩ => ?_⟩
      · have hqU : q ∈ U := (hUF q hq.2.1).2 (by rw [(ht0 q).2 hq.2.2, abs_zero]; exact hr)
        rw [hWe]
        refine ⟨hqU, ?_⟩
        rw [hefix ⟨q, hqU⟩ hq.2]
        exact (hVe.ge (show (⟨q, hq.2⟩ : C) ∈ S 1 ∩ S (-1) from ⟨h1, h2⟩) :)
      · rw [hWe] at hy
        obtain ⟨hyU, hyV⟩ := hy
        obtain ⟨hc1, hc2⟩ : (e ⟨y, hyU⟩).1 ∈ S 1 ∩ S (-1) := hVe.le hyV
        have hlt := (hUF y hf).1 hyU
        rcases lt_trichotomy (t y) 0 with h0 | h0 | h0
        · have := hside _ (-1) (by simp) (r / 2) (-t y) hr2.1 hr2.2 (by linarith)
            (by linarith [(abs_lt.1 hlt).1]) hc2
          rwa [neg_one_mul, neg_neg, hback y hyU hf] at this
        · have := hover _ 1 (by simp) (r / 2) hr2.1 hr2.2 hc1
          rwa [hefix ⟨y, hyU⟩ ⟨hf, (ht0 y).1 h0⟩] at this
        · have := hside _ 1 (by simp) (r / 2) (t y) hr2.1 hr2.2 h0 (abs_lt.1 hlt).2 hc1
          rwa [one_mul, hback y hyU hf] at this
    rcases hq' with h1 | h1
    · exact ⟨1, by simp, fun c => ⟨(hKsub 1 (by simp)).1 c, fun hc =>
        (hKsub 1 (by simp)).2 _ hq h1 c hc⟩, fun c hc => hboth ⟨h1,
          (hKsub (-1) (by simp)).2 c ((hKsub (-1) (by simp)).1 c hc) hc _ hq⟩⟩
    · exact ⟨-1, by simp, fun c => ⟨(hKsub (-1) (by simp)).1 c, fun hc =>
        (hKsub (-1) (by simp)).2 _ hq h1 c hc⟩, fun c hc => hboth ⟨by
          rw [neg_neg] at hc
          exact (hKsub 1 (by simp)).2 c ((hKsub 1 (by simp)).1 c hc) hc _ hq, h1⟩⟩
  have hσσ : σ * σ = 1 := by
    rcases eq_or_eq_neg_of_abs_eq hσ with h0 | h0 <;> rw [h0] <;> norm_num
  -- the depth of a point of the region
  have hpos : ∀ y ∈ D, y ∈ U → 0 ≤ σ * t y ∧
      ∀ hy : y ∈ U, ((e ⟨y, hy⟩).1 : N) ∈ K := fun y hy hyU => by
    have hf := hDF y hy
    have hlt := abs_lt.1 ((hUF y hf).1 hyU)
    have hkey : pt (e ⟨y, hyU⟩).1 (t y) ∈ D := by rw [hback y hyU hf]; exact hy
    rcases eq_or_ne (t y) 0 with h0 | h0
    · refine ⟨by simp [h0], fun hy' => ?_⟩
      rw [hefix ⟨y, hy'⟩ ⟨hf, (ht0 y).1 h0⟩]
      exact ⟨hy, hf, (ht0 y).1 h0⟩
    · have habs : |σ * t y| = |t y| := by rw [abs_mul, hσ, one_mul]
      have hne' : σ * t y ≠ 0 := mul_ne_zero (fun h => by simp [h] at hσ) h0
      have hlt' : |σ * t y| < r := habs.trans_lt (abs_lt.2 hlt)
      rcases hne'.lt_or_gt with h1 | h1
      · refine absurd (hside (e ⟨y, hyU⟩).1 (-σ) (by simp [hσ]) (-(σ * t y)) (r / 2) (by linarith)
          (by linarith [(abs_lt.1 hlt').1]) hr2.1 hr2.2 ?_) (hnot _)
        rwa [neg_mul_neg, ← mul_assoc, hσσ, one_mul]
      · refine ⟨h1.le, fun hy' => (hqσ _).1 (hside _ σ hσ (σ * t y) (r / 2) h1
          (abs_lt.1 hlt').2 hr2.1 hr2.2 ?_)⟩
        rwa [← mul_assoc, hσσ, one_mul]
  refine ⟨r / 2, hr2.1, fun w hw => ?_⟩
  have hw2 : w ≤ 1 / 2 := by linarith [hw.2]
  set m := 1 - w / (r / 2) with hm_def
  have hmr : w / (r / 2) * (r / 2) = w := div_mul_cancel₀ w hr2.1.ne'
  have hm : 0 < m ∧ m ≤ 1 := ⟨by
    have : w / (r / 2) < 1 := (div_lt_one hr2.1).2 hw.2
    simp only [m]; linarith,
    by simp only [m]; linarith [div_pos hw.1 hr2.1]⟩
  let lam : ℝ → ℝ := fun s => max s (w + s * m)
  have hlam_le : ∀ s, r / 2 ≤ s → lam s = s := fun s hs => max_eq_left (by
    nlinarith [mul_le_mul_of_nonneg_left hs (div_pos hw.1 hr2.1).le])
  have hlam_lt : ∀ s, s < r / 2 → lam s < r / 2 := fun s hs => max_lt hs (by
    nlinarith [mul_lt_mul_of_pos_right hs hm.1])
  have hlam_lo : ∀ s, 0 ≤ s → w ≤ lam s := fun s hs =>
    le_max_of_le_right (by nlinarith [mul_nonneg hs hm.1.le])
  have hlam_r : ∀ s, 0 ≤ s → s < r → 0 ≤ lam s ∧ lam s < r := fun s hs hsr => by
    refine ⟨hw.1.le.trans (hlam_lo s hs), ?_⟩
    rcases lt_or_ge s (r / 2) with h0 | h0
    · linarith [hlam_lt s h0]
    · rwa [hlam_le s h0]
  have hlam_mono : StrictMono lam := fun a b hab =>
    max_lt_max hab (by nlinarith [mul_lt_mul_of_pos_right hab hm.1])
  -- the push
  let Φ : N → N := fun y => if hy : y ∈ U ∧ |t y| ≤ r / 2 then
    pt (e ⟨y, hy.1⟩).1 (σ * lam (σ * t y)) else y
  have hΦU : ∀ y ∈ D, ∀ hy : y ∈ U, Φ y = pt (e ⟨y, hy⟩).1 (σ * lam (σ * t y)) := fun y hy hyU => by
    by_cases h0 : |t y| ≤ r / 2
    · simp only [Φ, dif_pos (show y ∈ U ∧ |t y| ≤ r / 2 from ⟨hyU, h0⟩)]
    · simp only [Φ, dif_neg (show ¬ (y ∈ U ∧ |t y| ≤ r / 2) from fun hc => h0 hc.2)]
      have hge : r / 2 ≤ σ * t y := by
        rw [← abs_of_nonneg (hpos y hy hyU).1, abs_mul, hσ, one_mul]
        exact (not_le.1 h0).le
      rw [hlam_le _ hge, ← mul_assoc, hσσ, one_mul, hback y hyU (hDF y hy)]
  have hΦt : ∀ y ∈ D, f (Φ y) = 1 ∧ w ≤ |t (Φ y)| ∧ Φ y ∈ D ∧
      (y ∈ U → Φ y ∈ U ∧ t (Φ y) = σ * lam (σ * t y)) ∧ (y ∉ U → Φ y = y) := fun y hy => by
    by_cases hyU : y ∈ U
    · have hs := (hpos y hy hyU).1
      have hlt : σ * t y < r := by
        refine lt_of_le_of_lt (le_abs_self _) ?_
        rw [abs_mul, hσ, one_mul]
        exact (hUF y (hDF y hy)).1 hyU
      obtain ⟨hl0, hlr⟩ := hlam_r _ hs hlt
      have hl : |σ * lam (σ * t y)| < r := by rwa [abs_mul, hσ, one_mul, abs_of_nonneg hl0]
      obtain ⟨h1, h2, h3, -⟩ := hpt (e ⟨y, hyU⟩).1 _ hl
      rw [← hΦU y hy hyU] at h1 h2 h3
      refine ⟨h2, by rw [h3, abs_mul, hσ, one_mul, abs_of_nonneg hl0]; exact hlam_lo _ hs, ?_,
        fun _ => ⟨h1, h3⟩, fun hc => absurd hyU hc⟩
      rw [hΦU y hy hyU]
      exact hside _ σ hσ (r / 2) _ hr2.1 hr2.2 (hw.1.trans_le (hlam_lo _ hs)) hlr
        ((hqσ _).2 ((hpos y hy hyU).2 hyU))
    · have heq : Φ y = y := dif_neg fun hc => hyU hc.1
      refine ⟨by rw [heq]; exact hDF y hy, ?_, by rw [heq]; exact hy, fun hc => absurd hc hyU,
        fun _ => heq⟩
      rw [heq]
      have := (hUF y (hDF y hy)).not.1 hyU
      linarith [hw.2, not_lt.1 this]
  have hΦc : ContinuousOn Φ D := by
    have hA : IsClosed {y : N | |t y| ≤ r / 2} := by
      have : {y : N | |t y| ≤ r / 2} = (fun y => g y) ⁻¹' {z | |Complex.arg z| ≤ π * r} := by
        ext y
        simp only [t, mem_ofPred_eq, mem_preimage, abs_div, abs_of_pos Real.two_pi_pos,
          div_le_iff₀ Real.two_pi_pos, show r / 2 * (2 * π) = π * r by ring]
      rw [this]
      exact (isClosed_setOf_abs_arg_le (by nlinarith [Real.pi_pos])).preimage g.continuous
    intro y hy
    by_cases hyU : y ∈ U
    · refine (continuousWithinAt_inter (hUo.mem_nhds hyU)).1 ?_
      have hc : ContinuousOn Φ (D ∩ U) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hlt : ∀ z : ↥(D ∩ U), |σ * lam (σ * t z)| < r := fun z => by
          have hs := (hpos z z.2.1 z.2.2).1
          have hlt : σ * t z < r := by
            refine lt_of_le_of_lt (le_abs_self _) ?_
            rw [abs_mul, hσ, one_mul]
            exact (hUF z (hDF z z.2.1)).1 z.2.2
          rw [abs_mul, hσ, one_mul, abs_of_nonneg (hlam_r _ hs hlt).1]
          exact (hlam_r _ hs hlt).2
        have h1 : Continuous fun z : ↥(D ∩ U) => t z :=
          htc.comp_continuous continuous_subtype_val fun z => z.2.2
        refine (hptc.comp_continuous (f := fun z : ↥(D ∩ U) =>
          ((e ⟨z, z.2.2⟩).1, σ * lam (σ * t z)))
          ((by fun_prop : Continuous fun z : ↥(D ∩ U) => (e ⟨z, z.2.2⟩).1).prodMk
            (continuous_const.mul ((by fun_prop : Continuous lam).comp
              (continuous_const.mul h1))))
          fun z => ⟨mem_univ _, abs_lt.1 (hlt z)⟩).congr fun z => ?_
        exact (hΦU z z.2.1 z.2.2).symm
      exact hc y ⟨hy, hyU⟩
    · have hev : ∀ᶠ z in 𝓝 y, r / 2 < |t z| := by
        refine (hA.isOpen_compl.mem_nhds ?_ : {z | |t z| ≤ r / 2}ᶜ ∈ 𝓝 y) |> fun h =>
          h |> fun h => by filter_upwards [h] with z hz; exact not_le.1 hz
        show ¬ |t y| ≤ r / 2
        have := not_lt.1 ((hUF y (hDF y hy)).not.1 hyU)
        linarith
      refine (continuousWithinAt_id.congr_of_eventuallyEq ?_ (dif_neg fun hc => hyU hc.1))
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with z hz
      exact dif_neg fun hc => absurd hc.2 (not_le.2 hz)
  have hΦi : InjOn Φ D := fun y hy z hz hyz => by
    by_cases hyU : y ∈ U
    · have hzU : z ∈ U := by
        by_contra hzU
        exact hzU (by rw [← (hΦt z hz).2.2.2.2 hzU, ← hyz]; exact ((hΦt y hy).2.2.2.1 hyU).1)
      have h2 := ((hΦt y hy).2.2.2.1 hyU).2
      rw [hyz, ((hΦt z hz).2.2.2.1 hzU).2] at h2
      have hteq : t y = t z := by
        have := hlam_mono.injective (mul_left_cancel₀ (fun h => by simp [h] at hσ) h2)
        exact (mul_left_cancel₀ (fun h => by simp [h] at hσ) this).symm
      have hl : |σ * lam (σ * t y)| < r := by
        have hs := (hpos y hy hyU).1
        have hlt : σ * t y < r := by
          refine lt_of_le_of_lt (le_abs_self _) ?_
          rw [abs_mul, hσ, one_mul]
          exact (hUF y (hDF y hy)).1 hyU
        rw [abs_mul, hσ, one_mul, abs_of_nonneg (hlam_r _ hs hlt).1]
        exact (hlam_r _ hs hlt).2
      have h3 := hyz
      rw [hΦU y hy hyU, hΦU z hz hzU, ← hteq] at h3
      obtain ⟨hu, -, -, h4⟩ := hpt (e ⟨y, hyU⟩).1 _ hl
      obtain ⟨hu', -, -, h5⟩ := hpt (e ⟨z, hzU⟩).1 _ hl
      have h6 : (e ⟨y, hyU⟩).1 = (e ⟨z, hzU⟩).1 := by
        rw [← h4 hu, ← h5 hu']
        exact congrArg (fun p : U => (e p).1) (Subtype.ext h3)
      rw [← hback y hyU (hDF y hy), ← hback z hzU (hDF z hz), h6, hteq]
    · have hzU : z ∉ U := fun hzU => hyU (by
        rw [← (hΦt y hy).2.2.2.2 hyU, hyz]; exact ((hΦt z hz).2.2.2.1 hzU).1)
      rwa [(hΦt y hy).2.2.2.2 hyU, (hΦt z hz).2.2.2.2 hzU] at hyz
  -- the pushed region
  set A := {y : N | f y = 1 ∧ (g y : ℂ).re ≤ Real.cos (2 * π * w)}
  set Z := {y : N | (g y : ℂ).re = Real.cos (2 * π * w)}
  have hA : ∀ y, y ∈ A ↔ f y = 1 ∧ w ≤ |t y| := fun y =>
    and_congr_right fun _ => re_le_cos_iff _ hw.1.le hw2
  have himg : Φ '' D = A ∩ D := by
    refine Subset.antisymm ?_ fun y ⟨hyA, hy⟩ => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hA _).2 ⟨(hΦt y hy).1, (hΦt y hy).2.1⟩, (hΦt y hy).2.2.1⟩
    have hf := hDF y hy
    by_cases hyU : y ∈ U
    · have hs := (hpos y hy hyU).1
      have hlt : σ * t y < r := by
        refine lt_of_le_of_lt (le_abs_self _) ?_
        rw [abs_mul, hσ, one_mul]
        exact (hUF y hf).1 hyU
      have hge : w ≤ σ * t y := by
        rw [← abs_of_nonneg hs, abs_mul, hσ, one_mul]
        exact ((hA y).1 hyA).2
      obtain ⟨s, hs0, hsr, hls⟩ : ∃ s, 0 ≤ s ∧ s < r ∧ lam s = σ * t y := by
        rcases le_or_gt (r / 2) (σ * t y) with h0 | h0
        · exact ⟨_, hs, hlt, hlam_le _ h0⟩
        · refine ⟨(σ * t y - w) / m, div_nonneg (by linarith) hm.1.le, ?_, ?_⟩
          · rw [div_lt_iff₀ hm.1]; nlinarith
          · simp only [lam]
            rw [div_mul_cancel₀ _ hm.1.ne', add_sub_cancel, max_eq_right]
            rw [div_le_iff₀ hm.1]
            nlinarith [mul_lt_mul_of_pos_right h0 (div_pos hw.1 hr2.1)]
      have hl : |σ * s| < r := by rwa [abs_mul, hσ, one_mul, abs_of_nonneg hs0]
      set c := (e ⟨y, hyU⟩).1
      obtain ⟨hu, hu1, hu2, hu3⟩ := hpt c _ hl
      have hmem : pt c (σ * s) ∈ D := by
        rcases hs0.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, hpt0]
          exact ((hpos y hy hyU).2 hyU).1
        · exact hside c σ hσ (r / 2) s hr2.1 hr2.2 h0 hsr ((hqσ c).2 ((hpos y hy hyU).2 hyU))
      refine ⟨pt c (σ * s), hmem, ?_⟩
      rw [hΦU _ hmem hu, hu3 hu, hu2, ← mul_assoc σ σ, hσσ, one_mul, hls, ← mul_assoc, hσσ,
        one_mul, hback y hyU hf]
    · exact ⟨y, hy, (hΦt y hy).2.2.2.2 hyU⟩
  have hpre : IsPreconnected (A ∩ D) := himg ▸ hDp.image Φ hΦc
  have hclosed : IsClosed (A ∩ D) := (himg ▸ hD.image_of_continuousOn hΦc).isClosed
  obtain ⟨z₀, hz₀⟩ : (A ∩ D).Nonempty := himg ▸ (hne.mono sdiff_subset).image Φ
  have hP : connectedComponentIn A z₀ = A ∩ D := by
    refine Subset.antisymm (fun z hz => ?_)
      (hpre.subset_connectedComponentIn hz₀ inter_subset_left)
    have hzA := connectedComponentIn_subset _ _ hz
    refine ⟨hzA, by_contra fun hzD => ?_⟩
    have hmem : ∀ u ∈ A, u ∈ D → u ∈ O := fun u hu huD => (hDO.ge ⟨huD, fun hC => by
      have := ((hA u).1 hu).2
      rw [(ht0 u).2 hC.2, abs_zero] at this
      linarith [hw.1]⟩).1
    obtain ⟨u, hu, huO, huD⟩ := isPreconnected_connectedComponentIn O (A ∩ D)ᶜ hO
      hclosed.isOpen_compl
      (fun u hu => (em (u ∈ A ∩ D)).imp (fun h => hmem u h.1 h.2) id)
      ⟨z₀, mem_connectedComponentIn hz₀.1, hmem z₀ hz₀.1 hz₀.2⟩ ⟨z, hz, fun h => hzD h.2⟩
    have huA := connectedComponentIn_subset _ _ hu
    exact huD ⟨huA, (hDO.le ⟨huO, huA.1⟩).1⟩
  refine ⟨z₀, ?_⟩
  simp only
  have hcut : ∀ y ∈ A ∩ D ∩ Z, y ∈ U ∧ ∀ hu : y ∈ U, ((e ⟨y, hu⟩).1 : N) ∈ K ∧
      pt (e ⟨y, hu⟩).1 (σ * w) = y := fun y hy => by
    have hwy : |t y| = w := (re_eq_cos_iff _ hw.1.le hw2).1 hy.2
    have hf := hDF y hy.1.2
    have hyU : y ∈ U := (hUF y hf).2 (by rw [hwy]; linarith [hw.2])
    refine ⟨hyU, fun hu => ⟨(hpos y hy.1.2 hu).2 hu, ?_⟩⟩
    have : σ * t y = w := by
      rw [← abs_of_nonneg (hpos y hy.1.2 hu).1, abs_mul, hσ, one_mul, hwy]
    rw [← this, ← mul_assoc, hσσ, one_mul, hback y hu hf]
  have hwr : |σ * w| < r := by rw [abs_mul, hσ, one_mul, abs_of_pos hw.1]; linarith [hw.2]
  have hKcut : ∀ c : C, (c : N) ∈ K → pt c (σ * w) ∈ A ∩ D ∩ Z := fun c hc => by
    obtain ⟨h1, h2, h3, -⟩ := hpt c _ hwr
    have habs : |t (pt c (σ * w))| = w := by rw [h3, abs_mul, hσ, one_mul, abs_of_pos hw.1]
    exact ⟨⟨(hA _).2 ⟨h2, habs.ge⟩, hside c σ hσ (r / 2) w hr2.1 hr2.2 hw.1
      (by linarith [hw.2]) ((hqσ c).2 hc)⟩, (re_eq_cos_iff _ hw.1.le hw2).2 habs⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hP]
    exact ⟨_, hKcut ⟨q, hq.2⟩ hq⟩
  · have : CompactSpace D := isCompact_iff_compactSpace.1 hD
    let eD : D ≃ ↥(A ∩ D) := Equiv.ofBijective (fun y => ⟨Φ y, himg.le (mem_image_of_mem Φ y.2)⟩)
      ⟨fun a b hab => Subtype.ext (hΦi a.2 b.2 (congrArg Subtype.val hab)), fun b => by
        obtain ⟨a, ha, hab⟩ := himg.ge b.2
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
    exact ⟨((Continuous.homeoOfEquivCompactToT2 (f := eD)
      ((hΦc.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _)).trans
        (Homeomorph.setCongr hP.symm)).symm⟩
  · refine ⟨(Homeomorph.setCongr (by rw [hP])).trans (Homeomorph.symm
      { toFun := fun c : K => ⟨pt ⟨c, c.2.2⟩ (σ * w), hKcut ⟨c, c.2.2⟩ c.2⟩
        invFun := fun y : ↥(A ∩ D ∩ Z) => ⟨(e ⟨y, (hcut y y.2).1⟩).1, ((hcut y y.2).2 _).1⟩
        left_inv := fun c => by
          refine Subtype.ext ?_
          show ((e ⟨pt ⟨c, c.2.2⟩ (σ * w), _⟩).1 : N) = c
          rw [(hpt ⟨c, c.2.2⟩ _ hwr).2.2.2]
        right_inv := fun y => Subtype.ext ((hcut y y.2).2 _).2
        continuous_toFun := (hptc.comp_continuous
          (by fun_prop : Continuous fun c : K => ((⟨c, c.2.2⟩ : C), σ * w))
          fun c => ⟨mem_univ _, abs_lt.1 hwr⟩).subtype_mk _
        continuous_invFun := by fun_prop })⟩

end Circle
