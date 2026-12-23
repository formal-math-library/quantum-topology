/-
Narrow bands around the ribbons of a diagram.
-/
import Canon.Lemmas.RibbonGraph.Bands.Basic

/-!
# Narrow bands

To draw a ribbon as a band it is enough to draw a surface around its core: close to the core it is
embedded, and it meets the coupons and the other ribbons only as the core does.

## Main definitions

* `RibbonGraphB.IsWideEnd κ b e top`: a surface leaves a square across a base, tangent to it.
* `RibbonGraphB.Diagram.IsWideBand D r b`: the surface `b` contains a band of the ribbon `r`.
* `RibbonGraphB.Diagram.narrow δ`: the map of the plane that makes bands narrower.

## Main results

* `RibbonGraphB.Diagram.exists_isBands_of_isWideBand`: wide bands become bands when they are made
  narrower.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The surface `b` leaves the square `κ` by its end `e`: this end runs along the line of the base
`top`, through a point of the base, and the surface leaves the square across the base and is tangent
to it. -/
def IsWideEnd (κ b : ℝ × ℝ → ℝ × ℝ × ℝ) (e top : Bool) : Prop :=
  ∃ (x : ℝ → ℝ) (w : ℝ → ℝ × ℝ), ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ w ∧ x 0 ∈ Ioo (0 : ℝ) 1 ∧
    0 < outward top * (w 0).2 ∧ ∀ s, b (level e, s) = κ (x s, level top) ∧
      -outward e • fderiv ℝ b (level e, s) (1, 0) = fderiv ℝ κ (x s, level top) (w s)

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- The surface `b` contains a band of the ribbon `r`, a neighbourhood of its line `ℝ × {0}`: it has
the properties of a band that concern points close to the core. -/
structure IsWideBand (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (r : Fin D.graph.ribbons) (b : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ b
  core (t : ℝ) : b (t, 0) = D.strand r t
  front (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < det3 (fderiv ℝ b (t, 0) (1, 0)) (fderiv ℝ b (t, 0) (0, 1)) (D.framing r t)
  periodic (hr : D.graph.annular r = true) (s : ℝ) : Periodic (fun t => b (t, s)) 1
  attached (e : Bool) (c : Fin D.graph.coupons) (top : Bool) (h : (r, e) ∈ D.graph.legs c top) :
    IsWideEnd (D.plaque c) b e top

variable {r : Fin D.graph.ribbons} {b : ℝ × ℝ → ℝ × ℝ × ℝ}

theorem IsWideBand.injective_fderiv (h : D.IsWideBand r b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Injective (fderiv ℝ b (t, 0)) :=
  injective_of_det3_ne_zero (h.front t ht).ne'

/-- Near its end a wide band meets the coupon in the base only. -/
theorem IsWideBand.eventually_meets (h : D.IsWideBand r b) {e top : Bool} {c : Fin D.graph.coupons}
    (hl : (r, e) ∈ D.graph.legs c top) : ∀ᶠ q in 𝓝 (level e, (0 : ℝ)), q.1 ∈ Icc (0 : ℝ) 1 →
      ∀ q' ∈ unitSquare, b q = D.plaque c q' → q.1 = level e ∧ q'.2 = level top := by
  obtain ⟨x, w, hx, hw, hx0, hw0, hb⟩ := h.attached e c top hl
  have hκ := D.plaque_contDiff c
  have ht : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have hA := hκ.comp (contDiff_baseStrip hx hw e top)
  have hbA (s) : b (level e, s) = D.plaque c (baseStrip x w e top (level e, s)) :=
    (hb s).1.trans (congrArg _ (baseStrip_level _ _ _ _ _)).symm
  have hder := fderiv_eq_of_eq_on_line h.contDiff hA hbA
    (fderiv_comp_baseStrip_fst hκ hx hw (hb 0).2).symm
  obtain ⟨k, hk, hkA, hkb⟩ := exists_chart_seam h.contDiff hA hbA hder (h.injective_fderiv ht)
  have h1 := eventually_mem_plaque_iff hκ.continuous
    (fun q hq q' hq' hqq => (D.plaque_injective _ _ q q' hq hq' hqq).2) hx hw hx0
    (deriv_ne_zero_of_fderiv_eq hκ hx hw (h.injective_fderiv ht) hder) hw0 k hk hkA
  have h2 : Tendsto (fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ)) (𝓝 (level e, 0))
      (𝓝 (level e, 0, 0)) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ)).tendsto _
  have h3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (level e, (0 : ℝ)), x q.2 ∈ Ioo (0 : ℝ) 1 :=
    (hx.continuous.comp continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds hx0)
  filter_upwards [h2.eventually h1, h3] with q h1 h3 hq q' hq' hqq
  have h4 : outward e * (q.1 - level e) ≤ 0 := by
    cases e
    · simpa [outward, level] using hq.1
    · simpa [outward, level] using hq.2
  have h5 := (h1.1 ((hkb q h4).trans hqq ▸ mem_image_of_mem _ hq')).2
  have h6 : q.1 = level e := by
    have h7 := h4.antisymm h5
    have h8 : outward e ≠ 0 := by cases e <;> simp [outward]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left h8)
  refine ⟨h6, ?_⟩
  have h7 : b q = D.plaque c (x q.2, level top) := by
    have := (hb q.2).1
    rwa [← h6] at this
  exact congrArg Prod.snd (D.plaque_injective c c q' _ hq'
    ⟨Ioo_subset_Icc_self h3, by cases top <;> simp [level]⟩ (hqq.symm.trans h7)).2

theorem IsWideBand.exists_injOn (h : D.IsWideBand r b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 (t, (0 : ℝ)), InjOn b U := by
  obtain ⟨c, hc, hcb⟩ := exists_chart_thicken (h.contDiff.contDiffAt.hasStrictFDerivAt (by simp))
    (h.injective_fderiv ht) (contDiff_chartNormal h.contDiff) rfl
  have h1 : Continuous fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ) := by fun_prop
  refine ⟨_, h1.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hc),
    fun q hq q' hq' hqq => ?_⟩
  have h2 (q : ℝ × ℝ) : c (q.1, q.2, 0) = b q := by
    rw [hcb]
    simp [thicken]
  have h3 : (q.1, q.2, (0 : ℝ)) = (q'.1, q'.2, 0) :=
    c.injOn hq hq' ((h2 q).trans (hqq.trans (h2 q').symm))
  exact Prod.ext (Prod.mk.inj h3).1 (Prod.mk.inj (Prod.mk.inj h3).2).1

/-- The map of the plane that makes bands narrower. -/
def narrow (δ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, δ * q.2)

/-- Narrow bands are close to their cores. -/
theorem tendsto_narrow {X : Type*} [TopologicalSpace X] {f : X → ℝ × ℝ} (hf : Continuous f)
    (y : X) : Tendsto (fun z : ℝ × X => narrow z.1 (f z.2)) (𝓝 (0, y)) (𝓝 ((f y).1, 0)) := by
  have h : Continuous fun z : ℝ × X => narrow z.1 (f z.2) := by
    unfold narrow
    fun_prop
  simpa [narrow] using h.tendsto (0, y)

/-- The derivative of a band that is made narrower. -/
theorem fderiv_comp_narrow {b : ℝ × ℝ → ℝ × ℝ × ℝ} (hb : ContDiff ℝ ∞ b) (δ : ℝ) (q v : ℝ × ℝ) :
    fderiv ℝ (fun q => b (narrow δ q)) q v = fderiv ℝ b (narrow δ q) (narrow δ v) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (δ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact congrArg (fun L => L v)
    ((hb.differentiable (by simp) (L q)).hasFDerivAt.comp q L.hasFDerivAt).fderiv

/-- Two narrow bands meet only as their cores do. -/
theorem eventually_injective {b b' : ℝ × ℝ → ℝ × ℝ × ℝ} {r r' : Fin D.graph.ribbons}
    (h : D.IsWideBand r b) (h' : D.IsWideBand r' b') (hb : r = r' → b = b') :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ bandSquare ×ˢ bandSquare, b (narrow δ y.1) = b' (narrow δ y.2) →
      r = r' ∧ (y.1.1 = y.2.1 ∨ D.graph.annular r = true ∧ |y.1.1 - y.2.1| = 1) ∧
        δ * y.1.2 = δ * y.2.2 := by
  refine (isCompact_bandSquare.prod
    isCompact_bandSquare).eventually_forall_of_forall_eventually fun y hy => ?_
  have h1 := tendsto_narrow (continuous_fst (X := ℝ × ℝ) (Y := ℝ × ℝ)) y
  have h2 := tendsto_narrow (continuous_snd (X := ℝ × ℝ) (Y := ℝ × ℝ)) y
  by_cases hst : D.strand r y.1.1 = D.strand r' y.2.1
  · obtain ⟨rfl, hk⟩ := D.strand_injective r r' _ _ hy.1.1 hy.2.1 hst
    obtain rfl := hb rfl
    obtain ⟨k, hk1, hk2, hk3⟩ : ∃ k, y.1.1 - k = y.2.1 ∧ (∀ t s, b (t - k, s) = b (t, s)) ∧
        (k = 0 ∨ D.graph.annular r = true ∧ |k| = 1) := by
      rcases hk with hk | ⟨hr, hk⟩
      · exact ⟨0, by rw [hk, sub_zero], fun t s => by rw [sub_zero], .inl rfl⟩
      · refine ⟨_, sub_sub_cancel _ _, fun t s => ?_, .inr ⟨hr, hk⟩⟩
        rcases (abs_eq one_pos.le).1 hk with hk | hk
        · rw [hk]
          exact (h.periodic hr s).sub_eq t
        · rw [hk, sub_neg_eq_add]
          exact h.periodic hr s t
    obtain ⟨U, hU, hinj⟩ := h.exists_injOn hy.2.1
    have h3 : Tendsto (fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ =>
        ((narrow z.1 z.2.1).1 - k, (narrow z.1 z.2.1).2)) (𝓝 (0, y)) (𝓝 (y.2.1, 0)) := by
      rw [← hk1]
      exact ((continuous_fst.tendsto _).comp h1 |>.sub_const k).prodMk_nhds
        ((continuous_snd.tendsto _).comp h1)
    filter_upwards [h3.eventually hU, h2.eventually hU] with z hz1 hz2 hzz
    have h4 := hinj hz1 hz2 ((hk2 _ _).trans hzz)
    have h5 : z.2.1.1 - k = z.2.2.1 := congrArg Prod.fst h4
    refine ⟨rfl, hk3.imp (fun h0 => ?_) fun h0 => ⟨h0.1, ?_⟩, congrArg Prod.snd h4⟩
    · rw [← h5, h0, sub_zero]
    · rw [← h5, sub_sub_cancel, h0.2]
  · rw [← h.core, ← h'.core] at hst
    filter_upwards [(((h.contDiff.continuous.tendsto _).comp h1).prodMk_nhds
      ((h'.contDiff.continuous.tendsto _).comp h2)).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hst)] with z hz hzz
    exact (hz hzz).elim

/-- A narrow band meets a coupon only where it is attached. -/
theorem eventually_meets {b : ℝ × ℝ → ℝ × ℝ × ℝ} {r : Fin D.graph.ribbons}
    (h : D.IsWideBand r b) (c : Fin D.graph.coupons) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ y ∈ bandSquare ×ˢ unitSquare, y ∈ bandSquare ×ˢ unitSquare →
      b (narrow δ y.1) = D.plaque c y.2 →
        ∃ e top, (r, e) ∈ D.graph.legs c top ∧ y.1.1 = level e ∧ y.2.2 = level top := by
  refine (isCompact_bandSquare.prod
    (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually fun y hy => ?_
  have h1 := tendsto_narrow (continuous_fst (X := ℝ × ℝ) (Y := ℝ × ℝ)) y
  by_cases hst : D.strand r y.1.1 = D.plaque c y.2
  · obtain ⟨e, top, hl, he, -⟩ := D.strand_plaque r c _ _ hy.1.1 hy.2 hst
    rw [he] at h1
    filter_upwards [h1.eventually (h.eventually_meets hl)] with z hz hzK hzz
    exact ⟨e, top, hl, hz hzK.1.1 _ hzK.2 hzz⟩
  · rw [← h.core] at hst
    have h2 : Tendsto (fun z : ℝ × (ℝ × ℝ) × ℝ × ℝ => D.plaque c z.2.2) (𝓝 (0, y))
        (𝓝 (D.plaque c y.2)) :=
      ((D.plaque_contDiff c).continuous.comp (continuous_snd.comp continuous_snd)).tendsto (0, y)
    filter_upwards [(((h.contDiff.continuous.tendsto _).comp h1).prodMk_nhds h2).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hst)] with z hz _ hzz
    exact (hz hzz).elim

/-- Narrow bands are immersed. -/
theorem IsWideBand.eventually_injective_fderiv (h : D.IsWideBand r b) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ bandSquare, Injective (fderiv ℝ b (narrow δ q)) := by
  refine isCompact_bandSquare.eventually_forall_of_forall_eventually fun q hq => ?_
  have h1 : Continuous fun p => det3 (fderiv ℝ b p (1, 0)) (fderiv ℝ b p (0, 1))
      (D.framing r q.1) := by
    have h2 := h.contDiff.continuous_fderiv (by simp)
    have h3 := h2.clm_apply (continuous_const (y := ((1 : ℝ), (0 : ℝ))))
    have h4 := h2.clm_apply (continuous_const (y := ((0 : ℝ), (1 : ℝ))))
    unfold det3
    fun_prop
  exact (((h1.tendsto _).comp (tendsto_narrow continuous_id q)).eventually
    (lt_mem_nhds (h.front q.1 hq.1))).mono fun z hz => injective_of_det3_ne_zero hz.ne'

/-- Narrow bands lie in a given neighbourhood of the diagram. -/
theorem IsWideBand.eventually_mem (h : D.IsWideBand r b) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hD : D.support ⊆ N) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q ∈ bandSquare, b (narrow δ q) ∈ N := by
  refine isCompact_bandSquare.eventually_forall_of_forall_eventually fun q hq => ?_
  refine ((h.contDiff.continuous.tendsto _).comp (tendsto_narrow continuous_id q)).eventually
    (hN.mem_nhds ?_)
  rw [h.core]
  exact hD (.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hq.1⟩))

/-- Where a narrow band is attached to a coupon, its end is an arc of the base. -/
theorem IsWideBand.eventually_attached (h : D.IsWideBand r b) {e top : Bool}
    {c : Fin D.graph.coupons} (hl : (r, e) ∈ D.graph.legs c top) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ (x : ℝ → ℝ) (w : ℝ → ℝ × ℝ),
      ContDiff ℝ ∞ x ∧ ContDiff ℝ ∞ w ∧ ∀ s ∈ Icc (-1 : ℝ) 1, x s ∈ Ioo (0 : ℝ) 1 ∧
        b (narrow δ (level e, s)) = D.plaque c (x s, level top) ∧ 0 < outward top * (w s).2 ∧
        -outward e • fderiv ℝ b (narrow δ (level e, s)) (1, 0) =
          fderiv ℝ (D.plaque c) (x s, level top) (w s) := by
  obtain ⟨x, w, hx, hw, hx0, hw0, hb⟩ := h.attached e c top hl
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      x (δ * s) ∈ Ioo (0 : ℝ) 1 ∧ 0 < outward top * (w (δ * s)).2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h2 : Tendsto (fun z : ℝ × ℝ => z.1 * z.2) (𝓝 (0, s)) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).tendsto ((0 : ℝ), s)
    have h3 : Continuous fun s => outward top * (w s).2 := by fun_prop
    exact (((hx.continuous.tendsto 0).comp h2).eventually (isOpen_Ioo.mem_nhds hx0)).and
      (((h3.tendsto 0).comp h2).eventually (lt_mem_nhds hw0))
  filter_upwards [h1] with δ hδ
  exact ⟨fun s => x (δ * s), fun s => w (δ * s), hx.comp (contDiff_const.mul contDiff_id),
    hw.comp (contDiff_const.mul contDiff_id), fun s hs =>
      ⟨(hδ s hs).1, (hb (δ * s)).1, (hδ s hs).2, (hb (δ * s)).2⟩⟩

/-- **Wide bands become bands when they are made narrower**, in every neighbourhood of the
diagram. -/
theorem exists_isBands_of_isWideBand {b : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : ∀ r, D.IsWideBand r (b r)) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hD : D.support ⊆ N) :
    ∃ β, D.IsBands β ∧ D.ribbonSurface β ⊆ N := by
  have h1 := eventually_all.2 fun r => (h r).eventually_injective_fderiv
  have h2 := eventually_all.2 fun r => (h r).eventually_mem hN hD
  have h3 := eventually_all.2 fun r => eventually_all.2 fun r' =>
    eventually_injective (h r) (h r') (congrArg b)
  have h4 := eventually_all.2 fun r => eventually_all.2 fun c => eventually_meets (h r) c
  have h5 := eventually_all.2 fun r => eventually_all.2 fun e => eventually_all.2 fun c =>
    eventually_all.2 fun top => eventually_all.2 fun hl => (h r).eventually_attached (e := e)
      (c := c) (top := top) hl
  obtain ⟨δ, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hδ⟩ := ((((((h1.and h2).and h3).and h4).and h5).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hδ' : (0 : ℝ) < δ := hδ
  have hder (r q v) := fderiv_comp_narrow (h r).contDiff δ q v
  have hnar₀ (t : ℝ) : narrow δ (t, 0) = (t, 0) := Prod.ext rfl (mul_zero δ)
  have hnar₂ : narrow δ (0, 1) = δ • (0, 1) := Prod.ext (mul_zero δ).symm rfl
  refine ⟨fun r q => b r (narrow δ q), ⟨fun r => ?_, fun r q hq => ?_, fun r hr s => ?_,
    fun r t ht => ?_, fun r t ht => ?_, fun r r' q q' hq hq' hqq => ?_,
    fun r c q q' hq hq' => h4 r c (q, q') ⟨hq, hq'⟩ ⟨hq, hq'⟩, fun r e c top hl => ?_⟩, ?_⟩
  · exact (h r).contDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h6 := h1 r q hq (((hder r q v).symm.trans hv).trans (map_zero _).symm)
    obtain ⟨h7, h8⟩ := Prod.mk_eq_zero.1 h6
    exact Prod.ext h7 ((mul_eq_zero.1 h8).resolve_left hδ'.ne')
  · exact (h r).periodic hr (δ * s)
  · rw [hnar₀, (h r).core]
  · rw [hder, hder, hnar₀, hnar₀, hnar₂, map_smul]
    have h7 := (det3Mid (fderiv ℝ (b r) (t, 0) (1, 0)) (D.framing r t)).map_smul δ
      (fderiv ℝ (b r) (t, 0) (0, 1))
    simp only [det3Mid_apply, smul_eq_mul] at h7
    rw [h7]
    exact mul_pos hδ' ((h r).front t ht)
  · obtain ⟨h6, h7, h8⟩ := h3 r r' (q, q') ⟨hq, hq'⟩ hqq
    have h9 := mul_left_cancel₀ hδ'.ne' h8
    exact ⟨h6, h7.imp (fun h0 => Prod.ext h0 h9) fun h0 => ⟨h0.1, h0.2, h9⟩⟩
  · obtain ⟨x, w, hx, hw, h6⟩ := h5 r e c top hl
    refine ⟨x, w, hx, hw, fun s hs => ?_⟩
    rw [hder, hnar₀]
    exact h6 s hs
  · exact union_subset (subset_union_right.trans hD)
      (iUnion_subset fun r => image_subset_iff.2 fun q hq => h2 r q hq)

end Diagram

end RibbonGraphB
