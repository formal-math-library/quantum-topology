/-
Two coupons bent away from the ribbon that joins them.
-/
import Canon.Lemmas.RibbonGraph.Dumbbell
import Canon.Lemmas.RibbonGraph.SmoothJointsImage
import Canon.RibbonGraph.Deformation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Two bent coupons joined by a ribbon

In `RibbonGraphB.Diagram.dumbbellSlide` the two coupons of the dumbbell are moved sideways by `δ`
and bent, and the ribbon stays. So the ribbon is attached at the parameter `1 / 2 - 2 δ` of the two
bases, and it is tangent to the coupons there, with another curvature.

* `RibbonGraphB.Diagram.isDeformationStep_dumbbellSlide`: the dumbbell deforms into the slid dumbbell
  through ribbon diagrams.
* `RibbonGraphB.Diagram.hasSmoothJoints_dumbbell`: the ribbon of the dumbbell continues its coupons
  smoothly.
* `RibbonGraphB.Diagram.not_hasSmoothJoints_dumbbellSlide`: the ribbon of the slid dumbbell does
  not.
-/

open CategoryTheory MonoidalCategory Set Filter FurtherNotions.SmoothJoints
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- Two functions that agree on one side of a point have the same derivatives there. -/
theorem iteratedDeriv_eq_of_eventuallyEq_within {f g : ℝ → ℝ} {n : ℕ} {s : Set ℝ} {x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : f =ᶠ[𝓝[s] x] g) : iteratedDeriv n f x = iteratedDeriv n g x := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs hf hx,
    ← iteratedDerivWithin_eq_iteratedDeriv hs hg hx,
    h.iteratedDerivWithin_eq (h.self_of_nhdsWithin hx)]

/-- Let `f`, two times continuously differentiable at zero, vanish after zero, and be a nonzero
multiple of the square of `g` before zero, where `g` has a zero. Then the derivative of `g` vanishes
there. -/
theorem deriv_eq_zero_of_eventually_sq {f g : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = 0)
    (h1 : ∀ᶠ t in 𝓝[≤] 0, f t = a * g t ^ 2) (h2 : ∀ᶠ t in 𝓝[≥] 0, f t = 0) : deriv g 0 = 0 := by
  have e1 := iteratedDeriv_eq_of_eventuallyEq_within (n := 2) (uniqueDiffOn_Iic 0) self_mem_Iic hf
    (contDiffAt_const.mul (hg.pow 2)) h1
  have e2 := iteratedDeriv_eq_of_eventuallyEq_within (n := 2) (uniqueDiffOn_Ici 0) self_mem_Ici hf
    (contDiffAt_const (c := (0 : ℝ))) h2
  have hg1 : deriv (fun t => a * g t ^ 2) =ᶠ[𝓝 0] fun t => a * (2 * g t * deriv g t) := by
    filter_upwards [hg.eventually (by simp)] with t ht
    simpa using ((ht.differentiableAt (by simp)).hasDerivAt.fun_pow 2).const_mul a |>.deriv
  have hg2 : DifferentiableAt ℝ (deriv g) 0 :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const 1)
  have hg3 := hg.differentiableAt (by simp)
  rw [e1, iteratedDeriv_succ, iteratedDeriv_one, hg1.deriv_eq,
    (((hg3.hasDerivAt.const_mul 2).fun_mul hg2.hasDerivAt).const_mul a).deriv, h0] at e2
  simpa [ha, iteratedDeriv_const] using e2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The squares of the two coupons of the dumbbell, moved sideways by `δ` and bent: they are
tangent to the plane of first coordinate `1 / 2` along the base at which the ribbon is
attached. -/
def slidePlaque (δ : ℝ) (c : Fin 2) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + δ * (q.2 - if c = 0 then 1 else 0) ^ 2, 1 / 4 + δ + 1 / 2 * q.1,
    (if c = 0 then 1 / 6 else 2 / 3) + 1 / 6 * q.2)

theorem fderiv_slidePlaque (δ : ℝ) (c : Fin 2) (q u : ℝ × ℝ) :
    fderiv ℝ (slidePlaque δ c) q u =
      (2 * δ * (q.2 - if c = 0 then 1 else 0) * u.2, 1 / 2 * u.1, 1 / 6 * u.2) := by
  set b : ℝ := if c = 0 then 1 else 0
  have h := (((((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const b).pow 2).const_mul δ).const_add
    (1 / 2)).prodMk (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (1 / 2)).const_add
    (1 / 4 + δ) |>.prodMk (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul (1 / 6)).const_add
    (if c = 0 then (1 / 6 : ℝ) else 2 / 3)))
  rw [show fderiv ℝ (slidePlaque δ c) q = _ from h.fderiv]
  simp
  ring

/-- At the base at which the ribbon is attached, the bent square looks like a flat one. -/
theorem isLegAt_slidePlaque {δ : ℝ} {c : Fin 2} {e top : Bool} {x : ℝ}
    (hc : level top = if c = 0 then 1 else 0)
    (h : IsLegAt Diagram.dumbbellStrand (fun _ => (1, 0, 0))
      (flatPlaque (1 / 2, 1 / 4 + δ, if c = 0 then 1 / 6 else 2 / 3) (1 / 2) (1 / 6)) e top x) :
    IsLegAt Diagram.dumbbellStrand (fun _ => (1, 0, 0)) (slidePlaque δ c) e top x := by
  simp only [IsLegAt, fderiv_flatPlaque, fderiv_slidePlaque, flatPlaque, slidePlaque, ← hc,
    sub_self, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero] at h ⊢
  exact h

namespace Diagram

variable {A B : Boundary C}

/-- The dumbbell with its two coupons moved sideways by `δ` and bent, and its ribbon in place. -/
def dumbbellSlide (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) (δ : ℝ) (hδ : |δ| ≤ 1 / 6) : Diagram A B where
  graph := dumbbellGraph ε
  colouring := col
  strand := fun _ => dumbbellStrand
  framing := fun _ _ => (1, 0, 0)
  plaque := slidePlaque δ
  boundary_covered := by
    intro top a ha
    cases top <;> simp [hA, hB] at ha
  plaque_upward := by
    intro c q _
    rw [fderiv_slidePlaque]
    norm_num
  strand_contDiff := fun _ => contDiff_vsegment _ _ _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => by
    unfold slidePlaque
    fun_prop
  framing_independent := (dumbbell hA hB ε col).framing_independent
  plaque_immersion := fun c q _ u u' h => by
    rw [fderiv_slidePlaque, fderiv_slidePlaque] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by linarith [h.2.1]) (by linarith [h.2.2])
  annular_periodic := (dumbbell hA hB ε col).annular_periodic
  strand_injective := (dumbbell hA hB ε col).strand_injective
  plaque_injective := by
    intro c c' q q' hq hq' h
    simp only [slidePlaque, Prod.mk.injEq] at h
    refine (dumbbell hA hB ε col).plaque_injective c c' q q' hq hq' ?_
    show dumbbellPlaque c q = dumbbellPlaque c' q'
    rw [dumbbellPlaque_apply, dumbbellPlaque_apply, show q.1 = q'.1 by linarith [h.2.1], h.2.2]
  strand_plaque := by
    intro r c s q hs hq h
    have h' : dumbbellStrand s = slidePlaque δ c q := h
    simp only [dumbbellStrand_apply, slidePlaque, Prod.mk.injEq] at h'
    have he : dumbbellStrand s = dumbbellPlaque c (1 / 2, q.2) := by
      rw [dumbbellStrand_apply, dumbbellPlaque_apply, h'.2.2]
      norm_num
    exact (dumbbell hA hB ε col).strand_plaque r c s (1 / 2, q.2) hs
      ⟨⟨by norm_num, by norm_num⟩, hq.2⟩ he
  legs_attached := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hδ
    have hx : ∀ x ∈ [1 / 2 - 2 * δ], x ∈ Ioo (0 : ℝ) 1 := by
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨by linarith, by linarith⟩
    intro c top
    fin_cases c <;> cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    · refine ⟨[1 / 2 - 2 * δ], by simp [List.sortedLT_iff_pairwise], hx, ?_⟩
      show List.Forall₂ _ [((0 : Fin 1), false)] [(1 / 2 - 2 * δ : ℝ)]
      refine List.Forall₂.cons (isLegAt_slidePlaque (by simp [level]) ?_) List.Forall₂.nil
      refine isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) false true _
        (by norm_num) (by simp; ring) (by simp [level]; norm_num)
        (by simp [outward]; norm_num)
    · refine ⟨[1 / 2 - 2 * δ], by simp [List.sortedLT_iff_pairwise], hx, ?_⟩
      show List.Forall₂ _ [((0 : Fin 1), true)] [(1 / 2 - 2 * δ : ℝ)]
      refine List.Forall₂.cons (isLegAt_slidePlaque (by simp [level]) ?_) List.Forall₂.nil
      refine isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) true false _
        (by norm_num) (by simp; ring) (by simp [level]) (by simp [outward]; norm_num)
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
  strand_mem_openCube := (dumbbell hA hB ε col).strand_mem_openCube
  plaque_mem_openCube := by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hδ
    rintro c q ⟨⟨h₃, h₄⟩, h₅, h₆⟩
    have hb : (q.2 - if c = 0 then 1 else 0) ^ 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 (by split_ifs <;> rw [abs_le] <;>
        constructor <;> linarith)⟩
    have hb' := (abs_le.1 ((abs_mul δ _).trans_le (mul_le_of_le_one_right (abs_nonneg δ)
      (abs_le.2 ⟨by linarith [hb.1], hb.2⟩))))
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [slidePlaque] <;> try linarith
    all_goals split_ifs <;> linarith
  free_end := fun b hb => absurd hb (dumbbellGraph_not_isFree ε b)

/-- The dumbbell deforms into the slid dumbbell through ribbon diagrams: slide the coupons and bend
them. -/
theorem isDeformationStep_dumbbellSlide (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) : (dumbbell hA hB ε col).IsDeformationStep
      (dumbbellSlide hA hB ε col (1 / 6) (by norm_num)) := by
  refine ⟨fun _ p => dumbbellStrand p.2, fun _ _ => (1, 0, 0), fun c p => slidePlaque (p.1 / 6) c p.2,
    fun _ => ((contDiff_vsegment _ _ _).comp contDiff_snd).contDiffOn,
    fun _ => contDiff_const.contDiffOn, fun c => ContDiff.contDiffOn ?_,
    fun t ht => ⟨dumbbellSlide hA hB ε col (t / 6)
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), rfl⟩, ?_, rfl⟩
  · simp only [slidePlaque]
    fun_prop
  · have e : dumbbellPlaque = slidePlaque ((0 : ℝ) / 6) := by
      funext c q
      rw [slidePlaque, dumbbellPlaque_apply]
      norm_num
    exact congrArg (fun κ : Fin 2 → ℝ × ℝ → ℝ × ℝ × ℝ => (⟨dumbbellGraph ε, col, fun _ => dumbbellStrand,
      fun _ _ => (1, 0, 0), κ⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C ×
        (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
          (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ))) e

/-- The ribbon of the dumbbell continues the two coupons: a vertical segment leads from every
coupon into the ribbon. -/
theorem hasSmoothJoints_dumbbell (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) : HasSmoothJoints (dumbbell hA hB ε col).figure := by
  rw [HasSmoothJoints, iUnion_range_figure, image_fst_figure_eq]
  change ∀ p ∈ (⋃ c : Fin 2, dumbbellPlaque c '' unitSquare) ∩
    ⋃ _ : Fin 1, dumbbellStrand '' Icc 0 1,
    LeadsInto (⋃ c : Fin 2, dumbbellPlaque c '' unitSquare)
      (⋃ _ : Fin 1, dumbbellStrand '' Icc 0 1) p
  rw [iUnion_const]
  rintro _ ⟨hK, s, hs, rfl⟩
  obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 hK
  have h3 := congrArg (fun z => z.2.2) h
  simp only [dumbbellPlaque_apply, dumbbellStrand_apply] at h3
  have hlead (σ : ℝ) (hσ : σ ≠ 0) (h1 : ∀ᶠ t in 𝓝[≤] 0, ∃ q' ∈ unitSquare,
      dumbbellPlaque c q' = dumbbellStrand (s + σ * t))
      (h2 : ∀ᶠ t in 𝓝[≥] 0, s + σ * t ∈ Icc (0 : ℝ) 1) :
      LeadsInto (⋃ c : Fin 2, dumbbellPlaque c '' unitSquare) (dumbbellStrand '' Icc 0 1)
        (dumbbellStrand s) := by
    have hd : HasDerivAt (fun t : ℝ => dumbbellStrand (s + σ * t))
        ((0 : ℝ), (0 : ℝ), 1 / 3 * σ) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s).const_mul (1 / 3)).const_add
        (1 / 3)
      simpa [dumbbellStrand_apply] using (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk h)
    refine ⟨fun t => dumbbellStrand (s + σ * t), ?_, by simp, ?_, ?_, ?_⟩
    · exact ((contDiff_infty.1 (contDiff_vsegment _ _ _) 2).comp (by fun_prop)).contDiffAt
    · rw [hd.deriv]
      simpa using hσ
    · exact h1.mono fun t ⟨q', hq', e⟩ => mem_iUnion.2 ⟨c, q', hq', e⟩
    · exact h2.mono fun t ht => ⟨_, ht, rfl⟩
  rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl
  · obtain rfl : s = 0 := by
      rw [if_pos rfl] at h3
      linarith [hs.1, hq.2.2]
    refine hlead 1 one_ne_zero ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE (show (-(1 / 2) : ℝ) < 0 by norm_num)] with t ht
      refine ⟨(1 / 2, 1 + 2 * t),
        ⟨⟨by norm_num, by norm_num⟩, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [dumbbellPlaque_apply, dumbbellStrand_apply, if_pos, Prod.mk.injEq, true_and]
      exact ⟨by norm_num, by ring⟩
    · filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 by norm_num)] with t ht
      simpa using ht
  · obtain rfl : s = 1 := by
      rw [if_neg one_ne_zero] at h3
      linarith [hs.2, hq.2.1]
    refine hlead (-1) (by norm_num) ?_ ?_
    · filter_upwards [Icc_mem_nhdsLE (show (-(1 / 2) : ℝ) < 0 by norm_num)] with t ht
      refine ⟨(1 / 2, -2 * t),
        ⟨⟨by norm_num, by norm_num⟩, by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      simp only [dumbbellPlaque_apply, dumbbellStrand_apply, if_neg one_ne_zero, Prod.mk.injEq,
        true_and]
      exact ⟨by norm_num, by ring⟩
    · filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The ribbon of the slid dumbbell does not continue its lower coupon, which is curved where
the ribbon is straight. -/
theorem not_hasSmoothJoints_dumbbellSlide (hA : A.pts = ∅) (hB : B.pts = ∅) (ε : Bool)
    (col : (dumbbellGraph ε).Colouring C) {δ : ℝ} (hδ : |δ| ≤ 1 / 6) (h0 : δ ≠ 0) :
    ¬ HasSmoothJoints (dumbbellSlide hA hB ε col δ hδ).figure := by
  rw [HasSmoothJoints, iUnion_range_figure, image_fst_figure_eq]
  change ¬ ∀ p ∈ (⋃ c : Fin 2, slidePlaque δ c '' unitSquare) ∩
    ⋃ _ : Fin 1, dumbbellStrand '' Icc 0 1,
    LeadsInto (⋃ c : Fin 2, slidePlaque δ c '' unitSquare)
      (⋃ _ : Fin 1, dumbbellStrand '' Icc 0 1) p
  rw [iUnion_const]
  intro h
  obtain ⟨h₁, h₂⟩ := abs_le.1 hδ
  have hj : dumbbellStrand 0 = slidePlaque δ 0 (1 / 2 - 2 * δ, 1) := by
    simp only [dumbbellStrand_apply, slidePlaque, if_pos]
    ring_nf
  obtain ⟨γ, hγ, hp, hd, hK, hR⟩ := h (dumbbellStrand 0) ⟨mem_iUnion.2 ⟨0, _,
    ⟨⟨by linarith, by linarith⟩, by norm_num, le_rfl⟩, hj.symm⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [dumbbellStrand_apply] at hp
  have hx : ∀ᶠ t in 𝓝[≥] 0, (γ t).1 = 1 / 2 ∧ (γ t).2.1 = 1 / 2 := by
    filter_upwards [hR] with t ht
    obtain ⟨s, -, e⟩ := ht
    rw [← e, dumbbellStrand_apply]
    exact ⟨rfl, rfl⟩
  have hlow : ∀ᶠ t in 𝓝[≤] 0, (γ t).2.2 < 1 / 2 :=
    nhdsWithin_le_nhds ((hγ.continuousAt.snd.snd).eventually_lt continuousAt_const
      (by rw [hp]; norm_num))
  have hsq : ∀ᶠ t in 𝓝[≤] 0, (γ t).1 - 1 / 2 = 36 * δ * ((γ t).2.2 - 1 / 3) ^ 2 := by
    filter_upwards [hK, hlow] with t ht hlt
    obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 ht
    rw [← e, slidePlaque] at hlt ⊢
    rcases Fin.exists_fin_two.1 ⟨c, rfl⟩ with rfl | rfl
    · simp only [if_pos]
      ring
    · simp only [if_neg one_ne_zero] at hlt
      linarith [hq.2.1]
  have hc : HasDerivAt γ (deriv γ 0) 0 := (hγ.differentiableAt (by simp)).hasDerivAt
  have h1 := iteratedDeriv_eq_of_eventuallyEq_within (n := 1) (uniqueDiffOn_Ici 0) self_mem_Ici
    (hγ.fst.of_le one_le_two) contDiffAt_const (hx.mono fun t ht => ht.1)
  have h2 := iteratedDeriv_eq_of_eventuallyEq_within (n := 1) (uniqueDiffOn_Ici 0) self_mem_Ici
    (hγ.snd.fst.of_le one_le_two) contDiffAt_const (hx.mono fun t ht => ht.2)
  have h3 := deriv_eq_zero_of_eventually_sq (mul_ne_zero (by norm_num) h0)
    (hγ.fst.sub contDiffAt_const) (hγ.snd.snd.sub contDiffAt_const) (by simp [hp]) hsq
    (hx.mono fun t ht => by simp [ht.1])
  rw [iteratedDeriv_one, iteratedDeriv_one, deriv_const] at h1 h2
  rw [deriv_sub_const] at h3
  have e1 := hc.hasFDerivAt.fst.hasDerivAt.deriv
  have e2 := hc.hasFDerivAt.snd.fst.hasDerivAt.deriv
  have e3 := hc.hasFDerivAt.snd.snd.hasDerivAt.deriv
  refine hd (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simpa using e1.symm.trans h1
  · simpa using e2.symm.trans h2
  · simpa using e3.symm.trans h3

end Diagram

end RibbonGraphB

end
