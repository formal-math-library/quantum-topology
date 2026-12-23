/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerCusp
import Canon.Lemmas.Surface.IdealRealization.CuspPlaneCoordinates
import Canon.Skein.MullerBasis

/-!
# A topological corner chart lies deep in one cusp

The corner charts of Müller's basis (`Skein.IsCornerChart`) are only continuous and may reverse
the orientation.  In a glued space of ideal triangles such a chart still sends the points near
the origin into the half-disc of one cusp on the boundary, as deep as we wish, and its two
boundary rays to the two sides of the centre of this cusp.

## Main statements

* `Surface.IdealRealization.exists_cusp_of_isCornerChart`: the cusp of a corner chart.
* `Surface.IdealRealization.base_eq_of_eventually_mem`: charts at one puncture have one cusp.
-/

open scoped Manifold Topology ContDiff
open Set Metric

noncomputable section

namespace Surface.IdealRealization

open Skein Skein.PuncturedHalfPlane Skein.HalfPlaneBoundary

universe u v

variable {ι : Type u} [Finite ι] [Nonempty ι] {E : Type v} {side : ι → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {ψ : EuclideanHalfSpace 2 → IdealRealization side}

omit [Nonempty ι] in
/-- A corner chart sends the points near the origin near the vertices of the triangles. -/
theorem exists_pos_forall_cuspRadius_lt_of_isCornerChart (hψ : IsCornerChart (𝓡∂ 2) ψ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 3 ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
      cuspRadius side (ψ x) < ρ := by
  have hT2 : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hK := (hψ.2.1.isCompact_preimage (isCompact_le_cuspRadius (side := side) hρ)).image
    continuous_subtype_val
  set P := Subtype.val '' ((standardHalfDisc \ {0}).domRestrict ψ ⁻¹'
    {z : IdealRealization side | ρ ≤ cuspRadius side z})
  have h0 : (0 : EuclideanHalfSpace 2) ∈ Pᶜ := by
    rintro ⟨y, -, hy⟩
    exact y.2.2 hy
  obtain ⟨U, hU, hUP⟩ := isOpen_induced_iff.1 hK.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU (0 : EuclideanHalfSpace 2).val (by
    show (0 : EuclideanHalfSpace 2) ∈ Subtype.val ⁻¹' U
    rwa [hUP])
  refine ⟨min (ε / 2) 3, lt_min (half_pos hε) three_pos, min_le_right _ _, fun x hx hx0 hx1 => ?_⟩
  by_contra hcon
  have hxD : x ∈ standardHalfDisc \ {0} := by
    refine ⟨fun k => ?_, hx⟩
    fin_cases k
    · change |x.1 0| ≤ 3
      rw [abs_of_nonneg x.2]
      exact (hx0.trans_le (min_le_right _ _)).le
    · exact (hx1.trans_le (min_le_right _ _)).le
  have hxU : x ∈ Subtype.val ⁻¹' U := hball ?_
  · rw [hUP] at hxU
    exact hxU ⟨⟨x, hxD⟩, not_lt.1 hcon, rfl⟩
  rw [mem_ball, show (0 : EuclideanHalfSpace 2).val = 0 from rfl, dist_zero_right,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have e0 : x.1 0 < ε / 2 := hx0.trans_le (min_le_left _ _)
  have e1 : |x.1 1| < ε / 2 := hx1.trans_le (min_le_left _ _)
  rw [Real.sqrt_lt (by positivity) hε.le]
  nlinarith [x.2, abs_lt.1 e1, abs_nonneg (x.1 1)]

/-- **A topological corner chart lies deep in one cusp on the boundary.**  Near the origin it
takes values in the half-disc of the cusp, as close to the centre as we wish; one of its
boundary rays goes below the centre and the other one above it. -/
theorem exists_cusp_of_isCornerChart (hψ : IsCornerChart (𝓡∂ 2) ψ) :
    ∃ (f : ι) (i : Fin 3) (σ : ℝ),
      CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners ι) (Sum.inl f, i) ∧
      (σ = 1 ∨ σ = -1) ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 3 ∧ ∀ x : EuclideanHalfSpace 2,
        x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
          ψ x ∈ cuspDomain side ∧
          ‖bCuspMapC hs.out (ψ x) - bCuspCentre hs.out (Sum.inl f, i)‖ < ρ ∧
          (x.1 0 = 0 → 0 < σ * x.1 1 *
            ((bCuspMapC hs.out (ψ x)).im - (bCuspCentre hs.out (Sum.inl f, i)).im)) := by
  have hT2 : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨δ₀, hδ₀, hδ₃, hdom⟩ := exists_pos_forall_cuspRadius_lt_of_isCornerChart hψ
    (ρ := 1 / 4) (by norm_num)
  set D : Set (EuclideanHalfSpace 2) := {x | x ≠ 0 ∧ x.1 0 < δ₀ ∧ |x.1 1| < δ₀} with hD
  have hdom' : ∀ x ∈ D, ψ x ∈ cuspDomain side := fun x hx => hdom x hx.1 hx.2.1 hx.2.2
  have hDopen : IsOpen D := by
    have h1 : D = {(0 : EuclideanHalfSpace 2)}ᶜ ∩
        ({x | x.1 0 < δ₀} ∩ {x | |x.1 1| < δ₀}) := rfl
    rw [h1]
    exact isOpen_compl_singleton.inter
      ((isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
        continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        continuous_subtype_val).abs continuous_const))
  set F := fun x => bCuspMapC hs.out (ψ x) with hF
  have hcont : ContinuousOn F D := fun x hx =>
    (ContinuousAt.comp (f := ψ) (continuousAt_bCuspMapC (hdom' x hx))
      ((hψ.1 x hx.1).continuousAt (isOpen_compl_singleton.mem_nhds hx.1))).continuousWithinAt
  have hbpt : ∀ s : ℝ, s ≠ 0 → bpt s ≠ 0 := fun s hs =>
    ne_zero_of_val (Or.inr (by rwa [bpt_val_one]))
  have hbD : ∀ s : ℝ, s ≠ 0 → |s| < δ₀ → bpt s ∈ D := fun s hs hsδ =>
    ⟨hbpt s hs, by rwa [bpt_val_zero], by rwa [bpt_val_one]⟩
  -- the points near the origin are in the disc of one cusp
  have hbx : bpt (δ₀ / 2) ∈ D :=
    hbD _ (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
  obtain ⟨c, hc⟩ := exists_norm_bCuspMapC_sub hs.out (hdom' _ hbx)
  set C : ℂ := bCuspCentre hs.out (Sum.inl c.1, c.2) with hC
  have hcase : ∀ y ∈ D, ‖F y - C‖ < 1 / 4 ∨ 1 < ‖F y - C‖ := by
    intro y hy
    obtain ⟨c', hc'⟩ := exists_norm_bCuspMapC_sub hs.out (hdom' y hy)
    have hr : cuspRadius side (ψ y) < 1 / 4 := hdom y hy.1 hy.2.1 hy.2.2
    by_cases hl : CuspCycle.label (doublePerm hs.out) (Sum.inl c'.1, c'.2) =
        CuspCycle.label (doublePerm hs.out) (Sum.inl c.1, c.2)
    · left
      simp only [hF, hC, ← bCuspCentre_congr ((CuspCycle.label_eq_iff_base_eq _).1 hl), hc']
      exact hr
    · right
      have h3 := three_le_norm_bCuspCentre_sub hs.out hl
      have h4 := norm_sub_le (F y - C) (F y - bCuspCentre hs.out (Sum.inl c'.1, c'.2))
      rw [sub_sub_sub_cancel_left] at h4
      simp only [hF] at h4 ⊢
      linarith
  have hnear : ∀ x ∈ D, ‖F x - C‖ < 1 / 4 := by
    intro x hx
    by_contra hcon
    obtain ⟨y, hyD, hyu, hyv⟩ := isPreconnected_setOf_ne_zero_and_lt hδ₀ _ _
      (hcont.isOpen_inter_preimage hDopen (t := {w : ℂ | ‖w - C‖ < 1 / 4})
        (isOpen_lt (by fun_prop) continuous_const))
      (hcont.isOpen_inter_preimage hDopen (t := {w : ℂ | 1 < ‖w - C‖})
        (isOpen_lt continuous_const (by fun_prop)))
      (fun y hy => (hcase y hy).imp (fun h' => ⟨hy, h'⟩) (fun h' => ⟨hy, h'⟩))
      ⟨_, hbx, hbx, by
        show ‖F _ - C‖ < 1 / 4
        simp only [hF, hC]
        rw [hc]
        exact hdom _ hbx.1 hbx.2.1 hbx.2.2⟩
      ⟨x, hx, hx, (hcase x hx).resolve_left hcon⟩
    have h5 : ‖F y - C‖ < 1 / 4 := hyu.2
    have h6 : 1 < ‖F y - C‖ := hyv.2
    linarith
  -- on the boundary rays the coordinate is imaginary
  have hre : ∀ s : ℝ, s ≠ 0 → |s| < δ₀ → (F (bpt s)).re = 0 := fun s hs hsδ =>
    re_bCuspMapC_eq_zero (hdom' _ (hbD s hs hsδ))
      ((hψ.2.2 _ (hbpt s hs)).2 (bpt_val_zero s))
  have hm : CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners ι)
      (Sum.inl c.1, c.2) := by
    by_contra hm
    have hCre : C.re = 1 := by
      rw [hC]
      unfold bCuspCentre
      rw [if_neg hm]
      exact cuspCentre_re _
    have h2 := (Complex.abs_re_le_norm _).trans_lt (hnear _ hbx)
    rw [Complex.sub_re, hre _ (by positivity) (by rw [abs_of_pos (by positivity)]; linarith),
      hCre] at h2
    norm_num at h2
  obtain ⟨V, par, pl, hV, hpc, hΦ⟩ := exists_isPlaneCoordinates_cusp hm
  have hmem : ∀ x ∈ D, ψ x ∈ V := fun x hx => (hV _).2 ⟨hdom' x hx, hnear x hx⟩
  have hinj : InjOn F D := by
    intro x hx y hy e
    have hxD : ∀ x ∈ D, x ∈ standardHalfDisc \ {0} := fun x hx =>
      ⟨fun k => by
        fin_cases k
        · change |x.1 0| ≤ 3
          rw [abs_of_nonneg x.2]
          linarith [hx.2.1]
        · change |x.1 1| ≤ 3
          linarith [hx.2.2], hx.1⟩
    have e1 : pl ⟨ψ x, hmem x hx⟩ = pl ⟨ψ y, hmem y hy⟩ := by
      have h1 := ((hΦ ⟨ψ x, hmem x hx⟩).symm.trans e).trans (hΦ ⟨ψ y, hmem y hy⟩)
      have h2 := Complex.mk.inj (add_left_cancel h1)
      ext k
      fin_cases k
      · exact h2.1
      · exact h2.2
    have e2 := congrArg par e1
    rw [hpc.par_pl, hpc.par_pl] at e2
    exact Subtype.ext_iff.1 (hψ.2.1.injective (a₁ := ⟨x, hxD x hx⟩) (a₂ := ⟨y, hxD y hy⟩)
      (congrArg Subtype.val e2))
  set g : ℝ → ℝ := fun s => (F (bpt s)).im - C.im with hg
  have hgne : ∀ s : ℝ, s ≠ 0 → |s| < δ₀ → g s ≠ 0 := by
    intro s hs' hsδ h0
    have hΦs := hΦ ⟨_, hmem _ (hbD s hs' hsδ)⟩
    have hne := (hpc.pl_mem ⟨_, hmem _ (hbD s hs' hsδ)⟩).2.1
    refine hne ?_
    have h1 := congrArg Complex.re hΦs
    have h2 := congrArg Complex.im hΦs
    rw [Complex.add_re, show (bCuspMapC hs.out (ψ (bpt s))).re = 0 from hre s hs' hsδ,
      re_bCuspCentre_of_isMixed hs.out hm, zero_add] at h1
    simp only [hg, hF] at h0
    rw [Complex.add_im, ← hC] at h2
    ext k
    fin_cases k
    · exact h1.symm
    · simp only at h2
      show pl _ (1 : Fin 2) = 0
      linarith
  have hbc : Continuous bpt := continuous_bpt
  have hgc : ∀ a b : ℝ, (∀ s ∈ Ioo a b, s ≠ 0 ∧ |s| < δ₀) → ContinuousOn g (Ioo a b) :=
    fun a b h => (Complex.continuous_im.comp_continuousOn (hcont.comp hbc.continuousOn
      fun s hs => hbD s (h s hs).1 (h s hs).2)).sub continuousOn_const
  have hpd : ∀ s ∈ Ioo (0 : ℝ) δ₀, s ≠ 0 ∧ |s| < δ₀ := fun s hs =>
    ⟨hs.1.ne', by rw [abs_of_pos hs.1]; exact hs.2⟩
  have hnd : ∀ s ∈ Ioo (-δ₀) 0, s ≠ 0 ∧ |s| < δ₀ := fun s hs =>
    ⟨hs.2.ne, by rw [abs_of_neg hs.2]; linarith [hs.1]⟩
  -- a ray stays on one side
  have hside : ∀ a b, (∀ s ∈ Ioo a b, s ≠ 0 ∧ |s| < δ₀) → ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b,
      0 < g s₁ → 0 < g s₂ := by
    intro a b h s₁ h₁ s₂ h₂ hpos
    rcases lt_or_gt_of_ne (hgne s₂ (h s₂ h₂).1 (h s₂ h₂).2) with hneg | hp
    · obtain ⟨s, hs', h0⟩ := isPreconnected_Ioo.intermediate_value h₂ h₁ (hgc a b h)
        ⟨hneg.le, hpos.le⟩
      exact absurd h0 (hgne s (h s hs').1 (h s hs').2)
    · exact hp
  -- the coordinate tends to the centre
  have hlim : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 →
      x.1 0 < δ → |x.1 1| < δ → ‖F x - C‖ < ρ := by
    intro ρ hρ
    obtain ⟨δ₁, hδ₁, -, h₁⟩ := exists_pos_forall_cuspRadius_lt_of_isCornerChart hψ hρ
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min_le_left _ _, fun x hx h0 h1 => ?_⟩
    have hxD : x ∈ D := ⟨hx, h0.trans_le (min_le_left _ _), h1.trans_le (min_le_left _ _)⟩
    rw [hF, hC, norm_bCuspMapC_sub_eq hs.out (hdom' x hxD) (by linarith [hnear x hxD])]
    exact h₁ x hx (h0.trans_le (min_le_right _ _)) (h1.trans_le (min_le_right _ _))
  -- the two rays are on different sides
  have hdiff : ∀ s t, s ∈ Ioo (-δ₀) 0 → t ∈ Ioo 0 δ₀ → g s * g t < 0 := by
    intro s t hs' ht
    by_contra hcon
    have hprod : 0 < g s * g t := lt_of_le_of_ne (not_lt.1 hcon)
      (mul_ne_zero (hgne s (hnd s hs').1 (hnd s hs').2)
        (hgne t (hpd t ht).1 (hpd t ht).2)).symm
    obtain ⟨δ, hδ, hδle, hδ'⟩ := hlim |g t| (abs_pos.2 (hgne t (hpd t ht).1 (hpd t ht).2))
    -- a point of the lower ray nearer to the centre than `t`
    have hs1 : -δ / 2 ∈ Ioo (-δ₀) 0 := ⟨by linarith, by linarith⟩
    have hlt : |g (-δ / 2)| < |g t| := by
      have h1 := hδ' (bpt (-δ / 2)) (hbpt _ (by linarith)) (by rwa [bpt_val_zero])
        (by rw [bpt_val_one, abs_of_neg (by linarith)]; linarith)
      have h2 := Complex.abs_im_le_norm (F (bpt (-δ / 2)) - C)
      rw [Complex.sub_im] at h2
      exact h2.trans_lt h1
    -- and a point of the upper ray nearer still
    obtain ⟨δ', hδp, hδle', hδ''⟩ := hlim |g (-δ / 2)|
      (abs_pos.2 (hgne _ (hnd _ hs1).1 (hnd _ hs1).2))
    have ht1 : min (δ' / 2) (t / 2) ∈ Ioo 0 δ₀ :=
      ⟨lt_min (by linarith) (by linarith [ht.1]), (min_le_left _ _).trans_lt (by linarith)⟩
    have hlt' : |g (min (δ' / 2) (t / 2))| < |g (-δ / 2)| := by
      have h1 := hδ'' (bpt (min (δ' / 2) (t / 2))) (hbpt _ ht1.1.ne') (by rwa [bpt_val_zero])
        (by rw [bpt_val_one, abs_of_pos ht1.1]; exact (min_le_left _ _).trans_lt (by linarith))
      have h2 := Complex.abs_im_le_norm (F (bpt (min (δ' / 2) (t / 2))) - C)
      rw [Complex.sub_im] at h2
      exact h2.trans_lt h1
    -- all three values have the sign of `g t`, so the middle one is taken twice
    have hbetween : g (-δ / 2) ∈ uIcc (g (min (δ' / 2) (t / 2))) (g t) := by
      rcases lt_or_gt_of_ne (hgne t (hpd t ht).1 (hpd t ht).2) with hn | hp
      · have hsn : g s < 0 := by nlinarith
        have h1 : g (-δ / 2) < 0 := by
          by_contra h
          have := hside _ _ hnd _ hs1 _ hs'
            (lt_of_le_of_ne (not_lt.1 h) (hgne _ (hnd _ hs1).1 (hnd _ hs1).2).symm)
          linarith
        have h2 : g (min (δ' / 2) (t / 2)) < 0 := by
          by_contra h
          have := hside _ _ hpd _ ht1 _ ht
            (lt_of_le_of_ne (not_lt.1 h) (hgne _ (hpd _ ht1).1 (hpd _ ht1).2).symm)
          linarith
        rw [abs_of_neg h1, abs_of_neg hn] at hlt
        rw [abs_of_neg h1, abs_of_neg h2] at hlt'
        exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · have hsp : 0 < g s := by nlinarith
        have h1 := hside _ _ hnd _ hs' _ hs1 hsp
        have h2 := hside _ _ hpd _ ht _ ht1 hp
        rw [abs_of_pos h1, abs_of_pos hp] at hlt
        rw [abs_of_pos h1, abs_of_pos h2] at hlt'
        exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    have hsub : uIcc (min (δ' / 2) (t / 2)) t ⊆ Ioo 0 δ₀ := fun u hu => by
      rw [uIcc_of_le ((min_le_right _ _).trans (by linarith [ht.1]))] at hu
      exact ⟨ht1.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
    obtain ⟨u, hu, hue⟩ := intermediate_value_uIcc ((hgc 0 δ₀ hpd).mono hsub) hbetween
    have e : F (bpt u) = F (bpt (-δ / 2)) := by
      refine Complex.ext ?_ ?_
      · rw [hre u (hpd u (hsub hu)).1 (hpd u (hsub hu)).2, hre _ (hnd _ hs1).1 (hnd _ hs1).2]
      · simp only [hg] at hue
        linarith
    have e' := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1)
      (hinj (hbD u (hpd u (hsub hu)).1 (hpd u (hsub hu)).2)
        (hbD _ (hnd _ hs1).1 (hnd _ hs1).2) e)
    simp only [bpt_val_one] at e'
    linarith [(hsub hu).1]
  have hhalf : δ₀ / 2 ∈ Ioo 0 δ₀ := ⟨by linarith, by linarith⟩
  have hhalf' : -δ₀ / 2 ∈ Ioo (-δ₀) 0 := ⟨by linarith, by linarith⟩
  refine ⟨c.1, c.2, if 0 < g (δ₀ / 2) then 1 else -1, hm, by split_ifs <;> simp,
    fun ρ hρ => ?_⟩
  obtain ⟨δ, hδ, hle, h⟩ := hlim ρ hρ
  refine ⟨δ, hδ, hle.trans hδ₃, fun x hx h0 h1 =>
    ⟨hdom' x ⟨hx, h0.trans_le hle, h1.trans_le hle⟩, h x hx h0 h1, fun hx0 => ?_⟩⟩
  have hx1 : x.1 1 ≠ 0 := fun h' => (val_ne_zero_of_ne hx).elim (· hx0) (· h')
  have hxb : x = bpt (x.1 1) := ext_val (by rw [bpt_val_zero, hx0]) (by rw [bpt_val_one])
  have hgx : g (x.1 1) = (bCuspMapC hs.out (ψ x)).im - C.im := by
    simp only [hg, hF, ← hxb]
  rw [← hgx]
  have hab := abs_lt.1 (h1.trans_le hle)
  rcases lt_or_gt_of_ne hx1 with hneg | hpos
  · have h2 := hdiff _ _ ⟨hab.1, hneg⟩ hhalf
    split_ifs with hg0
    · nlinarith
    · have hg0' := lt_of_le_of_ne (not_lt.1 hg0) (hgne _ (hpd _ hhalf).1 (hpd _ hhalf).2)
      have : 0 < g (x.1 1) := by nlinarith
      nlinarith
  · have hxm : x.1 1 ∈ Ioo 0 δ₀ := ⟨hpos, hab.2⟩
    split_ifs with hg0
    · have := hside _ _ hpd _ hhalf _ hxm hg0
      nlinarith
    · have hg1 : g (x.1 1) < 0 := by
        by_contra hcon
        exact hg0 (hside _ _ hpd _ hxm _ hhalf
          (lt_of_le_of_ne (not_lt.1 hcon) (hgne _ hx1 (h1.trans_le hle)).symm))
      nlinarith

/-- **Charts at one puncture have one cusp**: if `ψ'` sends the points near the origin into the
half-disc of `ψ`, the centres to which the two charts tend are those of one cusp. -/
theorem base_eq_of_eventually_mem {ψ' : EuclideanHalfSpace 2 → IdealRealization side}
    (hψ : IsCornerChart (𝓡∂ 2) ψ) (hψ' : IsCornerChart (𝓡∂ 2) ψ')
    (hnear : ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), ψ' x ∈ ψ '' (standardHalfDisc \ {0}))
    {f f' : ι} {i i' : Fin 3}
    (h : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2,
      x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
        ‖bCuspMapC hs.out (ψ x) - bCuspCentre hs.out (Sum.inl f, i)‖ < ρ)
    (h' : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ x : EuclideanHalfSpace 2,
      x ≠ 0 → x.1 0 < δ → |x.1 1| < δ →
        ‖bCuspMapC hs.out (ψ' x) - bCuspCentre hs.out (Sum.inl f', i')‖ < ρ) :
    CuspCycle.base (doublePerm hs.out) (Sum.inl f, i) =
      CuspCycle.base (doublePerm hs.out) (Sum.inl f', i') := by
  obtain ⟨δ, hδ, hC⟩ := h 1 one_pos
  obtain ⟨δ', hδ', hC'⟩ := h' 1 one_pos
  have hk : ∀ k : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 k := fun k =>
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  set K : Set (EuclideanHalfSpace 2) :=
    standardHalfDisc ∩ {y | δ ≤ y.1 0 ∨ δ ≤ |y.1 1|} with hKdef
  have hK : IsCompact K := TwoPunctures.isCompact_standardHalfDisc.inter_right
    ((isClosed_le continuous_const (hk 0)).union (isClosed_le continuous_const (hk 1).abs))
  have hK0 : ∀ y ∈ K, y ≠ 0 := by
    rintro _ ⟨-, h0⟩ rfl
    simp [show (0 : EuclideanHalfSpace 2).1 = 0 from rfl] at h0
    linarith
  obtain ⟨ρ₀, hρ₀, hlow⟩ : ∃ ρ₀, 0 < ρ₀ ∧ ∀ y ∈ K, ρ₀ ≤ cuspRadius side (ψ y) := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
    · obtain ⟨y, -, hy⟩ := hK.exists_isMinOn hne
        ((continuous_cuspRadius).comp_continuousOn (hψ.1.mono fun y hy => hK0 y hy))
      exact ⟨_, cuspRadius_pos _, fun z hz => hy hz⟩
  obtain ⟨δ₁, hδ₁, -, hrad⟩ := exists_pos_forall_cuspRadius_lt_of_isCornerChart hψ' hρ₀
  rw [eventually_nhdsWithin_iff] at hnear
  have hlim : Filter.Tendsto (fun s : ℝ => bpt s) (𝓝[>] 0) (𝓝 (0 : EuclideanHalfSpace 2)) := by
    refine (continuous_bpt.tendsto' 0 0 ?_).mono_left nhdsWithin_le_nhds
    exact Subtype.ext (PiLp.ext fun k => by
      fin_cases k <;> simp [bpt, show (0 : EuclideanHalfSpace 2).1 = 0 from rfl])
  obtain ⟨s, hs0, hmem, hsmall⟩ := (((eventually_mem_nhdsWithin (α := ℝ)).and
    ((hlim.eventually hnear).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (lt_min hδ' hδ₁)))))).exists
  have hs0' : (0 : ℝ) < s := hs0
  have hx : bpt s ≠ 0 := ne_zero_of_val (Or.inr (by rw [bpt_val_one]; exact hs0'.ne'))
  have hx0 : ∀ d, min δ' δ₁ ≤ d → (bpt s).1 0 < d ∧ |(bpt s).1 1| < d := fun d hd => by
    rw [bpt_val_zero, bpt_val_one, abs_of_pos hs0']
    exact ⟨hs0'.trans (hsmall.trans_le hd), hsmall.trans_le hd⟩
  obtain ⟨y, ⟨hyD, hy0⟩, hy⟩ := hmem hx
  have hyδ : y.1 0 < δ ∧ |y.1 1| < δ := by
    by_contra hn
    rw [not_and_or, not_lt, not_lt] at hn
    have h1 := hlow y ⟨hyD, hn⟩
    rw [hy] at h1
    exact absurd h1 (not_le.2 (hrad _ hx (hx0 _ (min_le_right _ _)).1
      (hx0 _ (min_le_right _ _)).2))
  have h1 := hC y hy0 hyδ.1 hyδ.2
  have h2 := hC' _ hx (hx0 _ (min_le_left _ _)).1 (hx0 _ (min_le_left _ _)).2
  rw [hy] at h1
  by_contra hne
  have h3 := three_le_norm_bCuspCentre_sub hs.out
    (fun hl => hne ((CuspCycle.label_eq_iff_base_eq _).1 hl))
  have h4 := norm_sub_le (bCuspMapC hs.out (ψ' (bpt s)) - bCuspCentre hs.out (Sum.inl f', i'))
    (bCuspMapC hs.out (ψ' (bpt s)) - bCuspCentre hs.out (Sum.inl f, i))
  rw [sub_sub_sub_cancel_left] at h4
  linarith

end Surface.IdealRealization
