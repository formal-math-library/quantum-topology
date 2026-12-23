/-
A ribbon diagram near the bottom and top faces of the cube.
-/
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A ribbon diagram near the faces of the cube

The free bases of a ribbon diagram are vertical, so in a thin slab next to a face of the cube
the diagram consists of the vertical segments over its boundary points on that face, with the
framing vectors of the points, and a segment is directed upwards exactly when its point is
positive.  No coupon reaches into the slab.

## Main results

* `RibbonGraphB.Diagram.exists_nearFace`: a height below which, measured from a face, the
  diagram consists of vertical segments, and above every boundary point the whole segment
  belongs to it.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)

/-- The distance of a point of space from the face `top` of the cube, positive inside. -/
def depth (top : Bool) (z : ℝ × ℝ × ℝ) : ℝ :=
  outward top * (level top - z.2.2)

/-- The distance from a face is continuous. -/
theorem continuous_depth (top : Bool) : Continuous (depth top) := by
  unfold depth
  fun_prop

/-- Inside the open cube the distance from a face is positive. -/
theorem depth_pos (top : Bool) {z : ℝ × ℝ × ℝ} (hz : z ∈ openCube) : 0 < depth top z := by
  cases top <;> simp only [depth, outward, level] <;> simp <;> linarith [hz.2.1, hz.2.2]

/-- The parameter `s` of the ribbon `ρ` is a point of the vertical segment over a point of the
boundary on the face `top`: the point of the ribbon lies over the point, with its framing and
colour, and the velocity is vertical, upwards in the direction of the ribbon exactly when the
point is positive. -/
def IsVerticalAt (top : Bool) (ρ : Fin D.graph.ribbons) (s : ℝ) : Prop :=
  ∃ a ∈ (if top then B else A).pts,
    (D.strand ρ s).1 = a.1.1 ∧ (D.strand ρ s).2.1 = a.1.2 ∧
    D.framing ρ s = (a.2.1.1, a.2.1.2, 0) ∧ D.colouring.ribbon ρ = a.2.2.1 ∧
    ∃ k : ℝ, deriv (D.strand ρ) s = (0, 0, k) ∧
      0 < (if a.2.2.2 then 1 else -1) * (outward (D.graph.dir ρ) * k)

/-- The end parameter of an interval, moved into it by `τ`. -/
private def inside (e : Bool) (τ : ℝ) : ℝ :=
  level e - outward e * τ

private theorem inside_mem_Ioo (e : Bool) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    inside e τ ∈ Ioo (0 : ℝ) 1 := by
  cases e <;> simp only [inside, level, outward] <;> constructor <;> simp <;>
    linarith [hτ.1, hτ.2]

private theorem inside_zero (e : Bool) : inside e 0 = level e := by simp [inside]

private theorem hasDerivAt_inside (e : Bool) (τ : ℝ) :
    HasDerivAt (inside e) (-outward e) τ := by
  have h := ((hasDerivAt_id τ).const_mul (outward e)).const_sub (level e)
  rw [mul_one] at h
  exact h

/-- Near a free end, the ribbon consists of points of a vertical segment, its distance from the
face grows from `0`, and it takes every small positive value. -/
theorem exists_vertical_near {ρ : Fin D.graph.ribbons} {e top : Bool}
    (hfree : D.graph.IsFree (ρ, e))
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts)
    (hcol : D.colouring.ribbon ρ = a.2.2.1) (hdir : a.2.2.2 = D.graph.upward (ρ, e) top)
    (hend : IsVerticalEnd (D.strand ρ) (D.framing ρ) e top a.1 a.2.1) :
    ∃ ε ∈ Ioc (0 : ℝ) 1,
      (∀ τ ∈ Ioo (0 : ℝ) ε, D.strand ρ (inside e τ) ∈ openCube ∧
        D.IsVerticalAt top ρ (inside e τ)) ∧
      ∃ η > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) η, ∃ τ ∈ Ioo (0 : ℝ) ε,
        D.strand ρ (inside e τ) = (a.1.1, a.1.2, level top - outward top * h) := by
  obtain ⟨h0, hν, hnear⟩ := hend
  obtain ⟨ε₀, hε₀, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set ε := min ε₀ 1 with hεdef
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hε₀ one_pos, min_le_right _ _⟩
  have hvert : ∀ τ ∈ Ico (0 : ℝ) ε, (D.strand ρ (inside e τ)).1 = a.1.1 ∧
      (D.strand ρ (inside e τ)).2.1 = a.1.2 ∧
        D.framing ρ (inside e τ) = (a.2.1.1, a.2.1.2, 0) := by
    intro τ hτ
    have hτ1 : τ < 1 := hτ.2.trans_le (min_le_right _ _)
    have hτε : τ < ε₀ := hτ.2.trans_le (min_le_left _ _)
    have hmem : inside e τ ∈ Metric.ball (level e) ε₀ ∩ Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq]
        cases e <;> simp [inside, outward, abs_of_nonneg hτ.1, hτε]
      · cases e <;> simp only [inside, level, outward] <;> constructor <;> simp <;>
          linarith [hτ.1]
    obtain ⟨h1, h2, h3⟩ := hsub hmem
    exact ⟨h1, h2, h3.trans hν⟩
  have hcube : ∀ τ ∈ Ioo (0 : ℝ) ε, D.strand ρ (inside e τ) ∈ openCube := by
    intro τ hτ
    have h := inside_mem_Ioo e (⟨hτ.1, hτ.2.trans_le hε.2⟩ : τ ∈ Ioo (0 : ℝ) 1)
    refine D.strand_mem_openCube ρ _ (Ioo_subset_Icc_self h) fun e' _ he' => ?_
    cases e' <;> simp [level] at he' <;> linarith [h.1, h.2]
  set g : ℝ → ℝ := fun τ => depth top (D.strand ρ (inside e τ)) with hg
  have hdiff : Differentiable ℝ (D.strand ρ) := (D.strand_contDiff ρ).differentiable (by simp)
  have hgd : ∀ τ, HasDerivAt g (outward top * outward e * (deriv (D.strand ρ) (inside e τ)).2.2)
      τ := by
    intro τ
    have h1 : HasDerivAt (fun u => D.strand ρ (inside e u))
        ((-outward e) • deriv (D.strand ρ) (inside e τ)) τ :=
      (hdiff _).hasDerivAt.scomp τ (hasDerivAt_inside e τ)
    have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ h1)
    have h3 := (h2.const_sub (level top)).const_mul (outward top)
    refine h3.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      Prod.smul_snd, smul_eq_mul]
    ring
  have hderiv : ∀ τ ∈ Ioo (0 : ℝ) ε, deriv (D.strand ρ) (inside e τ) =
      (0, 0, (deriv (D.strand ρ) (inside e τ)).2.2) ∧
        (deriv (D.strand ρ) (inside e τ)).2.2 ≠ 0 := by
    intro τ hτ
    have h1 : HasDerivAt (fun u => D.strand ρ (inside e u))
        ((-outward e) • deriv (D.strand ρ) (inside e τ)) τ :=
      (hdiff _).hasDerivAt.scomp τ (hasDerivAt_inside e τ)
    have hev : ∀ᶠ u in 𝓝 τ, (D.strand ρ (inside e u)).1 = a.1.1 ∧
        (D.strand ρ (inside e u)).2.1 = a.1.2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hτ] with u hu
      exact ⟨(hvert u (Ioo_subset_Ico_self hu)).1, (hvert u (Ioo_subset_Ico_self hu)).2.1⟩
    have hx := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ h1).unique
      ((hasDerivAt_const τ a.1.1).congr_of_eventuallyEq (hev.mono fun u hu => hu.1))
    have hy := ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt τ h1)).unique
      ((hasDerivAt_const τ a.1.2).congr_of_eventuallyEq (hev.mono fun u hu => hu.2))
    simp at hx hy
    have hxy : deriv (D.strand ρ) (inside e τ) =
        (0, 0, (deriv (D.strand ρ) (inside e τ)).2.2) := by
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · rcases hx with hx | hx
        · cases e <;> simp [outward] at hx
        · exact hx
      · rcases hy with hy | hy
        · cases e <;> simp [outward] at hy
        · exact hy
    refine ⟨hxy, fun hz => ?_⟩
    have hli := D.framing_independent ρ (inside e τ) (Ioo_subset_Icc_self
      (inside_mem_Ioo e ⟨hτ.1, hτ.2.trans_le hε.2⟩))
    exact hli.ne_zero (0 : Fin 2) (by rw [Matrix.cons_val_zero, hxy, hz]; rfl)
  have hg0 : g 0 = 0 := by
    simp [hg, inside_zero, h0, depth]
  have hgpos : ∀ τ ∈ Ioo (0 : ℝ) ε, 0 < g τ := fun τ hτ => depth_pos top (hcube τ hτ)
  -- the distance from the face grows
  have hgrow : ∀ τ ∈ Ioo (0 : ℝ) ε,
      0 < outward top * outward e * (deriv (D.strand ρ) (inside e τ)).2.2 := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo (0 : ℝ) ε)
        (fun τ _ => (hgd τ).hasDerivWithinAt) (m := 0) (fun τ hτ =>
          mul_ne_zero (mul_ne_zero (by cases top <;> simp [outward])
            (by cases e <;> simp [outward])) (hderiv τ hτ).2) with h | h
    · exfalso
      have hanti : StrictAntiOn g (Icc 0 (ε / 2)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun τ _ => (hgd τ).continuousAt.continuousWithinAt) fun τ hτ => ?_
        rw [interior_Icc] at hτ
        rw [(hgd τ).deriv]
        exact h τ ⟨hτ.1, hτ.2.trans (half_lt_self hε.1)⟩
      have := hanti (left_mem_Icc.2 (half_pos hε.1).le) (right_mem_Icc.2 (half_pos hε.1).le)
        (half_pos hε.1)
      linarith [hgpos _ ⟨half_pos hε.1, half_lt_self hε.1⟩]
    · exact h
  refine ⟨ε, hε, fun τ hτ => ⟨hcube τ hτ, a, ha, (hvert τ (Ioo_subset_Ico_self hτ)).1,
    (hvert τ (Ioo_subset_Ico_self hτ)).2.1, (hvert τ (Ioo_subset_Ico_self hτ)).2.2, hcol,
    _, (hderiv τ hτ).1, ?_⟩, g (ε / 2), hgpos _ ⟨half_pos hε.1, half_lt_self hε.1⟩,
    fun h hh => ?_⟩
  · have hk := hgrow τ hτ
    rw [hdir]
    unfold RibbonGraphB.upward
    cases top <;> cases e <;> cases hd : D.graph.dir ρ <;>
      simp [outward] at hk ⊢ <;> linarith
  · have hcont : ContinuousOn g (Icc 0 (ε / 2)) := fun τ _ =>
      (hgd τ).continuousAt.continuousWithinAt
    obtain ⟨τ, hτ, hτh⟩ := intermediate_value_Ioo (half_pos hε.1).le hcont (hg0 ▸ hh)
    have hτε : τ ∈ Ioo (0 : ℝ) ε := ⟨hτ.1, hτ.2.trans (half_lt_self hε.1)⟩
    refine ⟨τ, hτε, Prod.ext (hvert τ (Ioo_subset_Ico_self hτε)).1
      (Prod.ext (hvert τ (Ioo_subset_Ico_self hτε)).2.1 ?_)⟩
    have hdef : outward top * (level top - (D.strand ρ (inside e τ)).2.2) = h := hτh
    cases top <;> simp [outward, level] at hdef ⊢ <;> linarith

/-- At a parameter of a ribbon there is, on a neighbourhood within the unit interval, a positive
distance from the face within which the points of the ribbon in the open cube are points of
vertical segments. -/
theorem exists_nearFace_at (top : Bool) (ρ : Fin D.graph.ribbons) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ V ∈ 𝓝[Icc (0 : ℝ) 1] s₀, ∃ η > (0 : ℝ), ∀ s ∈ V, D.strand ρ s ∈ openCube →
      depth top (D.strand ρ s) < η → D.IsVerticalAt top ρ s := by
  have hcont : Continuous fun s => depth top (D.strand ρ s) :=
    (continuous_depth top).comp (D.strand_contDiff ρ).continuous
  by_cases hz : depth top (D.strand ρ s₀) = 0
  · have hnot : D.strand ρ s₀ ∉ openCube := fun h => (depth_pos top h).ne' hz
    obtain ⟨e, hfree, rfl⟩ : ∃ e, D.graph.IsFree (ρ, e) ∧ s₀ = level e := by
      by_contra h
      push Not at h
      exact hnot (D.strand_mem_openCube ρ s₀ hs₀ h)
    obtain ⟨top', a, ha, hcol, hdir, hend⟩ := D.free_end (ρ, e) hfree
    obtain rfl : top' = top := by
      have h1 : (D.strand ρ (level e)).2.2 = level top' := by rw [hend.1]
      rw [depth, h1] at hz
      cases top <;> cases top' <;> simp [level, outward] at hz ⊢
    obtain ⟨ε, hε, hgood, -⟩ := D.exists_vertical_near hfree ha hcol hdir hend
    refine ⟨Metric.ball (level e) ε ∩ Icc 0 1, inter_comm (Icc (0 : ℝ) 1) _ ▸
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hε.1), 1, one_pos, fun s hs hsc _ => ?_⟩
    obtain ⟨τ, hτ, rfl⟩ : ∃ τ ∈ Ioo (0 : ℝ) ε, inside e τ = s := by
      have hne : s ≠ level e := fun h => hnot (h ▸ hsc)
      obtain ⟨hb, hI⟩ := hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
      refine ⟨outward e * (level e - s), ?_, ?_⟩
      · cases e <;> simp [outward, level] at hb hne ⊢ <;> constructor
        · exact lt_of_le_of_ne hI.1 (Ne.symm hne)
        · linarith
        · exact lt_of_le_of_ne hI.2 hne
        · linarith
      · cases e <;> simp [inside, outward, level]
    exact (hgood τ hτ).2
  · have hnn : 0 < depth top (D.strand ρ s₀) := by
      by_cases hc : D.strand ρ s₀ ∈ openCube
      · exact depth_pos top hc
      obtain ⟨e, hfree, rfl⟩ : ∃ e, D.graph.IsFree (ρ, e) ∧ s₀ = level e := by
        by_contra h
        push Not at h
        exact hc (D.strand_mem_openCube ρ s₀ hs₀ h)
      obtain ⟨top', a, -, -, -, hend⟩ := D.free_end (ρ, e) hfree
      have h1 : (D.strand ρ (level e)).2.2 = level top' := by rw [hend.1]
      rw [depth, h1] at hz ⊢
      cases top <;> cases top' <;> simp [level, outward] at hz ⊢
    refine ⟨(fun s => depth top (D.strand ρ s)) ⁻¹' Ioi (depth top (D.strand ρ s₀) / 2),
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hnn))),
      depth top (D.strand ρ s₀) / 2, half_pos hnn, fun s hs _ hlt => ?_⟩
    exact absurd (mem_Ioi.1 hs) (not_lt.2 hlt.le)

/-- **A diagram near a face.**  There is a positive distance from the face `top` within which the
points of the ribbons in the open cube are points of vertical segments over the boundary points
of the face, no coupon has a point, and over every boundary point of the face all points are
points of the ribbons. -/
theorem exists_nearFace (top : Bool) :
    ∃ η ∈ Ioc (0 : ℝ) 1,
      (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, D.strand ρ s ∈ openCube → depth top (D.strand ρ s) < η →
        D.IsVerticalAt top ρ s) ∧
      (∀ c, ∀ q ∈ unitSquare, η ≤ depth top (D.plaque c q)) ∧
      ∀ a ∈ (if top then B else A).pts, ∀ h ∈ Ioo (0 : ℝ) η, ∃ ρ, ∃ s ∈ Ioo (0 : ℝ) 1,
        D.strand ρ s = (a.1.1, a.1.2, level top - outward top * h) := by
  -- the ribbons
  have h1 : ∀ ρ, ∃ η > (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, D.strand ρ s ∈ openCube →
      depth top (D.strand ρ s) < η → D.IsVerticalAt top ρ s := by
    intro ρ
    refine isCompact_Icc.induction_on (p := fun K => ∃ η > (0 : ℝ), ∀ s ∈ K,
      D.strand ρ s ∈ openCube → depth top (D.strand ρ s) < η → D.IsVerticalAt top ρ s)
      ⟨1, one_pos, fun s hs => hs.elim⟩
      (fun K K' hK ⟨η, hη, h⟩ => ⟨η, hη, fun s hs => h s (hK hs)⟩)
      (fun K K' ⟨η, hη, h⟩ ⟨η', hη', h'⟩ => ⟨min η η', lt_min hη hη', fun s hs hc hlt => ?_⟩)
      fun s₀ hs₀ => ?_
    · rcases hs with hs | hs
      · exact h s hs hc (hlt.trans_le (min_le_left _ _))
      · exact h' s hs hc (hlt.trans_le (min_le_right _ _))
    · obtain ⟨V, hV, η, hη, h⟩ := D.exists_nearFace_at top ρ hs₀
      exact ⟨V, hV, η, hη, h⟩
  -- the coupons
  have h2 : ∀ c, ∃ η > (0 : ℝ), ∀ q ∈ unitSquare, η ≤ depth top (D.plaque c q) := by
    intro c
    obtain ⟨q₀, hq₀, hmin⟩ :=
      (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_isMinOn ⟨(0, 0), by simp⟩
      ((continuous_depth top).comp (D.plaque_contDiff c).continuous).continuousOn
    exact ⟨_, depth_pos top (D.plaque_mem_openCube c q₀ hq₀), fun q hq => hmin hq⟩
  -- the boundary points
  have h3 : ∀ a ∈ (if top then B else A).pts, ∃ η > (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) η,
      ∃ ρ, ∃ s ∈ Ioo (0 : ℝ) 1,
        D.strand ρ s = (a.1.1, a.1.2, level top - outward top * h) := by
    intro a ha
    obtain ⟨⟨ρ, e⟩, hfree, hpos⟩ := D.boundary_covered top a ha
    obtain ⟨top', a', ha', hcol, hdir, hend⟩ := D.free_end (ρ, e) hfree
    have hp : D.strand ρ (level e) = (a'.1.1, a'.1.2, level top') := hend.1
    obtain rfl : top' = top := by
      have h := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) (hp.symm.trans hpos)
      cases top <;> cases top' <;> simp [level] at h ⊢
    have hxy : a'.1 = a.1 := by
      have h := hp.symm.trans hpos
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
    obtain ⟨ε, hε, -, η, hη, hall⟩ := D.exists_vertical_near hfree ha' hcol hdir hend
    refine ⟨η, hη, fun h hh => ?_⟩
    obtain ⟨τ, hτ, hτh⟩ := hall h hh
    exact ⟨ρ, _, inside_mem_Ioo e ⟨hτ.1, hτ.2.trans_le hε.2⟩, hxy ▸ hτh⟩
  choose η₁ hη₁ h1 using h1
  choose η₂ hη₂ h2 using h2
  choose! η₃ hη₃ h3 using h3
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 ∧ (∀ ρ, η ≤ η₁ ρ) ∧ (∀ c, η ≤ η₂ c) ∧
      ∀ a ∈ (if top then B else A).pts, η ≤ η₃ a := by
    have hle : ∀ x : ℝ, 0 < x → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ x := fun x hx =>
      nhdsWithin_le_nhds (Iic_mem_nhds hx)
    exact (hle 1 one_pos).and ((eventually_all.2 fun ρ => hle _ (hη₁ ρ)).and
      ((eventually_all.2 fun c => hle _ (hη₂ c)).and
        ((eventually_all_finite (Boundary.finite _)).2 fun a ha => hle _ (hη₃ a ha))))
  obtain ⟨η, ⟨hη1, hb1, hb2, hb3⟩, hη⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨η, ⟨hη, hη1⟩, fun ρ s hs hc hlt => h1 ρ s hs hc (hlt.trans_le (hb1 ρ)),
    fun c q hq => (hb2 c).trans (h2 c q hq),
    fun a ha h hh => h3 a ha h ⟨hh.1, hh.2.trans_le (hb3 a ha)⟩⟩

end RibbonGraphB.Diagram
