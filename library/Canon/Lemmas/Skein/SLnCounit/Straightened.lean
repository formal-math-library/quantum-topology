/-
Drawings from end-timed readings by straightening near the ends.
-/
import Canon.Lemmas.Skein.SLnCounit.Approximation
import Canon.Lemmas.Skein.SLnCounit.Openness
import Canon.Lemmas.Skein.SLnCounit.SmoothFraming

/-!
# Straightening an end-timed reading

A reading of a web with smooth curves which is timed by the tangents at its ends, and is framed by
a field that is constant near the ends, is straightened near the ends: it is blended there with
its tangent lines, tilted downwards at the end points where they are tangent to the wall.  For
small tilts and margins this gives a shaped drawing close to the reading, which near an end
depends only on the germ there.

## Main definitions

* `Skein.SLnCounit.Reading.endTilt`: the velocity of the straight piece at an end.
* `Skein.SLnCounit.Reading.straightened`: the drawing.

## Main results

* `Skein.SLnCounit.Reading.eventually_straightened`: it is shaped and close to the reading.
* `Skein.SLnCounit.Reading.straightened_intoTime`: the drawing near an end.
-/

open Set Filter Topology RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-- The velocity into the edge of the straight piece at an end: the unit tangent, lowered by `τ`
at an end point where it is tangent to the wall. -/
def Reading.endTilt (γ : Reading N) (τ : ℝ) (x : Fin N.edges × Bool) : ℝ × ℝ × ℝ :=
  match N.attach x with
  | .inl _ => if (γ.endDir x).2.2 = 0 then γ.endDir x + (0, 0, -τ) else γ.endDir x
  | .inr _ => γ.endDir x

/-- The drawing straightened with the margin `δ` and the tilt `τ`, framed by the field `H`; the
curves `h` continue the edges. -/
def Reading.straightened (γ : Reading N) (H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (h : Fin N.edges → ℝ → ℝ × ℝ × ℝ) (τ δ : ℝ) : Drawing N where
  loop := γ.loop
  loopFraming i t := H (γ.loop i t)
  edge j := blend δ (h j) fun b =>
    endLine (γ.pos (j, b)) ((-outward b) • γ.endTilt τ (j, b)) b
  edgeFraming j := blend δ (fun t => H (γ.edge j t)) fun b _ => H (γ.pos (j, b))

/-- The inward distance at the time from an end. -/
theorem inward_intoTime (b : Bool) (u : ℝ) : inward b (intoTime b u) = u := by
  cases b <;> simp [intoTime_false, intoTime_true]

/-- The time from an end at the inward distance. -/
theorem intoTime_inward (b : Bool) (s : ℝ) : intoTime b (inward b s) = s := by
  cases b <;> simp [intoTime_false, intoTime_true]

/-- Near one end a blend only weighs the line there. -/
theorem blend_intoTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 < δ)
    (c : ℝ → F) (L : Bool → ℝ → F) (b : Bool) {u : ℝ} (hu : u ≤ 1 - 2 * δ) :
    blend δ c L (intoTime b u) = smoothStep δ (2 * δ) u • c (intoTime b u) +
      (1 - smoothStep δ (2 * δ) u) • L b (intoTime b u) := by
  have h0 : endWeight δ (!b) (intoTime b u) = 0 :=
    endWeight_of_ge hδ (by cases b <;> simp [intoTime_false, intoTime_true] <;> linarith)
  have h1 : endWeight δ b (intoTime b u) = 1 - smoothStep δ (2 * δ) u := by
    rw [endWeight, inward_intoTime]
  cases b <;> simp_all [blend]

/-- A line at the time from its end. -/
theorem endLine_intoTime (p w : ℝ × ℝ × ℝ) (b : Bool) (u : ℝ) :
    endLine p ((-outward b) • w) b (intoTime b u) = p + u • w := by
  cases b <;> simp [endLine, intoTime_false, intoTime_true, endTime, outward]

namespace Reading

variable {γ : Reading N} {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {h : Fin N.edges → ℝ → ℝ × ℝ × ℝ}
  {τ δ : ℝ}

/-- **The straightened drawing near an end**, as curve and framing in the time from the end. -/
theorem straightened_intoTime (hδ : 0 < δ) (x : Fin N.edges × Bool) {u : ℝ}
    (hu : u ≤ 1 - 2 * δ) :
    (γ.straightened H h τ δ).edge x.1 (intoTime x.2 u) =
        smoothStep δ (2 * δ) u • h x.1 (intoTime x.2 u) +
          (1 - smoothStep δ (2 * δ) u) • (γ.pos x + u • γ.endTilt τ x) ∧
      (γ.straightened H h τ δ).edgeFraming x.1 (intoTime x.2 u) =
        smoothStep δ (2 * δ) u • H (γ.edge x.1 (intoTime x.2 u)) +
          (1 - smoothStep δ (2 * δ) u) • H (γ.pos x) := by
  refine ⟨?_, blend_intoTime hδ (fun t => H (γ.edge x.1 t)) (fun b _ => H (γ.pos (x.1, b))) x.2 hu⟩
  show blend δ (h x.1)
    (fun b => endLine (γ.pos (x.1, b)) ((-outward b) • γ.endTilt τ (x.1, b)) b) (intoTime x.2 u) = _
  rw [blend_intoTime hδ _ _ x.2 hu, endLine_intoTime]

/-- Away from the ends the straightened drawing is the curve. -/
theorem straightened_of_inward (hδ : 0 < δ) (j : Fin N.edges) {s : ℝ}
    (hs : ∀ b, 2 * δ ≤ inward b s) :
    (γ.straightened H h τ δ).edge j s = h j s ∧
      (γ.straightened H h τ δ).edgeFraming j s = H (γ.edge j s) := by
  constructor <;>
    simp [straightened, blend, endWeight_of_ge hδ (hs false), endWeight_of_ge hδ (hs true)]

/-- The straight piece at an end. -/
theorem straightened_of_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (x : Fin N.edges × Bool) {s : ℝ}
    (hs : inward x.2 s ≤ δ) :
    (γ.straightened H h τ δ).edge x.1 s =
        endLine (γ.pos x) ((-outward x.2) • γ.endTilt τ x) x.2 s ∧
      (γ.straightened H h τ δ).edgeFraming x.1 s = H (γ.pos x) :=
  ⟨blend_of_inward_le hδ hδ' (h x.1)
      (fun b => endLine (γ.pos (x.1, b)) ((-outward b) • γ.endTilt τ (x.1, b)) b) hs,
    blend_of_inward_le hδ hδ' (fun t => H (γ.edge x.1 t)) (fun b _ => H (γ.pos (x.1, b))) hs⟩

/-- The data of the straightened drawing at the ends. -/
theorem straightened_end (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (x : Fin N.edges × Bool) :
    (γ.straightened H h τ δ).reading.pos x = γ.pos x ∧
      (γ.straightened H h τ δ).away x = γ.endTilt τ x ∧
      (γ.straightened H h τ δ).reading.frame x = H (γ.pos x) := by
  have h0 : inward x.2 (endTime x.2) ≤ δ := by simp [inward, hδ.le]
  have hle : ∀ s, inward x.2 s ≤ δ → _ := fun s hs =>
    straightened_of_le (γ := γ) (H := H) (h := h) (τ := τ) hδ hδ' x hs
  refine ⟨?_, ?_, (hle _ h0).2⟩
  · show (γ.straightened H h τ δ).edge x.1 (endTime x.2) = _
    rw [(hle _ h0).1]
    simp [endLine]
  · have hev : (γ.straightened H h τ δ).edge x.1 =ᶠ[𝓝 (endTime x.2)]
        endLine (γ.pos x) ((-outward x.2) • γ.endTilt τ x) x.2 := by
      have hlt : ∀ᶠ s in 𝓝 (endTime x.2), inward x.2 s < δ :=
        ((hasDerivAt_inward x.2 (endTime x.2)).continuousAt).eventually
          (eventually_lt_nhds (show inward x.2 (endTime x.2) < δ by simpa [inward] using hδ))
      exact hlt.mono fun s hs => (hle s hs.le).1
    show (-outward x.2) • deriv ((γ.straightened H h τ δ).edge x.1) (endTime x.2) = _
    rw [hev.deriv_eq, (hasDerivAt_endLine _ _ _ _).deriv, smul_smul,
      show -outward x.2 * -outward x.2 = 1 by cases x.2 <;> simp [outward], one_smul]

variable (hγ : γ.IsWeb)
include hγ

/-- The unit tangent at an end point does not rise. -/
theorem IsWeb.endDir_level_nonpos {x : Fin N.edges × Bool} {i : Fin N.ends}
    (hx : N.attach x = .inl i) : (γ.endDir x).2.2 ≤ 0 := by
  have := hγ.outward_mul_vel_nonneg i
  rw [(N.attach_eq_inl x i).1 hx] at this
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) ?_
  show -outward x.2 * (γ.vel x).2.2 ≤ 0
  linarith

/-- The straight piece at an end point descends. -/
theorem IsWeb.endTilt_level_neg (hτ : 0 < τ) {x : Fin N.edges × Bool} {i : Fin N.ends}
    (hx : N.attach x = .inl i) : (γ.endTilt τ x).2.2 < 0 := by
  simp only [endTilt, hx]
  split_ifs with h0
  · simp [h0, hτ]
  · exact lt_of_le_of_ne (hγ.endDir_level_nonpos hx) h0

/-- **For small tilts and margins the straightened drawing is shaped and close to the reading.** -/
theorem eventually_straightened (ht : γ.IsEndTimed) (hloop : ∀ i, ContDiff ℝ ∞ (γ.loop i))
    (hh : ∀ j, ContDiff ℝ ∞ (h j)) (hhγ : ∀ j, EqOn (h j) (γ.edge j) (Icc 0 1))
    (hH : ∀ z ∈ γ.framedPoints, ContDiffAt ℝ ∞ H z.1)
    (hfl : ∀ i t, γ.loopFraming i t = H (γ.loop i t))
    (hfe : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, γ.edgeFraming j t = H (γ.edge j t)) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      γ.Near μ (γ.straightened H h τ δ) ∧ (γ.straightened H h τ δ).IsShaped := by
  have hperH : ∀ i, Function.Periodic (fun t => H (γ.loop i t)) 1 := fun i t => by
    simp only [hγ.loop_periodic i t]
  have hloopH : ∀ i, ContDiff ℝ ∞ fun t => H (γ.loop i t) := fun i => by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    obtain ⟨s, hs, he⟩ := Function.Periodic.exists_mem_Ico₀ (hγ.loop_periodic i) one_pos t
    exact ContDiffAt.comp (g := H) t (by
        rw [he]
        exact hH _ (γ.loop_mem_framedPoints i (Ico_subset_Icc_self hs) (SameFrame.refl _ _)))
      (hloop i).contDiffAt
  have hedgeH : ∀ j, ContDiffOn ℝ ∞ (fun t => H (γ.edge j t)) (Icc 0 1) := fun j t htI =>
    ((hH _ (γ.edge_mem_framedPoints j htI (SameFrame.refl _ _))).comp_contDiffWithinAt t
      (((hh j).contDiffOn (s := Icc 0 1)).congr (fun s hs => (hhγ j hs).symm) t htI))
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (h j) t = γ.edgeVel j t := fun j t htI =>
    (uniqueDiffOn_Icc zero_lt_one t htI).eq_deriv _
      (((hh j).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.congr
        (fun s hs => (hhγ j hs).symm) (hhγ j htI).symm) (hγ.edge_hasDeriv j t htI)
  choose ε hε hεs using fun j =>
    exists_blend_endLine_near (hγ.edge_hasDeriv j) (hγ.edge_continuous j) hμ
  filter_upwards [(eventually_all.2 fun j => eventually_lt_nhds (hε j)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with τ hτ hτ0
  replace hτ0 : (0 : ℝ) < τ := hτ0
  have hw : ∀ x, dist ((-outward x.2) • γ.endTilt τ x) (γ.vel x) ≤ τ := fun x => by
    have hv : γ.vel x = (-outward x.2) • γ.endDir x := by
      rw [← ht.away_eq, Reading.away, smul_smul,
        show -outward x.2 * -outward x.2 = 1 by cases x.2 <;> simp [outward], one_smul]
    rw [hv, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      show |(-outward x.2)| = 1 by cases x.2 <;> simp [outward], one_mul]
    unfold endTilt
    cases N.attach x with
    | inl i => dsimp only; split_ifs <;> simp [Prod.norm_def, hτ0.le, abs_of_pos hτ0]
    | inr v => simp [hτ0.le]
  -- below the level near the vertices
  have hlow : ∀ x v, N.attach x = .inr v → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u, 0 ≤ u → u ≤ 2 * δ →
      (γ.pos x + u • γ.endTilt τ x).2.2 < 1 / 2 := by
    intro x v hx
    have hc : ∀ᶠ u in 𝓝 (0 : ℝ), (γ.pos x + u • γ.endTilt τ x).2.2 < 1 / 2 :=
      ((by fun_prop : Continuous fun u : ℝ => (γ.pos x + u • γ.endTilt τ x).2.2)).continuousAt
        |>.eventually (eventually_lt_nhds (by simpa using hγ.pos_level_lt hx))
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hc
    filter_upwards [Ioo_mem_nhdsGT (half_pos he)] with δ hδ u hu hu'
    exact hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu]; linarith [hδ.2])
  -- the framings near the ends
  have hfr : ∀ x : Fin N.edges × Bool, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      inward x.2 s ≤ 2 * δ → dist (H (γ.edge x.1 s)) (H (γ.pos x)) < μ / 4 := by
    intro x
    obtain ⟨η, hη, hc⟩ := Metric.continuousWithinAt_iff.1
      ((hedgeH x.1).continuousOn _ (endTime_mem_unit x.2)) (μ / 4) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with δ hδ s hs hu
    refine hc hs ?_
    rw [Real.dist_eq, ← inward_eq_abs _ hs]
    linarith [hδ.2]
  filter_upwards [eventually_all.2 fun j => hεs j (fun b => (-outward b) • γ.endTilt τ (j, b))
      fun b => (hw (j, b)).trans_lt (hτ j),
    eventually_all.2 fun x => eventually_all.2 fun v => eventually_imp_distrib_left.2 (hlow x v),
    eventually_all.2 hfr, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with δ hnear hlow hfr hδ
  obtain ⟨hδ0, hδ4⟩ := hδ
  set D := γ.straightened H h τ δ with hD
  have hend := fun x => straightened_end (γ := γ) (H := H) (h := h) (τ := τ) hδ0 hδ4.le x
  have hv : ∀ x, D.reading.vel x = (-outward x.2) • γ.endTilt τ x := fun x => by
    rw [← (hend x).2.1, Drawing.away, smul_smul,
      show -outward x.2 * -outward x.2 = 1 by cases x.2 <;> simp [outward], one_smul]
  have hsm : D.IsSmooth :=
    { loop_contDiff := hloop
      loopFraming_contDiff := hloopH
      edge_contDiff := fun j => contDiff_blend hδ0 hδ4.le
        (L := fun b => endLine (γ.pos (j, b)) ((-outward b) • γ.endTilt τ (j, b)) b)
        (hh j).contDiffOn fun b => contDiff_endLine _ _ _
      edgeFraming_contDiff := fun j => contDiff_blend hδ0 hδ4.le
        (L := fun b _ => H (γ.pos (j, b))) (hedgeH j) fun b => contDiff_const }
  have hperv : ∀ i s, deriv (γ.loop i) s = γ.loopVel i s := fun i s => (hγ.loop_hasDeriv i s).deriv
  refine ⟨⟨fun i s _ => ⟨by rw [hD]; simpa [straightened] using hμ, ?_, ?_⟩, fun j s hs => ?_⟩,
    { toIsSmooth := hsm
      placed := ?_
      straight := ⟨δ, hδ0, fun x s hs => ?_⟩
      end_outward := fun i => ?_ }⟩
  · show dist (deriv (γ.loop i) s) (γ.loopVel i s) < μ
    rw [hperv, dist_self]
    exact hμ
  · show dist (H (γ.loop i s)) (γ.loopFraming i s) < μ
    rw [hfl, dist_self]
    exact hμ
  · obtain ⟨ρ, hρ, hb⟩ := hnear j
    obtain ⟨h1, h2⟩ := hb (h j) (hh j) (fun t htI => ⟨by rw [hhγ j htI, dist_self]; exact hρ.le,
      by rw [hvel j t htI, dist_self]; exact hρ.le⟩) s hs
    refine ⟨h1, h2, ?_⟩
    rw [hfe j s hs, dist_eq_norm]
    refine (norm_blend_sub_le hδ0 (r := μ / 4) (by positivity) fun b hu => ?_).trans_lt
      (by linarith)
    rw [← dist_eq_norm, dist_comm]
    exact (hfr (j, b) s hs hu).le
  · refine
      { loop_periodic := hγ.loop_periodic
        loopVel_periodic := fun i s => by
          show deriv (γ.loop i) (s + 1) = deriv (γ.loop i) s
          rw [hperv, hperv, hγ.loopVel_periodic]
        loopFraming_periodic := fun i s => hperH i s
        joined := fun x y v hx hy => by
          rw [(hend x).1, (hend y).1, (hend x).2.2, (hend y).2.2]
          exact ⟨(hγ.joined x y v hx hy).1, congrArg H (hγ.joined x y v hx hy).1⟩
        end_level := fun i => by rw [(hend _).1]; exact hγ.end_level i
        end_framing := fun i => by
          obtain ⟨r, hr, e⟩ := hγ.end_framing i
          refine ⟨r, hr, ?_⟩
          rw [(hend _).2.2, ← e]
          exact (hfe _ _ (endTime_mem_unit _)).symm
        loop_below := hγ.loop_below
        edge_below := fun j s hs hfree => ?_ }
    have hL : ∀ b, endWeight δ b s ≠ 0 →
        (endLine (γ.pos (j, b)) ((-outward b) • γ.endTilt τ (j, b)) b s).2.2 < 1 / 2 := by
      intro b hb
      have hu : inward b s ≤ 2 * δ := le_of_not_gt fun hh' => hb (endWeight_of_ge hδ0 hh'.le)
      have hu0 : 0 ≤ inward b s := by rw [inward_eq_abs b hs]; exact abs_nonneg _
      rw [← intoTime_inward b s, endLine_intoTime]
      rcases hx : N.attach (j, b) with i | v
      · have hne : 0 < inward b s := hu0.lt_of_ne fun hh' => hfree b i (by
          rw [inward_eq_abs b hs] at hh'
          exact sub_eq_zero.1 (abs_eq_zero.1 hh'.symm)) hx
        have hlev : (γ.pos (j, b)).2.2 = 1 / 2 := (hγ.pos_level_iff _).2 ⟨i, hx⟩
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hlev]
        nlinarith [mul_neg_of_pos_of_neg hne (hγ.endTilt_level_neg hτ0 hx)]
      · exact hlow (j, b) v hx _ hu0 hu
    show (blend δ (h j) _ s).2.2 < 1 / 2
    by_cases hmid : ∀ b, δ < inward b s
    · simp only [blend, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact weighted_lt (endWeight_nonneg _ _ _) (endWeight_nonneg _ _ _)
        (endWeight_add_le hδ0 hδ4.le s) (by rw [hhγ j hs]; exact hγ.edge_below j s hs hfree)
        (hL false) (hL true)
    · push Not at hmid
      obtain ⟨b, hb⟩ := hmid
      rw [blend_of_inward_le hδ0 hδ4.le _ _ hb]
      exact hL b (by rw [endWeight_of_le hδ0 hb]; exact one_ne_zero)
  · have hu : inward x.2 s ≤ δ := by
      refine le_trans ?_ hs
      rw [sub_endTime_eq_neg x.2 s, abs_neg, abs_mul,
        show |outward x.2| = 1 by cases x.2 <;> simp [outward], one_mul]
      exact le_abs_self _
    rw [(hend x).1, (hend x).2.2, hv x]
    exact straightened_of_le hδ0 hδ4.le x hu
  · rw [hv]
    have := hγ.endTilt_level_neg hτ0 (x := N.freeEnd i) ((N.attach_eq_inl _ _).2 rfl)
    cases hb : (N.freeEnd i).2 <;> simp [outward] at this ⊢ <;> linarith

end Reading

end Skein.SLnCounit

end
