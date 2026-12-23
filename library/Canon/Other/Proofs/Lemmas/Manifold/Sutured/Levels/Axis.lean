import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Window

/-!
# Directions in which a window rises and falls

Over the middle levels of a window the height varies along the lines parallel to the core. So
where it is level along one of them, near the segment to a tip and in the run widened a little, it
rises in the direction of the tip below the middle levels and falls above them. These are open
conditions on the point of the normal disc.

## Main definitions

* `Canon.Sutured.Window.Allows`, `Canon.Sutured.Window.IsAxis`

## Main results

* `Canon.Sutured.exists_coord_tube`, `Canon.Sutured.exists_vector_tube`
* `Canon.Sutured.Window.deriv_line_ne_zero`
* `Canon.Sutured.Window.eventually_isAxis`, `Canon.Sutured.Window.isOpen_setOf_isAxis`
* `Canon.Sutured.Window.eventually_core_crosses`
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

/-- The coordinates of a tube with the angle unrolled are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_unrollTube {f : Circle × ℂ → SphereThree}
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (q : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun p : ℝ × ℂ => f (Circle.exp p.1, p.2)) q := by
  have h := ((TQFT.isLocalDiffeomorph_circleExp.prodMap
    (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) q).comp (g := f) _ _ (hf _)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- A tangent vector at a point of a tube has coordinates in it. -/
theorem exists_coord_tube {f : Circle × ℂ → SphereThree}
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (q : ℝ × ℂ)
    (w : TangentSpace (𝓡 3) (f (Circle.exp q.1, q.2))) :
    ∃ v : ℝ × ℂ, ∀ G : SphereThree → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (f (Circle.exp q.1, q.2)) →
        mvfderiv (𝓡 3) G (f (Circle.exp q.1, q.2)) w =
          fderiv ℝ (fun p : ℝ × ℂ => G (f (Circle.exp p.1, p.2))) q v := by
  have hloc := isLocalDiffeomorphAt_unrollTube hf q
  obtain ⟨v, rfl⟩ := (bijective_differential hloc (by simp)).2 w
  refine ⟨v, fun G hG => ?_⟩
  have h := mfderiv_comp q hG (hloc.contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

/-- Coordinates in a tube give a tangent vector. -/
theorem exists_vector_tube {f : Circle × ℂ → SphereThree}
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (q v : ℝ × ℂ) :
    ∃ w : TangentSpace (𝓡 3) (f (Circle.exp q.1, q.2)), ∀ G : SphereThree → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (f (Circle.exp q.1, q.2)) →
        mvfderiv (𝓡 3) G (f (Circle.exp q.1, q.2)) w =
          fderiv ℝ (fun p : ℝ × ℂ => G (f (Circle.exp p.1, p.2))) q v := by
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => f (Circle.exp p.1, p.2)) q v,
    fun G hG => ?_⟩
  have h := mfderiv_comp q hG
    ((isLocalDiffeomorphAt_unrollTube hf q).contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

namespace Window

variable {K : Knot} (W : Window K)

/-- Over the middle levels the height varies along the lines parallel to the core. -/
theorem deriv_line_ne_zero {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hs : tubeHeight W.tube (s, w) ∈ Icc W.bottom W.top) :
    fderiv ℝ (tubeHeight W.tube) (s, w) (1, 0) ≠ 0 := by
  rw [← deriv_tubeHeight_line W.contMDiff_tube]
  intro h0
  set g : ℝ → ℝ := fun u => tubeHeight W.tube (u, 0)
  have hd : ∀ v : ℂ, DifferentiableAt ℝ (fun u => tubeHeight W.tube (u, v)) s := fun v =>
    DifferentiableAt.comp (g := tubeHeight W.tube) (f := fun u => (u, v)) s
      (W.differentiable_tubeHeight (s, v)) (differentiableAt_id.prodMk (differentiableAt_const v))
  have hg0 : tubeHeight W.tube (s, w) = g s := W.straight.straight _ w hw (.inl hs)
  have hI : g s ∈ Icc W.bottom W.top := hg0 ▸ hs
  have hne : deriv g s ≠ 0 := by
    have h := W.straight.crossing (Circle.exp s) hI
    rw [show (fun t => (W.tube (Circle.exp s * Circle.exp t, 0)).1 3) =
      fun t => g (s + t) by funext t; rw [← Circle.exp_add]; rfl, deriv_comp_const_add] at h
    simpa using h
  -- somewhere as near as wished the line has the height of the core
  set A : Set ℝ := {u | g u ∈ Icc W.bottom W.top}
  have hA : ∃ᶠ u in 𝓝[≠] s, u ∈ A := fun hev => by
    rcases eq_or_lt_of_le hI.1 with e | e
    · refine hne (IsLocalMax.deriv_eq_zero ?_)
      have hlt : ∀ᶠ u in 𝓝 s, g u < W.top :=
        (hd 0).continuousAt.eventually_lt continuousAt_const
          (show g s < W.top by linarith [W.straight.lt])
      filter_upwards [hlt, eventually_nhdsWithin_iff.1 hev] with u hu hu'
      rcases eq_or_ne u s with rfl | hus
      · exact le_rfl
      · exact le_of_not_gt fun h => hu' hus ⟨e.le.trans h.le, hu.le⟩
    rcases eq_or_lt_of_le hI.2 with e' | e'
    · refine hne (IsLocalMin.deriv_eq_zero ?_)
      have hlt : ∀ᶠ u in 𝓝 s, W.bottom < g u :=
        continuousAt_const.eventually_lt (hd 0).continuousAt e
      filter_upwards [hlt, eventually_nhdsWithin_iff.1 hev] with u hu hu'
      rcases eq_or_ne u s with rfl | hus
      · exact le_rfl
      · exact le_of_not_gt fun h => hu' hus ⟨hu.le, h.le.trans e'.le⟩
    · obtain ⟨u, hu, hu'⟩ := (hev.and (nhdsWithin_le_nhds
        ((hd 0).continuousAt.eventually (Icc_mem_nhds e e')))).exists
      exact hu hu'
  have : (𝓝[≠] s ⊓ 𝓟 A).NeBot := frequently_mem_iff_neBot.1 hA
  have hline := (hasDerivAt_iff_tendsto_slope.1 (hd w).hasDerivAt).mono_left
    (inf_le_left : 𝓝[≠] s ⊓ 𝓟 A ≤ _)
  have hcore := (hasDerivAt_iff_tendsto_slope.1 (hd 0).hasDerivAt).mono_left
    (inf_le_left : 𝓝[≠] s ⊓ 𝓟 A ≤ _)
  refine hne ((tendsto_nhds_unique (hcore.congr' ?_) hline).trans h0)
  filter_upwards [mem_inf_of_right (mem_principal_self A)] with u hu
  have hu' : tubeHeight W.tube (u, w) = g u := W.straight.straight _ w hw (.inr hu)
  rw [slope_def_field, slope_def_field, hu', hg0]

/-- The slabs and signs for which a piece in the window is to be monotone: all in the middle, only
rising below it and only falling above it. -/
def Allows (σ a b : ℝ) : Prop :=
  σ ^ 2 = 1 ∧ Icc a b ⊆ Icc W.low W.high ∧ (b ≤ W.top ∨ σ = -1) ∧ (W.bottom ≤ a ∨ σ = 1)

/-- At `w` the height, where it is level along the core and in the run widened by `δ`, moves in
the direction `p` as in every slab the window allows: up below the top and down above the bottom.
Nowhere between is it level. -/
def IsAxis (δ : ℝ) (p w : ℂ) : Prop :=
  ∀ u : ℝ, deriv (fun v => tubeHeight W.tube (v, w)) u = 0 →
    (tubeHeight W.tube (u, w) ∈ Icc (W.low - δ) (W.top + δ) →
      0 < fderiv ℝ (tubeHeight W.tube) (u, w) (0, p)) ∧
    (tubeHeight W.tube (u, w) ∈ Icc (W.bottom - δ) (W.high + δ) →
      fderiv ℝ (tubeHeight W.tube) (u, w) (0, p) < 0)

variable {W}

/-- In a slab that the window allows, widened by less, the height rises along an axis times the
sign of the slab. -/
theorem IsAxis.pos {δ δ' a b σ : ℝ} {p w : ℂ} (h : W.IsAxis δ p w) (hσ : W.Allows σ a b)
    (hab : a ≤ b) (hδ : δ' ≤ δ) {u : ℝ}
    (hz : tubeHeight W.tube (u, w) ∈ Icc (a - δ') (b + δ'))
    (hu : deriv (fun v => tubeHeight W.tube (v, w)) u = 0) :
    0 < σ * fderiv ℝ (tubeHeight W.tube) (u, w) (0, p) := by
  obtain ⟨hσ, hsub, htop, hbottom⟩ := hσ
  obtain ⟨ha, -⟩ := hsub (left_mem_Icc.2 hab)
  obtain ⟨-, hb⟩ := hsub (right_mem_Icc.2 hab)
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · have := htop.resolve_right (by norm_num)
    rw [one_mul]
    exact (h u hu).1 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · have := hbottom.resolve_right (by norm_num)
    have := (h u hu).2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    linarith

variable (W)

/-- An open condition on the widening, the height and its differential holds along whole lines
over an open set of widenings and points of the disc. -/
private theorem isOpen_setOf_forall_line {R : Set (ℝ × ℝ × (ℝ × ℂ →L[ℝ] ℝ))} (hR : IsOpen R) :
    IsOpen {q : ℝ × ℂ |
      ∀ u, (q.1, tubeHeight W.tube (u, q.2), fderiv ℝ (tubeHeight W.tube) (u, q.2)) ∈ R} := by
  have hc := contDiff_tubeHeight W.contMDiff_tube
  have hcont : Continuous fun y : (ℝ × ℂ) × ℝ =>
      (y.1.1, tubeHeight W.tube (y.2, y.1.2), fderiv ℝ (tubeHeight W.tube) (y.2, y.1.2)) :=
    (continuous_fst.comp continuous_fst).prodMk ((hc.continuous.comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).prodMk
        ((hc.continuous_fderiv (by simp)).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  filter_upwards
    [(isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).eventually_forall_of_forall_eventually
    (P := fun q u => (q.1, tubeHeight W.tube (u, q.2), fderiv ℝ (tubeHeight W.tube) (u, q.2)) ∈ R)
    fun u _ => hcont.continuousAt.eventually_mem (hR.mem_nhds (hq u))] with q hq u
  obtain ⟨u', hu', -, e₁, e₂⟩ := tubeHeight_periodic (f := W.tube) u q.2
  rw [← e₁, ← e₂]
  exact hq u' hu'

private theorem isOpen_setOf_isAxis_prod (p : ℂ) :
    IsOpen {q : ℝ × ℂ | W.IsAxis q.1 p q.2} := by
  set R : Set (ℝ × ℝ × (ℝ × ℂ →L[ℝ] ℝ)) := {x | x.2.2 (1, 0) ≠ 0 ∨
    ((x.2.1 < W.low - x.1 ∨ W.top + x.1 < x.2.1 ∨ 0 < x.2.2 (0, p)) ∧
      (x.2.1 < W.bottom - x.1 ∨ W.high + x.1 < x.2.1 ∨ x.2.2 (0, p) < 0))}
  have hR : IsOpen R := by
    have hev : ∀ v : ℝ × ℂ, Continuous fun x : ℝ × ℝ × (ℝ × ℂ →L[ℝ] ℝ) => x.2.2 v := fun v =>
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (continuous_snd.comp continuous_snd)
    simp only [R, ofPred_or, ofPred_and]
    exact (isOpen_ne_fun (hev _) continuous_const).union
      (((isOpen_lt (by fun_prop) (by fun_prop)).union ((isOpen_lt (by fun_prop) (by fun_prop)).union
        (isOpen_lt continuous_const (hev _)))).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).union ((isOpen_lt (by fun_prop) (by fun_prop)).union
        (isOpen_lt (hev _) continuous_const))))
  convert W.isOpen_setOf_forall_line hR using 1
  ext q
  refine forall_congr' fun u => ?_
  simp only [R, mem_ofPred_eq, deriv_tubeHeight_line W.contMDiff_tube, imp_iff_not_or, mem_Icc,
    not_and_or, not_le, ne_eq, or_assoc]

/-- The axes form an open set. -/
theorem isOpen_setOf_isAxis (δ : ℝ) (p : ℂ) : IsOpen {w | W.IsAxis δ p w} :=
  (W.isOpen_setOf_isAxis_prod p).preimage (continuous_const.prodMk continuous_id)

/-- A level point on the core is at no height of the run. -/
private theorem notMem_run {u : ℝ} (hu : deriv (fun v => tubeHeight W.tube (v, (0 : ℂ))) u = 0) :
    tubeHeight W.tube (u, 0) ∉ Icc W.low W.high := fun h =>
  W.noCritical _ h (tubeHeight_core_mem_critical W.seifert.1.isOpenEmbedding
    W.seifert.1.isLocalDiffeomorph W.seifert.1.range_core hu)

/-- In a run widened a little the segment to a tip consists of axes in its direction. -/
theorem eventually_isAxis {p : ℂ} (hp : p ∈ W.tips) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w ∈ segment ℝ (0 : ℂ) p, W.IsAxis δ p w := by
  have hcomp : IsCompact (segment ℝ (0 : ℂ) p) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  refine nhdsWithin_le_nhds (hcomp.eventually_forall_of_forall_eventually
    (P := fun δ w => W.IsAxis δ p w) fun w hw => (W.isOpen_setOf_isAxis_prod p).mem_nhds ?_)
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, s • p = w := by
    rw [segment_eq_image] at hw
    simpa using hw
  intro u hu
  simp only [sub_zero, add_zero]
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp only [zero_smul] at hu ⊢
    exact ⟨fun h => absurd (Icc_subset_Icc_right W.top_lt_high.le h) (W.notMem_run hu),
      fun h => absurd (Icc_subset_Icc_left W.low_lt_bottom.le h) (W.notMem_run hu)⟩
  have hnorm : ‖s • p‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_one₀ hs.2 (norm_nonneg _) (W.norm_tips p hp).2.le
  have hmid : tubeHeight W.tube (u, s • p) ∉ Icc W.bottom W.top := fun h =>
    W.deriv_line_ne_zero hnorm h (by rw [← deriv_tubeHeight_line W.contMDiff_tube]; exact hu)
  refine ⟨fun h => W.rising u p hp s ⟨hs0, hs.2⟩ ⟨h.1, le_of_not_gt fun h' => hmid ⟨h'.le, h.2⟩⟩ hu,
    fun h => W.falling u p hp s ⟨hs0, hs.2⟩ ⟨le_of_not_gt fun h' => hmid ⟨h.1, h'.le⟩, h.2⟩ hu⟩

/-- The core crosses all levels of the run widened a little. -/
theorem eventually_core_crosses : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u,
    tubeHeight W.tube (u, 0) ∈ Icc (W.low - δ) (W.high + δ) →
      fderiv ℝ (tubeHeight W.tube) (u, 0) (1, 0) ≠ 0 := by
  set R : Set (ℝ × ℝ × (ℝ × ℂ →L[ℝ] ℝ)) :=
    {x | x.2.1 < W.low - x.1 ∨ W.high + x.1 < x.2.1 ∨ x.2.2 (1, 0) ≠ 0}
  have hR : IsOpen R := by
    simp only [R, ofPred_or]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).union
      ((isOpen_lt (by fun_prop) (by fun_prop)).union
      (isOpen_ne_fun ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℂ))).continuous.comp
        (continuous_snd.comp continuous_snd)) continuous_const))
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ {q : ℝ × ℂ |
      ∀ u, (q.1, tubeHeight W.tube (u, q.2),
        fderiv ℝ (tubeHeight W.tube) (u, q.2)) ∈ R} := fun u => by
    simp only [R, mem_ofPred_eq, sub_zero, add_zero]
    by_contra! h
    exact W.notMem_run (by rw [deriv_tubeHeight_line W.contMDiff_tube]; exact h.2.2) ⟨h.1, h.2.1⟩
  filter_upwards [nhdsWithin_le_nhds ((Continuous.continuousAt (by fun_prop :
    Continuous fun δ : ℝ => (δ, (0 : ℂ)))).preimage_mem_nhds
      ((W.isOpen_setOf_forall_line hR).mem_nhds h0))] with δ hδ u hu
  rcases hδ u with h | h | h
  · exact absurd hu.1 h.not_ge
  · exact absurd hu.2 h.not_ge
  · exact h

end Window

end Canon.Sutured

end
