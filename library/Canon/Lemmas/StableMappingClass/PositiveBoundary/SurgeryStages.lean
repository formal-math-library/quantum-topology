import Canon.Lemmas.StableMappingClass.PositiveBoundary.Profiles
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The stages of the surgery on a disc

At the weight `u` up to one half, the disc is flattened, the main sheet dips and the trough comes
down.  From one half on, the inner cylinder moves to the main sheet and is joined to it.  The
changes of height of the sheets are functions of the squared radius `σ`, of the difference `g` of
the level of the disc and the old height, and of the weight.

## Main definitions

* `StableMappingClass.PositiveBoundary.Profile.dipParam`, `troughParam`, `joinParam`.
* `StableMappingClass.PositiveBoundary.Profile.earlyUp`, `lateUp`, `lateSide`.

## Main results

* `StableMappingClass.PositiveBoundary.Profile.lateUp_half_of_ge`, `lateUp_half_of_lt`: the two
  stages agree at one half.
* the limits at the ends of the domains, and smoothness inside.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace StableMappingClass.PositiveBoundary.Profile

/-- The parameters of flattening and dipping: degree, depth and radius. -/
def dipParam (u : ℝ) : ℝ × ℝ × ℝ := (clamp (6 * u), clamp (6 * u - 1), 3 * clamp (6 * u - 2) - 1)

/-- The parameter of the trough. -/
def troughParam (u : ℝ) : ℝ := clamp ((6 * u - 1) / 2)

/-- The parameters of moving and joining the inner cylinder. -/
def joinParam (u : ℝ) : ℝ × ℝ := (clamp (4 * u - 2), clamp (4 * u - 3))

/-- The rise of the main sheet while it dips. -/
def earlyUp (p : ℝ × ℝ × ℝ) (σ g : ℝ) : ℝ := p.1 * flat σ * g - dip p.2.1 p.2.2 σ

/-- The rise of the main sheet and inner cylinder while they are joined. -/
def lateUp (p : ℝ × ℝ) (σ g : ℝ) : ℝ := flat σ * g + join p.1 p.2 σ

/-- The sideways position of the main sheet and inner cylinder while they are joined. -/
def lateSide (c σ : ℝ) : ℝ := if σ < 2 then 1 - c else 0

/-- The parameters of dipping are continuous. -/
theorem continuous_dipParam : Continuous dipParam :=
  (continuous_clamp.comp (by fun_prop)).prodMk ((continuous_clamp.comp (by fun_prop)).prodMk
    ((continuous_const.mul (continuous_clamp.comp (by fun_prop))).sub continuous_const))

/-- The parameter of the trough is continuous. -/
theorem continuous_troughParam : Continuous troughParam := continuous_clamp.comp (by fun_prop)

/-- The parameters of joining are continuous. -/
theorem continuous_joinParam : Continuous joinParam :=
  (continuous_clamp.comp (by fun_prop)).prodMk (continuous_clamp.comp (by fun_prop))

/-- Without weight nothing is done. -/
theorem dipParam_zero : dipParam 0 = (0, 0, -1) := by
  simp [dipParam, clamp_of_nonpos]

/-- The radius of the dip is at most `2`. -/
theorem dipParam_radius_le (u : ℝ) : (dipParam u).2.2 ≤ 2 := by
  have := (clamp_mem (6 * u - 2)).2
  simp only [dipParam]
  linarith

/-- A dip reaching the disc is a full dip on a flat disc. -/
theorem dipParam_of_radius {u : ℝ} (h : -1 < (dipParam u).2.2) :
    (dipParam u).1 = 1 ∧ (dipParam u).2.1 = 1 := by
  have : 0 < 6 * u - 2 := by
    by_contra hle
    simp [dipParam, clamp_of_nonpos (not_lt.1 hle)] at h
  exact ⟨clamp_of_one_le (by linarith), clamp_of_one_le (by linarith)⟩

/-- A dip starts only on a flat disc. -/
theorem dipParam_flat_or (u : ℝ) : (dipParam u).1 = 1 ∨ (dipParam u).2.1 = 0 := by
  rcases le_total (6 * u) 1 with h | h
  · exact Or.inr (clamp_of_nonpos (by linarith))
  · exact Or.inl (clamp_of_one_le h)

/-- Joining starts only after the inner cylinder has moved. -/
theorem joinParam_of_join {u : ℝ} (h : 0 < (joinParam u).2) : (joinParam u).1 = 1 := by
  refine clamp_of_one_le ?_
  by_contra hle
  simp [joinParam, clamp_of_nonpos (show 4 * u - 3 ≤ 0 by linarith)] at h

/-- At one half the dip is complete. -/
theorem dipParam_half : dipParam (1 / 2) = (1, 1, 2) := by
  norm_num [dipParam, clamp_of_one_le]

/-- At one half the trough has split. -/
theorem troughParam_half : troughParam (1 / 2) = 1 := by
  norm_num [troughParam, clamp_of_one_le]

/-- At one half joining has not started. -/
theorem joinParam_half : joinParam (1 / 2) = (0, 0) := by
  norm_num [joinParam, clamp_of_nonpos]

/-- At full weight joining is over. -/
theorem joinParam_one : joinParam 1 = (1, 1) := by
  norm_num [joinParam, clamp_of_one_le]

/-- The trough at one half is the pair of cylinders. -/
theorem trough_one (σ : ℝ) : trough 1 σ = well σ - 1 / (σ - 2) ^ 2 := by
  simp [trough]

/-- At one half the main sheet agrees. -/
theorem lateUp_half_of_ge {σ g : ℝ} (h : 2 ≤ σ) : lateUp (0, 0) σ g = earlyUp (1, 1, 2) σ g := by
  simp only [lateUp, earlyUp, dip, join_of_ge h]
  ring

/-- At one half the inner cylinder agrees. -/
theorem lateUp_half_of_lt {σ g : ℝ} (h : σ < 2) : lateUp (0, 0) σ g = g + trough 1 σ := by
  simp only [lateUp, join, if_pos h, cut_of_le h.le, flat_of_le (h.le.trans (by norm_num)),
    trough_one]
  ring

/-- The rise while dipping is smooth off the radius of the dip. -/
theorem contDiffOn_earlyUp :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => earlyUp z.2 z.1.1 z.1.2)
      {z | z.2.2.2 < z.1.1} := by
  intro z hz
  have hσ : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => z.1.1 := contDiff_fst.fst
  have hρ : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ => z.2.2.2 := contDiff_snd.snd.snd
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.sub ?_ ?_)
  · exact ((contDiff_snd.fst.mul (contDiff_flat.comp hσ)).mul contDiff_fst.snd).contDiffAt
  · exact (contDiff_snd.snd.fst.mul (contDiff_cut.comp hσ)).contDiffAt.div
      ((hσ.sub hρ).pow 2).contDiffAt (pow_ne_zero 2 (sub_ne_zero.2 (ne_of_gt hz)))

/-- The trough is smooth where its parts are finite. -/
theorem contDiffOn_trough :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => trough z.2 z.1)
      {z | 0 < z.2 ∧ 1 < z.1 ∧ z.1 < 3 ∧ 0 < 1 - z.2 + (z.1 - 2) ^ 2} := by
  intro z hz
  obtain ⟨hb, h₁, h₃, hd⟩ := hz
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.sub (ContDiffAt.add ?_ ?_) ?_)
  · exact (contDiffAt_const.sub contDiffAt_snd).div contDiffAt_snd hb.ne'
  · exact (contDiffAt_well h₁ h₃).comp z contDiffAt_fst
  · exact contDiffAt_snd.div ((contDiff_const.sub contDiff_snd).add
      ((contDiff_fst.sub contDiff_const).pow 2)).contDiffAt hd.ne'

/-- The rise while joining, on one side of `2` or once the cylinder has moved, is smooth. -/
theorem contDiffAt_join_branch {f : (ℝ × ℝ) × ℝ × ℝ → ℝ} {z : (ℝ × ℝ) × ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f z) (hd : 0 < z.2.2 + (z.1.1 - 2) ^ 2) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => flat z.1.1 * z.1.2 +
      (f z - (1 - z.2.2) * cut z.1.1 / (z.2.2 + (z.1.1 - 2) ^ 2))) z := by
  have hσ : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1 := contDiff_fst.fst
  exact ((contDiff_flat.comp hσ).mul contDiff_fst.snd).contDiffAt.add (hf.sub
    (((contDiff_const.sub contDiff_snd.snd).mul (contDiff_cut.comp hσ)).contDiffAt.div
      (contDiff_snd.snd.add ((hσ.sub contDiff_const).pow 2)).contDiffAt hd.ne'))

/-- The rise while joining is smooth on either side of `2`. -/
theorem contDiffOn_lateUp :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => lateUp z.2 z.1.1 z.1.2)
      {z | 1 < z.1.1 ∧ z.1.1 ≠ 2 ∧ 0 < z.2.2 + (z.1.1 - 2) ^ 2} := by
  intro z hz
  obtain ⟨h₁, h₂, hd⟩ := hz
  have hσ : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1 := contDiff_fst.fst
  have hs : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => spike z.1.1) z :=
    ContDiffAt.comp (g := spike) (f := fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1) z
      (contDiffAt_spike h₁.ne') hσ.contDiffAt
  refine ContDiffAt.contDiffWithinAt ?_
  rcases h₂.lt_or_gt with h | h
  · have hw : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => well z.1.1) z :=
      ContDiffAt.comp (g := well) (f := fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1) z
        (contDiffAt_well h₁ (h.trans (by norm_num))) hσ.contDiffAt
    have h1c : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => (1 : ℝ) - z.2.1) z :=
      (contDiff_const.sub contDiff_snd.fst).contDiffAt
    refine (contDiffAt_join_branch ((h1c.mul hw).add
      (contDiff_snd.fst.contDiffAt.mul hs)) hd).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hσ.continuous continuous_const).mem_nhds h] with y hy
    simp only [lateUp, join, if_pos (show y.1.1 < 2 from hy)]
  · refine (contDiffAt_join_branch hs hd).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hσ.continuous).mem_nhds h] with y hy
    simp only [lateUp, join, if_neg (not_lt.2 (le_of_lt (show 2 < y.1.1 from hy)))]

/-- Once the inner cylinder has moved the rise while joining is smooth across `2`. -/
theorem contDiffOn_lateUp_one :
    ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × ℝ => lateUp (1, z.2.2) z.1.1 z.1.2)
      {z | 1 < z.1.1 ∧ 0 < z.2.2} := by
  intro z hz
  obtain ⟨h₁, hk⟩ := hz
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_join_branch
    ((contDiffAt_spike h₁.ne').comp z contDiff_fst.fst.contDiffAt)
      (add_pos_of_pos_of_nonneg hk (sq_nonneg _))).congr_of_eventuallyEq ?_)
  exact Eventually.of_forall fun y => by simp [lateUp, join]

variable {α : Type*} {l : Filter α} {b σ : α → ℝ}

/-- A positive quantity over one tending to zero from above tends to infinity. -/
theorem tendsto_div_atTop {f g : α → ℝ} {C : ℝ} (hC : 0 < C) (hf : Tendsto f l (𝓝 C))
    (hg : Tendsto g l (𝓝 0)) (hpos : ∀ᶠ x in l, 0 < g x) :
    Tendsto (fun x => f x / g x) l atTop :=
  hf.pos_mul_atTop hC (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hg, hpos⟩))

/-- The dip escapes at its radius. -/
theorem tendsto_dip {θ ρ : α → ℝ} {σ₀ : ℝ} (hσ : Tendsto σ l (𝓝 σ₀)) (hρ : Tendsto ρ l (𝓝 σ₀))
    (hθ : Tendsto θ l (𝓝 1)) (h₂ : σ₀ ≤ 2) (hlt : ∀ᶠ x in l, ρ x < σ x) :
    Tendsto (fun x => dip (θ x) (ρ x) (σ x)) l atTop := by
  refine tendsto_div_atTop zero_lt_one ?_ ?_ (hlt.mono fun x hx => pow_pos (sub_pos.2 hx) 2)
  · simpa [cut_of_le h₂] using hθ.mul ((contDiff_cut.continuous.tendsto σ₀).comp hσ)
  · simpa using (hσ.sub hρ).pow 2

/-- The well escapes at its poles. -/
theorem tendsto_well {σ₀ : ℝ} (hσ : Tendsto σ l (𝓝 σ₀)) (h : σ₀ = 1 ∨ σ₀ = 3)
    (hin : ∀ᶠ x in l, 1 < σ x ∧ σ x < 3) : Tendsto (fun x => well (σ x)) l atTop := by
  refine tendsto_div_atTop two_pos tendsto_const_nhds ?_
    (hin.mono fun x hx => by nlinarith [hx.1, hx.2])
  have : (1 : ℝ) - (σ₀ - 2) ^ 2 = 0 := by rcases h with rfl | rfl <;> norm_num
  exact this ▸ tendsto_const_nhds.sub ((hσ.sub_const 2).pow 2)

/-- The trough comes from `+∞`. -/
theorem tendsto_trough_start (hb : Tendsto b l (𝓝 0))
    (hin : ∀ᶠ x in l, 0 < b x ∧ 1 < σ x ∧ σ x < 3) :
    Tendsto (fun x => trough (b x) (σ x)) l atTop := by
  refine tendsto_atTop_mono' l ?_ (tendsto_atTop_add_const_right l (-1)
    (tendsto_div_atTop zero_lt_one (by simpa using hb.const_sub 1) hb (hin.mono fun x hx => hx.1)))
  filter_upwards [hin, hb.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with x hx hx'
  have := well_pos hx.2.1 hx.2.2
  have : b x / (1 - b x + (σ x - 2) ^ 2) ≤ 1 :=
    (div_le_one (by nlinarith)).2 (by nlinarith)
  simp only [trough]
  linarith

/-- The trough escapes at its outer poles. -/
theorem tendsto_trough_pole {b₀ σ₀ : ℝ} (hb : Tendsto b l (𝓝 b₀)) (hb₀ : 0 < b₀) (hb₁ : b₀ ≤ 1)
    (hσ : Tendsto σ l (𝓝 σ₀)) (h : σ₀ = 1 ∨ σ₀ = 3) (hin : ∀ᶠ x in l, 1 < σ x ∧ σ x < 3) :
    Tendsto (fun x => trough (b x) (σ x)) l atTop := by
  have hd : (0 : ℝ) < 1 - b₀ + (σ₀ - 2) ^ 2 := by rcases h with rfl | rfl <;> norm_num <;> linarith
  have h₁ : Tendsto (fun x => (1 - b x) / b x) l (𝓝 ((1 - b₀) / b₀)) :=
    (hb.const_sub 1).div hb hb₀.ne'
  have h₃ : Tendsto (fun x => b x / (1 - b x + (σ x - 2) ^ 2)) l
      (𝓝 (b₀ / (1 - b₀ + (σ₀ - 2) ^ 2))) :=
    hb.div ((hb.const_sub 1).add ((hσ.sub_const 2).pow 2)) hd.ne'
  exact ((h₁.add_atTop (tendsto_well hσ h hin)).atTop_add h₃.neg).congr fun x => by
    simp only [trough, sub_eq_add_neg]

/-- The split trough escapes downwards at `2`. -/
theorem tendsto_trough_split (hb : Tendsto b l (𝓝 1)) (hσ : Tendsto σ l (𝓝 2))
    (hpos : ∀ᶠ x in l, 0 < 1 - b x + (σ x - 2) ^ 2) :
    Tendsto (fun x => trough (b x) (σ x)) l atBot := by
  have h₁ : Tendsto (fun x => (1 - b x) / b x + well (σ x)) l (𝓝 2) := by
    have hw : Tendsto (fun x => well (σ x)) l (𝓝 2) := by
      simpa [well, Pi.div_def] using tendsto_const_nhds.div
        (tendsto_const_nhds.sub ((hσ.sub_const 2).pow 2)) (by norm_num : (1 : ℝ) - (2 - 2) ^ 2 ≠ 0)
    simpa using ((hb.const_sub 1).div hb one_ne_zero).add hw
  have h₃ : Tendsto (fun x => b x / (1 - b x + (σ x - 2) ^ 2)) l atTop :=
    tendsto_div_atTop zero_lt_one hb (by simpa using (hb.const_sub 1).add ((hσ.sub_const 2).pow 2))
      hpos
  exact (h₁.add_atBot (tendsto_neg_atTop_atBot.comp h₃)).congr fun x => by
    simp only [trough, Function.comp_apply, sub_eq_add_neg]

variable {c k : α → ℝ}

/-- The joined profile escapes upwards at `1`. -/
theorem tendsto_join_one (hc : ∀ᶠ x in l, c x ∈ Icc (0 : ℝ) 1) (hk : ∀ᶠ x in l, 0 ≤ k x)
    (hσ : Tendsto σ l (𝓝[>] 1)) : Tendsto (fun x => join (c x) (k x) (σ x)) l atTop := by
  refine tendsto_atTop_mono' l ?_
    (tendsto_atTop_add_const_right l (-4) (tendsto_min_well_spike.comp hσ))
  obtain ⟨hσ', hσ''⟩ := tendsto_nhdsWithin_iff.1 hσ
  filter_upwards [hc, hk, hσ'', hσ'.eventually (gt_mem_nhds (show (1 : ℝ) < 3 / 2 by norm_num))]
    with x hcx hkx hx hx'
  have : (1 - k x) / (k x + (σ x - 2) ^ 2) ≤ 4 :=
    (div_le_iff₀ (by nlinarith)).2 (by nlinarith)
  have := spike_le_join (k := k x) hcx hx (show σ x < 2 by linarith)
  simp only [Function.comp_apply]
  linarith

/-- Before joining the main sheet and the inner cylinder escape downwards at `2`. -/
theorem tendsto_join_two (hc : ∀ᶠ x in l, c x ∈ Icc (0 : ℝ) 1) (hk : Tendsto k l (𝓝 0))
    (hσ : Tendsto σ l (𝓝 2)) (hpos : ∀ᶠ x in l, 0 < k x + (σ x - 2) ^ 2) :
    Tendsto (fun x => join (c x) (k x) (σ x)) l atBot := by
  have h₁ : Tendsto (fun x => (1 - k x) * cut (σ x) / (k x + (σ x - 2) ^ 2)) l atTop := by
    refine tendsto_div_atTop zero_lt_one ?_ (by simpa using hk.add ((hσ.sub_const 2).pow 2)) hpos
    simpa [cut_of_le] using (hk.const_sub 1).mul ((contDiff_cut.continuous.tendsto 2).comp hσ)
  refine tendsto_atBot_mono' l ?_
    (tendsto_atBot_add_const_left l 8 (tendsto_neg_atTop_atBot.comp h₁))
  filter_upwards [hc, hσ.eventually (gt_mem_nhds (show (2 : ℝ) < 5 / 2 by norm_num)),
    hσ.eventually (lt_mem_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with x hcx hx hx'
  have hw : well (σ x) ≤ 8 := (div_le_iff₀ (by nlinarith)).2 (by nlinarith)
  have hw' := well_pos (show 1 < σ x by linarith) (show σ x < 3 by linarith)
  have hs : spike (σ x) ≤ 2 := (div_le_iff₀ (by linarith)).2
    (by nlinarith [Real.smoothTransition.le_one (2 - σ x)])
  have hs' := spike_nonneg (show 1 < σ x by linarith)
  simp only [join, Function.comp_apply]
  split_ifs <;> nlinarith [hcx.1, hcx.2]

end StableMappingClass.PositiveBoundary.Profile
