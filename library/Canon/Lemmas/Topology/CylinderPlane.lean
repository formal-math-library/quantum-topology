/-
The two ends of the cylinder, and the cylinder as the plane without the origin.
-/
import Canon.Lemmas.Topology.SphereMappingClass.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The cylinder and the plane without the origin

A homeomorphism of `Circle × ℝ` keeps or exchanges the two ends.  In the coordinates
`(θ, t) ↦ exp t • θ` the cylinder is the plane without the origin, and a homeomorphism which keeps
the ends extends to the plane by `0 ↦ 0`.

## Main statements

* `Homeomorph.tendsto_snd_atTop_or_atBot`: the ends of `Circle × ℝ` are kept or exchanged.
* `Homeomorph.tendsto_snd_comap_atBot`, `Homeomorph.tendsto_snd_symm_comap_atTop`: keeping one
  end, a homeomorphism keeps the other, and so does its inverse.
* `Homeomorph.planeExtend`: the extension to the plane.
-/

open Filter Set Topology

noncomputable section

namespace Homeomorph

/-! ### The ends of the cylinder -/

/-- Far out at one end a homeomorphism of the cylinder is beyond a given height on one side. -/
theorem exists_forall_snd_apply_gt (k : Circle × ℝ ≃ₜ Circle × ℝ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ N : ℝ, (∀ p : Circle × ℝ, N < p.2 → R < (k p).2) ∨
      ∀ p : Circle × ℝ, N < p.2 → (k p).2 < -R := by
  have hK : IsCompact (k ⁻¹' (univ ×ˢ Icc (-R) R)) :=
    k.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)
  obtain ⟨N, hN⟩ := (hK.image continuous_snd).bddAbove
  refine ⟨N, ?_⟩
  have hS : IsPreconnected ((fun p => (k p).2) '' (univ ×ˢ Ioi N)) :=
    (isPreconnected_univ.prod isPreconnected_Ioi).image _
      (continuous_snd.comp k.continuous).continuousOn
  have hout : ∀ p : Circle × ℝ, N < p.2 → (k p).2 ∉ Icc (-R) R := fun p hp h =>
    not_le.2 hp (hN ⟨p, ⟨mem_univ _, h⟩, rfl⟩)
  by_contra hcon
  simp only [not_or, not_forall, not_lt] at hcon
  obtain ⟨⟨p, hp, hpR⟩, ⟨q, hq, hqR⟩⟩ := hcon
  have hlow : (k p).2 < -R := not_le.1 fun h => hout p hp ⟨h, hpR⟩
  have hhigh : R < (k q).2 := not_le.1 fun h => hout q hq ⟨hqR, h⟩
  have hmem : R ∈ (fun p => (k p).2) '' (univ ×ˢ Ioi N) :=
    hS.Icc_subset ⟨p, ⟨mem_univ _, hp⟩, rfl⟩ ⟨q, ⟨mem_univ _, hq⟩, rfl⟩
      ⟨by linarith, hhigh.le⟩
  obtain ⟨x, hx, hxR⟩ := hmem
  exact hout x hx.2 ⟨by linarith [show (k x).2 = R from hxR], (show (k x).2 = R from hxR).le⟩

/-- One end goes to one end. -/
theorem tendsto_snd_comap_atTop (k : Circle × ℝ ≃ₜ Circle × ℝ) :
    Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atTop ∨
      Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atBot := by
  obtain ⟨N₀, h₀⟩ := exists_forall_snd_apply_gt k 0 le_rfl
  rcases h₀ with h₀ | h₀
  · refine Or.inl (tendsto_atTop.2 fun b => ?_)
    obtain ⟨N, hN⟩ := exists_forall_snd_apply_gt k (max b 0) (le_max_right _ _)
    rcases hN with hN | hN
    · exact ((eventually_gt_atTop N).comap _).mono fun p hp =>
        (le_max_left b 0).trans (hN p hp).le
    · have h1 := h₀ (1, max N N₀ + 1) (by linarith [le_max_right N N₀])
      have h2 := hN (1, max N N₀ + 1) (by linarith [le_max_left N N₀])
      linarith [le_max_right b 0]
  · refine Or.inr (tendsto_atBot.2 fun b => ?_)
    obtain ⟨N, hN⟩ := exists_forall_snd_apply_gt k (max (-b) 0) (le_max_right _ _)
    rcases hN with hN | hN
    · have h1 := h₀ (1, max N N₀ + 1) (by linarith [le_max_right N N₀])
      have h2 := hN (1, max N N₀ + 1) (by linarith [le_max_left N N₀])
      linarith [le_max_right (-b) 0]
    · exact ((eventually_gt_atTop N).comap _).mono fun p hp => show (k p).2 ≤ b by
        linarith [hN p hp, le_max_left (-b) 0]

/-- **The ends of the cylinder.**  A homeomorphism of `Circle × ℝ` keeps its two ends or exchanges
them. -/
theorem tendsto_snd_atTop_or_atBot (k : Circle × ℝ ≃ₜ Circle × ℝ) :
    (Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atTop ∧
        Tendsto (Prod.snd ∘ k) (comap Prod.snd atBot) atBot) ∨
      Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atBot ∧
        Tendsto (Prod.snd ∘ k) (comap Prod.snd atBot) atTop := by
  let flip : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)
  have hflip : Tendsto flip (comap Prod.snd atBot) (comap Prod.snd atTop) :=
    tendsto_comap_iff.2 (tendsto_neg_atBot_atTop.comp tendsto_comap)
  have hbot : Tendsto (Prod.snd ∘ k) (comap Prod.snd atBot) atTop ∨
      Tendsto (Prod.snd ∘ k) (comap Prod.snd atBot) atBot := by
    have hcongr : ∀ p, k p = (flip.trans k) (flip p) := fun p =>
      congrArg k (Prod.ext rfl (neg_neg p.2).symm)
    rcases tendsto_snd_comap_atTop (flip.trans k) with h | h
    · exact Or.inl ((h.comp hflip).congr fun p => congrArg Prod.snd (hcongr p).symm)
    · exact Or.inr ((h.comp hflip).congr fun p => congrArg Prod.snd (hcongr p).symm)
  -- both ends cannot go to the same end
  have not_both : ∀ s : ℝ → ℝ, Continuous s → Function.Surjective s →
      Tendsto (fun p => s (k p).2) (comap Prod.snd atTop) atTop →
      Tendsto (fun p => s (k p).2) (comap Prod.snd atBot) atTop → False := by
    intro s hs hsurj ht hb
    obtain ⟨U, hU, hU'⟩ := mem_comap.1 (ht (Ici_mem_atTop (0 : ℝ)))
    obtain ⟨L, hL, hL'⟩ := mem_comap.1 (hb (Ici_mem_atTop (0 : ℝ)))
    obtain ⟨T, hT⟩ := mem_atTop_sets.1 hU
    obtain ⟨B, hB⟩ := mem_atBot_sets.1 hL
    obtain ⟨c, hc⟩ := ((isCompact_univ.prod (isCompact_Icc (a := B) (b := T))).image
      (hs.comp (continuous_snd.comp k.continuous))).bddBelow
    obtain ⟨y, hy⟩ := hsurj (min c 0 - 1)
    have hp : s (k (k.symm ((1 : Circle), y))).2 = min c 0 - 1 := by
      rw [k.apply_symm_apply, hy]
    rcases le_or_gt T (k.symm ((1 : Circle), y)).2 with h | h
    · have h1 : (0 : ℝ) ≤ _ := hU' (hT _ h)
      linarith [min_le_right c 0]
    rcases le_or_gt (k.symm ((1 : Circle), y)).2 B with h' | h'
    · have h1 : (0 : ℝ) ≤ _ := hL' (hB _ h')
      linarith [min_le_right c 0]
    · have h1 : c ≤ _ := hc ⟨_, ⟨mem_univ _, h'.le, h.le⟩, rfl⟩
      simp only [Function.comp_apply] at h1
      linarith [min_le_left c 0]
  rcases tendsto_snd_comap_atTop k with ht | ht <;> rcases hbot with hb | hb
  · exact (not_both id continuous_id Function.surjective_id ht hb).elim
  · exact Or.inl ⟨ht, hb⟩
  · exact Or.inr ⟨ht, hb⟩
  · exact (not_both Neg.neg continuous_neg neg_surjective (tendsto_neg_atBot_atTop.comp ht)
      (tendsto_neg_atBot_atTop.comp hb)).elim

/-! ### The cylinder as the plane without the origin -/

/-- A point of the cylinder in the plane. -/
def toPlane (p : Circle × ℝ) : ℂ :=
  (Real.exp p.2 : ℂ) * p.1

/-- A point of the plane on the cylinder. -/
def toCylinder (z : ℂ) : Circle × ℝ :=
  (Circle.exp z.arg, Real.log ‖z‖)

theorem norm_toPlane (p : Circle × ℝ) : ‖toPlane p‖ = Real.exp p.2 := by
  simp [toPlane, Circle.norm_coe]

theorem toPlane_ne_zero (p : Circle × ℝ) : toPlane p ≠ 0 := by
  simp [toPlane]

theorem continuous_toPlane : Continuous toPlane := by
  unfold toPlane
  fun_prop

theorem toCylinder_toPlane (p : Circle × ℝ) : toCylinder (toPlane p) = p :=
  Prod.ext (Circle.exp_arg_ofReal_mul_coe (Real.exp_pos _) _)
    (by simp [toCylinder, norm_toPlane])

theorem toPlane_toCylinder {z : ℂ} (hz : z ≠ 0) : toPlane (toCylinder z) = z := by
  simp only [toPlane, toCylinder, Circle.coe_exp_arg hz]
  rw [Real.exp_log (norm_pos_iff.2 hz)]
  exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))

theorem continuousAt_toCylinder {z : ℂ} (hz : z ≠ 0) : ContinuousAt toCylinder z :=
  (Circle.continuousAt_exp_arg hz).prodMk
    (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hz))

open Classical in
/-- A map of the cylinder on the plane, keeping the origin. -/
def planeMap (k : Circle × ℝ → Circle × ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else toPlane (k (toCylinder z))

theorem planeMap_planeMap {k k' : Circle × ℝ → Circle × ℝ} (h : ∀ p, k' (k p) = p)
    (z : ℂ) : planeMap k' (planeMap k z) = z := by
  by_cases hz : z = 0
  · simp [planeMap, hz]
  · simp [planeMap, hz, toPlane_ne_zero, toCylinder_toPlane, h, toPlane_toCylinder hz]

theorem continuous_planeMap {k : Circle × ℝ → Circle × ℝ} (hk : Continuous k)
    (hb : Tendsto (Prod.snd ∘ k) (comap Prod.snd atBot) atBot) : Continuous (planeMap k) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have h0 : planeMap k 0 = 0 := if_pos rfl
    rw [h0, tendsto_zero_iff_norm_tendsto_zero]
    have hlog : Tendsto (fun w : ℂ => (toCylinder w).2) (𝓝[≠] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
    refine (Real.tendsto_exp_atBot.comp (hb.comp (tendsto_comap_iff.2 hlog))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [mem_compl_iff, mem_singleton_iff] at hw
    simp only [planeMap, if_neg hw, norm_toPlane]
    rfl
  · refine (continuous_toPlane.continuousAt.comp
      (hk.continuousAt.comp (continuousAt_toCylinder hz))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [planeMap, hw]

/-- A homeomorphism of the cylinder that keeps one end keeps the other. -/
theorem tendsto_snd_comap_atBot (k : Circle × ℝ ≃ₜ Circle × ℝ)
    (hk : Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atTop) :
    Tendsto (Prod.snd ∘ k) (comap Prod.snd atBot) atBot := by
  have : NeBot (comap (Prod.snd : Circle × ℝ → ℝ) atTop) :=
    comap_neBot fun U hU =>
      ⟨(1, (Filter.nonempty_of_mem hU).choose), (Filter.nonempty_of_mem hU).choose_spec⟩
  exact ((tendsto_snd_atTop_or_atBot k).resolve_right fun h =>
    hk.not_tendsto disjoint_atTop_atBot h.1).2

/-- The inverse of a homeomorphism of the cylinder that keeps the ends keeps the ends. -/
theorem tendsto_snd_symm_comap_atTop (k : Circle × ℝ ≃ₜ Circle × ℝ)
    (hk : Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atTop) :
    Tendsto (Prod.snd ∘ k.symm) (comap Prod.snd atTop) atTop := by
  have : NeBot (comap (Prod.snd : Circle × ℝ → ℝ) atTop) :=
    comap_neBot fun U hU =>
      ⟨(1, (Filter.nonempty_of_mem hU).choose), (Filter.nonempty_of_mem hU).choose_spec⟩
  rcases tendsto_snd_atTop_or_atBot k.symm with h | h
  · exact h.1
  · have h' := (tendsto_snd_comap_atBot k hk).comp (tendsto_comap_iff.2 h.1)
    exact ((tendsto_comap (f := Prod.snd)).not_tendsto disjoint_atTop_atBot
      (h'.congr fun p => congrArg Prod.snd (k.apply_symm_apply p))).elim

/-- The extension to the plane of a homeomorphism of the cylinder that keeps the ends. -/
def planeExtend (k : Circle × ℝ ≃ₜ Circle × ℝ)
    (hk : Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atTop) : ℂ ≃ₜ ℂ where
  toFun := planeMap k
  invFun := planeMap k.symm
  left_inv := planeMap_planeMap k.symm_apply_apply
  right_inv := planeMap_planeMap k.apply_symm_apply
  continuous_toFun := continuous_planeMap k.continuous (tendsto_snd_comap_atBot k hk)
  continuous_invFun := continuous_planeMap k.symm.continuous
    (tendsto_snd_comap_atBot k.symm (tendsto_snd_symm_comap_atTop k hk))

theorem planeExtend_zero (k : Circle × ℝ ≃ₜ Circle × ℝ)
    (hk : Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atTop) : planeExtend k hk 0 = 0 :=
  if_pos rfl

theorem planeExtend_toPlane (k : Circle × ℝ ≃ₜ Circle × ℝ)
    (hk : Tendsto (Prod.snd ∘ k) (comap Prod.snd atTop) atTop) (p : Circle × ℝ) :
    planeExtend k hk (toPlane p) = toPlane (k p) := by
  show planeMap k (toPlane p) = _
  rw [planeMap, if_neg (toPlane_ne_zero p), toCylinder_toPlane]

end Homeomorph

end
