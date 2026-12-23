/-
A germ of a homeomorphism of a half-space that fixes the boundary.
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Straightening a germ that fixes the boundary of a half-space

A partial homeomorphism `G` of `E × [0, ∞)` which is the identity on the boundary `E × {0}` is
undone near a boundary point by an isotopy of the half-space which fixes the boundary and is
supported in any given neighbourhood of that point.  In the full line the germ extends by the
identity below the boundary; a dip of the boundary, conjugated by the extension and followed by
the dip undone, is the wanted isotopy, as the extension is the identity on what the dip has
pushed below.

## Main results

* `Topology.exists_isotopy_eventually_inverse`: the isotopy.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace Topology

namespace HalfSpaceGerm

/-- A tent of height one over `[-a, a]`. -/
private def tent (a r : ℝ) : ℝ :=
  max 0 (1 - |r| / a)

/-- The line with a dip of depth `d` at the origin. -/
private def dip (a d r : ℝ) : ℝ :=
  r - d * tent a r

variable {a d d' r r' : ℝ}

private theorem continuous_dip {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => dip a (f x) (g x) := by
  unfold dip tent
  fun_prop

private theorem tent_mem (ha : 0 < a) : tent a r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg r) ha.le))⟩

private theorem tent_eq_zero (ha : 0 < a) (hr : a ≤ |r|) : tent a r = 0 :=
  max_eq_left (sub_nonpos.2 ((one_le_div ha).2 hr))

private theorem abs_tent_sub_le (ha : 0 < a) : |tent a r - tent a r'| ≤ |r - r'| / a := by
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
  rw [show 1 - |r| / a - (1 - |r'| / a) = (|r'| - |r|) / a by ring, abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right
    ((abs_abs_sub_abs_le_abs_sub r' r).trans_eq (abs_sub_comm r' r)) ha.le

private theorem abs_sub_le_of_dip (ha : 0 < a) (hd : d ∈ Icc 0 (a / 2)) :
    |r - r'| ≤ 2 * (|dip a d r - dip a d' r'| + |d - d'|) := by
  have h1 : |d * (tent a r - tent a r')| ≤ |r - r'| / 2 := by
    rw [abs_mul, abs_of_nonneg hd.1]
    calc d * |tent a r - tent a r'| ≤ a / 2 * (|r - r'| / a) :=
          mul_le_mul hd.2 (abs_tent_sub_le ha) (abs_nonneg _) (by positivity)
      _ = |r - r'| / 2 := by field_simp
  have h2 : |(d - d') * tent a r'| ≤ |d - d'| := by
    rw [abs_mul, abs_of_nonneg (tent_mem ha).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (tent_mem ha).2
  have h3 : r - r' = dip a d r - dip a d' r' + d * (tent a r - tent a r') +
      (d - d') * tent a r' := by simp only [dip]; ring
  have := abs_add_three (dip a d r - dip a d' r') (d * (tent a r - tent a r'))
    ((d - d') * tent a r')
  rw [← h3] at this
  linarith

private theorem injective_dip (ha : 0 < a) (hd : d ∈ Icc 0 (a / 2)) :
    Function.Injective (dip a d) := fun r r' h => by
  have := abs_sub_le_of_dip (r := r) (r' := r') (d' := d) ha hd
  simpa [h, sub_eq_zero] using this

private theorem strictMono_dip (ha : 0 < a) (hd : d ∈ Icc 0 (a / 2)) : StrictMono (dip a d) := by
  refine (continuous_dip continuous_const continuous_id).strictMono_of_inj
    (injective_dip ha hd) |>.resolve_right fun h => ?_
  have h0 := h (show (a : ℝ) < a + 1 by linarith)
  simp only [dip, id, tent_eq_zero ha (le_abs_self a),
    tent_eq_zero ha (show a ≤ |a + 1| by rw [abs_of_pos (by linarith)]; linarith)] at h0
  linarith

private theorem surjective_dip (ha : 0 < a) (hd : 0 ≤ d) : Function.Surjective (dip a d) := by
  refine (continuous_dip continuous_const continuous_id).surjective ?_ ?_
  · refine tendsto_atTop_mono (fun r => ?_) (tendsto_atTop_add_const_right _ (-d) tendsto_id)
    show r + -d ≤ dip a d r
    have := mul_le_of_le_one_right hd (tent_mem (r := r) ha).2
    simp only [dip]
    linarith
  · exact tendsto_atBot_mono (fun r => sub_le_self r (mul_nonneg hd (tent_mem ha).1)) tendsto_id

/-- The dip undone. -/
private def rise (a d : ℝ) : ℝ → ℝ :=
  Function.invFun (dip a d)

private theorem dip_rise (ha : 0 < a) (hd : 0 ≤ d) : dip a d (rise a d r) = r :=
  Function.invFun_eq (surjective_dip ha hd r)

private theorem rise_dip (ha : 0 < a) (hd : d ∈ Icc 0 (a / 2)) : rise a d (dip a d r) = r :=
  Function.leftInverse_invFun (injective_dip ha hd) r

private theorem continuous_rise (ha : 0 < a) {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfa : ∀ x, f x ∈ Icc 0 (a / 2)) :
    Continuous fun x => rise a (f x) (g x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_)
    (g := fun y => 2 * (|g y - g x| + |f y - f x|)) (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have := abs_sub_le_of_dip (r := rise a (f y) (g y)) (r' := rise a (f x) (g x)) (d' := f x) ha
    (hfa y)
  rwa [dip_rise ha (hfa y).1, dip_rise ha (hfa x).1] at this

/-- The dip takes the origin down by its depth. -/
private theorem dip_zero : dip a d 0 = -d := by
  simp [dip, tent]

private theorem dip_of_le_abs (ha : 0 < a) (hr : a ≤ |r|) : dip a d r = r := by
  simp [dip, tent_eq_zero ha hr]

private theorem dip_mem (ha : 0 < a) (hd : d ∈ Icc 0 (a / 2)) (hr : |r| ≤ a) :
    |dip a d r| ≤ a := by
  have h := (strictMono_dip ha hd).monotone
  rw [abs_le] at hr ⊢
  have h1 := h hr.1
  have h2 := h hr.2
  rw [dip_of_le_abs ha (show a ≤ |(-a)| by rw [abs_neg, abs_of_pos ha])] at h1
  rw [dip_of_le_abs ha (show a ≤ |a| from le_abs_self a)] at h2
  exact ⟨h1, h2⟩

private theorem rise_mem (ha : 0 < a) (hd : d ∈ Icc 0 (a / 2)) (hr : |r| ≤ a) :
    |rise a d r| ≤ a := by
  by_contra h
  rw [not_le] at h
  have h' := dip_of_le_abs (d := d) ha h.le
  rw [dip_rise ha hd.1] at h'
  rw [← h'] at h
  exact (h.trans_le hr).false

end HalfSpaceGerm

open HalfSpaceGerm

variable {E : Type*} [MetricSpace E]

/-- The projection of the line onto the half line, on the second coordinate. -/
private def clamp (x : E × ℝ) : E × Ici (0 : ℝ) :=
  (x.1, ⟨max x.2 0, mem_Ici.2 (le_max_right _ _)⟩)

/-- A map of the half-space, extended by the identity below the boundary. -/
private def extendBelow (f : E × Ici (0 : ℝ) → E × Ici (0 : ℝ)) (x : E × ℝ) : E × ℝ :=
  ((f (clamp x)).1, ((f (clamp x)).2 : ℝ) + min x.2 0)

private theorem continuous_clamp : Continuous (clamp : E × ℝ → E × Ici (0 : ℝ)) :=
  continuous_fst.prodMk ((continuous_snd.max continuous_const).subtype_mk _)

omit [MetricSpace E] in
private theorem clamp_fst (x : E × ℝ) : (clamp x).1 = x.1 := rfl

omit [MetricSpace E] in
private theorem clamp_snd (x : E × ℝ) : ((clamp x).2 : ℝ) = max x.2 0 := rfl

private theorem coe_nonneg (y : Ici (0 : ℝ)) : (0 : ℝ) ≤ y :=
  mem_Ici.1 y.2

omit [MetricSpace E] in
private theorem clamp_of_nonpos {x : E × ℝ} (h : x.2 ≤ 0) :
    clamp x = (x.1, ⟨0, self_mem_Ici⟩) :=
  Prod.ext rfl (Subtype.ext (max_eq_right h))

omit [MetricSpace E] in
private theorem clamp_coe (y : E × Ici (0 : ℝ)) : clamp (y.1, (y.2 : ℝ)) = y :=
  Prod.ext rfl (Subtype.ext (max_eq_left (coe_nonneg y.2)))

/-- A partial homeomorphism of the half-space that fixes its boundary, extended by the identity
below the boundary. -/
private theorem exists_extendBelow (G : OpenPartialHomeomorph (E × Ici (0 : ℝ)) (E × Ici (0 : ℝ)))
    (hfix : ∀ x ∈ G.source, (x.2 : ℝ) = 0 → G x = x)
    (hzero : ∀ x ∈ G.source, ((G x).2 : ℝ) = 0 → (x.2 : ℝ) = 0) :
    ∃ Φ : OpenPartialHomeomorph (E × ℝ) (E × ℝ), Φ.source = clamp ⁻¹' G.source ∧
      Φ.target = clamp ⁻¹' G.target ∧ (∀ x ∈ Φ.source, x.2 ≤ 0 → Φ x = x) ∧
      (∀ x ∈ Φ.source, 0 < x.2 → 0 < (Φ x).2) ∧
      ∀ y ∈ G.source, Φ (y.1, (y.2 : ℝ)) = ((G y).1, ((G y).2 : ℝ)) := by
  have hfix' : ∀ x ∈ G.target, (x.2 : ℝ) = 0 → G.symm x = x := fun x hx h => by
    have h0 : ((G.symm x).2 : ℝ) = 0 :=
      hzero _ (G.map_target hx) (by rw [G.right_inv hx]; exact h)
    have := hfix _ (G.map_target hx) h0
    rw [G.right_inv hx] at this
    exact this.symm
  have below : ∀ (f : E × Ici (0 : ℝ) → E × Ici (0 : ℝ)) (x : E × ℝ), x.2 ≤ 0 →
      f (clamp x) = clamp x → extendBelow f x = x := fun f x h hf => by
    unfold extendBelow
    rw [hf, clamp_of_nonpos h, min_eq_left h]
    exact Prod.ext rfl (zero_add _)
  have above : ∀ (f : E × Ici (0 : ℝ) → E × Ici (0 : ℝ)) (x : E × ℝ), 0 ≤ x.2 →
      extendBelow f x = ((f (clamp x)).1, ((f (clamp x)).2 : ℝ)) := fun f x h => by
    simp [extendBelow, min_eq_right h]
  have clampExtend : ∀ (f : E × Ici (0 : ℝ) → E × Ici (0 : ℝ)) (x : E × ℝ),
      (x.2 ≤ 0 → f (clamp x) = clamp x) → clamp (extendBelow f x) = f (clamp x) := fun f x hf => by
    rcases le_total x.2 0 with h | h
    · rw [below f x h (hf h), hf h]
    · rw [above f x h, clamp_coe]
  have z0 : ∀ x : E × ℝ, x.2 ≤ 0 → ((clamp x).2 : ℝ) = 0 := fun x h => by
    rw [clamp_snd, max_eq_right h]
  refine ⟨{
      toFun := extendBelow G
      invFun := extendBelow G.symm
      source := clamp ⁻¹' G.source
      target := clamp ⁻¹' G.target
      map_source' := fun x hx => by
        show clamp (extendBelow G x) ∈ G.target
        rw [clampExtend _ x fun h => hfix _ hx (z0 x h)]
        exact G.map_source hx
      map_target' := fun x hx => by
        show clamp (extendBelow G.symm x) ∈ G.source
        rw [clampExtend _ x fun h => hfix' _ hx (z0 x h)]
        exact G.map_target hx
      left_inv' := fun x hx => by
        rcases le_total x.2 0 with h | h
        · rw [below _ x h (hfix _ hx (z0 x h)),
            below _ x h (hfix' _ ((hfix _ hx (z0 x h)) ▸ G.map_source hx) (z0 x h))]
        · rw [above G x h, above G.symm _ (coe_nonneg (G (clamp x)).2), clamp_coe, G.left_inv hx]
          exact Prod.ext rfl (max_eq_left h)
      right_inv' := fun x hx => by
        rcases le_total x.2 0 with h | h
        · rw [below _ x h (hfix' _ hx (z0 x h)),
            below _ x h (hfix _ ((hfix' _ hx (z0 x h)) ▸ G.map_target hx) (z0 x h))]
        · rw [above G.symm x h, above G _ (coe_nonneg (G.symm (clamp x)).2), clamp_coe, G.right_inv hx]
          exact Prod.ext rfl (max_eq_left h)
      open_source := G.open_source.preimage continuous_clamp
      open_target := G.open_target.preimage continuous_clamp
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }, rfl, rfl, fun x hx h => below _ x h (hfix _ hx (z0 x h)),
    fun x hx h => ?_, fun y _ => ?_⟩
  · have := G.continuousOn.comp (continuous_clamp (E := E)).continuousOn
      (mapsTo_preimage clamp G.source)
    exact (continuous_fst.comp_continuousOn this).prodMk
      (((continuous_subtype_val.comp continuous_snd).comp_continuousOn this).add
        (continuous_snd.min continuous_const).continuousOn)
  · have := G.continuousOn_symm.comp (continuous_clamp (E := E)).continuousOn
      (mapsTo_preimage clamp G.target)
    exact (continuous_fst.comp_continuousOn this).prodMk
      (((continuous_subtype_val.comp continuous_snd).comp_continuousOn this).add
        (continuous_snd.min continuous_const).continuousOn)
  · show 0 < (extendBelow G x).2
    rw [above _ x h.le]
    refine lt_of_le_of_ne (coe_nonneg (G (clamp x)).2) fun he => ?_
    have h1 := hzero _ hx he.symm
    rw [clamp_snd, max_eq_left h.le] at h1
    exact h.ne' h1
  · show extendBelow G (y.1, (y.2 : ℝ)) = _
    rw [above _ _ (coe_nonneg y.2), clamp_coe]

variable [ProperSpace E]

/-- **A germ that fixes the boundary is undone by an isotopy.**  A partial homeomorphism `G` of
`E × [0, ∞)` is defined about the boundary point over `e`, fixes the points of the boundary and
carries only those into the boundary.  Then an isotopy of the half-space from the identity, which
fixes the boundary and moves only points of a compact subset of the given neighbourhood `O`, ends
in a homeomorphism that undoes `G` near the point. -/
theorem exists_isotopy_eventually_inverse
    (G : OpenPartialHomeomorph (E × Ici (0 : ℝ)) (E × Ici (0 : ℝ))) {e : E}
    (he : (e, ⟨0, self_mem_Ici⟩) ∈ G.source)
    (hfix : ∀ x ∈ G.source, (x.2 : ℝ) = 0 → G x = x)
    (hzero : ∀ x ∈ G.source, ((G x).2 : ℝ) = 0 → (x.2 : ℝ) = 0)
    {O : Set (E × Ici (0 : ℝ))} (hO : O ∈ 𝓝 (e, ⟨0, self_mem_Ici⟩)) :
    ∃ h : I → (E × Ici (0 : ℝ)) ≃ₜ (E × Ici (0 : ℝ)),
      Continuous (fun p : I × (E × Ici (0 : ℝ)) => h p.1 p.2) ∧
      h 0 = Homeomorph.refl _ ∧ (∀ t x, (x.2 : ℝ) = 0 → h t x = x) ∧
      (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ t, ∀ x ∉ K, h t x = x) ∧
      ∀ᶠ x in 𝓝 (e, ⟨0, self_mem_Ici⟩), h 1 (G x) = x := by
  obtain ⟨Φ, hΦs, hΦt, hΦlow, hΦpos, hΦG⟩ := exists_extendBelow G hfix hzero
  set e₀ : E × Ici (0 : ℝ) := (e, ⟨0, self_mem_Ici⟩) with he₀
  -- the box of the support
  have hn : G.source ∩ interior O ∩ G ⁻¹' interior O ∈ 𝓝 e₀ := by
    refine inter_mem (inter_mem (G.open_source.mem_nhds he) (interior_mem_nhds.2 hO)) ?_
    refine (G.continuousAt he).preimage_mem_nhds ?_
    rw [hfix e₀ he rfl]
    exact interior_mem_nhds.2 hO
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
  set a := ρ with ha_def
  set B : Set (E × ℝ) := Metric.closedBall e ρ ×ˢ Icc (-a) a
  have hBc : IsCompact B := (isCompact_closedBall _ _).prod isCompact_Icc
  have hclampB : ∀ x ∈ B, clamp x ∈ G.source ∧ clamp x ∈ O ∧ G (clamp x) ∈ O := fun x hx => by
    have : clamp x ∈ Metric.closedBall e₀ ρ := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [clamp_fst]
        exact Metric.mem_closedBall.1 hx.1
      rw [Subtype.dist_eq, Real.dist_eq, clamp_snd]
      show |max x.2 0 - 0| ≤ ρ
      rw [sub_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_le hx.2.2 hρ.le
    exact ⟨(hball this).1.1, interior_subset (hball this).1.2, interior_subset (hball this).2⟩
  have hBs : B ⊆ Φ.source := fun x hx => hΦs ▸ (hclampB x hx).1
  -- the depth
  let τ : E → ℝ := fun z => a / 2 * max 0 (min 1 (2 - 2 * dist z e / ρ))
  have hτc : Continuous τ := by fun_prop
  have hτmem : ∀ (t : I) z, (t : ℝ) * τ z ∈ Icc 0 (a / 2) := fun t z => by
    have h2 : max 0 (min 1 (2 - 2 * dist z e / ρ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨mul_nonneg t.2.1 (mul_nonneg (by positivity) (le_max_left _ _)),
      (mul_le_of_le_one_left (mul_nonneg (by positivity) (le_max_left _ _)) t.2.2).trans
        (mul_le_of_le_one_right (by positivity) h2)⟩
  have hτ0 : ∀ z, z ∉ Metric.closedBall e ρ → τ z = 0 := fun z hz => by
    rw [Metric.mem_closedBall, not_le] at hz
    have : 2 - 2 * dist z e / ρ ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hρ]
      linarith
    simp [τ, this]
  -- the dips of the line over each point
  let down : I → E × ℝ → E × ℝ := fun t x => (x.1, dip a ((t : ℝ) * τ x.1) x.2)
  let up : I → E × ℝ → E × ℝ := fun t x => (x.1, rise a ((t : ℝ) * τ x.1) x.2)
  have hdc : Continuous fun p : I × (E × ℝ) => down p.1 p.2 :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_dip (by fun_prop) (continuous_snd.comp continuous_snd))
  have huc : Continuous fun p : I × (E × ℝ) => up p.1 p.2 :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_rise hρ (by fun_prop) (continuous_snd.comp continuous_snd) fun p => hτmem _ _)
  have hud : ∀ t x, up t (down t x) = x := fun t x =>
    Prod.ext rfl (rise_dip hρ (hτmem t x.1))
  have hdu : ∀ t x, down t (up t x) = x := fun t x =>
    Prod.ext rfl (dip_rise hρ (hτmem t x.1).1)
  have hdB : ∀ t x, x ∉ B → down t x = x := fun t x hx => by
    refine Prod.ext rfl ?_
    by_cases h : x.1 ∈ Metric.closedBall e ρ
    · exact dip_of_le_abs hρ (le_of_lt (not_le.1 fun h' => hx ⟨h, abs_le.1 h'⟩))
    · simp [down, dip, hτ0 _ h]
  have huB : ∀ t x, x ∉ B → up t x = x := fun t x hx => by
    conv_lhs => rw [← hdB t x hx]
    exact hud t x
  have hdmem : ∀ t, ∀ x ∈ B, down t x ∈ B := fun t x hx =>
    ⟨hx.1, abs_le.1 (dip_mem hρ (hτmem t _) (abs_le.2 hx.2))⟩
  have humem : ∀ t, ∀ x ∈ B, up t x ∈ B := fun t x hx =>
    ⟨hx.1, abs_le.1 (rise_mem hρ (hτmem t _) (abs_le.2 hx.2))⟩
  -- a map supported in the box, conjugated by the extension
  classical
  let conj : (I → E × ℝ → E × ℝ) → I → E × ℝ → E × ℝ := fun f t x =>
    if x ∈ Φ.target then Φ (f t (Φ.symm x)) else x
  set S := Φ '' B
  have hSc : IsCompact S := hBc.image_of_continuousOn (Φ.continuousOn.mono hBs)
  have hSt : S ⊆ Φ.target := image_subset_iff.2 fun x hx => Φ.map_source (hBs hx)
  have conjId : ∀ f : I → E × ℝ → E × ℝ, (∀ t x, x ∉ B → f t x = x) →
      ∀ t x, x ∉ S → conj f t x = x := fun f hf t x hx => by
    show ite _ _ _ = _
    split_ifs with hxt
    · rw [hf t _ fun h => hx ⟨_, h, Φ.right_inv hxt⟩, Φ.right_inv hxt]
    · rfl
  have conjMem : ∀ f : I → E × ℝ → E × ℝ, (∀ t x, x ∉ B → f t x = x) →
      (∀ t, ∀ x ∈ B, f t x ∈ B) → ∀ t x, x ∈ Φ.target → f t (Φ.symm x) ∈ Φ.source :=
    fun f hf hfB t x hx => by
      by_cases h : Φ.symm x ∈ B
      · exact hBs (hfB t _ h)
      · rw [hf t _ h]
        exact Φ.map_target hx
  have conjCont : ∀ f : I → E × ℝ → E × ℝ, Continuous (fun p : I × (E × ℝ) => f p.1 p.2) →
      (∀ t x, x ∉ B → f t x = x) → (∀ t, ∀ x ∈ B, f t x ∈ B) →
      Continuous fun p : I × (E × ℝ) => conj f p.1 p.2 := fun f hfc hf hfB => by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ Φ.target
    · have h1 : ContinuousOn (fun q : I × (E × ℝ) => Φ (f q.1 (Φ.symm q.2)))
          (Prod.snd ⁻¹' Φ.target) :=
        Φ.continuousOn.comp (hfc.comp_continuousOn (continuousOn_fst.prodMk
          (Φ.continuousOn_symm.comp continuousOn_snd fun q hq => hq)))
          fun q hq => conjMem f hf hfB q.1 q.2 hq
      refine (h1.continuousAt ((Φ.open_target.preimage continuous_snd).mem_nhds hp)).congr
        (eventually_of_mem ((Φ.open_target.preimage continuous_snd).mem_nhds hp) fun q hq => ?_)
      exact (if_pos hq).symm
    · exact continuousAt_snd.congr (eventually_of_mem
        ((hSc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hp (hSt h))
        fun q hq => (conjId f hf q.1 q.2 hq).symm)
  have conjInv : ∀ f g : I → E × ℝ → E × ℝ, (∀ t x, x ∉ B → f t x = x) →
      (∀ t, ∀ x ∈ B, f t x ∈ B) → (∀ t x, g t (f t x) = x) →
      ∀ t x, conj g t (conj f t x) = x := fun f g hf hfB hgf t x => by
    by_cases hx : x ∈ Φ.target
    · have hm := conjMem f hf hfB t x hx
      simp only [conj, if_pos hx, if_pos (Φ.map_source hm), Φ.left_inv hm, hgf, Φ.right_inv hx]
    · simp only [conj, if_neg hx]
  -- the isotopy of the whole line
  let H : I → E × ℝ → E × ℝ := fun t x => up t (conj down t x)
  let H' : I → E × ℝ → E × ℝ := fun t x => conj up t (down t x)
  have hHc : Continuous fun p : I × (E × ℝ) => H p.1 p.2 :=
    huc.comp (continuous_fst.prodMk (conjCont down hdc hdB hdmem))
  have hH'c : Continuous fun p : I × (E × ℝ) => H' p.1 p.2 :=
    (conjCont up huc huB humem).comp (continuous_fst.prodMk hdc)
  have hinv : ∀ t x, H' t (H t x) = x := fun t x => by
    show conj up t (down t (up t (conj down t x))) = x
    rw [hdu]
    exact conjInv down up hdB hdmem hud t x
  have hinv' : ∀ t x, H t (H' t x) = x := fun t x => by
    show up t (conj down t (conj up t (down t x))) = x
    rw [conjInv up down huB humem hdu, hud]
  -- the half-space is kept
  have hdown : ∀ (t : I) (x : E × ℝ), (0 : ℝ) ≤ x.2 ↔
      -((t : ℝ) * τ x.1) ≤ (down t x).2 := fun t x => by
    rw [← (strictMono_dip hρ (hτmem t x.1)).le_iff_le, dip_zero]
  have hΦsign : ∀ u ∈ Φ.source, (0 : ℝ) ≤ (Φ u).2 ↔ 0 ≤ u.2 := fun u hu => by
    rcases le_or_gt u.2 0 with h | h
    · rw [hΦlow u hu h]
    · exact iff_of_true (hΦpos u hu h).le h.le
  have hΦdepth : ∀ (t : I), ∀ u ∈ Φ.source,
      -((t : ℝ) * τ (Φ u).1) ≤ (Φ u).2 ↔ -((t : ℝ) * τ u.1) ≤ u.2 := fun t u hu => by
    rcases le_or_gt u.2 0 with h | h
    · rw [hΦlow u hu h]
    · exact iff_of_true ((neg_nonpos.2 (hτmem t _).1).trans (hΦpos u hu h).le)
        ((neg_nonpos.2 (hτmem t _).1).trans h.le)
  have hHmem : ∀ t x, (0 : ℝ) ≤ (H t x).2 ↔ 0 ≤ x.2 := fun t x => by
    rw [hdown t (H t x), hdu]
    show -((t : ℝ) * τ (conj down t x).1) ≤ _ ↔ _
    by_cases hx : x ∈ Φ.target
    · have hm := conjMem down hdB hdmem t x hx
      simp only [conj, if_pos hx]
      rw [hΦdepth t _ hm]
      show -((t : ℝ) * τ (Φ.symm x).1) ≤ (down t (Φ.symm x)).2 ↔ _
      rw [← hdown, ← hΦsign _ (Φ.map_target hx), Φ.right_inv hx]
    · simp only [conj, if_neg hx]
      rcases le_or_gt 0 x.2 with h | h
      · exact iff_of_true ((neg_nonpos.2 (hτmem t _).1).trans h) h
      · have h0 : τ x.1 = 0 := hτ0 _ fun hz => hx (hΦt ▸ ?_)
        · rw [h0, mul_zero, neg_zero]
        · have h1 := (hclampB (x.1, 0) ⟨hz, by simp [hρ.le]⟩).1
          rw [mem_preimage, clamp_of_nonpos h.le]
          rw [clamp_of_nonpos (show (x.1, (0 : ℝ)).2 ≤ 0 from le_rfl)] at h1
          exact hfix _ h1 rfl ▸ G.map_source h1
  let h : I → (E × Ici (0 : ℝ)) ≃ₜ (E × Ici (0 : ℝ)) := fun t =>
    { toFun := fun x => ((H t (x.1, x.2)).1, ⟨(H t (x.1, x.2)).2, mem_Ici.2 ((hHmem t _).2 (coe_nonneg x.2))⟩)
      invFun := fun x => ((H' t (x.1, x.2)).1,
        ⟨(H' t (x.1, x.2)).2, mem_Ici.2 ((hHmem t _).1 (by rw [hinv']; exact coe_nonneg x.2))⟩)
      left_inv := fun x => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · exact (congrArg Prod.fst (hinv t (x.1, x.2)) :)
        · exact (congrArg Prod.snd (hinv t (x.1, x.2)) :)
      right_inv := fun x => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · exact (congrArg Prod.fst (hinv' t (x.1, x.2)) :)
        · exact (congrArg Prod.snd (hinv' t (x.1, x.2)) :)
      continuous_toFun := by
        have := hHc.comp ((continuous_const (y := t)).prodMk
          (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_snd (X := E)
            (Y := Ici (0 : ℝ))))))
        exact (continuous_fst.comp this).prodMk
          ((continuous_snd.comp this).subtype_mk _)
      continuous_invFun := by
        have := hH'c.comp ((continuous_const (y := t)).prodMk
          (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_snd (X := E)
            (Y := Ici (0 : ℝ))))))
        exact (continuous_fst.comp this).prodMk
          ((continuous_snd.comp this).subtype_mk _) }
  refine ⟨h, ?_, ?_, fun t x hx => ?_, ?_, ?_⟩
  · have := hHc.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd (X := I)
        (Y := E × Ici (0 : ℝ)))))))
    exact (continuous_fst.comp this).prodMk ((continuous_snd.comp this).subtype_mk _)
  · have hd0 : ∀ y, down 0 y = y := fun y => Prod.ext rfl (by simp [down, dip])
    have hu0 : ∀ y, up 0 y = y := fun y => by
      conv_lhs => rw [← hd0 y]
      exact hud 0 y
    refine Homeomorph.ext fun x => ?_
    have key : H 0 (x.1, (x.2 : ℝ)) = (x.1, (x.2 : ℝ)) := by
      show up 0 (conj down 0 _) = _
      rw [hu0]
      show ite _ _ _ = _
      split_ifs with hx
      · rw [hd0, Φ.right_inv hx]
      · rfl
    exact Prod.ext (congrArg Prod.fst key :) (Subtype.ext (congrArg Prod.snd key :))
  · have key : H t (x.1, (x.2 : ℝ)) = (x.1, (x.2 : ℝ)) := by
      show up t (conj down t _) = _
      rw [hx]
      suffices hc : conj down t (x.1, (0 : ℝ)) = down t (x.1, 0) by rw [hc, hud]
      show ite _ _ _ = _
      split_ifs with ht
      · have hs : ((x.1, (0 : ℝ)) : E × ℝ) ∈ Φ.source := by
          rw [hΦt, mem_preimage, clamp_of_nonpos (show (x.1, (0 : ℝ)).2 ≤ 0 from le_rfl)] at ht
          rw [hΦs, mem_preimage, clamp_of_nonpos (show (x.1, (0 : ℝ)).2 ≤ 0 from le_rfl)]
          have h0 := hzero _ (G.map_target ht) (by rw [G.right_inv ht])
          have h1 := hfix _ (G.map_target ht) h0
          rw [G.right_inv ht] at h1
          exact h1 ▸ G.map_target ht
        have hsymm : Φ.symm (x.1, (0 : ℝ)) = (x.1, 0) := by
          conv_lhs => rw [← hΦlow _ hs le_rfl]
          exact Φ.left_inv hs
        rw [hsymm, hΦlow _ ?_ ?_]
        · simpa [hsymm] using conjMem down hdB hdmem t _ ht
        · show dip a _ 0 ≤ 0
          rw [dip_zero]
          exact neg_nonpos.2 (hτmem t _).1
      · refine (hdB t _ fun h => ht ?_).symm
        rw [← hΦlow _ (hBs h) le_rfl]
        exact Φ.map_source (hBs h)
    exact Prod.ext (congrArg Prod.fst key :) (Subtype.ext (congrArg Prod.snd key :))
  · refine ⟨clamp '' (B ∩ {x | 0 ≤ x.2}) ∪ clamp '' (S ∩ {x | 0 ≤ x.2}),
      ((hBc.inter_right (isClosed_le continuous_const continuous_snd)).image
        continuous_clamp).union ((hSc.inter_right (isClosed_le continuous_const
          continuous_snd)).image continuous_clamp), union_subset ?_ ?_, fun t x hx => ?_⟩
    · exact image_subset_iff.2 fun y hy => (hclampB y hy.1).2.1
    · rintro _ ⟨_, ⟨⟨y, hy, rfl⟩, hy0⟩, rfl⟩
      have hy' : (0 : ℝ) ≤ y.2 := (hΦsign y (hBs hy)).1 hy0
      have h1 := hΦG _ (hclampB y hy).1
      rw [show (((clamp y).1, ((clamp y).2 : ℝ)) : E × ℝ) = y from
        Prod.ext rfl (max_eq_left hy')] at h1
      rw [h1, clamp_coe]
      exact (hclampB y hy).2.2
    · have hxS : ((x.1, (x.2 : ℝ)) : E × ℝ) ∉ S := fun hS =>
        hx (Or.inr ⟨_, ⟨hS, coe_nonneg x.2⟩, clamp_coe x⟩)
      have hxB : ((x.1, (x.2 : ℝ)) : E × ℝ) ∉ B := fun hB =>
        hx (Or.inl ⟨_, ⟨hB, coe_nonneg x.2⟩, clamp_coe x⟩)
      have key : H t (x.1, (x.2 : ℝ)) = (x.1, (x.2 : ℝ)) := by
        show up t (conj down t _) = _
        rw [conjId down hdB t _ hxS, huB t _ hxB]
      exact Prod.ext (congrArg Prod.fst key :) (Subtype.ext (congrArg Prod.snd key :))
  · have hN : G.source ∩ {x : E × Ici (0 : ℝ) | dist x.1 e < ρ / 2 ∧ (x.2 : ℝ) < a / 3} ∈ 𝓝 e₀ :=
      (G.open_source.inter
        ((isOpen_lt ((continuous_fst (X := E) (Y := Ici (0 : ℝ))).dist continuous_const)
          continuous_const).inter (isOpen_lt (continuous_subtype_val.comp
            (continuous_snd (X := E) (Y := Ici (0 : ℝ)))) continuous_const))).mem_nhds
        ⟨he, show dist e e < ρ / 2 by rw [dist_self]; positivity,
          show (0 : ℝ) < a / 3 by positivity⟩
    filter_upwards [hN] with x hx
    obtain ⟨hxs, hxd, hxr⟩ := hx
    have hxΦ : ((x.1, (x.2 : ℝ)) : E × ℝ) ∈ Φ.source := by
      rw [hΦs, mem_preimage, clamp_coe]
      exact hxs
    have hneg : (down 1 (x.1, (x.2 : ℝ))).2 ≤ 0 := by
      have hx0 : (0 : ℝ) ≤ x.2 := coe_nonneg x.2
      have hτ1 : τ x.1 = a / 2 := by
        have h2 : 1 ≤ 2 - 2 * dist x.1 e / ρ := by
          rw [le_sub_comm, div_le_iff₀ hρ]
          linarith
        simp [τ, h2]
      show dip a _ _ ≤ 0
      have : (x.2 : ℝ) / a ≤ 1 := by
        rw [div_le_one hρ]
        linarith
      simp only [dip, tent, abs_of_nonneg hx0, Icc.coe_one, one_mul, hτ1,
        max_eq_right (sub_nonneg.2 this)]
      have : a / 2 * (1 - (x.2 : ℝ) / a) = a / 2 - (x.2 : ℝ) / 2 := by field_simp
      linarith
    have key : H 1 ((G x).1, ((G x).2 : ℝ)) = (x.1, (x.2 : ℝ)) := by
      show up 1 (conj down 1 _) = _
      rw [← hΦG x hxs]
      suffices hc : conj down 1 (Φ (x.1, (x.2 : ℝ))) = down 1 (x.1, (x.2 : ℝ)) by rw [hc, hud]
      show ite _ _ _ = _
      rw [if_pos (Φ.map_source hxΦ), Φ.left_inv hxΦ, hΦlow _ ?_ hneg]
      have := conjMem down hdB hdmem 1 _ (Φ.map_source hxΦ)
      rwa [Φ.left_inv hxΦ] at this
    exact Prod.ext (congrArg Prod.fst key :) (Subtype.ext (congrArg Prod.snd key :))

end Topology

end
