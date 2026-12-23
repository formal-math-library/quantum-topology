/-
Cylinders are units for the gluing of stratified bordisms.
-/
import Canon.Lemmas.OrientedStratified.GluingLaws
import Canon.Lemmas.OrientedStratified.UnitLine

/-!
# Cylinders are units

A cylinder glued to an end is the half line with the coordinate of
`OrientedStratified.UnitLine.line`, which absorbs it into the collar of that end.

* `OrientedStratified.Absorb.exists_homeomorph`: the absorption of an extended collar.
* `OrientedStratified.Bord.cylinder_comp`, `OrientedStratified.Bord.comp_cylinder`: the cylinders
  are units up to equivalence.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped NNReal ContDiff

noncomputable section

universe u

namespace OrientedStratified

namespace Absorb

variable {n : ℕ} {N : Closed.{u} n}

/-- The change of coordinate of `OrientedStratified.UnitLine.line` on the half line. -/
def absorb (p : N.carrier × (Ici 0 : Set ℝ)) : N.carrier × (Ici 0 : Set ℝ) :=
  (p.1, ⟨max (UnitLine.line p.2) 0, mem_Ici.2 (le_max_right _ _)⟩)

theorem coe_absorb (p : N.carrier × (Ici 0 : Set ℝ)) :
    ((absorb p).2 : ℝ) = UnitLine.line p.2 := by
  refine max_eq_left ?_
  rcases (show (0 : ℝ) ≤ p.2 from p.2.2).lt_or_eq with h | h
  · exact ((UnitLine.line_pos_iff _).2 h).le
  · exact ((UnitLine.line_eq_zero_iff _).1 h.symm).ge

theorem isOrientedIsoAt_absorb (p : N.carrier × (Ici 0 : Set ℝ)) :
    N.strat.prodHalf.IsOrientedIsoAt N.strat.prodHalf absorb p :=
  N.strat.isOrientedIsoAt_reparam UnitLine.line UnitLine.contDiff_line.contDiffOn
    UnitLine.contDiffOn_line_symm (fun t _ => (UnitLine.line_pos_iff t).symm)
    (fun t _ => UnitLine.line_eq_zero_iff t) p (mem_univ _) absorb
    (fun q _ => ⟨rfl, coe_absorb q⟩) fun t _ => UnitLine.deriv_line_pos t

theorem absorb_injective : Function.Injective (absorb (N := N)) := fun p q h => by
  refine Prod.ext (congrArg Prod.fst h :)
    (Subtype.ext (UnitLine.strictMono_log_profile.injective ?_))
  have h' := congrArg (fun r : N.carrier × (Ici 0 : Set ℝ) => (r.2 : ℝ)) h
  simpa only [coe_absorb, UnitLine.line_apply] using h'

theorem absorb_surjective : Function.Surjective (absorb (N := N)) := by
  rintro ⟨y, t⟩
  obtain ⟨L, hL⟩ := UnitLine.surjective_log_profile t
  change UnitLine.line L = t at hL
  have h : 0 ≤ L := by
    rcases (show (0 : ℝ) ≤ t from t.2).lt_or_eq with h | h
    · exact ((UnitLine.line_pos_iff L).1 (hL ▸ h)).le
    · exact ((UnitLine.line_eq_zero_iff L).2 (hL.trans h.symm)).ge
  exact ⟨(y, ⟨L, mem_Ici.2 h⟩), Prod.ext rfl (Subtype.ext ((coe_absorb _).trans hL))⟩

/-- The coordinate on the extended collar of the point `t` of a collar. -/
def shift (t : (Ici 0 : Set ℝ)) : (Ici 0 : Set ℝ) :=
  ⟨(1 + Real.exp t) / 2, mem_Ici.2 (by positivity)⟩

theorem one_le_shift (t : (Ici 0 : Set ℝ)) : 1 ≤ (shift t : ℝ) := by
  show 1 ≤ (1 + Real.exp (t : ℝ)) / 2
  linarith [Real.one_le_exp (show (0 : ℝ) ≤ t from t.2)]

theorem absorb_shift {y : N.carrier} {t : (Ici 0 : Set ℝ)} (h : 4 ≤ (shift t : ℝ)) :
    absorb (y, shift t) = (y, t) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  rw [coe_absorb, UnitLine.line_of_ge h]
  show Real.log (2 * ((1 + Real.exp t) / 2) - 1) = t
  rw [show (2 : ℝ) * ((1 + Real.exp t) / 2) - 1 = Real.exp t by ring, Real.log_exp]

variable {X W : Type u} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace W] [T2Space W]
  {S : Stratification halfSpace (n + 1) X} {S' : Stratification halfSpace (n + 1) W}
  {T : Stratification halfSpace (n + 1) (N.carrier × (Ici 0 : Set ℝ))}

/-- A space covered by a copy of `W` and by an extension `J` of its collar `c` is isomorphic to
`W`, by a map carrying the germ of `J` at `L = 0` in the coordinate `-log (1 - 2 L)` to that of
`c` and equal to the identity off a compact part of the collar. -/
theorem exists_homeomorph (hT : ∀ p, T.IsOrientedIsoAt T absorb p) (J : StratifiedEmbedding T S)
    (c : StratifiedEmbedding T S') {i : W → X} (hi : Function.Injective i)
    (hiso : ∀ w ∉ range (fun y => c.toFun (y, halfLineZero)), S'.IsOrientedIsoAt S i w)
    (hJ : ∀ y t, i (c.toFun (y, t)) = J.toFun (y, shift t))
    (hcover : range J.toFun ∪ range i = univ)
    (hmeet : ∀ p, J.toFun p ∈ range i → 1 ≤ (p.2 : ℝ)) :
    ∃ H : X ≃ₜ W, (∀ x, S.IsIsoAt S' H x) ∧ (∀ p, H (J.toFun p) = c.toFun (absorb p)) ∧
      ∀ w, (∀ p : N.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) ≤ Real.log 8 → c.toFun p ≠ w) →
        H (i w) = w := by
  classical
  have hout : ∀ w, w ∉ range c.toFun → i w ∉ range J.toFun := by
    rintro w hw ⟨⟨y, L⟩, hp⟩
    have hL : 1 ≤ (L : ℝ) := hmeet _ ⟨w, hp.symm⟩
    let t : (Ici 0 : Set ℝ) := ⟨Real.log (2 * L - 1), mem_Ici.2 (Real.log_nonneg (by linarith))⟩
    refine hw ⟨(y, t), hi ?_⟩
    rw [hJ, ← hp]
    refine congrArg J.toFun (Prod.ext rfl (Subtype.ext ?_))
    show (1 + Real.exp (Real.log (2 * L - 1))) / 2 = L
    rw [Real.exp_log (by linarith)]
    ring
  have hpick : ∀ x ∉ range J.toFun, ∃ w, i w = x ∧ w ∉ range c.toFun := by
    intro x hx
    obtain ⟨w, rfl⟩ : x ∈ range i := (hcover.ge (mem_univ x)).resolve_left hx
    exact ⟨w, rfl, fun ⟨⟨y, t⟩, ht⟩ => hx ⟨(y, shift t), by rw [← hJ, ht]⟩⟩
  let f : X → W := fun x => if h : x ∈ range J.toFun then c.toFun (absorb h.choose)
    else (hpick x h).choose
  have hfJ : ∀ p, f (J.toFun p) = c.toFun (absorb p) := fun p => by
    show dite _ _ _ = _
    rw [dif_pos ⟨p, rfl⟩]
    exact congrArg _ (congrArg absorb (J.injective
      (Exists.choose_spec (⟨p, rfl⟩ : J.toFun p ∈ range J.toFun))))
  have hfi : ∀ w, w ∉ range c.toFun → f (i w) = w := fun w hw => by
    show dite _ _ _ = _
    rw [dif_neg (hout w hw)]
    exact hi (hpick _ (hout w hw)).choose_spec.1
  have hfar : ∀ w, (∀ p : N.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) ≤ Real.log 8 → c.toFun p ≠ w) →
      f (i w) = w := by
    intro w hw
    by_cases h : w ∈ range c.toFun
    · obtain ⟨⟨y, t⟩, rfl⟩ := h
      rw [hJ, hfJ, absorb_shift]
      have ht : Real.log 8 < t := not_le.1 fun h => hw (y, t) h rfl
      have h8 : 8 < Real.exp (t : ℝ) := (Real.log_lt_iff_lt_exp (by norm_num)).1 ht
      show 4 ≤ (1 + Real.exp (t : ℝ)) / 2
      linarith
    · exact hfi w h
  have hcompact :
      IsCompact (c.toFun '' (univ ×ˢ {t : (Ici 0 : Set ℝ) | (t : ℝ) ≤ Real.log 8})) := by
    refine (isCompact_univ.prod ?_).image
      (continuous_iff_continuousAt.2 fun p => (c.isOrientedIsoAt p).1.continuousAt)
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert isCompact_Icc (a := (0 : ℝ)) (b := Real.log 8)
    ext t
    exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ ⟨s.2, hs⟩, fun ht => ⟨⟨t, mem_Ici.2 ht.1⟩, ht.2, rfl⟩⟩
  have hf : ∀ x, S.IsIsoAt S' f x := by
    intro x
    by_cases hx : x ∈ range J.toFun
    · obtain ⟨p, rfl⟩ := hx
      refine (J.isOrientedIsoAt p).2.of_comp_right (J.isOrientedIsoAt p).map_nhds ?_
      exact ((hT p).comp (c.isOrientedIsoAt _)).2.congr (Eventually.of_forall hfJ)
    · obtain ⟨w, rfl, hw⟩ := hpick x hx
      have hiw := hiso w fun ⟨y, hy⟩ => hw ⟨_, hy⟩
      refine hiw.2.of_comp_right hiw.map_nhds ((Stratification.isIsoAt_id S' w).congr ?_)
      have hU : (c.toFun '' (univ ×ˢ {t : (Ici 0 : Set ℝ) | (t : ℝ) ≤ Real.log 8}))ᶜ ∈ 𝓝 w :=
        hcompact.isClosed.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hw ⟨p, hp⟩
      filter_upwards [hU] with v hv
      exact hfar v fun p hp hpv => hv ⟨p, ⟨trivial, hp⟩, hpv⟩
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ range J.toFun
    · obtain ⟨p, rfl⟩ := hx
      rw [ContinuousAt, ← (J.isOrientedIsoAt p).map_nhds, tendsto_map'_iff, hfJ]
      exact ((hT p).comp (c.isOrientedIsoAt _)).1.continuousAt.tendsto.congr fun q => (hfJ q).symm
    · obtain ⟨w, rfl, hw⟩ := hpick x hx
      have hiw := hiso w fun ⟨y, hy⟩ => hw ⟨_, hy⟩
      rw [ContinuousAt, ← hiw.map_nhds, tendsto_map'_iff, hfi w hw]
      refine tendsto_id.congr' ?_
      have hU : (c.toFun '' (univ ×ˢ {t : (Ici 0 : Set ℝ) | (t : ℝ) ≤ Real.log 8}))ᶜ ∈ 𝓝 w :=
        hcompact.isClosed.isOpen_compl.mem_nhds fun ⟨p, _, hp⟩ => hw ⟨p, hp⟩
      filter_upwards [hU] with v hv
      exact (hfar v fun p hp hpv => hv ⟨p, ⟨trivial, hp⟩, hpv⟩).symm
  have hbij : Function.Bijective f := by
    refine ⟨fun x x' h => ?_, fun w => ?_⟩
    · by_cases hx : x ∈ range J.toFun <;> by_cases hx' : x' ∈ range J.toFun
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨q, rfl⟩ := hx'
        rw [hfJ, hfJ] at h
        exact congrArg _ (absorb_injective (c.injective h))
      · obtain ⟨p, rfl⟩ := hx
        obtain ⟨w, rfl, hw⟩ := hpick x' hx'
        rw [hfJ, hfi w hw] at h
        exact absurd ⟨_, h⟩ hw
      · obtain ⟨w, rfl, hw⟩ := hpick x hx
        obtain ⟨q, rfl⟩ := hx'
        rw [hfJ, hfi w hw] at h
        exact absurd ⟨_, h.symm⟩ hw
      · obtain ⟨w, rfl, hw⟩ := hpick x hx
        obtain ⟨w', rfl, hw'⟩ := hpick x' hx'
        rw [hfi w hw, hfi w' hw'] at h
        rw [h]
    · by_cases hw : w ∈ range c.toFun
      · obtain ⟨p, rfl⟩ := hw
        obtain ⟨q, rfl⟩ := absorb_surjective p
        exact ⟨_, hfJ q⟩
      · exact ⟨_, hfi w hw⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), hf, hfJ, hfar⟩

end Absorb


namespace UnitGluing

open Gluing Cylinder

variable {n : ℕ}

/-- The change `L ↦ -log (1 - L)` from the coordinate of the cylinder to that of its first piece. -/
def beforeEnd : OpenPartialHomeomorph ℝ ℝ where
  toFun L := -Real.log (1 - L)
  invFun t := 1 - Real.exp (-t)
  source := Iio 1
  target := univ
  map_source' _ _ := trivial
  map_target' t _ := sub_lt_self 1 (Real.exp_pos _)
  left_inv' L hL := by simp [Real.exp_log (sub_pos.2 (mem_Iio.1 hL))]
  right_inv' t _ := by simp
  open_source := isOpen_Iio
  open_target := isOpen_univ
  continuousOn_toFun := ((continuousOn_const.sub continuousOn_id).log fun _ hL =>
    (sub_pos.2 (mem_Iio.1 hL)).ne').neg
  continuousOn_invFun := (continuous_const.sub
    (Real.continuous_exp.comp continuous_neg)).continuousOn

/-- `r ↦ (1 + r) / 2` on the positive half line. -/
def afterHalf : OpenPartialHomeomorph ℝ ℝ where
  toFun r := (1 + r) / 2
  invFun L := 2 * L - 1
  source := Ioi 0
  target := Ioi (1 / 2)
  map_source' r hr := by simp only [mem_Ioi] at *; linarith
  map_target' L hL := by simp only [mem_Ioi] at *; linarith
  left_inv' r _ := by ring
  right_inv' L _ := by ring
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

/-- `r ↦ (1 + r⁻¹) / 2` on the positive half line. -/
def afterHalfRev : OpenPartialHomeomorph ℝ ℝ where
  toFun r := (1 + r⁻¹) / 2
  invFun L := (2 * L - 1)⁻¹
  source := Ioi 0
  target := Ioi (1 / 2)
  map_source' r hr := by
    have := inv_pos.2 (mem_Ioi.1 hr)
    simp only [mem_Ioi] at *
    linarith
  map_target' L hL := inv_pos.2 (show (0 : ℝ) < 2 * L - 1 by linarith [mem_Ioi.1 hL])
  left_inv' r _ := by rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_left, inv_inv]
  right_inv' L _ := by rw [inv_inv]; ring
  open_source := isOpen_Ioi
  open_target := isOpen_Ioi
  continuousOn_toFun :=
    (continuousOn_const.add (continuousOn_inv₀.mono fun _ h => ne_of_gt h)).div_const 2
  continuousOn_invFun := ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).inv₀
    fun L hL => ne_of_gt (show (0 : ℝ) < 2 * L - 1 by linarith [mem_Ioi.1 hL])

theorem isOrientedIsoAt_beforeEnd (M : Closed.{u} n) (p : M.carrier × (Ici 0 : Set ℝ))
    (hp : (p.2 : ℝ) < 1) :
    M.strat.prodHalf.IsOrientedIsoAt M.strat.prodHalf
      (fun q => (q.1, ⟨max (beforeEnd q.2) 0, mem_Ici.2 (le_max_right _ _)⟩)) p := by
  refine M.strat.isOrientedIsoAt_reparam beforeEnd ?_ ?_ (fun t ht => ?_) (fun t ht => ?_) p hp _
    (fun q hq => ⟨rfl, max_eq_left ?_⟩) fun t ht => ?_
  · exact ((contDiffOn_const.sub contDiffOn_id).log fun _ hL => (sub_pos.2 (mem_Iio.1 hL)).ne').neg
  · exact (contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).contDiffOn
  · show 0 < t ↔ 0 < -Real.log (1 - t)
    rw [neg_pos, Real.log_neg_iff (sub_pos.2 ht), sub_lt_self_iff]
  · show t = 0 ↔ -Real.log (1 - t) = 0
    refine ⟨fun h => by simp [h], fun h => ?_⟩
    have := congrArg Real.exp (neg_eq_zero.1 h)
    rw [Real.exp_log (sub_pos.2 ht), Real.exp_zero] at this
    linarith
  · exact neg_nonneg.2 (Real.log_nonpos (sub_nonneg.2 (le_of_lt hq)) (sub_le_self 1 q.2.2))
  · show 0 < deriv (fun L => -Real.log (1 - L)) t
    have h : HasDerivAt (fun L => -Real.log (1 - L)) (-(-1 / (1 - t))) t :=
      (((hasDerivAt_id t).const_sub 1).log (sub_pos.2 ht).ne').neg
    rw [h.deriv, neg_div, neg_neg]
    exact one_div_pos.2 (sub_pos.2 ht)

section Left

variable {M P : Closed.{u} n} (W : Bord M P)

/-- The collar of the cylinder of `M` glued before `W`, extended by the incoming collar. -/
def leftExtend (p : M.carrier × (Ici 0 : Set ℝ)) : Space (Bord.cylinder M) W :=
  if h : (p.2 : ℝ) ≤ 1 then GluedSpace.inl _ _ (p.1, ⟨p.2, p.2.2, h⟩)
  else GluedSpace.inr _ _ (W.inCollar.toFun (p.1, ⟨Real.log (2 * p.2 - 1),
    mem_Ici.2 (Real.log_nonneg (by linarith [not_le.1 h]))⟩))

theorem leftExtend_shift (y : M.carrier) (t : (Ici 0 : Set ℝ)) :
    leftExtend W (y, Absorb.shift t) = GluedSpace.inr _ _ (W.inCollar.toFun (y, t)) := by
  by_cases h : (Absorb.shift t : ℝ) ≤ 1
  · have ht : t = halfLineZero := by
      refine Subtype.ext (le_antisymm ?_ t.2)
      change (1 + Real.exp (t : ℝ)) / 2 ≤ 1 at h
      exact Real.exp_le_one_iff.1 (by linarith)
    subst ht
    rw [leftExtend, dif_pos h]
    refine (congrArg (GluedSpace.inl (outEnd (Bord.cylinder M)) (inEnd W)) ?_).trans
      (GluedSpace.inl_seam y)
    refine Eq.trans ?_ (collarMap_zero M.toMfd true y).symm
    exact Prod.ext rfl (Subtype.ext (show (1 + Real.exp (0 : ℝ)) / 2 = 1 by norm_num))
  · rw [leftExtend, dif_neg h]
    refine congrArg _ (congrArg W.inCollar.toFun (Prod.ext rfl (Subtype.ext ?_)))
    show Real.log (2 * ((1 + Real.exp t) / 2) - 1) = t
    rw [show (2 : ℝ) * ((1 + Real.exp t) / 2) - 1 = Real.exp t by ring, Real.log_exp]

theorem isOrientedIsoAt_leftExtend (p : M.carrier × (Ici 0 : Set ℝ)) :
    M.strat.prodHalf.IsOrientedIsoAt (Gluing.strat (Bord.cylinder M) W) (leftExtend W) p := by
  rcases lt_or_ge (p.2 : ℝ) 1 with hp | hp
  · refine (((isOrientedIsoAt_beforeEnd M p hp).comp
      (Cylinder.isOrientedIsoAt_incl M.toMfd false _)).comp
      (isOrientedIsoAt_inl (Bord.cylinder M) W _ ?_)).congr ?_
    · rintro ⟨y, hy⟩
      have h := (collarMap_zero M.toMfd true y).symm.trans hy
      have h2 := congrArg (fun r : M.carrier × unitInterval => (r.2 : ℝ)) h
      simp [Cylinder.incl, lineToInterval] at h2
      linarith [Real.exp_pos (-max (beforeEnd p.2) 0)]
    · filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hp)] with q hq
      rw [leftExtend, dif_pos (le_of_lt hq)]
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      show (q.2 : ℝ) = 1 - Real.exp (-max (-Real.log (1 - q.2)) 0)
      have hq' : (q.2 : ℝ) < 1 := hq
      rw [max_eq_left (neg_nonneg.2 (Real.log_nonpos (sub_nonneg.2 hq'.le)
        (sub_le_self 1 q.2.2))), neg_neg, Real.exp_log (sub_pos.2 hq')]
      ring
  · let g : M.carrier × (Ici 0 : Set ℝ) → M.carrier × (Ici 0 : Set ℝ) :=
      fun q => (q.1, ⟨max (afterHalf q.2) 0, mem_Ici.2 (le_max_right _ _)⟩)
    let q : M.carrier × ℝ := (p.1, Real.log (2 * p.2 - 1))
    have hg : M.strat.prodHalf.IsOrientedIsoAt M.strat.prodHalf g (expLine q) :=
      M.strat.isOrientedIsoAt_reparam afterHalf
        (contDiff_const.add contDiff_id |>.div_const 2).contDiffOn
        ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
        (fun t ht => ⟨fun _ => by show 0 < (1 + t) / 2; linarith [mem_Ioi.1 ht], fun _ => ht⟩)
        (fun t ht => iff_of_false (ne_of_gt ht)
          (ne_of_gt (show 0 < (1 + t) / 2 by linarith [mem_Ioi.1 ht])))
        (expLine q) (Real.exp_pos _) g
        (fun r hr => ⟨rfl, max_eq_left (by
          show 0 ≤ (1 + (r.2 : ℝ)) / 2
          linarith [mem_Ioi.1 hr])⟩) fun t _ => by
          show 0 < deriv (fun r : ℝ => (1 + r) / 2) t
          simp
    have hgq : g (expLine q) = p := by
      refine Prod.ext rfl (Subtype.ext ?_)
      show max ((1 + Real.exp (Real.log (2 * p.2 - 1))) / 2) 0 = (p.2 : ℝ)
      rw [Real.exp_log (by linarith), max_eq_left (by linarith)]
      ring
    rw [← hgq]
    refine ((Stratification.isOrientedIsoAt_comap M.strat.prodHalf expLine
      (isOpenEmbedding_expLine _) q).comp hg).of_comp_right
      ((Gluing.isOrientedIsoAt_incl (Bord.cylinder M) W 1 q).congr
        (Eventually.of_forall fun r => ?_))
    show leftExtend W (g (expLine r)) = seam (Bord.cylinder M) W r
    have hv : ((g (expLine r)).2 : ℝ) = (1 + Real.exp r.2) / 2 :=
      max_eq_left (show (0 : ℝ) ≤ (1 + Real.exp r.2) / 2 by positivity)
    rcases le_or_gt r.2 0 with h | h
    · rw [leftExtend, dif_pos (by rw [hv]; linarith [Real.exp_le_one_iff.2 h]),
        seam_of_nonpos _ _ h]
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      show ((g (expLine r)).2 : ℝ) =
        1 - (1 - Real.exp (- -Real.log ((1 + Real.exp (- -r.2)) / 2)))
      rw [hv, neg_neg, neg_neg, Real.exp_log (by positivity)]
      ring
    · rw [leftExtend, dif_neg (by rw [hv]; linarith [Real.one_lt_exp_iff.2 h]),
        seam_of_nonneg _ _ h.le]
      refine congrArg _ (congrArg W.inCollar.toFun (Prod.ext rfl (Subtype.ext ?_)))
      show Real.log (2 * ((g (expLine r)).2 : ℝ) - 1) = r.2
      rw [hv, show (2 : ℝ) * ((1 + Real.exp r.2) / 2) - 1 = Real.exp r.2 by ring, Real.log_exp]

theorem leftExtend_injective : Function.Injective (leftExtend W) := by
  have hne : ∀ p q : M.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) ≤ 1 → 1 < (q.2 : ℝ) →
      leftExtend W p ≠ leftExtend W q := by
    intro p q hp hq h
    rw [leftExtend, dif_pos hp, leftExtend, dif_neg (not_le.2 hq)] at h
    obtain ⟨y, -, hy⟩ := (GluedSpace.inl_eq_inr_iff
      (isClosedEmbedding_outEnd (Bord.cylinder M)).injective
      (isClosedEmbedding_inEnd W).injective).1 h
    have h0 := congrArg (fun r : M.carrier × (Ici 0 : Set ℝ) => (r.2 : ℝ))
      (W.inCollar.injective hy)
    exact (Real.log_pos (show (1 : ℝ) < 2 * q.2 - 1 by linarith)).ne' h0
  intro p q h
  rcases le_or_gt (p.2 : ℝ) 1 with hp | hp <;> rcases le_or_gt (q.2 : ℝ) 1 with hq | hq
  · rw [leftExtend, dif_pos hp, leftExtend, dif_pos hq] at h
    have h' := GluedSpace.inl_injective (isClosedEmbedding_outEnd (Bord.cylinder M)).injective
      (isClosedEmbedding_inEnd W).injective h
    exact Prod.ext (congrArg Prod.fst h' :)
      (Subtype.ext (congrArg (fun r : M.carrier × unitInterval => (r.2 : ℝ)) h' :))
  · exact absurd h (hne p q hp hq)
  · exact absurd h.symm (hne q p hq hp)
  · rw [leftExtend, dif_neg (not_le.2 hp), leftExtend, dif_neg (not_le.2 hq)] at h
    have h' := W.inCollar.injective (GluedSpace.inr_injective
      (isClosedEmbedding_outEnd (Bord.cylinder M)).injective
      (isClosedEmbedding_inEnd W).injective h)
    have h'' := congrArg (fun r : M.carrier × (Ici 0 : Set ℝ) => Real.exp r.2) h'
    simp only [Real.exp_log (show (0 : ℝ) < 2 * p.2 - 1 by linarith),
      Real.exp_log (show (0 : ℝ) < 2 * q.2 - 1 by linarith)] at h''
    exact Prod.ext (congrArg Prod.fst h' :) (Subtype.ext (by linarith))

end Left

section Right

variable {M N : Closed.{u} n} (W : Bord M N)

/-- The collar of the cylinder of `N` glued after `W`, extended by the outgoing collar, in the
coordinate pointing into `W`. -/
def rightExtend (p : N.carrier × (Ici 0 : Set ℝ)) : Space W (Bord.cylinder N) :=
  if h : (p.2 : ℝ) ≤ 1 then GluedSpace.inr _ _ (p.1, unitInterval.symm ⟨p.2, p.2.2, h⟩)
  else GluedSpace.inl _ _ (W.outCollar.toFun (p.1, ⟨Real.log (2 * p.2 - 1),
    mem_Ici.2 (Real.log_nonneg (by linarith [not_le.1 h]))⟩))

theorem rightExtend_shift (y : N.carrier) (t : (Ici 0 : Set ℝ)) :
    rightExtend W (y, Absorb.shift t) = GluedSpace.inl _ _ (W.outCollar.toFun (y, t)) := by
  by_cases h : (Absorb.shift t : ℝ) ≤ 1
  · have ht : t = halfLineZero := by
      refine Subtype.ext (le_antisymm ?_ t.2)
      change (1 + Real.exp (t : ℝ)) / 2 ≤ 1 at h
      exact Real.exp_le_one_iff.1 (by linarith)
    subst ht
    rw [rightExtend, dif_pos h]
    refine (congrArg (GluedSpace.inr (outEnd W) (inEnd (Bord.cylinder N))) ?_).trans
      (GluedSpace.inl_seam y).symm
    refine Eq.trans ?_ (collarMap_zero N.toMfd false y).symm
    exact Prod.ext rfl (Subtype.ext (show 1 - (1 + Real.exp (0 : ℝ)) / 2 = 0 by norm_num))
  · rw [rightExtend, dif_neg h]
    refine congrArg _ (congrArg W.outCollar.toFun (Prod.ext rfl (Subtype.ext ?_)))
    show Real.log (2 * ((1 + Real.exp t) / 2) - 1) = t
    rw [show (2 : ℝ) * ((1 + Real.exp t) / 2) - 1 = Real.exp t by ring, Real.log_exp]

theorem isOrientedIsoAt_rightExtend (p : N.carrier × (Ici 0 : Set ℝ)) :
    N.strat.prodHalf.rev.IsOrientedIsoAt (Gluing.strat W (Bord.cylinder N)) (rightExtend W) p := by
  rcases lt_or_ge (p.2 : ℝ) 1 with hp | hp
  · refine (((isOrientedIsoAt_beforeEnd N p hp).rev.comp
      (Cylinder.isOrientedIsoAt_incl N.toMfd true _)).comp
      (isOrientedIsoAt_inr W (Bord.cylinder N) _ ?_)).congr ?_
    · rintro ⟨y, hy⟩
      have h := (collarMap_zero N.toMfd false y).symm.trans hy
      have h2 := congrArg (fun r : N.carrier × unitInterval => (r.2 : ℝ)) h
      simp [Cylinder.incl, lineToInterval] at h2
      linarith [Real.exp_pos (-max (beforeEnd p.2) 0)]
    · filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hp)] with q hq
      have hq' : (q.2 : ℝ) < 1 := hq
      rw [rightExtend, dif_pos hq'.le]
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      show 1 - (q.2 : ℝ) = 1 - (1 - Real.exp (-max (-Real.log (1 - q.2)) 0))
      rw [max_eq_left (neg_nonneg.2 (Real.log_nonpos (sub_nonneg.2 hq'.le)
        (sub_le_self 1 q.2.2))), neg_neg, Real.exp_log (sub_pos.2 hq')]
      ring
  · let g : N.carrier × (Ici 0 : Set ℝ) → N.carrier × (Ici 0 : Set ℝ) :=
      fun q => (q.1, ⟨max (afterHalfRev q.2) 0, mem_Ici.2 (le_max_right _ _)⟩)
    let q : N.carrier × ℝ := (p.1, -Real.log (2 * p.2 - 1))
    have hpos : ∀ t ∈ afterHalfRev.source, 0 < afterHalfRev t := fun t ht => by
      show 0 < (1 + t⁻¹) / 2
      have := inv_pos.2 (mem_Ioi.1 ht)
      linarith
    have hg : N.strat.prodHalf.IsOrientedIsoAt N.strat.prodHalf.rev g (expLine q) :=
      N.strat.isOrientedIsoAt_reparam_rev afterHalfRev
        ((contDiffOn_const.add (contDiffOn_id.inv fun t ht => ne_of_gt ht)).div_const 2)
        (((contDiffOn_const.mul contDiffOn_id).sub contDiffOn_const).inv fun L hL =>
          ne_of_gt (show (0 : ℝ) < 2 * L - 1 by linarith [mem_Ioi.1 hL]))
        (fun t ht => ⟨fun _ => hpos t ht, fun _ => ht⟩)
        (fun t ht => iff_of_false (ne_of_gt ht) (hpos t ht).ne')
        (expLine q) (Real.exp_pos _) g
        (fun r hr => ⟨rfl, max_eq_left (hpos _ hr).le⟩) fun t ht => by
          have h : HasDerivAt (fun r : ℝ => (1 + r⁻¹) / 2) (-(t ^ 2)⁻¹ / 2) t :=
            ((hasDerivAt_inv (ne_of_gt ht)).const_add 1).div_const 2
          show deriv (fun r : ℝ => (1 + r⁻¹) / 2) t < 0
          rw [h.deriv]
          have : 0 < (t ^ 2)⁻¹ := inv_pos.2 (pow_pos ht 2)
          linarith
    have hgq : g (expLine q) = p := by
      refine Prod.ext rfl (Subtype.ext ?_)
      show max ((1 + (Real.exp (-Real.log (2 * p.2 - 1)))⁻¹) / 2) 0 = (p.2 : ℝ)
      rw [Real.exp_neg, inv_inv, Real.exp_log (by linarith), max_eq_left (by linarith)]
      ring
    rw [← hgq]
    refine ((Stratification.isOrientedIsoAt_comap N.strat.prodHalf expLine
      (isOpenEmbedding_expLine _) q).comp hg).of_comp_right
      ((Gluing.isOrientedIsoAt_incl W (Bord.cylinder N) 1 q).congr
        (Eventually.of_forall fun r => ?_))
    show rightExtend W (g (expLine r)) = seam W (Bord.cylinder N) r
    have hv : ((g (expLine r)).2 : ℝ) = (1 + Real.exp (-r.2)) / 2 := by
      show max ((1 + (Real.exp r.2)⁻¹) / 2) 0 = _
      rw [← Real.exp_neg]
      exact max_eq_left (by positivity)
    rcases le_or_gt 0 r.2 with h | h
    · rw [rightExtend, dif_pos (by rw [hv]; linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 h)]),
        seam_of_nonneg _ _ h]
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      show 1 - ((g (expLine r)).2 : ℝ) =
        1 - Real.exp (- -Real.log ((1 + Real.exp (-r.2)) / 2))
      rw [hv, neg_neg, Real.exp_log (by positivity)]
    · rw [rightExtend, dif_neg (by rw [hv]; linarith [Real.one_lt_exp_iff.2 (neg_pos.2 h)]),
        seam_of_nonpos _ _ h.le]
      refine congrArg _ (congrArg W.outCollar.toFun (Prod.ext rfl (Subtype.ext ?_)))
      show Real.log (2 * ((g (expLine r)).2 : ℝ) - 1) = -r.2
      rw [hv, show (2 : ℝ) * ((1 + Real.exp (-r.2)) / 2) - 1 = Real.exp (-r.2) by ring,
        Real.log_exp]

theorem rightExtend_injective : Function.Injective (rightExtend W) := by
  have hne : ∀ p q : N.carrier × (Ici 0 : Set ℝ), (p.2 : ℝ) ≤ 1 → 1 < (q.2 : ℝ) →
      rightExtend W p ≠ rightExtend W q := by
    intro p q hp hq h
    rw [rightExtend, dif_pos hp, rightExtend, dif_neg (not_le.2 hq)] at h
    obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff
      (isClosedEmbedding_outEnd W).injective
      (isClosedEmbedding_inEnd (Bord.cylinder N)).injective).1 h.symm
    have h0 := congrArg (fun r : N.carrier × (Ici 0 : Set ℝ) => (r.2 : ℝ))
      (W.outCollar.injective hy)
    exact (Real.log_pos (show (1 : ℝ) < 2 * q.2 - 1 by linarith)).ne' h0
  intro p q h
  rcases le_or_gt (p.2 : ℝ) 1 with hp | hp <;> rcases le_or_gt (q.2 : ℝ) 1 with hq | hq
  · rw [rightExtend, dif_pos hp, rightExtend, dif_pos hq] at h
    have h' := GluedSpace.inr_injective (isClosedEmbedding_outEnd W).injective
      (isClosedEmbedding_inEnd (Bord.cylinder N)).injective h
    refine Prod.ext (congrArg Prod.fst h' :) (Subtype.ext ?_)
    have h'' := congrArg (fun r : N.carrier × unitInterval => 1 - (r.2 : ℝ)) h'
    simpa using h''
  · exact absurd h (hne p q hp hq)
  · exact absurd h.symm (hne q p hq hp)
  · rw [rightExtend, dif_neg (not_le.2 hp), rightExtend, dif_neg (not_le.2 hq)] at h
    have h' := W.outCollar.injective (GluedSpace.inl_injective
      (isClosedEmbedding_outEnd W).injective
      (isClosedEmbedding_inEnd (Bord.cylinder N)).injective h)
    have h'' := congrArg (fun r : N.carrier × (Ici 0 : Set ℝ) => Real.exp r.2) h'
    simp only [Real.exp_log (show (0 : ℝ) < 2 * p.2 - 1 by linarith),
      Real.exp_log (show (0 : ℝ) < 2 * q.2 - 1 by linarith)] at h''
    exact Prod.ext (congrArg Prod.fst h' :) (Subtype.ext (by linarith))

end Right

end UnitGluing

namespace Bord

open Gluing UnitGluing Cylinder

variable {n : ℕ} {M N : Closed.{u} n}

/-- A cylinder glued to the incoming end is absorbed; labels that are constant along the collar are
kept. -/
theorem exists_isEquiv_cylinder_comp (W : Bord M N) {Λ : Type*} (k : W.carrier → Λ)
    (l : M.carrier → Λ) (hk : ∀ p, k (W.inCollar.toFun p) = l p.1) :
    ∃ H, IsEquiv ((cylinder M).comp W) W H ∧ (∀ p, k (H (GluedSpace.inl _ _ p)) = l p.1) ∧
      ∀ w, k (H (GluedSpace.inr _ _ w)) = k w := by
  let J : StratifiedEmbedding M.strat.prodHalf (Gluing.strat (cylinder M) W) :=
    ⟨leftExtend W, isOrientedIsoAt_leftExtend W, leftExtend_injective W⟩
  have hinj := GluedSpace.inr_injective (isClosedEmbedding_outEnd (cylinder M)).injective
    (isClosedEmbedding_inEnd W).injective
  obtain ⟨H, hH, hHJ, hHi⟩ := Absorb.exists_homeomorph (X := Space (cylinder M) W)
    (S := Gluing.strat (cylinder M) W) (fun p => Absorb.isOrientedIsoAt_absorb p) J W.inCollar
    (i := GluedSpace.inr _ _) hinj (fun w hw => isOrientedIsoAt_inr (cylinder M) W w hw)
    (fun y t => (leftExtend_shift W y t).symm)
    (eq_univ_of_forall fun x => by
      rcases GluedSpace.exists_inl_or_inr x with ⟨⟨y, u⟩, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨(y, ⟨u, mem_Ici.2 u.2.1⟩), dif_pos u.2.2⟩
      · exact Or.inr ⟨w, rfl⟩)
    (fun p ⟨w, hw⟩ => by
      by_contra hp
      change GluedSpace.inr _ _ w = leftExtend W p at hw
      rw [leftExtend, dif_pos (not_le.1 hp).le] at hw
      obtain ⟨y, hy, -⟩ := (GluedSpace.inl_eq_inr_iff
        (isClosedEmbedding_outEnd (cylinder M)).injective
        (isClosedEmbedding_inEnd W).injective).1 hw.symm
      have h := congrArg (fun r : M.carrier × unitInterval => (r.2 : ℝ))
        (hy.trans (collarMap_zero M.toMfd true y))
      simp at h
      linarith [not_le.1 hp])
  refine ⟨H, ⟨hH, Real.log (4 / 3), Real.log_pos (by norm_num), fun p hp => ?_, fun p _ => ?_⟩,
    fun p => ?_, fun w => ?_⟩
  · let L : (Ici 0 : Set ℝ) := ⟨(1 - Real.exp (-p.2)) / 2, mem_Ici.2 (div_nonneg
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 p.2.2))) two_pos.le)⟩
    have hL : (L : ℝ) ≤ 1 / 8 := by
      have h : 3 / 4 ≤ Real.exp (-p.2 : ℝ) := by
        rw [Real.exp_neg, show (3 : ℝ) / 4 = (4 / 3)⁻¹ by norm_num]
        exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (by norm_num)).1 hp.le)
      show (1 - Real.exp (-p.2)) / 2 ≤ 1 / 8
      linarith
    have hJL : J.toFun (p.1, L) = ((cylinder M).comp W).inCollar.toFun p := by
      show leftExtend W (p.1, L) = _
      rw [leftExtend, dif_pos (by linarith)]
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      show (1 - Real.exp (-p.2 : ℝ)) / 2 =
        1 - Real.exp (- -Real.log ((1 + Real.exp (-(p.2 : ℝ))) / 2))
      rw [neg_neg, Real.exp_log (by positivity)]
      ring
    rw [← hJL]
    refine (hHJ _).trans ?_
    refine congrArg W.inCollar.toFun (Prod.ext rfl (Subtype.ext ?_))
    rw [Absorb.coe_absorb, UnitLine.line_of_le hL]
    show -Real.log (1 - 2 * ((1 - Real.exp (-p.2)) / 2)) = p.2
    rw [show (1 : ℝ) - 2 * ((1 - Real.exp (-p.2)) / 2) = Real.exp (-p.2) by ring, Real.log_exp,
      neg_neg]
  · exact hHi _ fun q _ h => W.disjoint_range.le_bot ⟨⟨q, h⟩, ⟨p, rfl⟩⟩
  · exact (congrArg (fun x => k (H x)) (dif_pos p.2.2.2).symm).trans
      ((congrArg k (hHJ (p.1, ⟨p.2, mem_Ici.2 p.2.2.1⟩))).trans (hk _))
  · by_cases hw : w ∈ range W.inCollar.toFun
    · obtain ⟨⟨y, t⟩, rfl⟩ := hw
      exact (congrArg (fun x => k (H x)) (leftExtend_shift W y t).symm).trans
        ((congrArg k (hHJ _)).trans ((hk _).trans (hk (y, t)).symm))
    · exact congrArg k (hHi w fun p _ hp => hw ⟨p, hp⟩)

/-- The cylinder is a left unit up to equivalence. -/
theorem cylinder_comp (W : Bord M N) : Equiv ((cylinder M).comp W) W :=
  have ⟨H, hH, _⟩ := exists_isEquiv_cylinder_comp W (fun _ => ()) (fun _ => ()) fun _ => rfl
  ⟨H, hH⟩

/-- A cylinder glued to the outgoing end is absorbed; labels that are constant along the collar are
kept. -/
theorem exists_isEquiv_comp_cylinder (W : Bord M N) {Λ : Type*} (k : W.carrier → Λ)
    (l : N.carrier → Λ) (hk : ∀ p, k (W.outCollar.toFun p) = l p.1) :
    ∃ H, IsEquiv (W.comp (cylinder N)) W H ∧ (∀ w, k (H (GluedSpace.inl _ _ w)) = k w) ∧
      ∀ p, k (H (GluedSpace.inr _ _ p)) = l p.1 := by
  let J : StratifiedEmbedding N.strat.prodHalf.rev (Gluing.strat W (cylinder N)) :=
    ⟨rightExtend W, isOrientedIsoAt_rightExtend W, rightExtend_injective W⟩
  have hinj := GluedSpace.inl_injective (isClosedEmbedding_outEnd W).injective
    (isClosedEmbedding_inEnd (cylinder N)).injective
  obtain ⟨H, hH, hHJ, hHi⟩ := Absorb.exists_homeomorph (X := Space W (cylinder N))
    (S := Gluing.strat W (cylinder N)) (fun p => (Absorb.isOrientedIsoAt_absorb p).rev) J
    W.outCollar (i := GluedSpace.inl _ _) hinj
    (fun w hw => isOrientedIsoAt_inl W (cylinder N) w hw)
    (fun y t => (rightExtend_shift W y t).symm)
    (eq_univ_of_forall fun x => by
      rcases GluedSpace.exists_inl_or_inr x with ⟨w, rfl⟩ | ⟨⟨y, u⟩, rfl⟩
      · exact Or.inr ⟨w, rfl⟩
      · refine Or.inl ⟨(y, ⟨1 - u, mem_Ici.2 (sub_nonneg.2 u.2.2)⟩), ?_⟩
        show rightExtend W _ = _
        rw [rightExtend, dif_pos (sub_le_self 1 u.2.1)]
        exact congrArg _ (Prod.ext rfl (Subtype.ext (by simp))))
    (fun p ⟨w, hw⟩ => by
      by_contra hp
      change GluedSpace.inl _ _ w = rightExtend W p at hw
      rw [rightExtend, dif_pos (not_le.1 hp).le] at hw
      obtain ⟨y, -, hy⟩ := (GluedSpace.inl_eq_inr_iff
        (isClosedEmbedding_outEnd W).injective
        (isClosedEmbedding_inEnd (cylinder N)).injective).1 hw
      have h := congrArg (fun r : N.carrier × unitInterval => (r.2 : ℝ))
        (hy.trans (collarMap_zero N.toMfd false y))
      simp at h
      linarith [not_le.1 hp])
  refine ⟨H, ⟨hH, Real.log (4 / 3), Real.log_pos (by norm_num), fun p _ => ?_, fun p hp => ?_⟩,
    fun w => ?_, fun p => ?_⟩
  · exact hHi _ fun q _ h => W.disjoint_range.le_bot ⟨⟨p, rfl⟩, ⟨q, h⟩⟩
  · let L : (Ici 0 : Set ℝ) := ⟨(1 - Real.exp (-p.2)) / 2, mem_Ici.2 (div_nonneg
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 p.2.2))) two_pos.le)⟩
    have hL : (L : ℝ) ≤ 1 / 8 := by
      have h : 3 / 4 ≤ Real.exp (-p.2 : ℝ) := by
        rw [Real.exp_neg, show (3 : ℝ) / 4 = (4 / 3)⁻¹ by norm_num]
        exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (by norm_num)).1 hp.le)
      show (1 - Real.exp (-p.2)) / 2 ≤ 1 / 8
      linarith
    have hJL : J.toFun (p.1, L) = (W.comp (cylinder N)).outCollar.toFun p := by
      show rightExtend W (p.1, L) = _
      rw [rightExtend, dif_pos (by linarith)]
      refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
      show 1 - (1 - Real.exp (-p.2 : ℝ)) / 2 =
        1 - (1 - Real.exp (- -Real.log ((1 + Real.exp (-(p.2 : ℝ))) / 2)))
      rw [neg_neg, Real.exp_log (by positivity)]
      ring
    rw [← hJL]
    refine (hHJ _).trans ?_
    refine congrArg W.outCollar.toFun (Prod.ext rfl (Subtype.ext ?_))
    rw [Absorb.coe_absorb, UnitLine.line_of_le hL]
    show -Real.log (1 - 2 * ((1 - Real.exp (-p.2)) / 2)) = p.2
    rw [show (1 : ℝ) - 2 * ((1 - Real.exp (-p.2)) / 2) = Real.exp (-p.2) by ring, Real.log_exp,
      neg_neg]
  · by_cases hw : w ∈ range W.outCollar.toFun
    · obtain ⟨⟨y, t⟩, rfl⟩ := hw
      exact (congrArg (fun x => k (H x)) (rightExtend_shift W y t).symm).trans
        ((congrArg k (hHJ _)).trans ((hk _).trans (hk (y, t)).symm))
    · exact congrArg k (hHi w fun p _ hp => hw ⟨p, hp⟩)
  · refine (congrArg (fun x => k (H x)) ?_).trans ((congrArg k (hHJ
      (p.1, ⟨unitInterval.symm p.2, mem_Ici.2 (unitInterval.symm p.2).2.1⟩))).trans (hk _))
    show _ = rightExtend W _
    rw [rightExtend, dif_pos (unitInterval.symm p.2).2.2]
    exact congrArg _ (Prod.ext rfl (unitInterval.symm_symm p.2).symm)

/-- The cylinder is a right unit up to equivalence. -/
theorem comp_cylinder (W : Bord M N) : Equiv (W.comp (cylinder N)) W :=
  have ⟨H, hH, _⟩ := exists_isEquiv_comp_cylinder W (fun _ => ()) (fun _ => ()) fun _ => rfl
  ⟨H, hH⟩

end Bord

end OrientedStratified

end
