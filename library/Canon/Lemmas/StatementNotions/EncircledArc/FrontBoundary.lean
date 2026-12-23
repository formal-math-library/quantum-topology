/-
The front boundary of the handlebody of a half circle and a dotted unknot round it.
-/
import Canon.Lemmas.StatementNotions.EncircledArc.Tori
import Canon.Lemmas.Topology.CompactQuotient

/-!
# The front boundary for one arc through one dotted unknot

The 2-handles attached along the tubes round the half circle and round the dotted unknot cancel: the
front boundary is the 3-dimensional handlebody `M_{0,1}` again.  Outside the round solid torus that
contains both nothing changes.  The solid torus without the two tubes is the product of a disk with
two holes and of a circle, and the homeomorphism moves one hole to the place of the other.

## Main results

* `StatementNotions.EncircledArc.exists_homeomorph_frontBoundary`
-/

open FiniteTypeFoundations Kirby Metric Real Set Topology
open StatementNotions.RelativeHandlebody

noncomputable section

namespace StatementNotions

namespace EncircledArc

/-! ### A homeomorphism of the disk -/

/-- A homeomorphism of the disk that fixes the boundary and moves the circle of radius `ε` about the
centre to the one about `p`. -/
theorem exists_slide {p : ℂ} {ε : ℝ} (hε : ‖p‖ < 1 - ε) :
    ∃ φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → φ z = z) ∧
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = ε → (φ z : ℂ) = z + p) ∧
      ∀ z : closedBall (0 : ℂ) 1, ε ≤ ‖(z : ℂ)‖ ↔ ε ≤ ‖(φ z : ℂ) - p‖ := by
  have h1 : 0 < 1 - ε := (norm_nonneg p).trans_lt hε
  set m : ℂ := (1 - ε)⁻¹ • p
  have hm : ‖m‖ < 1 := by
    rw [norm_smul, norm_inv, norm_of_nonneg h1.le, inv_mul_lt_one₀ h1]
    exact hε
  have hmp : (1 - ε) • m = p := by rw [smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  let f : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨z + (1 - ‖(z : ℂ)‖) • m, mem_closedBall_zero_iff.2 (by
      have hz := sub_nonneg.2 (mem_closedBall_zero_iff.1 z.2)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_of_nonneg hz]
      nlinarith)⟩
  have hf : ∀ z, (f z : ℂ) = z + (1 - ‖(z : ℂ)‖) • m := fun z => rfl
  have hc : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hi : Function.Injective f := fun z z' h => by
    have e : (z : ℂ) - z' = (‖(z : ℂ)‖ - ‖(z' : ℂ)‖) • m := by
      have := congrArg Subtype.val h
      rw [hf, hf] at this
      rw [sub_smul]
      rw [sub_smul, sub_smul] at this
      linear_combination this
    have h2 := congrArg norm e
    rw [norm_smul, Real.norm_eq_abs] at h2
    have h3 := abs_norm_sub_norm_le (z : ℂ) z'
    have h4 : ‖(z : ℂ) - z'‖ = 0 := by nlinarith [norm_nonneg ((z : ℂ) - z'), norm_nonneg m]
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h4))
  have hs : Function.Surjective f := fun ζ => by
    have hζ := mem_closedBall_zero_iff.1 ζ.2
    have hcont : Continuous fun ρ : ℝ => ‖(ζ : ℂ) - (1 - ρ) • m‖ - ρ := by fun_prop
    obtain ⟨ρ, hρ, h0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hζ, by simp⟩)
    have hn : ‖(ζ : ℂ) - (1 - ρ) • m‖ = ρ := sub_eq_zero.1 h0
    refine ⟨⟨ζ - (1 - ρ) • m, mem_closedBall_zero_iff.2 (hn.trans_le hρ.2)⟩, Subtype.ext ?_⟩
    change (ζ : ℂ) - (1 - ρ) • m + (1 - ‖(ζ : ℂ) - (1 - ρ) • m‖) • m = ζ
    rw [hn, sub_add_cancel]
  refine ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩),
    fun z hz => Subtype.ext ?_, fun z hz => ?_, fun z => ?_⟩
  · change (f z : ℂ) = z
    rw [hf, hz, sub_self, zero_smul, add_zero]
  · change (f z : ℂ) = z + p
    rw [hf, hz, hmp]
  · change _ ↔ ε ≤ ‖(f z : ℂ) - p‖
    have e : (f z : ℂ) - p = z - (‖(z : ℂ)‖ - ε) • m := by
      rw [hf, ← hmp, sub_smul, sub_smul, sub_smul]
      ring
    rw [e]
    constructor
    · intro h
      have h2 := norm_sub_norm_le (z : ℂ) ((‖(z : ℂ)‖ - ε) • m)
      rw [norm_smul, norm_of_nonneg (sub_nonneg.2 h)] at h2
      nlinarith
    · intro h
      by_contra h'
      have h2 := norm_sub_le (z : ℂ) ((‖(z : ℂ)‖ - ε) • m)
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)] at h2
      nlinarith

/-! ### The pieces of the front boundary -/

theorem annulusPoint_of_norm_eq_one {ζ : ℂ} (h : ‖ζ‖ = 1) (β : ℂ) :
    annulusPoint ζ β = torusPoint ζ β := by
  rw [annulusPoint, radius, h, NormedSpace.normalize_eq_self_of_norm_eq_one h]
  norm_num

/-- The point with the coordinate `ζ` in the disk, in the direction `β`, when the distance from the
core is that from the centre of the disk. -/
def polarPoint (ζ β : ℂ) : Space :=
  torusPoint (NormedSpace.normalize ζ) (‖ζ‖ • β)

theorem polarPoint_of_norm_eq_one {ζ : ℂ} (h : ‖ζ‖ = 1) (β : ℂ) :
    polarPoint ζ β = torusPoint ζ β := by
  rw [polarPoint, h, NormedSpace.normalize_eq_self_of_norm_eq_one h, one_smul]

theorem polarPoint_injective {ζ ζ' β β' : ℂ} (hζ : ‖ζ‖ ∈ Ioc (0 : ℝ) 1) (hζ' : ‖ζ'‖ ∈ Ioc (0 : ℝ) 1)
    (hβ : ‖β‖ = 1) (hβ' : ‖β'‖ = 1) (h : polarPoint ζ β = polarPoint ζ' β') : ζ = ζ' ∧ β = β' := by
  obtain ⟨e1, e2, e3⟩ := torusPoint_smul_injective
    (NormedSpace.norm_normalize (norm_pos_iff.1 hζ.1))
    (NormedSpace.norm_normalize (norm_pos_iff.1 hζ'.1)) hβ hβ' hζ hζ' h
  rw [← NormedSpace.norm_smul_normalize ζ, ← NormedSpace.norm_smul_normalize ζ', e1, e2]
  exact ⟨rfl, e3⟩

/-- The centre of the disk around the dotted unknot. -/
def ringCentre : ℂ :=
  (7 / 8 : ℝ) • ringPlace

theorem norm_ringCentre : ‖ringCentre‖ = 7 / 8 := by
  rw [ringCentre, norm_smul, norm_ringPlace]
  norm_num

theorem ringDisk_eq {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ringDisk w = (1 / 32 : ℝ) • (ringPlace * w) + ringCentre := by
  rw [ringDisk, cutoff_smul hw, add_comm]
  rfl

/-- A homeomorphism of the disk that fixes the boundary and moves the disk around the dotted unknot
to the centre. -/
def slide : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  (exists_slide (p := ringCentre) (ε := 1 / 32) (by rw [norm_ringCentre]; norm_num)).choose.symm

theorem slide_spec : (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → slide.symm z = z) ∧
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 / 32 → (slide.symm z : ℂ) = z + ringCentre) ∧
      ∀ z : closedBall (0 : ℂ) 1, 1 / 32 ≤ ‖(z : ℂ)‖ ↔ 1 / 32 ≤ ‖(slide.symm z : ℂ) - ringCentre‖ :=
  (exists_slide (p := ringCentre) (ε := 1 / 32) (by rw [norm_ringCentre]; norm_num)).choose_spec

theorem slide_of_norm_eq_one {z : closedBall (0 : ℂ) 1} (h : ‖(z : ℂ)‖ = 1) : slide z = z :=
  slide.symm.injective (by rw [slide.symm_apply_apply, slide_spec.1 z h])

theorem norm_slide_eq_one_iff {z : closedBall (0 : ℂ) 1} : ‖(slide z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [slide_of_norm_eq_one h, h]⟩
  have := slide_spec.1 (slide z) h
  rw [slide.symm_apply_apply] at this
  rw [this, h]

theorem le_norm_slide_iff {z : closedBall (0 : ℂ) 1} :
    1 / 32 ≤ ‖(slide z : ℂ)‖ ↔ 1 / 32 ≤ ‖(z : ℂ) - ringCentre‖ := by
  rw [slide_spec.2.2, slide.symm_apply_apply]

theorem slide_eq_iff {z : closedBall (0 : ℂ) 1} {x : ℂ} (hx : ‖x‖ = 1 / 32) :
    (slide z : ℂ) = x ↔ (z : ℂ) = x + ringCentre := by
  have h := slide_spec.2.1 ⟨x, mem_closedBall_zero_iff.2 (hx.trans_le (by norm_num))⟩ hx
  constructor
  · intro e
    have e' : slide z = ⟨x, mem_closedBall_zero_iff.2 (hx.trans_le (by norm_num))⟩ := Subtype.ext e
    rw [← h, ← e', slide.symm_apply_apply]
  · intro e
    have e' : slide.symm ⟨x, mem_closedBall_zero_iff.2 (hx.trans_le (by norm_num))⟩ = z :=
      Subtype.ext (h.trans e.symm)
    rw [← e', slide.apply_symm_apply]

/-- The points of the handlebody outside the open round solid torus. -/
def outside : Set (baseHandlebody 0 1) :=
  {q | (1 / 12) ^ 2 ≤ coreDistSq 1 0 ((q : Space) - vertical)}

theorem isClosed_outside : IsClosed outside := by
  refine isClosed_le continuous_const ?_
  simp only [coreDistSq_one]
  fun_prop

/-- The part of the disk that lies outside both tubes. -/
def between : Set (closedBall (0 : ℂ) 1) :=
  {ζ | 1 / 2 ≤ ‖(ζ : ℂ)‖ ∧ 1 / 32 ≤ ‖(ζ : ℂ) - ringCentre‖}

theorem isClosed_between : IsClosed between := by
  have h1 : Continuous fun ζ : closedBall (0 : ℂ) 1 => ‖(ζ : ℂ)‖ := by fun_prop
  have h2 : Continuous fun ζ : closedBall (0 : ℂ) 1 => ‖(ζ : ℂ) - ringCentre‖ := by fun_prop
  exact (isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2)

theorem norm_mem_of_between (ζ : between) : ‖(ζ : ℂ)‖ ∈ Icc (1 / 2 : ℝ) 1 :=
  ⟨ζ.2.1, mem_closedBall_zero_iff.1 ζ.1.2⟩

theorem ne_zero_of_between (ζ : between) : (ζ : ℂ) ≠ 0 :=
  norm_pos_iff.1 (one_half_pos.trans_le ζ.2.1)

/-- A point of the round solid torus outside both tubes. -/
def frontPoint (p : between × Circle) : baseHandlebody 0 1 :=
  ⟨annulusPoint p.1 p.2, annulusPoint_mem (norm_mem_of_between p.1) (Circle.norm_coe p.2)⟩

theorem continuous_frontPoint : Continuous frontPoint := by
  have h : Continuous fun p : between × Circle => annulusPoint p.1 p.2 :=
    continuous_annulusPoint (by fun_prop) (fun p => ne_zero_of_between p.1) (by fun_prop)
  exact h.subtype_mk _

/-- The point of the disk half as far from the centre. -/
def halved (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨(z : ℂ) / 2, mem_closedBall_zero_iff.2 (by
    rw [norm_div, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 z.2])⟩

theorem norm_halved (z : closedBall (0 : ℂ) 1) : ‖(halved z : ℂ)‖ = ‖(z : ℂ)‖ / 2 :=
  (norm_div _ _).trans (by rw [Complex.norm_ofNat])

theorem halved_injective : Function.Injective halved := fun z z' h =>
  Subtype.ext (by simpa [halved] using h)

theorem exists_eq_halved {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ ≤ 1 / 2) :
    ∃ y, halved y = z :=
  ⟨⟨2 * z, mem_closedBall_zero_iff.2 (by rw [norm_mul, Complex.norm_ofNat]; linarith)⟩,
    Subtype.ext (mul_div_cancel_left₀ _ two_ne_zero)⟩

/-- The point of the round solid torus that corresponds to one of the free part of a handle. -/
def beltPoint : Component × closedBall (0 : ℂ) 1 × Circle → Space
  | (.inl _, z, β) => polarPoint (slide (halved z)) β
  | (.inr _, z, β) => torusPoint (ringPlace * β) ((1 / 32 : ℝ) • turned z)

/-- A point near the centre of the disk moves away from it. -/
theorem norm_slide_halved_mem (z : closedBall (0 : ℂ) 1) :
    ‖(slide (halved z) : ℂ)‖ ∈ Ioo (1 / 32 : ℝ) 1 := by
  have h : ‖(halved z : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_halved]
    linarith [mem_closedBall_zero_iff.1 z.2]
  have h1 : 1 / 32 ≤ ‖(halved z : ℂ) - ringCentre‖ := by
    have := norm_sub_norm_le ringCentre (halved z : ℂ)
    rw [norm_sub_rev, norm_ringCentre] at this
    linarith
  refine ⟨(le_norm_slide_iff.2 h1).lt_of_ne fun e => ?_,
    (mem_closedBall_zero_iff.1 (slide (halved z)).2).lt_of_ne fun e => ?_⟩
  · have h2 := norm_sub_norm_le ringCentre (-(slide (halved z) : ℂ))
    rw [sub_neg_eq_add, add_comm ringCentre, ← (slide_eq_iff e.symm).1 rfl, norm_neg,
      norm_ringCentre, ← e] at h2
    linarith
  · rw [norm_slide_eq_one_iff.1 e] at h
    norm_num at h

theorem continuous_beltPoint : Continuous beltPoint := by
  refine continuous_prod_of_discrete_left.2 fun x => ?_
  rcases x with a | j
  · have h1 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => (slide (halved p.1) : ℂ) :=
      continuous_subtype_val.comp (slide.continuous.comp (Continuous.subtype_mk (by fun_prop) _))
    have h2 := continuous_normalize h1 fun p => norm_pos_iff.1
      ((by norm_num : (0 : ℝ) < 1 / 32).trans (norm_slide_halved_mem p.1).1)
    exact contDiff_torusPoint.continuous.comp (h2.prodMk (h1.norm.smul
      (continuous_subtype_val.comp continuous_snd)))
  · have h1 : Continuous fun p : closedBall (0 : ℂ) 1 × Circle => turned p.1 :=
      contDiff_turned.continuous.comp (continuous_subtype_val.comp continuous_fst)
    exact contDiff_torusPoint.continuous.comp ((continuous_const.mul (continuous_subtype_val.comp
      continuous_snd)).prodMk (h1.const_smul (1 / 32 : ℝ)))

/-! ### How the pieces meet -/

theorem norm_slide_mem (ζ : between) : ‖(slide ζ : ℂ)‖ ∈ Ioc (0 : ℝ) 1 :=
  ⟨(by norm_num : (0 : ℝ) < 1 / 32).trans_le (le_norm_slide_iff.2 ζ.2.2),
    mem_closedBall_zero_iff.1 (slide ζ.1).2⟩

theorem norm_slide_halved_mem' (z : closedBall (0 : ℂ) 1) :
    ‖(slide (halved z) : ℂ)‖ ∈ Ioc (0 : ℝ) 1 :=
  ⟨(by norm_num : (0 : ℝ) < 1 / 32).trans (norm_slide_halved_mem z).1,
    (norm_slide_halved_mem z).2.le⟩

theorem norm_ringPlace_mul (β : Circle) : ‖ringPlace * β‖ = 1 := by
  rw [norm_mul, norm_ringPlace, one_mul, Circle.norm_coe]

/-- Points outside the round solid torus are at least as far from its core as those of its side. -/
theorem one_le_norm_of_outside {q : baseHandlebody 0 1} (hq : q ∈ outside) {c w : ℂ} (hc : ‖c‖ = 1)
    (hw : ‖w‖ ≤ 2) (h : (q : Space) = torusPoint c w) : 1 ≤ ‖w‖ := by
  have h1 : (1 / 12 : ℝ) ^ 2 ≤ _ := hq
  rw [h, coreDistSq_torusPoint hc hw, div_pow, div_pow, one_pow] at h1
  have h2 : 1 ≤ ‖w‖ ^ 2 := by linarith
  exact (one_le_sq_iff₀ (norm_nonneg w)).1 h2

theorem outside_eq_frontPoint_iff {q : baseHandlebody 0 1} (hq : q ∈ outside) (ζ : between)
    (β : Circle) : q = frontPoint (ζ, β) ↔ (q : Space) = polarPoint (slide ζ) β := by
  have h : ‖(ζ : ℂ)‖ = 1 → annulusPoint ζ β = polarPoint (slide ζ) β := fun h => by
    rw [annulusPoint_of_norm_eq_one h, slide_of_norm_eq_one h, polarPoint_of_norm_eq_one h]
  have hr := radius_le ζ (norm_mem_of_between ζ).2
  refine ⟨fun e => ?_, fun e => Subtype.ext ?_⟩
  · have e' : (q : Space) = annulusPoint ζ β := congrArg Subtype.val e
    have h1 := one_le_norm_of_outside hq (NormedSpace.norm_normalize (ne_zero_of_between ζ))
      ((norm_radius_smul_of_mem (norm_mem_of_between ζ) (Circle.norm_coe β)).trans_le
        ((radius_mem (norm_mem_of_between ζ)).2.trans one_le_two)) e'
    rw [norm_radius_smul_of_mem (norm_mem_of_between ζ) (Circle.norm_coe β)] at h1
    rw [e', h (le_antisymm (norm_mem_of_between ζ).2 (h1.trans hr))]
  · have hn : ‖‖(slide ζ : ℂ)‖ • (β : ℂ)‖ = ‖(slide ζ : ℂ)‖ := by
      rw [norm_smul, Circle.norm_coe, mul_one, norm_norm]
    have h1 := one_le_norm_of_outside hq
      (NormedSpace.norm_normalize (norm_pos_iff.1 (norm_slide_mem ζ).1))
      (hn.trans_le ((norm_slide_mem ζ).2.trans one_le_two)) e
    rw [hn] at h1
    exact e.trans (h (norm_slide_eq_one_iff.1 (le_antisymm (norm_slide_mem ζ).2 h1))).symm

/-- The free parts of the handles do not reach the side of the round solid torus. -/
theorem outside_ne_beltPoint {q : baseHandlebody 0 1} (hq : q ∈ outside)
    (p : Component × closedBall (0 : ℂ) 1 × Circle) :
    (q : Space) ≠ beltPoint p := by
  intro e
  obtain ⟨a | j, z, β⟩ := p
  · have hn : ‖‖(slide (halved z) : ℂ)‖ • (β : ℂ)‖ = ‖(slide (halved z) : ℂ)‖ := by
      rw [norm_smul, Circle.norm_coe, mul_one, norm_norm]
    have h1 := one_le_norm_of_outside hq
      (NormedSpace.norm_normalize (norm_pos_iff.1 (norm_slide_halved_mem' z).1))
      (hn.trans_le ((norm_slide_halved_mem' z).2.trans one_le_two)) e
    rw [hn] at h1
    exact absurd h1 (not_le.2 (norm_slide_halved_mem z).2)
  · have hn : ‖(1 / 32 : ℝ) • turned z‖ ≤ 1 / 32 := by
      rw [norm_smul, norm_turned, norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.1 z.2]
    have h1 := one_le_norm_of_outside hq (norm_ringPlace_mul β) (hn.trans (by norm_num)) e
    linarith

theorem outside_ne_tori {q : baseHandlebody 0 1} (hq : q ∈ outside)
    (p : Component × Circle × closedBall (0 : ℂ) 1) : q ≠ tori p := by
  intro e
  obtain ⟨a | j, c, w⟩ := p
  · have hw := mem_closedBall_zero_iff.1 w.2
    have hn : ‖(tubeWidth c / 2) • (w : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_of_nonneg (half_pos (tubeWidth_pos _)).le]
      nlinarith [tubeWidth_le_one c, tubeWidth_pos c, norm_nonneg (w : ℂ)]
    have h1 := one_le_norm_of_outside hq (Circle.norm_coe c) (hn.trans (by norm_num))
      ((congrArg Subtype.val e).trans (tori_arc a c w))
    linarith
  · have hw : ‖(w : ℂ)‖ ≤ 2 := (mem_closedBall_zero_iff.1 w.2).trans one_le_two
    have hn : ‖radius (ringDisk w) • turned c‖ = radius (ringDisk w) := by
      rw [norm_smul, norm_turned, Circle.norm_coe, mul_one,
        norm_of_nonneg (radius_ringDisk_pos hw).le]
    have h0 := (radius_le _ (norm_ringDisk_mem' hw).2).trans (norm_ringDisk_mem hw).2
    have h1 := one_le_norm_of_outside hq (NormedSpace.norm_normalize (ringDisk_ne_zero w))
      (hn.trans_le (h0.trans (by norm_num))) ((congrArg Subtype.val e).trans (tori_ring j c w))
    linarith


theorem frontPoint_injective : Function.Injective frontPoint := by
  rintro ⟨ζ, β⟩ ⟨ζ', β'⟩ h
  obtain ⟨e1, e2⟩ := annulusPoint_injective (norm_mem_of_between ζ) (norm_mem_of_between ζ')
    (Circle.norm_coe β) (Circle.norm_coe β') (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext (Subtype.ext e1)) (Circle.ext e2)

theorem polarPoint_slide_injective {ζ ζ' : closedBall (0 : ℂ) 1} {β β' : Circle}
    (hζ : ‖(slide ζ : ℂ)‖ ∈ Ioc (0 : ℝ) 1) (hζ' : ‖(slide ζ' : ℂ)‖ ∈ Ioc (0 : ℝ) 1)
    (h : polarPoint (slide ζ) β = polarPoint (slide ζ') β') : ζ = ζ' ∧ β = β' := by
  obtain ⟨e1, e2⟩ := polarPoint_injective hζ hζ' (Circle.norm_coe β) (Circle.norm_coe β') h
  exact ⟨slide.injective (Subtype.ext e1), Circle.ext e2⟩

/-- On the side of the tube round the arc the two coordinates agree. -/
theorem annulusPoint_half (c : Circle) (β : ℂ) :
    annulusPoint ((c : ℂ) / 2) β = torusPoint c ((tubeWidth c / 2) • β) := by
  have h : (c : ℂ) / 2 = (1 / 2 : ℝ) • (c : ℂ) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [annulusPoint, radius, h, NormedSpace.normalize_smul_of_pos one_half_pos,
    NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe c), norm_smul, Circle.norm_coe]
  norm_num
  ring_nf

theorem norm_smul_turned (z : ℂ) : ‖(1 / 32 : ℝ) • turned z‖ = ‖z‖ / 32 := by
  rw [norm_smul, norm_turned, norm_of_nonneg (by norm_num)]
  ring

theorem polarPoint_ring (β : Circle) (β' : ℂ) : polarPoint ((1 / 32 : ℝ) • (ringPlace * β)) β' =
    torusPoint (ringPlace * β) ((1 / 32 : ℝ) • β') := by
  rw [polarPoint, NormedSpace.normalize_smul_of_pos (by norm_num),
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_ringPlace_mul β), norm_smul,
    norm_ringPlace_mul, mul_one, norm_of_nonneg (by norm_num)]

/-- A point in both coordinates. -/
theorem eq_of_polarPoint_eq {x : ℂ} (hx : ‖x‖ ∈ Ioc (0 : ℝ) 1) {β β' : Circle}
    {z : closedBall (0 : ℂ) 1}
    (e : polarPoint x β = torusPoint (ringPlace * β') ((1 / 32 : ℝ) • turned z)) :
    NormedSpace.normalize x = ringPlace * β' ∧ ‖x‖ = ‖(z : ℂ)‖ / 32 ∧
      ‖x‖ • (β : ℂ) = (1 / 32 : ℝ) • turned z := by
  have hz := mem_closedBall_zero_iff.1 z.2
  have hn : ‖‖x‖ • (β : ℂ)‖ = ‖x‖ := by rw [norm_smul, Circle.norm_coe, mul_one, norm_norm]
  obtain ⟨e1, e2⟩ := torusPoint_injective (NormedSpace.norm_normalize (norm_pos_iff.1 hx.1))
    (norm_ringPlace_mul β') (hn.trans_le (hx.2.trans one_le_two))
    ((norm_smul_turned z).trans_le (by linarith)) e
  exact ⟨e1, by rw [← hn, e2, norm_smul_turned], e2⟩

theorem beltPoint_injective : Function.Injective beltPoint := by
  have ha : ∀ a a' : ArcIndex 1 0, a = a'
    | .inl a, .inl a' => congrArg _ (Subsingleton.elim _ _)
    | .inr a, _ => a.elim0
    | _, .inr a => a.elim0
  have hne : ∀ (z z' : closedBall (0 : ℂ) 1) (β β' : Circle), polarPoint (slide (halved z)) β ≠
      torusPoint (ringPlace * β') ((1 / 32 : ℝ) • turned z') := fun z z' β β' e => by
    linarith [(eq_of_polarPoint_eq (norm_slide_halved_mem' z) e).2.1, (norm_slide_halved_mem z).1,
      mem_closedBall_zero_iff.1 z'.2]
  rintro ⟨a | j, z, β⟩ ⟨a' | j', z', β'⟩ e
  · obtain ⟨e1, rfl⟩ := polarPoint_slide_injective (norm_slide_halved_mem' z)
      (norm_slide_halved_mem' z') e
    rw [ha a a', halved_injective e1]
  · exact absurd e (hne _ _ _ _)
  · exact absurd e.symm (hne _ _ _ _)
  · have hz : ∀ z : closedBall (0 : ℂ) 1, ‖(1 / 32 : ℝ) • turned z‖ ≤ 2 := fun z =>
      (norm_smul_turned z).trans_le (by linarith [mem_closedBall_zero_iff.1 z.2])
    obtain ⟨e1, e2⟩ := torusPoint_injective (norm_ringPlace_mul β) (norm_ringPlace_mul β') (hz z)
      (hz z') e
    have e3 := turned_injective (smul_right_injective ℂ (by norm_num : (1 / 32 : ℝ) ≠ 0) e2)
    have e4 := mul_left_cancel₀ (norm_ne_zero_iff.1 (norm_ringPlace.trans_ne one_ne_zero)) e1
    rw [Subsingleton.elim (α := Fin 1) j j', Subtype.ext e3, Circle.ext e4]

/-- The side of the tube round the arc. -/
theorem frontPoint_eq_tori_arc {a : ArcIndex 1 0} {ζ : between} {β β' : Circle} {c : Circle}
    {b : closedBall (0 : ℂ) 1} (hb : (b : ℂ) = β') :
    frontPoint (ζ, β) = tori (.inl a, c, b) ↔ (ζ : ℂ) = c / 2 ∧ β = β' := by
  have hc : ‖(c : ℂ) / 2‖ = 1 / 2 := by rw [norm_div, Circle.norm_coe, Complex.norm_ofNat]
  refine Subtype.ext_iff.trans ?_
  rw [tori_arc, hb, ← annulusPoint_half]
  constructor
  · intro e
    obtain ⟨e1, e2⟩ := annulusPoint_injective (norm_mem_of_between ζ)
      ⟨hc.ge, hc.trans_le (by norm_num)⟩ (Circle.norm_coe β) (Circle.norm_coe β') e
    exact ⟨e1, Circle.ext e2⟩
  · rintro ⟨e1, rfl⟩
    exact congrArg (annulusPoint · β) e1

/-- The side of the tube round the dotted unknot. -/
theorem frontPoint_eq_tori_ring {j : Fin (0 + 1)} {ζ : between} {β β' : Circle} {c : Circle}
    {b : closedBall (0 : ℂ) 1} (hb : (b : ℂ) = β') : frontPoint (ζ, β) = tori (.inr j, c, b) ↔
      (slide ζ : ℂ) = (1 / 32 : ℝ) • (ringPlace * β') ∧ (β : ℂ) = turned c := by
  have hn : ‖(1 / 32 : ℝ) • (ringPlace * (β' : ℂ))‖ = 1 / 32 := by
    rw [norm_smul, norm_ringPlace_mul, mul_one, norm_of_nonneg (by norm_num)]
  have hβ : ‖(β' : ℂ)‖ ≤ 2 := (Circle.norm_coe β').trans_le one_le_two
  refine Subtype.ext_iff.trans ?_
  rw [tori_ring, hb, slide_eq_iff hn, ← ringDisk_eq hβ]
  constructor
  · exact annulusPoint_injective (norm_mem_of_between ζ) (norm_ringDisk_mem' hβ) (Circle.norm_coe β)
      ((norm_turned c).trans (Circle.norm_coe c))
  · rintro ⟨e1, e2⟩
    exact congrArg₂ annulusPoint e1 e2

theorem front_frontPoint_eq_iff (ζ : between) (β : Circle)
    (p : Component × closedBall (0 : ℂ) 1 × Circle) :
    front tori (frontPoint (ζ, β)) = freePoint p ↔
      polarPoint (slide ζ) β = beltPoint p := by
  refine front_eq_freePoint_iff.trans ?_
  obtain ⟨a | j, z, β'⟩ := p
  · constructor
    · rintro ⟨c, hc, e⟩
      obtain ⟨e1, rfl⟩ := (frontPoint_eq_tori_arc rfl).1 e
      have e2 : (ζ : closedBall (0 : ℂ) 1) = halved z := Subtype.ext (e1.trans (by rw [← hc]; rfl))
      rw [e2]
      rfl
    · intro e
      obtain ⟨e1, rfl⟩ := polarPoint_slide_injective (norm_slide_mem ζ) (norm_slide_halved_mem' z) e
      have hz : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (by
        have := (norm_mem_of_between ζ).1
        rw [e1, norm_halved] at this
        linarith)
      obtain ⟨c, hc⟩ := eq_circle hz
      exact ⟨c, hc.symm, (frontPoint_eq_tori_arc rfl).2 ⟨by rw [e1, hc]; rfl, rfl⟩⟩
  · constructor
    · rintro ⟨c, hc, e⟩
      obtain ⟨e1, e2⟩ := (frontPoint_eq_tori_ring rfl).1 e
      rw [e1, polarPoint_ring, e2, ← hc]
      rfl
    · intro e
      obtain ⟨e1, e2, e3⟩ := eq_of_polarPoint_eq (norm_slide_mem ζ) e
      have h1 := le_norm_slide_iff.2 ζ.2.2
      have hz : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (by linarith)
      obtain ⟨c, hc⟩ := eq_circle hz
      rw [hz] at e2
      refine ⟨c, hc.symm, (frontPoint_eq_tori_ring rfl).2 ⟨?_, ?_⟩⟩
      · rw [← NormedSpace.norm_smul_normalize (slide ζ : ℂ), e1, e2]
      · rw [e2] at e3
        rw [hc]
        exact smul_right_injective ℂ (by norm_num : (1 / 32 : ℝ) ≠ 0) e3


/-! ### The pieces cover -/

theorem exists_turned_eq (x : ℂ) : ∃ z, turned z = x ∧ ‖z‖ = ‖x‖ := by
  refine ⟨(starRingEnd ℂ) (Complex.I * x), ?_, ?_⟩
  · rw [turned, Complex.conj_conj, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · rw [RCLike.norm_conj, norm_mul, Complex.norm_I, one_mul]

theorem exists_circle_smul {w : ℂ} (h : w ≠ 0) : ∃ β : Circle, ‖w‖ • (β : ℂ) = w := by
  obtain ⟨β, hβ⟩ := eq_circle (NormedSpace.norm_normalize h)
  exact ⟨β, by rw [hβ, NormedSpace.norm_smul_normalize]⟩

theorem exists_ringPlace_mul (c : ℂ) : ∃ b, ringPlace * b = c ∧ ‖b‖ = ‖c‖ := by
  have h : ringPlace ≠ 0 := norm_ne_zero_iff.1 (norm_ringPlace.trans_ne one_ne_zero)
  refine ⟨ringPlace⁻¹ * c, by rw [← mul_assoc, mul_inv_cancel₀ h, one_mul], ?_⟩
  rw [norm_mul, norm_inv, norm_ringPlace, inv_one, one_mul]

/-- The part of the front that no handle covers. -/
theorem uncovered_iff (q : baseHandlebody 0 1) :
    (∀ i a b, tori (i, a, b) = q → ‖(b : ℂ)‖ = 1) ↔ q ∈ outside ∨ q ∈ range frontPoint := by
  constructor
  · intro h
    by_cases hq : q ∈ outside
    · exact Or.inl hq
    obtain ⟨c, w, hc, hw, e⟩ := exists_torusPoint_eq (i := 0) (not_le.1 hq)
    obtain ⟨c, rfl⟩ := eq_circle hc
    have hσ := tubeWidth_pos c
    have hσ1 := tubeWidth_le_one c
    have h1 : tubeWidth c / 2 ≤ ‖w‖ := by
      by_contra h1
      have h2 : ‖(2 / tubeWidth c) • w‖ < 1 := by
        rw [norm_smul, norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_one hσ]
        linarith
      refine h2.ne (h (.inl (.inl 0)) c ⟨_, mem_closedBall_zero_iff.2 h2.le⟩ (Subtype.ext ?_))
      rw [tori_arc, ← e, smul_smul, show tubeWidth c / 2 * (2 / tubeWidth c) = 1 by field_simp,
        one_smul]
    have hw0 : 0 < ‖w‖ := (half_pos hσ).trans_le h1
    obtain ⟨β, hβ⟩ := exists_circle_smul (norm_pos_iff.1 hw0)
    set ρ := (‖w‖ + 1 - tubeWidth c) / (2 - tubeWidth c) with hρ
    have hρ1 : 1 / 2 ≤ ρ := by
      rw [hρ, le_div_iff₀ (by linarith)]
      linarith
    have hρ2 : ρ ≤ 1 := by
      rw [hρ, div_le_one (by linarith)]
      linarith
    have hn : ‖ρ • (c : ℂ)‖ = ρ := by
      rw [norm_smul, Circle.norm_coe, mul_one, norm_of_nonneg (by linarith)]
    have hr : annulusPoint (ρ • (c : ℂ)) β = q := by
      rw [annulusPoint, radius, NormedSpace.normalize_smul_of_pos (by linarith),
        NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe c), hn, ← e]
      congr 1
      rw [← hβ]
      congr 1
      linear_combination div_mul_cancel₀ (‖w‖ + 1 - tubeWidth c)
        (by linarith : (0 : ℝ) < 2 - tubeWidth c).ne'
    have hd : 1 / 32 ≤ ‖ρ • (c : ℂ) - ringCentre‖ := by
      by_contra hd
      obtain ⟨b, hb, hb'⟩ := exists_ringPlace_mul ((32 : ℝ) • (ρ • (c : ℂ) - ringCentre))
      have hb1 : ‖b‖ < 1 := by
        rw [hb', norm_smul, norm_of_nonneg (by norm_num)]
        linarith
      obtain ⟨z, hz, hz'⟩ := exists_turned_eq β
      obtain ⟨z, rfl⟩ := eq_circle (hz'.trans (Circle.norm_coe β))
      refine hb1.ne (h (.inr 0) z ⟨b, mem_closedBall_zero_iff.2 hb1.le⟩ (Subtype.ext ?_))
      rw [tori_ring, hz, ← hr, ringDisk_eq (hb1.le.trans one_le_two), hb, smul_smul]
      norm_num
    exact Or.inr ⟨(⟨⟨ρ • (c : ℂ), mem_closedBall_zero_iff.2 (hn.trans_le hρ2)⟩,
      hn.symm ▸ hρ1, hd⟩, β), Subtype.ext hr⟩
  · rintro (hq | ⟨⟨ζ, β⟩, rfl⟩) i c b e
    · exact absurd e.symm (outside_ne_tori hq _)
    · have hb := mem_closedBall_zero_iff.1 b.2
      refine le_antisymm hb ?_
      rcases i with a | j
      · have hn : ‖(tubeWidth c / 2) • (b : ℂ)‖ = tubeWidth c / 2 * ‖(b : ℂ)‖ := by
          rw [norm_smul, norm_of_nonneg (half_pos (tubeWidth_pos _)).le]
        have hr := norm_radius_smul_of_mem (norm_mem_of_between ζ) (Circle.norm_coe β)
        obtain ⟨e1, e2⟩ := torusPoint_injective (Circle.norm_coe c)
          (NormedSpace.norm_normalize (ne_zero_of_between ζ))
          (hn.trans_le (by nlinarith [tubeWidth_pos c, tubeWidth_le_one c]))
          (hr.trans_le ((radius_mem (norm_mem_of_between ζ)).2.trans one_le_two))
          ((tori_arc a c b).symm.trans (congrArg Subtype.val e))
        have h := tubeWidth_le_radius (norm_mem_of_between ζ).1
        rw [← hr, ← e2, hn, ← e1] at h
        exact le_of_mul_le_mul_left (by linarith) (half_pos (tubeWidth_pos c))
      · have e' := ((tori_ring j c b).symm.trans (congrArg Subtype.val e))
        have h := (annulusPoint_injective (norm_ringDisk_mem' (hb.trans one_le_two))
          (norm_mem_of_between ζ) ((norm_turned c).trans (Circle.norm_coe c)) (Circle.norm_coe β)
          e').1
        have h2 := ζ.2.2
        rw [← h, ringDisk_eq (hb.trans one_le_two), add_sub_cancel_right, norm_smul, norm_mul,
          norm_ringPlace, one_mul, norm_of_nonneg (by norm_num)] at h2
        linarith


theorem polarPoint_mem {x : ℂ} (hx : ‖x‖ ∈ Ioc (0 : ℝ) 1) (β : Circle) :
    polarPoint x β ∈ baseHandlebody 0 1 :=
  torusPoint_mem (NormedSpace.norm_normalize (norm_pos_iff.1 hx.1))
    (by rw [norm_smul, Circle.norm_coe, mul_one, norm_norm]; exact hx.2)

/-- Every point of the handlebody corresponds to one of the front boundary. -/
theorem exists_piece (q : baseHandlebody 0 1) : q ∈ outside ∨
    (∃ (ζ : between) (β : Circle), polarPoint (slide ζ) β = q) ∨ ∃ p, beltPoint p = q := by
  by_cases hq : q ∈ outside
  · exact Or.inl hq
  obtain ⟨c, w, hc, hw, e⟩ := exists_torusPoint_eq (i := 0) (not_le.1 hq)
  obtain ⟨c, rfl⟩ := eq_circle hc
  refine Or.inr ?_
  rcases le_or_gt ‖w‖ (1 / 32) with h | h
  · obtain ⟨b, hb, hb'⟩ := exists_ringPlace_mul c
    obtain ⟨b, rfl⟩ := eq_circle (hb'.trans (Circle.norm_coe c))
    obtain ⟨z, hz, hz'⟩ := exists_turned_eq ((32 : ℝ) • w)
    have hz1 : ‖z‖ ≤ 1 := by
      rw [hz', norm_smul, norm_of_nonneg (by norm_num)]
      linarith
    refine Or.inr ⟨(.inr 0, ⟨z, mem_closedBall_zero_iff.2 hz1⟩, b), ?_⟩
    change torusPoint (ringPlace * b) ((1 / 32 : ℝ) • turned z) = q
    rw [hb, hz, smul_smul, ← e]
    norm_num
  · have hn : ‖‖w‖ • (c : ℂ)‖ = ‖w‖ := by rw [norm_smul, Circle.norm_coe, mul_one, norm_norm]
    have hw0 : 0 < ‖w‖ := (by norm_num : (0 : ℝ) < 1 / 32).trans h
    obtain ⟨β, hβ⟩ := exists_circle_smul (norm_pos_iff.1 hw0)
    obtain ⟨ζ, hζ⟩ := slide.surjective
      ⟨‖w‖ • (c : ℂ), mem_closedBall_zero_iff.2 (hn.trans_le hw.le)⟩
    have e2 : polarPoint (slide ζ) β = q := by
      rw [hζ, polarPoint, NormedSpace.normalize_smul_of_pos hw0,
        NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe c), hn, hβ, e]
    rcases le_total (1 / 2) ‖(ζ : ℂ)‖ with h1 | h1
    · refine Or.inl ⟨⟨ζ, h1, le_norm_slide_iff.1 ?_⟩, β, e2⟩
      rw [hζ]
      exact h.le.trans hn.ge
    · obtain ⟨z, rfl⟩ := exists_eq_halved h1
      exact Or.inr ⟨(.inl (.inl 0), z, β), e2⟩

/-- **The front boundary is the handlebody** `M_{0,1}`, the points outside the round solid torus
staying fixed. -/
theorem exists_homeomorph_frontBoundary : ∃ e : frontBoundary tori ≃ₜ baseHandlebody 0 1,
    ∀ q ∈ outside, ∀ h, e ⟨front tori q, h⟩ = q := by
  let P := (outside ⊕ between × Circle) ⊕ Component × closedBall (0 : ℂ) 1 × Circle
  let F : P → RelativeHandlebody tori :=
    Sum.elim (Sum.elim (fun q => front tori q) fun p => front tori (frontPoint p)) freePoint
  let G : P → Space :=
    Sum.elim (Sum.elim (fun q => ((q : baseHandlebody 0 1) : Space))
      fun p => polarPoint (slide p.1) p.2) beltPoint
  have : CompactSpace outside := isCompact_iff_compactSpace.1 isClosed_outside.isCompact
  have : CompactSpace between := isCompact_iff_compactSpace.1 isClosed_between.isCompact
  have hF : Continuous F := ((continuous_front.comp continuous_subtype_val).sumElim
    (continuous_front.comp continuous_frontPoint)).sumElim continuous_freePoint
  have hG : Continuous G := by
    have h1 : Continuous fun p : between × Circle => (slide p.1 : ℂ) := by fun_prop
    have h2 := continuous_normalize h1 fun p => norm_pos_iff.1 (norm_slide_mem p.1).1
    exact ((continuous_subtype_val.comp continuous_subtype_val).sumElim
      (contDiff_torusPoint.continuous.comp (h2.prodMk (h1.norm.smul
        (continuous_subtype_val.comp continuous_snd))))).sumElim continuous_beltPoint
  have hFm : ∀ x, F x ∈ frontBoundary tori := by
    rintro ((q | p) | ⟨i, z, β⟩)
    · exact Or.inl ⟨q, (uncovered_iff _).2 (Or.inl q.2), rfl⟩
    · exact Or.inl ⟨_, (uncovered_iff _).2 (Or.inr ⟨p, rfl⟩), rfl⟩
    · exact Or.inr ⟨_, Circle.norm_coe β, rfl⟩
  have hGm : ∀ x, G x ∈ baseHandlebody 0 1 := by
    rintro ((q | p) | ⟨a | j, z, β⟩)
    · exact q.1.2
    · exact polarPoint_mem (norm_slide_mem p.1) p.2
    · exact polarPoint_mem (norm_slide_halved_mem' z) β
    · exact torusPoint_mem (norm_ringPlace_mul β) ((norm_smul_turned z).trans_le
        (by linarith [mem_closedBall_zero_iff.1 z.2]))
  have hF' := IsQuotientMap.of_compact_t2 (hF.subtype_mk hFm) (by
    rintro ⟨_, ⟨q, hq, rfl⟩ | ⟨⟨i, z, b⟩, hb, rfl⟩⟩
    · rcases (uncovered_iff q).1 hq with h | ⟨p, rfl⟩
      exacts [⟨.inl (.inl ⟨q, h⟩), rfl⟩, ⟨.inl (.inr p), rfl⟩]
    · exact ⟨.inr (i, z, ⟨b, mem_sphere_zero_iff_norm.2 hb⟩), rfl⟩)
  have hG' := IsQuotientMap.of_compact_t2 (hG.subtype_mk hGm) (by
    intro q
    rcases exists_piece q with h | ⟨ζ, β, h⟩ | ⟨p, h⟩
    exacts [⟨.inl (.inl ⟨_, h⟩), rfl⟩, ⟨.inl (.inr (ζ, β)), Subtype.ext h⟩,
      ⟨.inr p, Subtype.ext h⟩])
  have hOF : ∀ (q : outside) p, front tori q = front tori (frontPoint p) ↔
      ((q : baseHandlebody 0 1) : Space) = polarPoint (slide p.1) p.2 := fun q p =>
    front_injective.eq_iff.trans (outside_eq_frontPoint_iff q.2 p.1 p.2)
  have hOH : ∀ (q : outside) p, front tori q = freePoint p ↔
      ((q : baseHandlebody 0 1) : Space) = beltPoint p := fun q p =>
    iff_of_false (fun e => by
      obtain ⟨c, -, e⟩ := front_eq_freePoint_iff.1 e
      exact outside_ne_tori q.2 _ e) (outside_ne_beltPoint q.2 p)
  have hFG : ∀ x y, F x = F y ↔ G x = G y := by
    rintro ((q | p) | x) ((q' | p') | x')
    · exact front_injective.eq_iff.trans Subtype.ext_iff
    · exact hOF q p'
    · exact hOH q x'
    · exact eq_comm.trans ((hOF q' p).trans eq_comm)
    · refine front_injective.eq_iff.trans (frontPoint_injective.eq_iff.trans
        ⟨fun e => by rw [e], fun e => ?_⟩)
      obtain ⟨e1, e2⟩ := polarPoint_slide_injective (norm_slide_mem p.1) (norm_slide_mem p'.1) e
      exact Prod.ext (Subtype.ext e1) e2
    · exact front_frontPoint_eq_iff p.1 p.2 x'
    · exact eq_comm.trans ((hOH q' x).trans eq_comm)
    · exact eq_comm.trans ((front_frontPoint_eq_iff p'.1 p'.2 x).trans eq_comm)
    · exact freePoint_injective.eq_iff.trans beltPoint_injective.eq_iff.symm
  have hk : ∀ x y, (⟨F x, hFm x⟩ : frontBoundary tori) = ⟨F y, hFm y⟩ ↔
      (⟨G x, hGm x⟩ : baseHandlebody 0 1) = ⟨G y, hGm y⟩ := fun x y => by
    rw [Subtype.mk.injEq, Subtype.mk.injEq, hFG]
  exact ⟨hF'.homeomorphOfKerEq hG' hk,
    fun q hq h => hF'.homeomorphOfKerEq_apply hG' hk (.inl (.inl ⟨q, hq⟩))⟩

end EncircledArc

end StatementNotions

end
