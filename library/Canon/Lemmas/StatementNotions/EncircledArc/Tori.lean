/-
The attaching maps along the tubes of a half circle and a dotted unknot round it.
-/
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Lemmas.StatementNotions.EncircledArc.Tubes
import Canon.StatementNotions.PresentedCobordism

/-!
# The attaching maps for one arc through one dotted unknot

The relative handlebody of the half circle under the top face and of the dotted unknot round it is
attached along two solid tori in the handlebody `M_{0,1}`, both inside a round solid torus.

## Main definitions and results

* `StatementNotions.EncircledArc.tori`: the attaching maps.
* `StatementNotions.EncircledArc.areAttachingMaps_tori`
* `StatementNotions.EncircledArc.front_eq_freePoint_iff`: how the handles meet the front.
-/

open FiniteTypeFoundations Kirby Metric Real Set
open StatementNotions.RelativeHandlebody
open scoped unitInterval

noncomputable section

namespace StatementNotions

namespace EncircledArc

/-! ### The round solid torus in the handlebody -/

theorem eq_circle {c : ℂ} (hc : ‖c‖ = 1) : ∃ d : Circle, (d : ℂ) = c :=
  ⟨⟨c, mem_sphere_zero_iff_norm.2 hc⟩, rfl⟩

theorem sqrt_torusPoint {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 2) :
    √((torusPoint c w - vertical) 0 ^ 2 + (torusPoint c w - vertical) 2 ^ 2) =
      1 / 4 + w.im / 12 := by
  have h1 : c.re ^ 2 + c.im ^ 2 = 1 := by
    have := Complex.sq_norm c
    rw [hc, Complex.normSq_apply] at this
    linarith
  have h2 := (abs_le.1 ((Complex.abs_im_le_norm w).trans hw)).1
  rw [← sqrt_sq (by linarith : 0 ≤ 1 / 4 + w.im / 12)]
  congr 1
  simp only [torusPoint, vertical, PiLp.sub_apply, Matrix.cons_val]
  linear_combination (1 / 4 + w.im / 12) ^ 2 * h1

theorem coreDistSq_torusPoint {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 2) (i : Fin 1) :
    coreDistSq 1 i (torusPoint c w - vertical) = (‖w‖ / 12) ^ 2 := by
  rw [coreDistSq_one, sqrt_torusPoint hc hw, div_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [torusPoint, vertical]
  ring

theorem exists_torusPoint_eq {q : Space} {i : Fin 1}
    (hq : coreDistSq 1 i (q - vertical) < (1 / 12) ^ 2) :
    ∃ c w : ℂ, ‖c‖ = 1 ∧ ‖w‖ < 1 ∧ torusPoint c w = q := by
  rw [coreDistSq_one] at hq
  set x := (q - vertical) 0 with hx
  set z := (q - vertical) 2 with hz
  set r := √(x ^ 2 + z ^ 2)
  have hr : 0 < r := by
    by_contra hr
    have : r = 0 := le_antisymm (not_lt.1 hr) (sqrt_nonneg _)
    rw [this] at hq
    nlinarith [sq_nonneg ((q - vertical) 1)]
  have hr2 : r ^ 2 = x ^ 2 + z ^ 2 := sq_sqrt (by positivity)
  refine ⟨⟨-(x / r), -(z / r)⟩, ⟨-(12 * q 1), 12 * (r - 1 / 4)⟩, ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    field_simp
    linarith
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp [vertical] at hq
    nlinarith
  · refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [torusPoint, hx, hz, vertical]
    all_goals field_simp
    ring

theorem torusPoint_mem {c w : ℂ} (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) :
    torusPoint c w ∈ baseHandlebody 0 1 := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm c).trans hc.le)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm c).trans hc.le)
  have h3 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h4 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have e : (torusPoint c w - vertical) 2 = -((1 / 4 + w.im / 12) * c.im) := by
    simp [torusPoint, vertical]
  refine Or.inl ⟨torusPoint c w - vertical, ⟨?_, ?_, ?_⟩, sub_add_cancel _ _⟩
  · simp only [torusPoint, vertical, PiLp.sub_apply, Matrix.cons_val]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · simp only [torusPoint, vertical, PiLp.sub_apply, Matrix.cons_val]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [e]
    rcases le_total 0 c.im with h | h
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · refine Or.inr ⟨by nlinarith, 0, ?_⟩
      rw [coreDistSq_torusPoint hc (hw.trans one_le_two)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-! ### The attaching maps -/

theorem continuous_normalize {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => NormedSpace.normalize (f x) :=
  (hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)).smul hf

theorem continuous_annulusPoint {X : Type*} [TopologicalSpace X] {f β : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) (hβ : Continuous β) : Continuous fun x => annulusPoint (f x) (β x) := by
  have h2 := continuous_normalize hf h
  have h4 : Continuous fun x => radius (f x) := (((continuous_tubeWidth.comp h2).mul
    (continuous_const.sub hf.norm)).add (continuous_const.mul hf.norm)).sub continuous_const
  exact contDiff_torusPoint.continuous.comp (h2.prodMk (h4.smul hβ))

theorem norm_radius_smul_of_mem {ζ β : ℂ} (h : ‖ζ‖ ∈ Icc (1 / 2 : ℝ) 1) (hβ : ‖β‖ = 1) :
    ‖radius ζ • β‖ = radius ζ := by
  rw [norm_smul, hβ, mul_one, norm_of_nonneg (radius_mem h).1.le]

theorem annulusPoint_mem {ζ β : ℂ} (h : ‖ζ‖ ∈ Icc (1 / 2 : ℝ) 1) (hβ : ‖β‖ = 1) :
    annulusPoint ζ β ∈ baseHandlebody 0 1 :=
  torusPoint_mem (NormedSpace.norm_normalize (norm_pos_iff.1 (one_half_pos.trans_le h.1)))
    ((norm_radius_smul_of_mem h hβ).trans_le (radius_mem h).2)

theorem norm_half_tubeWidth_smul_le (c : ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(tubeWidth c / 2) • w‖ ≤ 1 / 2 := by
  rw [norm_smul, norm_of_nonneg (half_pos (tubeWidth_pos _)).le]
  nlinarith [tubeWidth_le_one c, tubeWidth_pos c, norm_nonneg w]

/-- The indices of the components: one arc and one closed component. -/
abbrev Component : Type :=
  ArcIndex 1 0 ⊕ Fin (0 + 1)

/-- The attaching maps along the two tubes, the first of which is closed through the handle. -/
def tori : Component × Circle × closedBall (0 : ℂ) 1 → baseHandlebody 0 1
  | (.inl _, c, w) => ⟨torusPoint c ((tubeWidth c / 2) • (w : ℂ)),
      torusPoint_mem (Circle.norm_coe c) ((norm_half_tubeWidth_smul_le c
        (mem_closedBall_zero_iff.1 w.2)).trans (by norm_num))⟩
  | (.inr _, c, w) => ⟨annulusPoint (ringDisk w) (turned c), annulusPoint_mem
      (norm_ringDisk_mem' ((mem_closedBall_zero_iff.1 w.2).trans one_le_two))
      ((norm_turned c).trans (Circle.norm_coe c))⟩

theorem tori_arc (a : ArcIndex 1 0) (c : Circle) (w : closedBall (0 : ℂ) 1) :
    (tori (.inl a, c, w) : Space) = torusPoint c ((tubeWidth c / 2) • (w : ℂ)) :=
  rfl

theorem tori_ring (j : Fin (0 + 1)) (c : Circle) (w : closedBall (0 : ℂ) 1) :
    (tori (.inr j, c, w) : Space) = annulusPoint (ringDisk w) (turned c) :=
  rfl

theorem arcIndex_eq (a b : ArcIndex 1 0) : a = b := by
  rcases a with a | a
  · rcases b with b | b
    exacts [congrArg _ (Subsingleton.elim _ _), b.elim0]
  · exact a.elim0

/-- Over the top face the round solid torus is the handle. -/
theorem torusPoint_exp_neg (u : ℝ) (w : ℂ) :
    torusPoint (Circle.exp (-(π * u))) w = overArc (t := 1) (s := 0) (.inl 0) u w := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [torusPoint, overArc, solidHandlePoint, handlePoint, circle_exp_re,
    circle_exp_im, vertical, mul_sub, cos_pi_sub, sin_pi_sub, -Circle.coe_exp] <;> ring

theorem areAttachingMaps_tori : AreAttachingMaps (s := 0) (t := 1) undottedTangle tori := by
  refine ⟨_, _, areTubesOf, fun _ _ _ => rfl, fun a u w => ?_⟩
  obtain rfl := arcIndex_eq a (.inl 0)
  have hw : ∀ x : ℝ, (x / 2) • (w : ℂ) = x • ((w : ℂ) / 2) := fun x => by
    simp only [Complex.real_smul]
    push_cast
    ring
  have hs : 0 ≤ sin (π * u) := sin_nonneg_of_mem_Icc (pi_mul_mem u.2)
  constructor
  · exact (congrArg (torusPoint _) (hw _)).trans (archTube_eq u.2 _).symm
  · refine (congrArg (torusPoint _) (hw _)).trans ?_
    rw [tubeWidth_of_nonpos (by rw [circle_exp_im, sin_neg]; linarith), one_smul,
      torusPoint_exp_neg]

theorem continuous_tori : Continuous tori := by
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  have hc : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  rcases i with a | j
  · exact (contDiff_torusPoint.continuous.comp (hc.prodMk
      (((continuous_tubeWidth.comp hc).div_const 2).smul hw))).subtype_mk _
  · exact (continuous_annulusPoint (contDiff_ringDisk.continuous.comp hw)
      (fun p => ringDisk_ne_zero p.2) (contDiff_turned.continuous.comp hc)).subtype_mk _

theorem tori_injective : Function.Injective tori := by
  have hne : ∀ (c c' : Circle) (w w' : closedBall (0 : ℂ) 1),
      torusPoint c ((tubeWidth c / 2) • (w : ℂ)) ≠ annulusPoint (ringDisk w') (turned c') :=
    fun c c' w w' e => by
      have hw' := (mem_closedBall_zero_iff.1 w'.2).trans one_le_two
      have hw := norm_half_tubeWidth_smul_le c (mem_closedBall_zero_iff.1 w.2)
      have hr := norm_radius_smul_of_mem (norm_ringDisk_mem' hw')
        ((norm_turned c').trans (Circle.norm_coe c'))
      obtain ⟨e1, e2⟩ := torusPoint_injective (Circle.norm_coe c)
        (NormedSpace.norm_normalize (ringDisk_ne_zero w')) (hw.trans (by norm_num))
        (hr.trans_le ((radius_mem (norm_ringDisk_mem' hw')).2.trans one_le_two)) e
      have h := two_mul_tubeWidth_lt hw'
      rw [← hr, ← e2, ← e1, norm_smul, norm_of_nonneg (half_pos (tubeWidth_pos _)).le] at h
      nlinarith [tubeWidth_pos c, mem_closedBall_zero_iff.1 w.2]
  rintro ⟨a | j, c, w⟩ ⟨a' | j', c', w'⟩ e
  · have hw : ∀ (c : Circle) (w : closedBall (0 : ℂ) 1), ‖(tubeWidth c / 2) • (w : ℂ)‖ ≤ 2 :=
      fun c w => (norm_half_tubeWidth_smul_le c (mem_closedBall_zero_iff.1 w.2)).trans (by norm_num)
    obtain ⟨e1, e2⟩ := torusPoint_injective (Circle.norm_coe c) (Circle.norm_coe c') (hw c w)
      (hw c' w') (congrArg Subtype.val e)
    rw [e1] at e2
    rw [arcIndex_eq a a', Circle.ext e1,
      Subtype.ext (smul_right_injective ℂ (half_pos (tubeWidth_pos _)).ne' e2)]
  · exact absurd (congrArg Subtype.val e) (hne _ _ _ _)
  · exact absurd (congrArg Subtype.val e).symm (hne _ _ _ _)
  · have hw : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 2 := fun w =>
      (mem_closedBall_zero_iff.1 w.2).trans one_le_two
    obtain ⟨e1, e2⟩ := annulusPoint_injective (norm_ringDisk_mem' (hw w))
      (norm_ringDisk_mem' (hw w')) ((norm_turned c).trans (Circle.norm_coe c))
      ((norm_turned c').trans (Circle.norm_coe c'))
      (congrArg Subtype.val e)
    rw [Subsingleton.elim (α := Fin 1) j j', Circle.ext (turned_injective e2),
      Subtype.ext (ringDisk_injOn (hw w) (hw w') e1)]

/-! ### Points of the handlebody -/

theorem seam_injective : Function.Injective fun p => ((tori p, 1) : baseHandlebody 0 1 × I) :=
  fun _ _ e => tori_injective (Prod.mk.inj e).1

/-- The part of the handles that is attached. -/
def rim (p : Component × Circle × closedBall (0 : ℂ) 1) :
    Component × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
  (p.1, ⟨p.2.1, mem_closedBall_zero_iff.2 p.2.1.norm_coe.le⟩, p.2.2)

theorem rim_injective : Function.Injective rim := by
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩ e
  simp only [rim, Prod.mk.injEq, Subtype.mk.injEq] at e
  rw [e.1, Circle.ext e.2.1, e.2.2]

theorem front_injective : Function.Injective (front tori) := fun _ _ e =>
  (Prod.mk.inj (GluedSpace.inl_injective seam_injective rim_injective e)).1

/-- A point of the free part of a handle. -/
def freePoint (p : Component × closedBall (0 : ℂ) 1 × Circle) : RelativeHandlebody tori :=
  GluedSpace.inr _ rim (p.1, p.2.1, ⟨p.2.2, mem_closedBall_zero_iff.2 p.2.2.norm_coe.le⟩)

theorem freePoint_injective : Function.Injective freePoint := by
  rintro ⟨i, z, β⟩ ⟨j, z', β'⟩ e
  have h := GluedSpace.inr_injective seam_injective rim_injective e
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  rw [h.1, h.2.1, Circle.ext h.2.2]

/-- A point of the front is in a handle just when the handle is attached there. -/
theorem front_eq_freePoint_iff {q : baseHandlebody 0 1}
    {p : Component × closedBall (0 : ℂ) 1 × Circle} : front tori q = freePoint p ↔
      ∃ c : Circle, (p.2.1 : ℂ) = c ∧
        q = tori (p.1, c, ⟨p.2.2, mem_closedBall_zero_iff.2 p.2.2.norm_coe.le⟩) := by
  refine (GluedSpace.inl_eq_inr_iff seam_injective rim_injective).trans ⟨?_, ?_⟩
  · rintro ⟨⟨i, c, w⟩, e1, e2⟩
    obtain ⟨rfl, e3, rfl⟩ := by simpa only [rim, Prod.mk.injEq] using e2
    exact ⟨c, congrArg Subtype.val e3, (Prod.mk.inj e1).1⟩
  · rintro ⟨c, hc, e⟩
    exact ⟨_, Prod.ext e rfl, Prod.ext rfl (Prod.ext (Subtype.ext hc) rfl)⟩

theorem continuous_front : Continuous (front tori) :=
  GluedSpace.continuous_inl.comp (Continuous.prodMk_left 1)

theorem continuous_freePoint : Continuous freePoint :=
  GluedSpace.continuous_inr.comp (by fun_prop)

/-- The handlebody `M_{0,1}` is the standard handlebody of genus one, moved up. -/
theorem baseHandlebody_eq : baseHandlebody 0 1 = (· + vertical) '' standardHandlebody 1 := by
  refine union_eq_left.2 ?_
  rintro _ ⟨q, ⟨h0, h1, h2 | ⟨-, i, -⟩⟩, rfl⟩
  · refine ⟨mirrored q - vertical - vertical, ⟨?_, ?_, Or.inl ⟨?_, ?_⟩⟩, sub_add_cancel _ _⟩
    all_goals simp only [mirrored, vertical, PiLp.sub_apply, Matrix.cons_val]
    · simpa using h0
    · simpa using h1
    · linarith [h2.2]
    · linarith [h2.1]
  · exact i.elim0

instance : CompactSpace (baseHandlebody 0 1) :=
  isCompact_iff_compactSpace.1
    (baseHandlebody_eq ▸ (isCompact_standardHandlebody 1).image (by fun_prop))

instance : T2Space (RelativeHandlebody tori) :=
  GluedSpace.t2Space ((continuous_tori.prodMk continuous_const).isClosedEmbedding seam_injective)
    (Continuous.isClosedEmbedding (by fun_prop) rim_injective)

end EncircledArc

end StatementNotions

end
