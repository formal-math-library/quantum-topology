/-
Sets of classes invariant under the squares of the twists are invariant under the twist flows.
-/
import Canon.Lemmas.Dynamics.IrrationalFlow
import Canon.Lemmas.SU2Rep.Ergodicity.ClassNullSets
import Canon.Lemmas.SU2Rep.Ergodicity.CurveTraceNull
import Canon.Lemmas.SU2Rep.Ergodicity.TwistClass

/-!
# Invariance under twist flows from invariance under twists

The flow along a curve, its time divided by the frequency `sin θ / 2π` of the class, has period
one, and the square of the twist along the curve is this flow at the time `θ / π`, where `cos θ`
is half the trace on the curve.  This time is irrational outside a null set, so a set invariant
under the square of the twist is invariant up to null sets under the flow.

## Main definitions

* `SU2Rep.twistPeriod`, `SU2Rep.IsStandardGenerators.periodTwist`

## Main results

* `SU2Rep.IsStandardGenerators.twistClass_preimage_ae_eq`
-/

open Matrix MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

attribute [local instance] homTopology

/-- The sine of the rotation angle of a class on an element of the group. -/
def classSine (c : Γ) (x : RepSpace Γ) : ℝ := √(1 - (RepSpace.trace c x / 2) ^ 2)

/-- The period of the twist flow along a curve with value `c` at a class; `0` where the class is
central on the curve, the flow being constant there. -/
def twistPeriod (c : Γ) (x : RepSpace Γ) : ℝ := 2 * Real.pi / classSine c x

/-- Half a trace function at the class of a representation. -/
theorem trace_mk_div_two (c : Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.trace c (RepSpace.mk ρ) / 2 = ((ρ c).1 0 0).re := by
  rw [repSpaceTrace_mk, trace_su2, Complex.ofReal_re]
  ring

/-- The sine at the class of a representation is the imaginary part of the upper eigenvalue. -/
theorem classSine_mk (c : Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    classSine c (RepSpace.mk ρ) = (upperEigenvalue (ρ c)).im := by
  rw [classSine, trace_mk_div_two]
  rfl

/-- The sine is continuous. -/
theorem continuous_classSine (c : Γ) : Continuous (classSine c : RepSpace Γ → ℝ) :=
  (continuous_const.sub (((continuous_repSpaceTrace c).div_const 2).pow 2)).sqrt

/-- The sine along a family with smooth entries is smooth where it does not vanish. -/
theorem contDiffOn_classSine {n : ℕ} {V : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) (c : Γ)
    (hne : ∀ x ∈ V, classSine c (RepSpace.mk (ρ x)) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => classSine c (RepSpace.mk (ρ x))) V := by
  simp only [classSine, repSpaceTrace_mk] at hne ⊢
  exact (contDiffOn_const.sub (((contDiffOn_re_trace hρ c).div_const 2).pow 2)).sqrt
    fun x hx h => hne x hx (by rw [h, Real.sqrt_zero])

/-- The flow along a curve is periodic in the time. -/
theorem IsStandardGenerators.twistClass_add_mul_period (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (t : ℝ) (n : ℤ) (x : RepSpace Γ) :
    hab.twistClass T (t + n * twistPeriod (curveValue T (standardTuple a b)) x) x =
      hab.twistClass T t x := by
  induction x using Quotient.inductionOn with | _ ρ => ?_
  show hab.twistClass T (t + n * twistPeriod _ (RepSpace.mk ρ)) (RepSpace.mk ρ) =
    hab.twistClass T t (RepSpace.mk ρ)
  rw [twistPeriod, classSine_mk, map_curveValue]
  set γ := curveValue T (ρ ∘ standardTuple a b) with hγ
  rcases eq_or_ne (upperEigenvalue γ).im 0 with h | h
  · rw [h, div_zero, mul_zero, add_zero]
  · refine congrArg RepSpace.mk (hab.hom_ext_tuple ?_)
    rw [hab.twistHom_comp, hab.twistHom_comp, twistFlow, twistFlow, ← hγ]
    congr 1
    have hp : Function.Periodic (fun u => twistPower u γ)
        (2 * Real.pi / (upperEigenvalue γ).im) := fun u => twistPower_add_period h u
    exact (hp.int_mul n) t

/-- The flow along a curve with the time divided by the frequency: an action of the circle. -/
def IsStandardGenerators.periodTwist (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (s : AddCircle (1 : ℝ)) (x : RepSpace Γ) : RepSpace Γ :=
  hab.twistClass T
    ((AddCircle.equivIco 1 0 s : ℝ) * twistPeriod (curveValue T (standardTuple a b)) x) x

/-- The action of the circle at the class of a real number. -/
theorem IsStandardGenerators.periodTwist_coe (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (r : ℝ) (x : RepSpace Γ) :
    hab.periodTwist T r x =
      hab.twistClass T (r * twistPeriod (curveValue T (standardTuple a b)) x) x := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (AddCircle.equivIco (1 : ℝ) 0 r : ℝ) = r + n :=
    ⟨-toIcoDiv one_pos 0 r, by
      show toIcoMod one_pos 0 r = _
      rw [toIcoMod, zsmul_eq_mul, mul_one, sub_eq_add_neg, Int.cast_neg]⟩
  rw [periodTwist, hn, add_mul, hab.twistClass_add_mul_period]

/-- The trace on the curve is constant along the action of the circle. -/
theorem IsStandardGenerators.trace_periodTwist (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (s : AddCircle (1 : ℝ)) (x : RepSpace Γ) :
    RepSpace.trace (curveValue T (standardTuple a b)) (hab.periodTwist T s x) =
      RepSpace.trace (curveValue T (standardTuple a b)) x :=
  hab.trace_twistClass T _ x

/-- The action of the circle is additive. -/
theorem IsStandardGenerators.periodTwist_add (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (s t : AddCircle (1 : ℝ)) (x : RepSpace Γ) :
    hab.periodTwist T (s + t) x = hab.periodTwist T s (hab.periodTwist T t x) := by
  induction s using QuotientAddGroup.induction_on with | _ r => ?_
  induction t using QuotientAddGroup.induction_on with | _ u => ?_
  rw [← QuotientAddGroup.mk_add, hab.periodTwist_coe, hab.periodTwist_coe, hab.periodTwist_coe,
    twistPeriod, twistPeriod, classSine, classSine, hab.trace_twistClass, add_mul,
    hab.twistClass_add]

/-- The time zero of the action of the circle is the identity. -/
theorem IsStandardGenerators.periodTwist_zero (hab : IsStandardGenerators a b) (T : TwistCurve g)
    (x : RepSpace Γ) : hab.periodTwist T 0 x = x := by
  rw [show (0 : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) from rfl, hab.periodTwist_coe,
    zero_mul, hab.twistClass_zero]

/-- Twist flows lift to smooth families, also for times that vary smoothly with the class. -/
theorem IsStandardGenerators.liftsSmoothly_twistClass (hab : IsStandardGenerators a b) {n : ℕ}
    (T : TwistCurve g) {U : Set (RepSpace Γ)} (hU : IsOpen U) {τ : RepSpace Γ → ℝ}
    (hτ : ∀ c : TraceChart Γ n, ContDiffOn ℝ ∞ (fun w => τ (RepSpace.mk (c.σ w)))
      (c.V ∩ (fun w => RepSpace.mk (c.σ w)) ⁻¹' U)) :
    LiftsSmoothly n U fun x => hab.twistClass T (τ x) x := fun c _ hz hzU =>
  ⟨c.V ∩ (fun w => RepSpace.mk (c.σ w)) ⁻¹' U,
    fun w => hab.twistHom T (τ (RepSpace.mk (c.σ w))) (c.σ w),
    c.continuousOn_mk.isOpen_inter_preimage c.isOpen_V hU, ⟨hz, hzU⟩,
    hab.contDiffOn_twistHom T (hτ c) fun γ p q => (c.contDiffOn γ p q).mono inter_subset_left,
    fun _ _ => rfl⟩

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

/-- The action of the circle is measurable. -/
theorem IsStandardGenerators.measurable_periodTwist (hab : IsStandardGenerators a b)
    (T : TwistCurve g) :
    Measurable fun q : AddCircle (1 : ℝ) × RepSpace Γ => hab.periodTwist T q.1 q.2 :=
  (hab.continuous_twistClass T).measurable.comp
    (((measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco 1 0).measurable.comp measurable_fst)).mul
        ((measurable_const.div (continuous_classSine _).measurable).comp measurable_snd)).prodMk
      measurable_snd)

/-- The twist flow at a given time keeps null sets. -/
theorem IsStandardGenerators.quasiMeasurePreserving_twistClass (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (t : ℝ) :
    Measure.QuasiMeasurePreserving (hab.twistClass T t) (liouvilleMeasure g Γ)
      (liouvilleMeasure g Γ) := by
  have hm : Measurable (hab.twistClass T t) :=
    ((hab.continuous_twistClass T).comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun D hD h0 => ?_⟩
  rw [Measure.map_apply hm hD]
  refine measure_mono_null (t := (irreducibleLocus Γ)ᶜ ∪
    hab.twistClass T (-t) '' (D ∩ irreducibleLocus Γ)) ?_ (measure_union_null
      (liouvilleMeasure_compl_irreducibleLocus g Γ)
      (hab.measure_image_eq_zero_of_liftsSmoothly
        (hab.liftsSmoothly_twistClass T (τ := fun _ => -t) isOpen_univ fun _ => contDiffOn_const)
        (fun x hx => ⟨hx.2, mem_univ x⟩) (measure_mono_null inter_subset_left h0)))
  intro x hx
  by_cases hxi : x ∈ irreducibleLocus Γ
  · exact Or.inr ⟨_, ⟨hx, hab.twistClass_mem_irreducibleLocus T t hxi⟩,
      by rw [← hab.twistClass_add, neg_add_cancel, hab.twistClass_zero]⟩
  · exact Or.inl hxi

/-- The times of the action of the circle keep null sets. -/
theorem IsStandardGenerators.quasiMeasurePreserving_periodTwist (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (s : AddCircle (1 : ℝ)) :
    Measure.QuasiMeasurePreserving (hab.periodTwist T s) (liouvilleMeasure g Γ)
      (liouvilleMeasure g Γ) := by
  induction s using QuotientAddGroup.induction_on with | _ r => ?_
  set c := curveValue T (standardTuple a b)
  have hm : Measurable (hab.periodTwist T (r : AddCircle (1 : ℝ))) :=
    Measurable.comp (f := fun x : RepSpace Γ => ((r : AddCircle (1 : ℝ)), x))
      (hab.measurable_periodTwist T) measurable_prodMk_left
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun D hD h0 => ?_⟩
  rw [Measure.map_apply hm hD]
  set U := {x : RepSpace Γ | classSine c x ≠ 0}
  have hU : IsOpen U := (continuous_classSine c).isOpen_preimage _ isOpen_ne
  have hlift : LiftsSmoothly (6 * g - 6) U (hab.periodTwist T ((-r : ℝ) : AddCircle (1 : ℝ))) := by
    have e : hab.periodTwist T ((-r : ℝ) : AddCircle (1 : ℝ)) =
        fun x => hab.twistClass T (-r * twistPeriod c x) x :=
      funext fun x => hab.periodTwist_coe T (-r) x
    rw [e]
    exact hab.liftsSmoothly_twistClass T hU fun d => contDiffOn_const.mul (contDiffOn_const.div
      (contDiffOn_classSine (fun γ p q => (d.contDiffOn γ p q).mono inter_subset_left) c
        fun w hw => hw.2) fun w hw => hw.2)
  refine measure_mono_null (t := ((irreducibleLocus Γ)ᶜ ∪ D) ∪
    hab.periodTwist T ((-r : ℝ) : AddCircle (1 : ℝ)) '' (D ∩ (irreducibleLocus Γ ∩ U))) ?_
    (measure_union_null (measure_union_null (liouvilleMeasure_compl_irreducibleLocus g Γ) h0)
      (hab.measure_image_eq_zero_of_liftsSmoothly hlift inter_subset_right
        (measure_mono_null inter_subset_left h0)))
  intro x hx
  by_cases hxi : x ∈ irreducibleLocus Γ
  · by_cases hxU : x ∈ U
    · refine Or.inr ⟨_, ⟨hx, hab.twistClass_mem_irreducibleLocus T _ hxi, ?_⟩, ?_⟩
      · simpa only [U, Set.mem_ofPred_eq, classSine, c, hab.trace_periodTwist] using hxU
      · rw [← hab.periodTwist_add, ← QuotientAddGroup.mk_add, neg_add_cancel]
        exact hab.periodTwist_zero T x
    · refine Or.inl (Or.inr ?_)
      have h0 : classSine c x = 0 := not_not.1 hxU
      have hx' : hab.periodTwist T (r : AddCircle (1 : ℝ)) x ∈ D := hx
      rwa [hab.periodTwist_coe, twistPeriod, h0, div_zero, mul_zero, hab.twistClass_zero] at hx'
  · exact Or.inl (Or.inl hxi)

/-- The classes with a given trace on a curve form a null set. -/
theorem IsStandardGenerators.measure_setOf_trace_curveValue (hab : IsStandardGenerators a b)
    (T : TwistCurve g) (v : ℝ) :
    liouvilleMeasure g Γ {x | RepSpace.trace (curveValue T (standardTuple a b)) x = v} = 0 := by
  obtain ⟨α, i, hα⟩ := hab.exists_mulAut_curveValue T
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_comp α
  refine (hab.measure_image_comp_liouvilleMeasure α hΦ _).symm.trans
    (measure_mono_null ?_ (hab.measure_setOf_trace_eq i v))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ρ, rfl⟩ : ∃ ρ, RepSpace.mk ρ = x := Quotient.exists_rep x
  rw [Set.mem_ofPred_eq, repSpaceTrace_mk] at hx
  rw [Set.mem_ofPred_eq, hΦ, repSpaceTrace_mk, ← hx, ← hα]
  rfl

/-- The rotation number on a curve is irrational almost everywhere. -/
theorem IsStandardGenerators.ae_addOrderOf_rotation_eq_zero (hab : IsStandardGenerators a b)
    (T : TwistCurve g) :
    ∀ᵐ x ∂liouvilleMeasure g Γ, addOrderOf ((Real.arccos (RepSpace.trace
      (curveValue T (standardTuple a b)) x / 2) / Real.pi : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  refine ae_iff.2 (measure_mono_null (t := ⋃ q : ℚ, {x | RepSpace.trace
    (curveValue T (standardTuple a b)) x = 2 * Real.cos (q * Real.pi)}) ?_
    (measure_iUnion_null fun q => hab.measure_setOf_trace_curveValue T _))
  intro x hx
  obtain ⟨ρ, rfl⟩ : ∃ ρ, RepSpace.mk ρ = x := Quotient.exists_rep x
  obtain ⟨m, -, -, hm⟩ := (AddCircle.addOrderOf_eq_pos_iff (Nat.pos_of_ne_zero hx)).1 rfl
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 hm : _)
  simp only [zsmul_eq_mul, mul_one] at hk
  have habs : |((ρ (curveValue T (standardTuple a b))).1 0 0).re| ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).1 (re_sq_le_one _)
  rw [trace_mk_div_two] at hk
  refine mem_iUnion.2 ⟨(m : ℚ) / (addOrderOf ((Real.arccos (RepSpace.trace
    (curveValue T (standardTuple a b)) (RepSpace.mk ρ) / 2) / Real.pi : ℝ) :
      AddCircle (1 : ℝ)) : ℕ) - k, ?_⟩
  rw [Set.mem_ofPred_eq, ← trace_mk_div_two] at *
  push_cast
  rw [hk, sub_sub_cancel, div_mul_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos]
  · ring
  · exact (abs_le.1 habs).1
  · exact (abs_le.1 habs).2

/-- **Invariance under the twist flows.**  A set of classes invariant under the squares of all
automorphisms of the group is invariant up to null sets under every twist flow at every time. -/
theorem IsStandardGenerators.twistClass_preimage_ae_eq (hab : IsStandardGenerators a b)
    {A : Set (RepSpace Γ)} (hA : MeasurableSet A)
    (hinv : ∀ (α : MulAut Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ),
      RepSpace.mk (ρ.comp (α * α).toMonoidHom) ∈ A ↔ RepSpace.mk ρ ∈ A)
    (T : TwistCurve g) (t : ℝ) :
    hab.twistClass T t ⁻¹' A =ᵐ[liouvilleMeasure g Γ] A := by
  have := hab.sFinite_liouvilleMeasure
  set c := curveValue T (standardTuple a b) with hc
  set θ : RepSpace Γ → AddCircle (1 : ℝ) :=
    fun x => ((Real.arccos (RepSpace.trace c x / 2) / Real.pi : ℝ) : AddCircle (1 : ℝ))
  have hθm : Measurable θ := (AddCircle.measurable_mk').comp
    ((Real.continuous_arccos.comp ((continuous_repSpaceTrace c).div_const 2)).measurable.div_const
      _)
  have hsquare : (fun x => hab.periodTwist T (θ x) x) ⁻¹' A =ᵐ[liouvilleMeasure g Γ] A := by
    obtain ⟨α, hα, -⟩ := hab.exists_twistAut T
    refine eventuallyEq_set.2 ?_
    filter_upwards [hab.ae_addOrderOf_rotation_eq_zero T] with x hx
    obtain ⟨ρ, rfl⟩ : ∃ ρ, RepSpace.mk ρ = x := Quotient.exists_rep x
    show hab.periodTwist T _ (RepSpace.mk ρ) ∈ A ↔ _
    set γ := curveValue T (ρ ∘ standardTuple a b) with hγ
    have hval : ρ c = γ := map_curveValue ρ T _
    have habs := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (re_sq_le_one γ))
    have hi : (upperEigenvalue γ).im ≠ 0 := fun h => by
      have h1 : (γ.1 0 0).re ^ 2 = 1 :=
        le_antisymm (re_sq_le_one γ) (sub_nonpos.1 (Real.sqrt_eq_zero'.1 h))
      rw [trace_mk_div_two, hval] at hx
      rcases sq_eq_one_iff.1 h1 with h2 | h2
      · rw [h2, Real.arccos_one, zero_div, QuotientAddGroup.mk_zero, addOrderOf_zero] at hx
        exact one_ne_zero hx
      · rw [h2, Real.arccos_neg_one, div_self Real.pi_ne_zero, AddCircle.coe_period,
          addOrderOf_zero] at hx
        exact one_ne_zero hx
    have harg : (upperEigenvalue γ).arg = Real.arccos (γ.1 0 0).re := by
      rw [Complex.arg_of_im_nonneg_of_ne_zero (z := upperEigenvalue γ) (Real.sqrt_nonneg _)
          (fun h => hi (by rw [h, Complex.zero_im])),
        show ‖upperEigenvalue γ‖ = 1 by
          rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
            normSq_upperEigenvalue], div_one]
      rfl
    have htime : Real.arccos (RepSpace.trace c (RepSpace.mk ρ) / 2) / Real.pi *
        twistPeriod c (RepSpace.mk ρ) =
        (upperEigenvalue γ).arg / (upperEigenvalue γ).im +
          (upperEigenvalue γ).arg / (upperEigenvalue γ).im := by
      rw [twistPeriod, classSine_mk, trace_mk_div_two, hval, harg]
      field_simp
      ring
    rw [hab.periodTwist_coe, ← hc, htime, hab.twistClass_mk,
      show hab.twistHom T _ ρ = ρ.comp (α * α).toMonoidHom from hab.hom_ext_tuple (by
        rw [hab.twistHom_comp, twistFlow, ← hγ, twistPower_add, twistPower_arg hi,
          show ρ.comp (α * α).toMonoidHom = (ρ.comp α.toMonoidHom).comp α.toMonoidHom from rfl,
          comp_comp_eq_twistMove hα, comp_comp_eq_twistMove hα, ← hγ,
          curveValue_twistMove T (Commute.refl γ), ← hγ, twistMove_twistMove])]
    exact hinv α ρ
  have hall := AddCircle.flow_preimage_ae_eq_of_irrational_time (hab.periodTwist_add T)
    (hab.periodTwist_zero T) (hab.measurable_periodTwist T)
    (hab.quasiMeasurePreserving_periodTwist T) hθm
    (fun s x => by simp only [θ, c, hab.trace_periodTwist]) (hab.ae_addOrderOf_rotation_eq_zero T)
    hA hsquare
  refine AddCircle.preimage_ae_eq_of_forall_preimage_ae_eq (hab.periodTwist_add T)
    (hab.measurable_periodTwist T) hA hall (hab.quasiMeasurePreserving_twistClass T t) fun x => ?_
  refine ⟨(t / twistPeriod c x : ℝ), ?_⟩
  rw [hab.periodTwist_coe, ← hc]
  rcases eq_or_ne (twistPeriod c x) 0 with h | h
  · rw [h, mul_zero, hab.twistClass_zero]
    induction x using Quotient.inductionOn with | _ ρ => ?_
    replace h : twistPeriod c (RepSpace.mk ρ) = 0 := h
    rw [twistPeriod, div_eq_zero_iff, classSine_mk, map_curveValue] at h
    set γ := curveValue T (ρ ∘ standardTuple a b) with hγ
    have h0 := h.resolve_left Real.two_pi_pos.ne'
    refine congrArg RepSpace.mk (hab.hom_ext_tuple ?_)
    obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag γ
    rw [hab.twistHom_comp, twistFlow, ← hγ, twistPower_eq _ hk,
      su2Diag_congr (w := 1) (hw := Complex.normSq_one) (by simp [h0]), su2Diag_one]
    rw [mul_one, inv_mul_cancel, twistMove_one]
  · rw [div_mul_cancel₀ _ h]

end SU2Rep
