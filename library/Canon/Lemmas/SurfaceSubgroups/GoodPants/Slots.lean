import Canon.Lemmas.SurfaceSubgroups.GoodPants.GoodPair
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Window
import Canon.Lemmas.SurfaceSubgroups.Matching.Feet

/-!
# The weighted feet of the good pairs

The slots are the classes of good pairs under conjugation by `Γ`, the axes the classes of good
cuffs. On each axis a frame and a period of least translation length are chosen; the position of a
slot is the foot of a representative pair whose first cuff is the chosen representative of the
axis. The weight of a slot is the product of a weight of its three scaled traces.

The sum over the slots of one axis of the periodised weight of the feet is the sum over the group
of the test function of the recentred second cuff, to which the counting applies.

## Main definitions

* `Hyperbolic.GoodPants.IsPantsSetting`: the hypotheses on the group and the parameters.
* `Hyperbolic.GoodPants.weightedFeet`: the slots as weighted feet.

## Main results

* `Hyperbolic.GoodPants.sum_weight_mul_tsum`: the unfolding of a sum over the slots of an axis.
-/

open Complex Matrix MatrixGroups Set
open SurfaceSubgroups.Matching (WeightedFeet)

noncomputable section

namespace Hyperbolic.GoodPants

variable {Γ : Subgroup SL(2, ℂ)} {R ρ : ℝ}

/-- The group contains `-1` and has no other torsion; the length is large and the tolerance
small. -/
structure IsPantsSetting (Γ : Subgroup SL(2, ℂ)) (R ρ : ℝ) : Prop where
  /-- The centre lies in the group. -/
  neg_one_mem : -1 ∈ Γ
  /-- The only elements of finite order are `±1`. -/
  torsion : ∀ γ ∈ Γ, IsOfFinOrder γ → γ = 1 ∨ γ = -1
  /-- The length is large. -/
  le_length : 10 ≤ R
  /-- The tolerance is small. -/
  le_eighth : ρ ≤ 1 / 8

/-- The scaled trace of a conjugate. -/
theorem scaledTrace_conj (R : ℝ) (g a : SL(2, ℂ)) :
    scaledTrace R (g * a * g⁻¹) = scaledTrace R a := by
  rw [scaledTrace, scaledTrace, negTrace_conj]

/-- The conjugate of a good pair by an element of the group. -/
def GoodPair.conj (p : GoodPair Γ R ρ) {γ : SL(2, ℂ)} (hγ : γ ∈ Γ) : GoodPair Γ R ρ where
  fst := γ * p.fst * γ⁻¹
  snd := γ * p.snd * γ⁻¹
  fst_mem := Γ.mul_mem (Γ.mul_mem hγ p.fst_mem) (Γ.inv_mem hγ)
  snd_mem := Γ.mul_mem (Γ.mul_mem hγ p.snd_mem) (Γ.inv_mem hγ)
  near₁ := by rw [scaledTrace_conj]; exact p.near₁
  near₂ := by rw [scaledTrace_conj]; exact p.near₂
  near₃ := by
    rw [show γ * p.fst * γ⁻¹ * (γ * p.snd * γ⁻¹) = γ * (p.fst * p.snd) * γ⁻¹ by group,
      scaledTrace_conj]
    exact p.near₃

/-- A conjugate pair is in the class of the pair. -/
theorem GoodPair.conj_equiv (p : GoodPair Γ R ρ) {γ : SL(2, ℂ)} (hγ : γ ∈ Γ) : p.conj hγ ≈ p :=
  ⟨γ⁻¹, Γ.inv_mem hγ, by simp only [GoodPair.conj]; group, by simp only [GoodPair.conj]; group⟩

/-- The classes of good pairs. -/
abbrev SlotClass (Γ : Subgroup SL(2, ℂ)) (R ρ : ℝ) : Type :=
  Quotient (GoodPair.setoid Γ R ρ)

/-- The classes of good cuffs. -/
abbrev CuffClass (Γ : Subgroup SL(2, ℂ)) (R ρ : ℝ) : Type :=
  Quotient (GoodCuff.setoid Γ R ρ)

/-- The axis of a slot. -/
def slotAxis : SlotClass Γ R ρ → CuffClass Γ R ρ :=
  Quotient.map GoodPair.cuff fun _ _ ⟨γ, hγ, e, _⟩ => ⟨γ, hγ, e⟩

/-- The next cuff of the same pants. -/
def slotRot : Equiv.Perm (SlotClass Γ R ρ) where
  toFun := Quotient.map GoodPair.rot fun _ _ => GoodPair.rot_equiv
  invFun := Quotient.map (fun p => p.rot.rot) fun _ _ h => GoodPair.rot_equiv (GoodPair.rot_equiv h)
  left_inv s := by
    induction s using Quotient.inductionOn with
    | _ p => exact congrArg Quotient.mk'' p.rot_rot_rot
  right_inv s := by
    induction s using Quotient.inductionOn with
    | _ p => exact congrArg Quotient.mk'' p.rot_rot_rot

/-- The reversed pants. -/
def slotRev : Equiv.Perm (SlotClass Γ R ρ) :=
  Function.Involutive.toPerm (Quotient.map GoodPair.rev fun _ _ => GoodPair.rev_equiv) fun s => by
    induction s using Quotient.inductionOn with
    | _ p => exact congrArg Quotient.mk'' p.rev_rev

/-- The half length of the cuff of a slot. -/
def slotHalfLength : SlotClass Γ R ρ → ℂ :=
  Quotient.lift (fun p => halfLength (negTrace p.fst)) fun p q ⟨γ, _, e, _⟩ => by
    rw [← e, negTrace_conj]

/-- The weight of a pair: a weight of each of its three scaled traces. -/
def slotWeight (χ : ℂ → ℝ) : SlotClass Γ R ρ → ℝ :=
  Quotient.lift
    (fun p => χ (scaledTrace R p.fst) * χ (scaledTrace R p.snd) * χ (scaledTrace R (p.fst * p.snd)))
    fun p q ⟨γ, _, e₁, e₂⟩ => by
      rw [← e₁, ← e₂, show γ * p.fst * γ⁻¹ * (γ * p.snd * γ⁻¹) = γ * (p.fst * p.snd) * γ⁻¹ by group,
        scaledTrace_conj, scaledTrace_conj, scaledTrace_conj]

/-- The chosen element of an axis. -/
def cuffRep (x : CuffClass Γ R ρ) : SL(2, ℂ) := x.out.elt

variable (H : IsPantsSetting Γ R ρ)
include H

/-- The trace of a good cuff is neither `0` nor `±2`. -/
theorem IsPantsSetting.negTrace_ne (x : GoodCuff Γ R ρ) :
    negTrace x.elt ≠ 0 ∧ negTrace x.elt ^ 2 ≠ 4 := by
  rw [negTrace_eq_mul_scaledTrace R]
  exact ne_zero_and_sq_ne_four H.le_length (x.near.trans (by linarith [H.le_eighth]))

/-- The trace of the chosen element of an axis is neither `0` nor `±2`. -/
theorem IsPantsSetting.negTrace_cuffRep_ne (x : CuffClass Γ R ρ) :
    negTrace (cuffRep x) ≠ 0 ∧ negTrace (cuffRep x) ^ 2 ≠ 4 :=
  H.negTrace_ne x.out

/-- A frame diagonalising the chosen element of an axis. -/
def axisBase (x : CuffClass Γ R ρ) : SL(2, ℂ) :=
  (exists_conj_diag (H.negTrace_cuffRep_ne x).1 (H.negTrace_cuffRep_ne x).2).choose

/-- The frame of an axis diagonalises its chosen element. -/
theorem axisBase_spec (x : CuffClass Γ R ρ) :
    ((axisBase H x)⁻¹ * cuffRep x * axisBase H x).1 =
      !![-eigen (negTrace (cuffRep x)), 0; 0, -(eigen (negTrace (cuffRep x)))⁻¹] :=
  (exists_conj_diag (H.negTrace_cuffRep_ne x).1 (H.negTrace_cuffRep_ne x).2).choose_spec

variable [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)]

/-- The periods of an axis have a generator with small imaginary part. -/
theorem exists_axisPeriod (x : CuffClass Γ R ρ) :
    ∃ τ : ℂ, 0 < τ.re ∧ τ.re ≤ 2 * R + 2 ∧ |τ.im| ≤ Real.pi ∧
      ∀ z, z ∈ periods Γ (axisBase H x) ↔ ∃ m n : ℤ, z = m * τ + n * (2 * Real.pi * I) := by
  obtain ⟨c, hc, hcle⟩ := exists_forall_le_abs_re (Γ := Γ)
  obtain ⟨τ, hτc, hτR, -, hτ⟩ := exists_period H.neg_one_mem H.torsion hc hcle
    (a := cuffRep x) (R := R) (by linarith [H.le_length]) (x.out.near.trans (by linarith [H.le_eighth]))
    x.out.mem (axisBase_spec H x)
  set k := round (τ.im / (2 * Real.pi))
  refine ⟨τ - k * (2 * Real.pi * I), by simpa using hc.trans_le hτc, by simpa using hτR, ?_,
    fun z => ?_⟩
  · have h := abs_sub_round (τ.im / (2 * Real.pi))
    have e : (τ - k * (2 * Real.pi * I)).im = (τ.im / (2 * Real.pi) - k) * (2 * Real.pi) := by
      rw [show (τ - k * (2 * Real.pi * I)).im = τ.im - k * (2 * Real.pi) by simp, sub_mul,
        div_mul_cancel₀ _ Real.two_pi_pos.ne']
    rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_pos]
  · rw [hτ]
    constructor <;> rintro ⟨m, n, rfl⟩
    · exact ⟨m, n + m * k, by push_cast; ring⟩
    · exact ⟨m, n - m * k, by push_cast; ring⟩

/-- The period of an axis. -/
def axisPeriod (x : CuffClass Γ R ρ) : ℂ :=
  (exists_axisPeriod H x).choose

/-- The properties of the period. -/
theorem axisPeriod_spec (x : CuffClass Γ R ρ) :
    0 < (axisPeriod H x).re ∧ (axisPeriod H x).re ≤ 2 * R + 2 ∧
      |(axisPeriod H x).im| ≤ Real.pi ∧
      ∀ z, z ∈ periods Γ (axisBase H x) ↔
        ∃ m n : ℤ, z = m * axisPeriod H x + n * (2 * Real.pi * I) :=
  (exists_axisPeriod H x).choose_spec

/-- A lower bound for the translation lengths in the group bounds the periods from below. -/
theorem le_axisPeriod_re {c : ℝ} (hcle : ∀ g z, z ∈ periods Γ g → z.re ≠ 0 → c ≤ |z.re|)
    (x : CuffClass Γ R ρ) : c ≤ (axisPeriod H x).re := by
  obtain ⟨h1, -, -, h4⟩ := axisPeriod_spec H x
  exact (hcle _ _ ((h4 _).2 ⟨1, 0, by simp⟩) h1.ne').trans_eq (abs_of_pos h1)

/-- The period is at most `4 R` in size. -/
theorem norm_axisPeriod_le (x : CuffClass Γ R ρ) : ‖axisPeriod H x‖ ≤ 4 * R := by
  obtain ⟨h1, h2, h3, -⟩ := axisPeriod_spec H x
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos h1]
  linarith [Real.pi_le_four, H.le_length]

/-- The multiples of the period are periods. -/
theorem zsmul_axisPeriod_mem (x : CuffClass Γ R ρ) (m : ℤ) :
    axisBase H x * axisShift (m * axisPeriod H x) * (axisBase H x)⁻¹ ∈ Γ :=
  ((axisPeriod_spec H x).2.2.2 _).2 ⟨m, 0, by simp⟩

omit [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)] in
/-- The translations along an axis commute with its chosen element. -/
theorem axisShift_conj_cuffRep (x : CuffClass Γ R ρ) (z : ℂ) :
    (axisBase H x * axisShift z * (axisBase H x)⁻¹) * cuffRep x *
      (axisBase H x * axisShift z * (axisBase H x)⁻¹)⁻¹ = cuffRep x := by
  have e := eq_neg_conj_axisShift (H.negTrace_cuffRep_ne x).1 (axisBase_spec H x)
  generalize hw : 2 * halfLength (negTrace (cuffRep x)) = w at e
  set g := axisBase H x
  have hc : axisShift z * axisShift w * (axisShift z)⁻¹ = axisShift w := by
    rw [axisShift_mul_axisShift, add_comm z, ← axisShift_mul_axisShift, mul_inv_cancel_right]
  rw [e, mul_neg, neg_mul, show g * axisShift z * g⁻¹ * (g * axisShift w * g⁻¹) *
    (g * axisShift z * g⁻¹)⁻¹ = g * (axisShift z * axisShift w * (axisShift z)⁻¹) * g⁻¹ by group,
    hc]

/-- Each slot has a representative starting with the chosen element of its axis, with the foot in
one period. -/
theorem exists_slotRep (s : SlotClass Γ R ρ) :
    ∃ (q : GoodPair Γ R ρ) (f : ℂ), ⟦q⟧ = s ∧ q.fst = cuffRep (slotAxis s) ∧
      IsFrame q.fst q.snd (axisBase H (slotAxis s) * axisShift f) ∧
      0 ≤ f.re ∧ f.re ≤ (axisPeriod H (slotAxis s)).re := by
  induction s using Quotient.inductionOn with
  | _ p =>
    set x := slotAxis (⟦p⟧ : SlotClass Γ R ρ) with hx
    obtain ⟨γ, hγ, hγe⟩ : x.out ≈ p.cuff := Quotient.mk_out p.cuff
    set p₁ := p.conj (Γ.inv_mem hγ) with hp₁
    have hfst : p₁.fst = cuffRep x := by
      simp only [hp₁, GoodPair.conj, cuffRep]
      rw [show p.fst = γ * x.out.elt * γ⁻¹ from hγe.symm]
      group
    obtain ⟨h, hh⟩ := exists_isFrame (p₁.isGood H.le_length H.le_eighth)
    obtain ⟨f₀, rfl⟩ := exists_eq_mul_axisShift (H.negTrace_cuffRep_ne x).1 (H.negTrace_cuffRep_ne x).2
      (axisBase_spec H x) (h := h) (by simpa only [hfst] using hh.diag)
    set τ := axisPeriod H x
    have hτ := (axisPeriod_spec H x).1
    set m : ℤ := -⌊f₀.re / τ.re⌋ with hm
    set δ := axisBase H x * axisShift (m * τ) * (axisBase H x)⁻¹ with hδ
    refine ⟨p₁.conj (zsmul_axisPeriod_mem H x m), m * τ + f₀,
      Quotient.sound (Setoid.trans (p₁.conj_equiv _) (p.conj_equiv _)), ?_, ?_, ?_, ?_⟩
    · show δ * p₁.fst * δ⁻¹ = cuffRep x
      rw [hfst]
      exact axisShift_conj_cuffRep H x _
    · have := hh.conj δ
      rwa [show δ * (axisBase H x * axisShift f₀) =
        axisBase H x * axisShift (m * τ + f₀) by
          rw [← axisShift_mul_axisShift, hδ]; group] at this
    all_goals
      have h0 := Int.floor_le (f₀.re / τ.re)
      have h1 := Int.lt_floor_add_one (f₀.re / τ.re)
      rw [le_div_iff₀ hτ] at h0
      rw [div_lt_iff₀ hτ] at h1
      simp [hm]
      linarith

/-- The representative of a slot. -/
def slotRep (s : SlotClass Γ R ρ) : GoodPair Γ R ρ :=
  (exists_slotRep H s).choose

/-- The position of the foot of a slot on its axis. -/
def slotPosition (s : SlotClass Γ R ρ) : ℂ :=
  (exists_slotRep H s).choose_spec.choose

/-- The properties of the representative and of the position. -/
theorem slotRep_spec (s : SlotClass Γ R ρ) :
    ⟦slotRep H s⟧ = s ∧ (slotRep H s).fst = cuffRep (slotAxis s) ∧
      IsFrame (slotRep H s).fst (slotRep H s).snd
        (axisBase H (slotAxis s) * axisShift (slotPosition H s)) ∧
      0 ≤ (slotPosition H s).re ∧ (slotPosition H s).re ≤ (axisPeriod H (slotAxis s)).re :=
  (exists_slotRep H s).choose_spec.choose_spec

/-- The frame at the foot of a slot. -/
def slotFrame (s : SlotClass Γ R ρ) : SL(2, ℂ) :=
  axisBase H (slotAxis s) * axisShift (slotPosition H s)

/-- The frame of a pair in the class of a slot is the frame of the slot modulo `Γ`. -/
theorem slotFrame_mul_inv_mem {p : GoodPair Γ R ρ} {s : SlotClass Γ R ρ} (hs : ⟦p⟧ = s)
    {h : SL(2, ℂ)} (hh : IsFrame p.fst p.snd h) : slotFrame H s * h⁻¹ ∈ Γ := by
  obtain ⟨hq, -, hf, -⟩ := slotRep_spec H s
  obtain ⟨γ, hγ, e₁, e₂⟩ := Quotient.exact (hs.trans hq.symm)
  exact hh.mul_inv_mem H.neg_one_mem (p.isGood H.le_length H.le_eighth) hγ (by
    rw [e₁, e₂]; exact hf)

/-- The axes are finite in number. -/
theorem finite_cuffClass : Finite (CuffClass Γ R ρ) := by
  obtain ⟨F, hF, -, hF'⟩ := exists_finite_conj_classes (Γ := Γ) (2 * Real.exp R)
  have : Finite {c : GoodCuff Γ R ρ // c.elt ∈ F} :=
    @Finite.of_injective _ _ hF.to_subtype (fun c => (⟨c.1.elt, c.2⟩ : F)) fun c d h =>
      Subtype.ext (GoodCuff.ext (Subtype.mk.inj h))
  refine Finite.of_surjective (fun c : {c : GoodCuff Γ R ρ // c.elt ∈ F} => ⟦c.1⟧) fun x => ?_
  induction x using Quotient.inductionOn with
  | _ c =>
    obtain ⟨n0, n4⟩ := H.negTrace_ne c
    have hle : ‖negTrace c.elt‖ ≤ 2 * Real.exp R := by
      rw [negTrace_eq_mul_scaledTrace R, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos R).le, mul_comm]
      gcongr
      refine (norm_le_norm_add_norm_sub' _ (1 : ℂ)).trans ?_
      rw [norm_one]
      linarith [c.near, H.le_eighth]
    obtain ⟨γ, hγ, hγF⟩ := hF' c.elt c.mem n0 n4 hle
    exact ⟨⟨⟨_, Γ.mul_mem (Γ.mul_mem hγ c.mem) (Γ.inv_mem hγ),
      by rw [scaledTrace_conj]; exact c.near⟩, hγF⟩,
      Quotient.sound ⟨γ⁻¹, Γ.inv_mem hγ, by group⟩⟩

/-- The slots are finite in number. -/
theorem finite_slotClass : Finite (SlotClass Γ R ρ) := by
  have := finite_cuffClass H
  set S : CuffClass Γ R ρ → Set SL(2, ℂ) := fun x => {b | b ∈ Γ ∧
    ‖negTrace b‖ ≤ 2 * Real.exp R ∧ ‖negTrace (cuffRep x * b)‖ ≤ 2 * Real.exp R ∧
    ∃ z : ℂ, |z.re| ≤ (axisPeriod H x).re ∧
      IsFrame (cuffRep x) b (axisBase H x * axisShift z)}
  have hS : ∀ x, Finite (S x) := fun x => (finite_setOf_isFrame_foot (H.negTrace_cuffRep_ne x).1
    (H.negTrace_cuffRep_ne x).2 (axisBase_spec H x) _ _).to_subtype
  have hnear : ∀ a : SL(2, ℂ), ‖scaledTrace R a - 1‖ ≤ ρ → ‖negTrace a‖ ≤ 2 * Real.exp R := by
    intro a ha
    rw [negTrace_eq_mul_scaledTrace R, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos R).le, mul_comm]
    gcongr
    refine (norm_le_norm_add_norm_sub' _ (1 : ℂ)).trans ?_
    rw [norm_one]
    linarith [H.le_eighth]
  have hmem : ∀ s, (slotRep H s).snd ∈ S (slotAxis s) := fun s => by
    obtain ⟨-, hfst, hf, h0, h1⟩ := slotRep_spec H s
    refine ⟨(slotRep H s).snd_mem, hnear _ (slotRep H s).near₂, ?_, slotPosition H s, ?_, ?_⟩
    · rw [← hfst]; exact hnear _ (slotRep H s).near₃
    · rwa [abs_of_nonneg h0]
    · rw [← hfst]; exact hf
  refine Finite.of_injective (β := Σ x, S x)
    (fun s => ⟨slotAxis s, (slotRep H s).snd, hmem s⟩) fun s t h => ?_
  simp only [Sigma.mk.injEq] at h
  obtain ⟨hx, hb⟩ := h
  rw [Subtype.heq_iff_coe_eq (fun _ => by rw [hx])] at hb
  rw [← (slotRep_spec H s).1, ← (slotRep_spec H t).1]
  refine congrArg _ (GoodPair.ext ?_ hb)
  rw [(slotRep_spec H s).2.1, (slotRep_spec H t).2.1, hx]

/-- **The weighted feet of the good pairs.** -/
def weightedFeet {χ : ℂ → ℝ} (hχ : ∀ z, 0 ≤ χ z) : WeightedFeet Γ where
  Slot := SlotClass Γ R ρ
  fintype := @Fintype.ofFinite _ (finite_slotClass H)
  Axis := CuffClass Γ R ρ
  rot := slotRot
  rot_rot_rot := fun s => by
    induction s using Quotient.inductionOn with
    | _ p => exact congrArg Quotient.mk'' p.rot_rot_rot
  rot_ne := fun s => by
    induction s using Quotient.inductionOn with
    | _ p => exact fun h => p.rot_not_conj H.torsion H.le_length H.le_eighth (Quotient.exact h)
  rev := slotRev
  rev_rev := fun s => by
    induction s using Quotient.inductionOn with
    | _ p => exact congrArg Quotient.mk'' p.rev_rev
  halfLength := slotHalfLength
  halfLength_rev := fun s => by
    induction s using Quotient.inductionOn with
    | _ p => exact congrArg halfLength (negTrace_inv p.fst)
  axis := slotAxis
  halfLength_axis := fun s t => by
    induction s using Quotient.inductionOn with
    | _ p =>
      induction t using Quotient.inductionOn with
      | _ q =>
        intro h
        obtain ⟨γ, -, e⟩ := Quotient.exact h
        show halfLength (negTrace p.fst) = halfLength (negTrace q.fst)
        rw [show q.fst = γ * p.fst * γ⁻¹ from e.symm, negTrace_conj]
  base := axisBase H
  period := axisPeriod H
  period_re_pos := fun x => (axisPeriod_spec H x).1
  base_mem := fun x => by simpa using zsmul_axisPeriod_mem H x 1
  frame := slotFrame H
  position := slotPosition H
  frame_mem := fun s => by simp [slotFrame, Γ.one_mem]
  rev_mem := fun s => by
    obtain ⟨hq, -, hf, -⟩ := slotRep_spec H s
    exact slotFrame_mul_inv_mem H (p := (slotRep H s).rev)
      (show ⟦(slotRep H s).rev⟧ = slotRev s by (conv_rhs => rw [← hq]); rfl) hf.reverse
  cuff_mem := fun s => by
    obtain ⟨hq, -, hf, -⟩ := slotRep_spec H s
    set q := slotRep H s
    have hl : slotHalfLength s = halfLength (negTrace q.fst) := by (conv_lhs => rw [← hq]); rfl
    have e := eq_neg_conj_axisShift (q.isGood H.le_length H.le_eighth).ne_zero₁ hf.diag
    rw [hl, slotFrame, ← neg_neg (_ * axisShift (2 * _) * _⁻¹), ← e, ← neg_one_mul]
    exact Γ.mul_mem H.neg_one_mem q.fst_mem
  rot_mem := fun s => by
    obtain ⟨hq, -, hf, -⟩ := slotRep_spec H s
    set q := slotRep H s
    have hg := q.isGood H.le_length H.le_eighth
    have hl : slotHalfLength s = halfLength (negTrace q.fst) := by (conv_lhs => rw [← hq]); rfl
    have hl₂ : slotHalfLength (slotRot s) = halfLength (negTrace q.snd) := by
      (conv_lhs => rw [← hq]); rfl
    have hl₃ : slotHalfLength (slotRot (slotRot s)) =
        halfLength (negTrace (q.fst * q.snd)) := by
      conv_lhs => rw [← hq]
      exact congrArg halfLength (GoodPair.negTrace_rot q.fst q.snd).1
    rw [hl, hl₂, hl₃, SurfaceSubgroups.seam, two_cosh_halfLength hg.ne_zero₁,
      two_cosh_halfLength hg.ne_zero₂, two_cosh_halfLength hg.ne_zero₃]
    exact slotFrame_mul_inv_mem H (p := q.rot)
      (show ⟦q.rot⟧ = slotRot s by (conv_rhs => rw [← hq]); rfl) (q.isFrame_rot H.le_length H.le_eighth hf)
  weight := slotWeight χ
  weight_nonneg := fun s => by
    induction s using Quotient.inductionOn with
    | _ p => exact mul_nonneg (mul_nonneg (hχ _) (hχ _)) (hχ _)
  weight_rot := fun s => by
    induction s using Quotient.inductionOn with
    | _ p =>
      show χ (scaledTrace R p.rot.fst) * χ (scaledTrace R p.rot.snd) *
          χ (scaledTrace R (p.rot.fst * p.rot.snd)) =
        χ (scaledTrace R p.fst) * χ (scaledTrace R p.snd) * χ (scaledTrace R (p.fst * p.snd))
      simp only [GoodPair.rot, scaledTrace, (GoodPair.negTrace_rot p.fst p.snd).1,
        (GoodPair.negTrace_rot p.fst p.snd).2]
      ring
  weight_rev := fun s => by
    induction s using Quotient.inductionOn with
    | _ p =>
      show χ (scaledTrace R p.rev.fst) * χ (scaledTrace R p.rev.snd) *
          χ (scaledTrace R (p.rev.fst * p.rev.snd)) =
        χ (scaledTrace R p.fst) * χ (scaledTrace R p.snd) * χ (scaledTrace R (p.fst * p.snd))
      simp only [GoodPair.rev, scaledTrace, negTrace_inv, GoodPair.negTrace_rev]

/-- The half lengths of the slots are near `R`. -/
theorem norm_weightedFeet_halfLength_sub_le {χ : ℂ → ℝ} (hχ : ∀ z, 0 ≤ χ z)
    (s : (weightedFeet H hχ).Slot) :
    ‖(weightedFeet H hχ).halfLength s - R‖ ≤ 2 * ρ + Real.exp (-R) := by
  induction s using Quotient.inductionOn with
  | _ p =>
    show ‖halfLength (negTrace p.fst) - R‖ ≤ _
    rw [negTrace_eq_mul_scaledTrace R]
    exact norm_halfLength_sub_le H.le_length H.le_eighth p.near₁

/-- The second cuff of the representative of a slot, turned `m` times round its axis. -/
def turnedSnd (s : SlotClass Γ R ρ) (m : ℤ) : Γ :=
  ⟨axisBase H (slotAxis s) * axisShift (m * axisPeriod H (slotAxis s)) *
      (axisBase H (slotAxis s))⁻¹ * (slotRep H s).snd *
      (axisBase H (slotAxis s) * axisShift (m * axisPeriod H (slotAxis s)) *
        (axisBase H (slotAxis s))⁻¹)⁻¹,
    Γ.mul_mem (Γ.mul_mem (zsmul_axisPeriod_mem H _ m) (slotRep H s).snd_mem)
      (Γ.inv_mem (zsmul_axisPeriod_mem H _ m))⟩

/-- The turned second cuff has the traces of the representative and the moved foot. -/
theorem turnedSnd_spec (s : SlotClass Γ R ρ) (m : ℤ) :
    scaledTrace R (turnedSnd H s m : SL(2, ℂ)) = scaledTrace R (slotRep H s).snd ∧
      scaledTrace R (cuffRep (slotAxis s) * (turnedSnd H s m : SL(2, ℂ))) =
        scaledTrace R ((slotRep H s).fst * (slotRep H s).snd) ∧
      IsFrame (cuffRep (slotAxis s)) (turnedSnd H s m : SL(2, ℂ))
        (axisBase H (slotAxis s) *
          axisShift (slotPosition H s + m * axisPeriod H (slotAxis s))) ∧
      IsGood (negTrace (cuffRep (slotAxis s))) (negTrace (turnedSnd H s m : SL(2, ℂ)))
        (negTrace (cuffRep (slotAxis s) * (turnedSnd H s m : SL(2, ℂ)))) := by
  obtain ⟨-, hfst, hf, -⟩ := slotRep_spec H s
  have hg := (slotRep H s).isGood H.le_length H.le_eighth
  rw [hfst] at hf hg ⊢
  simp only [turnedSnd]
  set x := slotAxis s
  set g := axisBase H x
  set δ := g * axisShift (m * axisPeriod H x) * g⁻¹ with hδ
  set b := (slotRep H s).snd
  have hc : δ * cuffRep x * δ⁻¹ = cuffRep x := axisShift_conj_cuffRep H x _
  have hab : cuffRep x * (δ * b * δ⁻¹) = δ * (cuffRep x * b) * δ⁻¹ := by
    calc cuffRep x * (δ * b * δ⁻¹) = δ * cuffRep x * δ⁻¹ * (δ * b * δ⁻¹) := by rw [hc]
      _ = _ := by group
  refine ⟨scaledTrace_conj R δ b, by rw [hab, scaledTrace_conj], ?_, ?_⟩
  · have h := hf.conj δ
    rw [hc] at h
    convert h using 1
    rw [add_comm, ← axisShift_mul_axisShift, hδ]
    group
  · rwa [negTrace_conj, hab, negTrace_conj]

/-- The test function at a turned second cuff. -/
theorem footTest_turnedSnd (χ φ : ℂ → ℝ) (s : SlotClass Γ R ρ) (m : ℤ) :
    footTest R (scaledTrace R (cuffRep (slotAxis s))) χ φ
        (recentre R ((axisBase H (slotAxis s))⁻¹ * (turnedSnd H s m : SL(2, ℂ)) *
          axisBase H (slotAxis s))) =
      φ (exp (slotPosition H s + m * axisPeriod H (slotAxis s))) *
        χ (scaledTrace R (slotRep H s).snd) *
        χ (scaledTrace R ((slotRep H s).fst * (slotRep H s).snd)) := by
  obtain ⟨e₂, e₃, hf, hg⟩ := turnedSnd_spec H s m
  set b := (turnedSnd H s m : SL(2, ℂ))
  have hve := negTrace_eq_mul_scaledTrace R (cuffRep (slotAxis s))
  have hE : ((Real.exp R : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos R).ne'
  obtain ⟨s₂, s₃⟩ := scaledTrace_recentre (b := b) R (axisBase_spec H (slotAxis s))
  rw [negTrace_eq_mul_scaledTrace R b] at s₂
  rw [negTrace_eq_mul_scaledTrace R (cuffRep (slotAxis s) * b), hve] at s₃
  rw [footTest, mul_left_cancel₀ hE s₂, mul_left_cancel₀ hE s₃,
    footCoord_recentre R hve (axisBase_spec H _) hg hf, e₂, e₃]

/-- Different slots or turns on one axis give different second cuffs. -/
theorem turnedSnd_inj {s t : SlotClass Γ R ρ} {m n : ℤ} (hst : slotAxis s = slotAxis t)
    (h : turnedSnd H s m = turnedSnd H t n) : s = t ∧ m = n := by
  have hb : (turnedSnd H s m : SL(2, ℂ)) = turnedSnd H t n := congrArg Subtype.val h
  have hδ := zsmul_axisPeriod_mem H (slotAxis s) m
  have hδ' := zsmul_axisPeriod_mem H (slotAxis t) n
  simp only [turnedSnd] at hb
  obtain rfl : s = t := by
    rw [← (slotRep_spec H s).1, ← (slotRep_spec H t).1]
    refine Quotient.sound ⟨_, Γ.mul_mem (Γ.inv_mem hδ') hδ, ?_, ?_⟩
    all_goals
      set δ := axisBase H (slotAxis s) * axisShift (m * axisPeriod H (slotAxis s)) *
        (axisBase H (slotAxis s))⁻¹
      set δ' := axisBase H (slotAxis t) * axisShift (n * axisPeriod H (slotAxis t)) *
        (axisBase H (slotAxis t))⁻¹
    · rw [(slotRep_spec H s).2.1, (slotRep_spec H t).2.1]
      calc δ'⁻¹ * δ * cuffRep (slotAxis s) * (δ'⁻¹ * δ)⁻¹
          = δ'⁻¹ * (δ * cuffRep (slotAxis s) * δ⁻¹) * δ' := by group
        _ = δ'⁻¹ * (δ' * cuffRep (slotAxis t) * δ'⁻¹) * δ' := by
          rw [axisShift_conj_cuffRep, axisShift_conj_cuffRep, hst]
        _ = _ := by group
    · calc δ'⁻¹ * δ * (slotRep H s).snd * (δ'⁻¹ * δ)⁻¹
          = δ'⁻¹ * (δ * (slotRep H s).snd * δ⁻¹) * δ' := by group
        _ = δ'⁻¹ * (δ' * (slotRep H t).snd * δ'⁻¹) * δ' := by rw [hb]
        _ = _ := by group
  refine ⟨rfl, ?_⟩
  obtain ⟨-, -, hf, hg⟩ := turnedSnd_spec H s m
  obtain ⟨-, -, hf', -⟩ := turnedSnd_spec H s n
  rw [← h] at hf'
  set τ := axisPeriod H (slotAxis s)
  set g := axisBase H (slotAxis s)
  set f := slotPosition H s
  have hcase : axisShift ((n : ℂ) * τ - m * τ) = 1 ∨ axisShift ((n : ℂ) * τ - m * τ) = -1 := by
    have e : g * axisShift (f + n * τ) =
        g * axisShift (f + m * τ) * axisShift ((n : ℂ) * τ - m * τ) := by
      rw [mul_assoc, axisShift_mul_axisShift]; congr 2; ring
    rcases hf.eq_or_eq_neg hg hf' with h' | h' <;> rw [e] at h'
    · exact Or.inl (mul_eq_left.1 h')
    · exact Or.inr (mul_left_cancel (h'.trans (mul_neg_one _).symm))
  obtain ⟨k, hk⟩ := (axisShift_eq_one_or_eq_neg_one_iff _).1 hcase
  have hre := congrArg Complex.re hk
  simp at hre
  rcases mul_eq_zero.1 (show ((n : ℝ) - m) * τ.re = 0 by linarith) with h' | h'
  · exact_mod_cast (sub_eq_zero.1 h').symm
  · exact absurd h' (axisPeriod_spec H (slotAxis s)).1.ne'

/-- Every second cuff where the test function is nonzero is a turned one. -/
theorem exists_turnedSnd_eq {χ φ : ℂ → ℝ} (hχρ : ∀ z, χ z ≠ 0 → ‖z - 1‖ ≤ ρ)
    (x : CuffClass Γ R ρ) (b : Γ)
    (hb : footTest R (scaledTrace R (cuffRep x)) χ φ
      (recentre R ((axisBase H x)⁻¹ * b * axisBase H x)) ≠ 0) :
    ∃ s m, slotAxis s = x ∧ turnedSnd H s m = b := by
  have hE : ((Real.exp R : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos R).ne'
  obtain ⟨s₂, s₃⟩ := scaledTrace_recentre (b := (b : SL(2, ℂ))) R (axisBase_spec H x)
  rw [negTrace_eq_mul_scaledTrace R (b : SL(2, ℂ))] at s₂
  rw [negTrace_eq_mul_scaledTrace R (cuffRep x * b),
    negTrace_eq_mul_scaledTrace R (cuffRep x)] at s₃
  simp only [footTest, ne_eq, mul_eq_zero, not_or] at hb
  rw [mul_left_cancel₀ hE s₂, mul_left_cancel₀ hE s₃] at hb
  let p : GoodPair Γ R ρ :=
    ⟨cuffRep x, b, x.out.mem, b.2, x.out.near, hχρ _ hb.1.2, hχρ _ hb.2⟩
  have hx : slotAxis (⟦p⟧ : SlotClass Γ R ρ) = x := by
    conv_rhs => rw [← Quotient.out_eq x]
    rfl
  obtain ⟨hq, hfst, -, -⟩ := slotRep_spec H (⟦p⟧ : SlotClass Γ R ρ)
  obtain ⟨γ, hγ, e₁, e₂⟩ := Quotient.exact hq
  rw [hfst, hx] at e₁
  obtain ⟨z, hz, rfl⟩ := exists_eq_conj_axisShift (H.negTrace_cuffRep_ne x).1
    (H.negTrace_cuffRep_ne x).2 (axisBase_spec H x) hγ (mul_inv_eq_iff_eq_mul.1 e₁)
  obtain ⟨m, n, rfl⟩ := ((axisPeriod_spec H x).2.2.2 z).1 hz
  refine ⟨⟦p⟧, m, hx, Subtype.ext (Eq.trans ?_ e₂)⟩
  simp only [turnedSnd, hx, ← axisShift_mul_axisShift]
  rcases (axisShift_eq_one_or_eq_neg_one_iff _).2 ⟨n, rfl⟩ with h | h
  · rw [h, mul_one]
  · rw [h, mul_neg_one, mul_neg, neg_mul, inv_neg, neg_mul, neg_mul_neg]

open scoped Classical in
/-- **Unfolding.** The periodised weight of the feet on an axis is the sum over the group of the
test function of the recentred second cuff. -/
theorem sum_weight_mul_tsum {χ φ : ℂ → ℝ} (hχ : ∀ z, 0 ≤ χ z)
    (hχρ : ∀ z, χ z ≠ 0 → ‖z - 1‖ ≤ ρ) {r : ℝ} (hr : 0 < r)
    (hφ : ∀ z, φ z ≠ 0 → r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹) (x : CuffClass Γ R ρ) :
    ∑ s with (weightedFeet H hχ).axis s = x, (weightedFeet H hχ).weight s *
        ∑' m : ℤ, φ (exp ((weightedFeet H hχ).position s + m * (weightedFeet H hχ).period x)) =
      χ (scaledTrace R (cuffRep x)) * ∑' b : Γ, footTest R (scaledTrace R (cuffRep x)) χ φ
        (recentre R ((axisBase H x)⁻¹ * b * axisBase H x)) := by
  have := finite_slotClass H
  let T : Γ → ℝ := fun b => footTest R (scaledTrace R (cuffRep x)) χ φ
    (recentre R ((axisBase H x)⁻¹ * b * axisBase H x))
  let S := {s : SlotClass Γ R ρ // slotAxis s = x}
  let := Fintype.ofFinite S
  let ψ : S × ℤ → Γ := fun y => turnedSnd H y.1.1 y.2
  have hval : ∀ y : S × ℤ, T (ψ y) =
      φ (exp (slotPosition H y.1.1 + y.2 * axisPeriod H x)) *
        χ (scaledTrace R (slotRep H y.1.1).snd) *
        χ (scaledTrace R ((slotRep H y.1.1).fst * (slotRep H y.1.1).snd)) := by
    rintro ⟨⟨s, rfl⟩, m⟩
    exact footTest_turnedSnd H χ φ s m
  have hinj : Function.Injective ψ := fun y y' h => by
    obtain ⟨hs, hm⟩ := turnedSnd_inj H (y.1.2.trans y'.1.2.symm) h
    exact Prod.ext (Subtype.ext hs) hm
  have hsupp : Function.support T ⊆ range ψ := fun b hb => by
    obtain ⟨s, m, hs, h⟩ := exists_turnedSnd_eq H hχρ x b hb
    exact ⟨(⟨s, hs⟩, m), h⟩
  have hτ := (axisPeriod_spec H x).1
  have hsum : Summable fun y : S × ℤ => T (ψ y) := by
    refine summable_of_hasFiniteSupport (Set.Finite.subset
      (finite_iUnion fun s : S => (finite_singleton s).prod (finite_Icc
        ⌊(Real.log r - (slotPosition H s.1).re) / (axisPeriod H x).re⌋
        ⌈(-Real.log r - (slotPosition H s.1).re) / (axisPeriod H x).re⌉)) fun y hy => ?_)
    rw [Function.mem_support, hval] at hy
    simp only [ne_eq, mul_eq_zero, not_or] at hy
    obtain ⟨h₁, h₂⟩ := hφ _ hy.1.1
    rw [norm_exp, ← Real.log_le_iff_le_exp hr] at h₁
    rw [norm_exp, ← Real.exp_log (inv_pos.2 hr), Real.exp_le_exp, Real.log_inv] at h₂
    simp only [add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero] at h₁ h₂
    refine mem_iUnion.2 ⟨y.1, rfl, ?_, ?_⟩
    · have h : (Real.log r - (slotPosition H y.1.1).re) / (axisPeriod H x).re ≤ y.2 := by
        rw [div_le_iff₀ hτ]; linarith
      exact_mod_cast (Int.floor_le _).trans h
    · have h : (y.2 : ℝ) ≤
          (-Real.log r - (slotPosition H y.1.1).re) / (axisPeriod H x).re := by
        rw [le_div_iff₀ hτ]; linarith
      exact_mod_cast h.trans (Int.le_ceil _)
  show _ = _ * ∑' b, T b
  rw [← hinj.tsum_eq hsupp, hsum.tsum_prod, tsum_fintype, Finset.mul_sum]
  refine (Finset.sum_subtype _ (fun s => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ s))) _).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  simp only [hval, tsum_mul_right]
  have hw : slotWeight χ s.1 = χ (scaledTrace R (cuffRep x)) *
      χ (scaledTrace R (slotRep H s.1).snd) *
      χ (scaledTrace R ((slotRep H s.1).fst * (slotRep H s.1).snd)) := by
    obtain ⟨hq, hfst, -⟩ := slotRep_spec H s.1
    conv_lhs => rw [← hq]
    show χ (scaledTrace R (slotRep H s.1).fst) * _ * _ = _
    rw [hfst, show slotAxis s.1 = x from s.2]
  show slotWeight χ s.1 * (∑' m : ℤ, φ (exp (slotPosition H s.1 + m * axisPeriod H x))) = _
  rw [hw]
  ring

end Hyperbolic.GoodPants
