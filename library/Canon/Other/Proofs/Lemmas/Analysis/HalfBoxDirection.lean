import Canon.Other.Proofs.Lemmas.Analysis.RectangleTurning
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# The direction of an embedded half box along its bottom

An injective map of a half box into the plane carries the bottom into the real axis and the rest
off it. If the image lies above the axis, the bottom is run through towards increasing real part
exactly when the derivative at a point inside has positive determinant: the vector between the
images of two points that turn round one another by a half turn can be followed from the bottom
to the derivative. The image of the inside moreover covers a half disc about the image of the
middle of the bottom.
-/

noncomputable section

open Complex Set Filter Topology
open scoped ComplexConjugate

namespace Canon

/-- The closed half box `[-a, a] × [0, a]`. -/
def halfSquare (a : ℝ) : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc 0 a

/-- The open half box `(-a, a) × (0, a)`. -/
def openHalfSquare (a : ℝ) : Set (ℝ × ℝ) := Ioo (-a) a ×ˢ Ioo 0 a

lemma openHalfSquare_subset (a : ℝ) : openHalfSquare a ⊆ halfSquare a :=
  prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

/-- A family of nowhere vanishing paths that end opposite to where they start cannot turn to the
left at one end of the family and to the right at the other. -/
lemma not_left_and_right_turn {v : ℝ × ℝ → ℂ} (hv : ContinuousOn v (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, v x ≠ 0)
    (hopp : ∀ t ∈ Icc (0 : ℝ) 1, v (t, 1) = -v (t, 0))
    (hl : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 < (conj (v (0, 0)) * v (0, θ)).im) :
    ¬∀ θ ∈ Ioo (0 : ℝ) 1, (conj (v (1, 0)) * v (1, θ)).im < 0 := by
  intro hr
  let c : ℝ → ℝ := fun s => projIcc (0 : ℝ) 1 zero_le_one s
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s => Subtype.coe_prop _
  have hcid : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs => by simp [c, projIcc_of_mem _ hs]
  have h0' : ∀ x : ℝ × ℝ, v (c x.1, c x.2) ≠ 0 := fun x => h0 _ ⟨hcm _, hcm _⟩
  have h00 : ∀ t : ℝ, v (c t, 0) ≠ 0 := fun t => h0 _ ⟨hcm _, left_mem_Icc.2 zero_le_one⟩
  let w : ℝ × ℝ → {z : ℂ // z ≠ 0} := fun x =>
    ⟨v (c x.1, c x.2) / v (c x.1, 0), div_ne_zero (h0' x) (h00 _)⟩
  have hw : Continuous w := by
    refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun x => h00 _) _
    · exact hv.comp_continuous ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
        fun x => ⟨hcm _, hcm _⟩
    · exact hv.comp_continuous ((hc.comp continuous_fst).prodMk continuous_const)
        fun x => ⟨hcm _, left_mem_Icc.2 zero_le_one⟩
  have hw0 : ∀ t, (w (t, 0) : ℂ) = 1 := fun t => by
    simp [w, hcid 0 (left_mem_Icc.2 zero_le_one), h00 t]
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨w, hw⟩ (0, 0) 0 (Subtype.ext (by simp [hw0]))
  have hexp : ∀ x, exp (L x) = (w x : ℂ) := fun x => congrArg Subtype.val (congrFun hL x)
  -- the angle at the start is constantly zero
  have hstart : ∀ t : ℝ, L (t, 0) = 0 := by
    intro t
    have := Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s : ℝ => L (s, 0))
      (g₂ := fun _ : ℝ => (0 : ℂ)) (by fun_prop) continuous_const
      (funext fun s => Subtype.ext (by simp [hexp, hw0])) 0 hL0
    exact congrFun this t
  -- the angle at the end is constant
  have hend : L (1, 1) = L (0, 1) := by
    have := Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun s : ℝ => L (s, 1))
      (g₂ := fun _ : ℝ => L (0, 1)) (by fun_prop) continuous_const
      (funext fun s => Subtype.ext (by
        have hone : ∀ t, (w (t, 1) : ℂ) = -1 := fun t => by
          simp [w, hcid 1 (right_mem_Icc.2 zero_le_one), hopp _ (hcm t), h00 t]
        simp [hexp, hone])) 0 rfl
    exact congrFun this 1
  -- the angle inside stays on the side where it begins
  have hside : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ θ ∈ Ioo (0 : ℝ) 1,
      Real.sin (L (t, θ)).im ≠ 0 →
      Real.sign (Real.sin (L (t, θ)).im) = Real.sign (conj (v (t, 0)) * v (t, θ)).im := by
    intro t ht θ hθ hne
    have h := congrArg Complex.im (hexp (t, θ))
    have e : (w (t, θ) : ℂ) = v (t, θ) / v (t, 0) := by
      simp [w, hcid t ht, hcid θ (Ioo_subset_Icc_self hθ)]
    rw [e, div_im_eq, exp_im] at h
    have hn : 0 < normSq (v (t, 0)) := normSq_pos.2 (h0 _ ⟨ht, left_mem_Icc.2 zero_le_one⟩)
    have he : 0 < Real.exp (L (t, θ)).re := Real.exp_pos _
    have h' : Real.sin (L (t, θ)).im =
        (conj (v (t, 0)) * v (t, θ)).im / (normSq (v (t, 0)) * Real.exp (L (t, θ)).re) := by
      field_simp at h ⊢
      linarith
    rw [h']
    rcases lt_trichotomy (conj (v (t, 0)) * v (t, θ)).im 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, Real.sign_of_neg (div_neg_of_neg_of_pos hlt (by positivity))]
    · simp [heq]
    · rw [Real.sign_of_pos hgt, Real.sign_of_pos (div_pos hgt (by positivity))]
  have hsin : ∀ t ∈ Icc (0 : ℝ) 1, (∀ θ ∈ Ioo (0 : ℝ) 1, (conj (v (t, 0)) * v (t, θ)).im ≠ 0) →
      ∀ θ ∈ Ioo (0 : ℝ) 1, Real.sin (L (t, θ)).im ≠ 0 := by
    intro t ht hne θ hθ hs
    have h := congrArg Complex.im (hexp (t, θ))
    have e : (w (t, θ) : ℂ) = v (t, θ) / v (t, 0) := by
      simp [w, hcid t ht, hcid θ (Ioo_subset_Icc_self hθ)]
    rw [e, div_im_eq, exp_im, hs, mul_zero, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · exact hne θ hθ h
    · exact h0 _ ⟨ht, left_mem_Icc.2 zero_le_one⟩ (normSq_eq_zero.1 h)
  -- angles with a sine of one sign stay within a half turn of their start
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) 1,
      (∀ u ∈ Ioo (0 : ℝ) 1, Real.sin (L (t, u)).im ≠ 0) →
      (L (t, θ)).im ∈ Ioo (-Real.pi) Real.pi := by
    intro t _ θ hθ hne
    have hcont : Continuous fun u : ℝ => (L (t, u)).im := by fun_prop
    by_contra hout
    have hπ := Real.pi_pos
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hout
    have key : ∃ y ∈ Icc 0 θ, (L (t, y)).im = Real.pi ∨ (L (t, y)).im = -Real.pi := by
      rcases hout with h | h
      · obtain ⟨y, hy, e⟩ := intermediate_value_Icc' hθ.1.le hcont.continuousOn
          (show -Real.pi ∈ Icc (L (t, θ)).im (L (t, 0)).im from
            ⟨h, by rw [hstart]; simp [hπ.le]⟩)
        exact ⟨y, hy, .inr e⟩
      · obtain ⟨y, hy, e⟩ := intermediate_value_Icc hθ.1.le hcont.continuousOn
          (show Real.pi ∈ Icc (L (t, 0)).im (L (t, θ)).im from
            ⟨by rw [hstart]; simp [hπ.le], h⟩)
        exact ⟨y, hy, .inl e⟩
    obtain ⟨y, hy, he⟩ := key
    have hy0 : y ≠ 0 := fun e => by subst e; simp [hstart, hπ.ne', hπ.ne] at he
    refine hne y ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hy.2.trans_lt hθ.2⟩ ?_
    rcases he with he | he <;> simp [he]
  have hlt : ∀ θ ∈ Ioo (0 : ℝ) 1, (L (0, θ)).im ∈ Icc 0 Real.pi := by
    intro θ hθ
    have ht := left_mem_Icc.2 (zero_le_one' ℝ)
    have hne := hsin 0 ht fun u hu => (hl u hu).ne'
    obtain ⟨h₁, h₂⟩ := hrange 0 ht θ hθ hne
    refine ⟨le_of_not_gt fun h => ?_, h₂.le⟩
    have := hside 0 ht θ hθ (hne θ hθ)
    rw [Real.sign_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h h₁),
      Real.sign_of_pos (hl θ hθ)] at this
    norm_num at this
  have hrt : ∀ θ ∈ Ioo (0 : ℝ) 1, (L (1, θ)).im ∈ Icc (-Real.pi) 0 := by
    intro θ hθ
    have ht := right_mem_Icc.2 (zero_le_one' ℝ)
    have hne := hsin 1 ht fun u hu => (hr u hu).ne
    obtain ⟨h₁, h₂⟩ := hrange 1 ht θ hθ hne
    refine ⟨h₁.le, le_of_not_gt fun h => ?_⟩
    have := hside 1 ht θ hθ (hne θ hθ)
    rw [Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi h h₂), Real.sign_of_neg (hr θ hθ)] at this
    norm_num at this
  have hA : (L (0, 1)).im ∈ Icc 0 Real.pi := isClosed_Icc.mem_of_tendsto
    (((by fun_prop : Continuous fun u : ℝ => (L (0, u)).im).tendsto 1).mono_left
      nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hlt)
  have hB : (L (1, 1)).im ∈ Icc (-Real.pi) 0 := isClosed_Icc.mem_of_tendsto
    (((by fun_prop : Continuous fun u : ℝ => (L (1, u)).im).tendsto 1).mono_left
      nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hrt)
  rw [hend] at hB
  have hzero : (L (0, 1)).im = 0 := le_antisymm hB.2 hA.1
  have h := congrArg Complex.re (hexp (0, 1))
  have e : (w (0, 1) : ℂ) = -1 := by
    simp [w, hcid 1 (right_mem_Icc.2 zero_le_one), hcid 0 (left_mem_Icc.2 zero_le_one),
      hopp _ (left_mem_Icc.2 zero_le_one),
      h0 (0, 0) ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩]
  rw [e, exp_re, hzero, Real.cos_zero, mul_one] at h
  simp at h
  linarith [Real.exp_pos (L (0, 1)).re]

section HalfSquare

variable {F : ℝ × ℝ → ℂ} {L : ℝ × ℝ →L[ℝ] ℂ} {a : ℝ}

/-- The direction of the bottom of an embedded half box above the axis is given by the sign of
the determinant inside. -/
theorem re_lt_iff_planeDet_pos (ha : 0 < a) (hF : ContinuousOn F (halfSquare a))
    (hinj : InjOn F (halfSquare a)) (hbot : ∀ x ∈ Icc (-a) a, (F (x, 0)).im = 0)
    (htop : ∀ z ∈ openHalfSquare a, 0 < (F z).im) (hL : HasFDerivAt F L (0, a / 4))
    (hdet : planeDet L ≠ 0) :
    (F (-a / 4, 0)).re < (F (a / 4, 0)).re ↔ 0 < planeDet L := by
  let r : ℝ → ℝ := fun t => a / 4 * min 1 (2 - 2 * t)
  let z : ℝ → ℝ × ℝ := fun t => (0, a / 4 * min 1 (2 * t))
  let p : ℝ → ℝ × ℝ := fun θ => (Real.cos (Real.pi * θ), 2 * Real.sin (Real.pi * θ))
  let q : ℝ → ℝ × ℝ := fun θ => (-Real.cos (Real.pi * θ), 0)
  let P : ℝ × ℝ → ℝ × ℝ := fun x => z x.1 + r x.1 • p x.2
  let Q : ℝ × ℝ → ℝ × ℝ := fun x => z x.1 + r x.1 • q x.2
  let v : ℝ × ℝ → ℂ := fun x =>
    if x.1 = 1 then L (p x.2 - q x.2) else ((r x.1)⁻¹ : ℝ) • (F (P x) - F (Q x))
  have hpi := Real.pi_pos
  have hsin : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Real.pi * θ) := fun θ hθ =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hθ.1]) (by nlinarith [hθ.2])
  have hpq : ∀ θ, p θ - q θ ≠ 0 := fun θ h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp [p, q] at h₁ h₂
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ)]
  have hr0 : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 → 0 < r t := fun t ht h1 =>
    mul_pos (by positivity) (lt_min one_pos (by linarith [lt_of_le_of_ne ht.2 h1]))
  have hrle : ∀ t ∈ Icc (0 : ℝ) 1, r t ∈ Icc 0 (a / 4) := fun t ht =>
    ⟨mul_nonneg (by positivity) (le_min zero_le_one (by linarith [ht.2])),
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)⟩
  have hzle : ∀ t ∈ Icc (0 : ℝ) 1, (z t).2 ∈ Icc 0 (a / 4) := fun t ht =>
    ⟨mul_nonneg (by positivity) (le_min zero_le_one (by linarith [ht.1])),
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_one _)⟩
  have hP : MapsTo P (Icc 0 1 ×ˢ Icc 0 1) (halfSquare a) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    obtain ⟨r0, r1⟩ := hrle t ht
    obtain ⟨z0, z1⟩ := hzle t ht
    refine ⟨?_, ?_⟩
    · have : |r t * Real.cos (Real.pi * θ)| ≤ a / 4 := by
        rw [abs_mul, abs_of_nonneg r0]
        exact (mul_le_mul r1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      obtain ⟨h₁, h₂⟩ := abs_le.1 this
      simp only [P, z, p, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_Icc]
      constructor <;> linarith
    · have h₀ := hsin θ hθ
      have h₁ := Real.sin_le_one (Real.pi * θ)
      have h₂ : r t * (2 * Real.sin (Real.pi * θ)) ≤ a / 2 := by nlinarith
      have h₃ : 0 ≤ r t * (2 * Real.sin (Real.pi * θ)) := by positivity
      simp only [P, p, Prod.smul_mk, Prod.snd_add, smul_eq_mul, mem_Icc]
      constructor <;> linarith
  have hQ : MapsTo Q (Icc 0 1 ×ˢ Icc 0 1) (halfSquare a) := by
    rintro ⟨t, θ⟩ ⟨ht, hθ⟩
    obtain ⟨r0, r1⟩ := hrle t ht
    obtain ⟨z0, z1⟩ := hzle t ht
    refine ⟨?_, ?_⟩
    · have : |r t * Real.cos (Real.pi * θ)| ≤ a / 4 := by
        rw [abs_mul, abs_of_nonneg r0]
        exact (mul_le_mul r1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      obtain ⟨h₁, h₂⟩ := abs_le.1 this
      simp only [Q, z, q, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_Icc, mul_neg]
      constructor <;> linarith
    · simp only [Q, q, Prod.smul_mk, Prod.snd_add, smul_eq_mul, mem_Icc, mul_zero, add_zero]
      constructor <;> linarith
  have hne : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, v x ≠ 0 := by
    rintro ⟨t, θ⟩ hx
    simp only [v]
    split_ifs with h1
    · exact map_ne_zero_of_planeDet hdet (hpq θ)
    · refine smul_ne_zero (inv_ne_zero (hr0 t hx.1 h1).ne') (sub_ne_zero.2 fun e => ?_)
      have := hinj (hP hx) (hQ hx) e
      simp only [P, Q, add_right_inj] at this
      exact hpq θ (sub_eq_zero.2 (smul_right_injective _ (hr0 t hx.1 h1).ne' this))
  have hcont : ContinuousOn v (Icc 0 1 ×ˢ Icc 0 1) := by
    rintro ⟨t, θ⟩ hx
    by_cases h1 : t = 1
    · subst h1
      rw [ContinuousWithinAt, show v (1, θ) = L (p θ - q θ) by simp [v]]
      have hlin : Tendsto (fun x : ℝ × ℝ => L (p x.2 - q x.2)) (𝓝 (1, θ)) (𝓝 (L (p θ - q θ))) :=
        (by fun_prop : Continuous fun x : ℝ × ℝ => L (p x.2 - q x.2)).tendsto (1, θ)
      have hz1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (1, θ), z x.1 = (0, a / 4) := by
        filter_upwards [continuous_fst.tendsto (1, θ) (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by
          norm_num))] with x hx
        have : (1 / 2 : ℝ) < x.1 := hx
        simp [z, min_eq_left (show (1 : ℝ) ≤ 2 * x.1 by linarith)]
      suffices h : Tendsto (fun x => v x - L (p x.2 - q x.2))
          (𝓝[Icc 0 1 ×ˢ Icc 0 1] (1, θ)) (𝓝 0) by
        simpa using h.add (hlin.mono_left nhdsWithin_le_nhds)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlim : ∀ u : ℝ → ℝ × ℝ, Continuous u →
          Tendsto (fun x : ℝ × ℝ => ((0, a / 4) : ℝ × ℝ) + r x.1 • u x.2) (𝓝 (1, θ))
            (𝓝 (0, a / 4)) := fun u hu => by
        have : Continuous fun x : ℝ × ℝ => ((0, a / 4) : ℝ × ℝ) + r x.1 • u x.2 := by fun_prop
        simpa [r] using this.tendsto (1, θ)
      have hε' : (0 : ℝ) < ε / 5 := by positivity
      have hp := (hlim p (by fun_prop)).eventually (hL.isLittleO.def hε')
      have hq := (hlim q (by fun_prop)).eventually (hL.isLittleO.def hε')
      filter_upwards [self_mem_nhdsWithin, hz1.filter_mono nhdsWithin_le_nhds,
        hp.filter_mono nhdsWithin_le_nhds, hq.filter_mono nhdsWithin_le_nhds] with x hx hzx hp hq
      obtain ⟨s, φ⟩ := x
      simp only [v]
      split_ifs with h1
      · simpa using hε
      · have hs := hr0 s hx.1 h1
        simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, map_smul] at hp hq
        have hpn : ‖p φ‖ ≤ 2 := by
          simp only [p, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_mul, abs_two]
          exact ⟨(Real.abs_cos_le_one _).trans one_le_two,
            by linarith [Real.abs_sin_le_one (Real.pi * φ)]⟩
        have hqn : ‖q φ‖ ≤ 2 := by
          simp only [q, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_neg, abs_zero]
          exact ⟨(Real.abs_cos_le_one _).trans one_le_two, zero_le_two⟩
        rw [dist_zero_right]
        simp only [P, Q, hzx]
        have e : ((r s)⁻¹ : ℝ) • (F ((0, a / 4) + r s • p φ) - F ((0, a / 4) + r s • q φ)) -
            L (p φ - q φ) = ((r s)⁻¹ : ℝ) •
              ((F ((0, a / 4) + r s • p φ) - F (0, a / 4) - r s • L (p φ)) -
                (F ((0, a / 4) + r s • q φ) - F (0, a / 4) - r s • L (q φ))) := by
          simp only [map_sub, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
          abel
        rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs]
        refine (norm_sub_le _ _).trans_lt ?_
        nlinarith [mul_pos hs hε]
    · have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 (t, θ), x.1 ≠ 1 :=
        continuous_fst.tendsto (t, θ) (isOpen_ne.mem_nhds h1)
      have hPc : Continuous P := by fun_prop
      have hQc : Continuous Q := by fun_prop
      have hF' : ContinuousWithinAt (fun x => F (P x) - F (Q x)) (Icc 0 1 ×ˢ Icc 0 1) (t, θ) :=
        ((hF _ (hP hx)).comp hPc.continuousWithinAt hP).sub
          ((hF _ (hQ hx)).comp hQc.continuousWithinAt hQ)
      have hinv : ContinuousWithinAt (fun x : ℝ × ℝ => (r x.1)⁻¹) (Icc 0 1 ×ˢ Icc 0 1) (t, θ) :=
        ((show ContinuousAt (fun x : ℝ × ℝ => r x.1) (t, θ) by fun_prop).inv₀
          (hr0 t hx.1 h1).ne').continuousWithinAt
      refine (hinv.smul hF').congr_of_eventuallyEq ?_ (by simp [v, h1])
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with x hx
      simp [v, hx]
  have hopp : ∀ t ∈ Icc (0 : ℝ) 1, v (t, 1) = -v (t, 0) := by
    intro t _
    by_cases h1 : t = 1
    · simp only [v, h1, if_true]
      rw [← map_neg]
      congr 1
      simp [p, q]
      norm_num
    · simp only [v, h1, if_false]
      rw [← smul_neg, neg_sub]
      simp [P, Q, p, q]
  set d := (F (a / 4, 0)).re - (F (-a / 4, 0)).re
  have hmem : ∀ c ∈ ({a / 4, -a / 4} : Set ℝ), c ∈ Icc (-a) a := fun c hc => by
    rcases hc with rfl | rfl <;> constructor <;> linarith
  have hv00 : v (0, 0) = ((4 / a * d : ℝ) : ℂ) := by
    have h₁ := hbot (a / 4) (hmem _ (by simp))
    have h₂ := hbot (-a / 4) (hmem _ (by simp))
    apply Complex.ext <;>
      simp [v, P, Q, p, q, r, z, d, ← neg_div, h₁, h₂]
  have hstart : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 < (v (0, θ)).im := by
    intro θ hθ
    have hs : 0 < Real.sin (Real.pi * θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hθ.1]) (by nlinarith [hθ.2])
    have hc := Real.abs_cos_le_one (Real.pi * θ)
    obtain ⟨hc₁, hc₂⟩ := abs_le.1 hc
    have hp' : P (0, θ) ∈ openHalfSquare a := by
      have := Real.sin_le_one (Real.pi * θ)
      simp only [P, z, r, p, openHalfSquare, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_prod,
        mem_Ioo]
      norm_num
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    have hq' : Q (0, θ) = (a / 4 * -Real.cos (Real.pi * θ), 0) := by simp [Q, z, r, q]
    have hqm : a / 4 * -Real.cos (Real.pi * θ) ∈ Icc (-a) a := by constructor <;> nlinarith
    have hv : v (0, θ) = ((r 0)⁻¹ : ℝ) • (F (P (0, θ)) - F (Q (0, θ))) := by simp [v]
    rw [hv, Complex.smul_im, sub_im, smul_eq_mul, hq', hbot _ hqm, sub_zero]
    exact mul_pos (by simp [r, ha]) (htop _ hp')
  have hend : ∀ θ ∈ Ioo (0 : ℝ) 1, (conj (v (1, 0)) * v (1, θ)).im =
      planeDet L * (4 * Real.sin (Real.pi * θ)) := by
    intro θ _
    simp only [v, if_true, im_conj_mul_map]
    congr 1
    simp [p, q]
    ring
  have hd : d ≠ 0 := fun h => by
    have := hne (0, 0) ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    rw [hv00, h] at this
    simp at this
  have hsinp : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * θ) := fun θ hθ =>
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hθ.1]) (by nlinarith [hθ.2])
  rw [← sub_pos]
  change 0 < d ↔ _
  constructor
  · intro hdpos
    by_contra hneg
    refine not_left_and_right_turn hcont hne hopp (fun θ hθ => ?_) fun θ hθ => ?_
    · rw [hv00, Complex.conj_ofReal, Complex.im_ofReal_mul]
      exact mul_pos (by positivity) (hstart θ hθ)
    · rw [hend θ hθ]
      exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt hneg) hdet)
        (by linarith [hsinp θ hθ])
  · intro hpos
    by_contra hneg
    have hdneg : d < 0 := lt_of_le_of_ne (le_of_not_gt hneg) hd
    refine not_left_and_right_turn (v := fun x => conj (v x))
      (continuous_conj.comp_continuousOn hcont) (fun x hx => by simpa using hne x hx)
      (fun t ht => by simp [hopp t ht]) (fun θ hθ => ?_) fun θ hθ => ?_
    · rw [hv00, Complex.conj_ofReal, Complex.conj_ofReal, Complex.im_ofReal_mul, conj_im, mul_neg,
        neg_pos]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hdneg) (hstart θ hθ)
    · have := hend θ hθ
      simp only [Complex.conj_conj]
      rw [show (v (1, 0) * conj (v (1, θ))).im = -(conj (v (1, 0)) * v (1, θ)).im by
        simp [mul_im, conj_re, conj_im]; ring, this]
      nlinarith [mul_pos hpos (hsinp θ hθ)]

/-- The image of the inside of an embedded half box, if open and above the axis, contains the
part above the axis of a disc about the image of the middle of the bottom. -/
theorem exists_halfDisc_subset_image (ha : 0 < a) (hF : ContinuousOn F (halfSquare a))
    (hinj : InjOn F (halfSquare a)) (hbot : ∀ x ∈ Icc (-a) a, (F (x, 0)).im = 0)
    (htop : ∀ z ∈ openHalfSquare a, 0 < (F z).im) (hopen : IsOpen (F '' openHalfSquare a)) :
    ∃ ε > 0, Metric.ball (F (0, 0)) ε ∩ {w : ℂ | 0 < w.im} ⊆ F '' openHalfSquare a := by
  -- the sides and the top
  let B : Set (ℝ × ℝ) := ({-a, a} : Set ℝ) ×ˢ Icc 0 a ∪ Icc (-a) a ×ˢ {a}
  have hBK : B ⊆ halfSquare a := by
    rintro x (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨by rcases h₁ with e | e <;> rw [e] <;> constructor <;> linarith, h₂⟩
    · exact ⟨h₁, by rw [show x.2 = a from h₂]; exact right_mem_Icc.2 ha.le⟩
  have hBc : IsCompact B :=
    ((toFinite _).isCompact.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_singleton)
  have hFB : IsClosed (F '' B) := (hBc.image_of_continuousOn (hF.mono hBK)).isClosed
  have h0K : ((0, 0) : ℝ × ℝ) ∈ halfSquare a :=
    ⟨⟨by linarith, ha.le⟩, left_mem_Icc.2 ha.le⟩
  have h0 : F (0, 0) ∉ F '' B := by
    rintro ⟨x, hx, he⟩
    have := hinj (hBK hx) h0K he
    subst this
    rcases hx with ⟨h | h, -⟩ | ⟨-, h⟩ <;> simp at h <;> linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hFB.isOpen_compl _ h0
  refine ⟨ε, hε, ?_⟩
  set U := Metric.ball (F (0, 0)) ε ∩ {w : ℂ | 0 < w.im} with hU
  have hKc : IsCompact (halfSquare a) := isCompact_Icc.prod isCompact_Icc
  have hUimg : U ∩ F '' halfSquare a ⊆ F '' openHalfSquare a := by
    rintro _ ⟨⟨hb, hi⟩, ⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hnb : (x, y) ∉ B := fun h => hball hb (mem_image_of_mem _ h)
    have hy0 : y ≠ 0 := fun e => by
      subst e
      simp [hbot x hx] at hi
    refine ⟨(x, y), ⟨⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩,
      lt_of_le_of_ne hy.1 hy0.symm, lt_of_le_of_ne hy.2 ?_⟩, rfl⟩
    · rintro rfl; exact hnb (.inl ⟨.inl rfl, hy⟩)
    · rintro rfl; exact hnb (.inl ⟨.inr rfl, hy⟩)
    · rintro rfl; exact hnb (.inr ⟨hx, rfl⟩)
  have hconn : IsPreconnected U :=
    ((convex_ball _ ε).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  refine hconn.subset_of_closure_inter_subset hopen ?_ ?_
  · -- points of the inside close to the middle of the bottom
    have h0F : Tendsto (fun t : ℝ => F (0, t)) (𝓝[>] 0) (𝓝 (F (0, 0))) := by
      refine (hF (0, 0) h0K).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT ha] with t ht
        exact ⟨h0K.1, ht.1.le, ht.2⟩
    obtain ⟨t, htb, ht⟩ := ((h0F.eventually (Metric.ball_mem_nhds _ hε)).and
      (Ioo_mem_nhdsGT ha)).exists
    have htm : ((0, t) : ℝ × ℝ) ∈ openHalfSquare a := ⟨⟨by linarith, ha⟩, ht⟩
    exact ⟨F (0, t), ⟨htb, htop _ htm⟩, mem_image_of_mem _ htm⟩
  · rintro w ⟨hw, hwU⟩
    exact hUimg ⟨hwU, (closure_minimal (image_mono (openHalfSquare_subset a))
      (hKc.image_of_continuousOn hF).isClosed) hw⟩

end HalfSquare

end Canon

end
