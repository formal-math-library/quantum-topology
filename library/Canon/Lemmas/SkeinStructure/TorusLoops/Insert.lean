/-
The toroidal closure of a braid outside another one round one axis is the product of the closures.
-/
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ConfLoop.BlockReads
import Canon.Lemmas.Homfly.Annulus.SideBySide
import Canon.Lemmas.SkeinStructure.TorusLoops.InsertRow
import Canon.Lemmas.SkeinStructure.TorusLoops.Stack

/-!
# Braids outside one another

Draw the points of a braid `v` very close to the axis of a braid `u`, and let `v` move after `u`.
The loop obtained reads `u` with a row inserted at the axis followed by `v` on the first slots, and
its points are separated: so its toroidal closure is the product of those of `u` and `v`.

## Main results

* `SkeinStructure.TorusLoops.closure_insertRow_append`: the product formula.
* `SkeinStructure.TorusLoops.closure_eq_mul_of_slots`: the same for a word given by the numbers of
  its letters.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Set Braid Braid.ClosedBraid

/-- A loop that follows the strands of a word over part of a turn and rests elsewhere. -/
theorem exists_readsOn_delayed {n : ℕ} (w : List (Fin (n - 1) × Bool)) {α β : ℝ} (hα : 0 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 2 * Real.pi) :
    ∃ (r z : Fin n → ℝ → ℝ) (δ : ℝ), IsConfLoop (strandPerm w) r z ∧ 0 < δ ∧
      α + δ * w.length < β ∧ ReadsOn r z w (Equiv.refl _) 0 (2 * Real.pi) ∧
      ReadsOn r z w (Equiv.refl _) α β ∧
      (∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a,
        r a θ = (n : ℝ) - (strand w a ((θ - α) / δ)).re ∧ z a θ = -(strand w a ((θ - α) / δ)).im) ∧
      ∀ a θ, 1 ≤ r a θ ∧ r a θ ≤ n ∧ |z a θ| ≤ 1 := by
  have hπ := Real.pi_pos
  set δ : ℝ := (β - α) / (w.length + 1) with hδdef
  have hδ : 0 < δ := div_pos (sub_pos.2 hαβ) (by positivity)
  have hlen : δ * w.length < β - α := by
    rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set Λ : ℝ := 2 * Real.pi / δ with hΛdef
  have hΛ : α / δ + w.length ≤ Λ := by
    rw [hΛdef, le_div_iff₀ hδ, add_mul, div_mul_cancel₀ _ hδ.ne']
    linarith
  have hp := Homfly.AnnulusLoop.isBraidPath_delay w (div_nonneg hα hδ.le) hΛ
  set r := pathLoopR (strandPerm w) (fun a t => strand w a (t - α / δ)) Λ
  set z := pathLoopZ (strandPerm w) (fun a t => strand w a (t - α / δ)) Λ
  have h : IsConfLoop (strandPerm w) r z :=
    isConfLoop_pathLoop hp fun t => strand_injective w _
  have hdepth : ∀ θ, Λ * (θ / (2 * Real.pi)) - α / δ = (θ - α) / δ := fun θ => by
    rw [hΛdef]
    field_simp
  have hrz : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a, r a θ = (n : ℝ) - (strand w a ((θ - α) / δ)).re ∧
      z a θ = -(strand w a ((θ - α) / δ)).im := fun θ hθ a => by
    constructor
    · simp only [r, pathLoopR_of_mem_Icc hp a hθ, hdepth]
    · simp only [z, pathLoopZ_of_mem_Icc hp a hθ, hdepth]
  have hI : Icc α β ⊆ Icc 0 (2 * Real.pi) := Icc_subset_Icc hα hβ
  have hread : ReadsOn r z w (Equiv.refl _) α β :=
    readsOn_of_strand (n : ℝ) hδ w (Equiv.refl _) hαβ (by linarith)
      (fun θ hθ a => (hrz θ (hI hθ) a).1) fun θ hθ a => (hrz θ (hI hθ) a).2
  have hbefore : IdleOn r (Equiv.refl _) 0 α := fun θ hθ a b hab => by
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
    have hd : (θ - α) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) hδ.le
    rw [(hrz θ hθ' a).1, (hrz θ hθ' b).1, strand_of_nonpos w _ hd, strand_of_nonpos w _ hd,
      Complex.natCast_re, Complex.natCast_re]
    exact sub_lt_sub_left (by exact_mod_cast (hab : (a : ℕ) < b)) _
  have hafter : IdleOn r (slotsAfter w (Equiv.refl _)) β (2 * Real.pi) := fun θ hθ a b hab => by
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], hθ.2⟩
    have hd : (w.length : ℝ) ≤ (θ - α) / δ := by
      rw [le_div_iff₀ hδ]; linarith [hθ.1]
    have he : ∀ c : Fin n, r c θ = r c β := fun c => by
      rw [(hrz θ hθ' c).1, (hrz β ⟨by linarith, hβ⟩ c).1, strand_of_length_le w _ hd,
        strand_of_length_le w _ (by rw [le_div_iff₀ hδ]; linarith)]
    rw [he a, he b]
    exact hread.idle_end a b hab
  refine ⟨r, z, δ, h, hδ, by linarith,
    ReadsOn.extend_left hα hbefore (ReadsOn.extend_right hread hβ hafter), hread, hrz,
    fun a θ => ?_⟩
  obtain ⟨q, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  rw [h.shift_r_int q, h.shift_z_int q, (hrz θ₀ ⟨hθ₀.1, hθ₀.2.le⟩ _).1,
    (hrz θ₀ ⟨hθ₀.1, hθ₀.2.le⟩ _).2, abs_neg]
  obtain ⟨h1, h2⟩ := strand_re_mem w ((strandPerm w ^ q) a) ((θ₀ - α) / δ)
  exact ⟨by linarith, by linarith,
    le_trans (strand_abs_im_le w _ _) (by norm_num)⟩

/-- The slots after a word are the images of the slots under its permutation. -/
theorem slotsAfter_apply {A : Type*} {n : ℕ} (w : List (Fin (n - 1) × Bool)) (e : A ≃ Fin n)
    (a : A) : slotsAfter w e a = strandPerm w (e a) := by
  induction w generalizing e with
  | nil => simp [slotsAfter, strandPerm_nil]
  | cons l w ih =>
    show slotsAfter w (e.trans (slotSwap l.1)) a = _
    rw [ih, strandPerm_cons]
    rfl

variable {R : Type*} [CommRing R] (a z δ : R) {m c : ℕ}

/-- **A braid outside another one.**  The word `u` with a row of `c` points inserted at the axis,
followed by the word `v` on the axis and the row, closes to the product of the closures of `u`
and of `v`, the first on top. -/
theorem closure_insertRow_append (u : List (Fin (m + 1 - 1) × Bool))
    (v : List (Fin (c + 1 - 1) × Bool)) (hu : strandPerm u 0 = 0) (hv : strandPerm v 0 = 0) :
    closure a z δ (0 : Fin (c + (m + 1))) (BraidGroup.mk _ (FreeGroup.mk (insertRow c u 0 ++
        v.map (shiftLetter 0 (show 0 + (c + 1) ≤ c + (m + 1) by omega))))) =
      closure a z δ (0 : Fin (m + 1)) (BraidGroup.mk _ (FreeGroup.mk u)) *
        closure a z δ (0 : Fin (c + 1)) (BraidGroup.mk _ (FreeGroup.mk v)) := by
  have hπ := Real.pi_pos
  obtain ⟨r₁, z₁, δ₁, h₁, hδ₁, hlen₁, hread₁, -, hrz₁, hb₁⟩ :=
    exists_readsOn_delayed u le_rfl hπ (show Real.pi ≤ 2 * Real.pi by linarith)
  obtain ⟨r₂, z₂, δ₂, h₂, hδ₂, hlen₂, hread₂, hread₂', hrz₂, hb₂⟩ :=
    exists_readsOn_delayed v hπ.le (show Real.pi < 2 * Real.pi by linarith) le_rfl
  obtain ⟨σ, hσ, hsep₁⟩ := h₁.exists_separation
  have hc0 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  set η : ℝ := min (1 / (2 * ((c : ℝ) + 1))) (σ / (4 * ((c : ℝ) + 1))) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηc : η * (c + 1) ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (by positivity)).1 (hηdef.trans_le (min_le_left _ _))]
  have hησ : η * (c + 1) ≤ σ / 4 := by
    linarith [(le_div_iff₀ (by positivity)).1 (hηdef.trans_le (min_le_right _ _))]
  have hdr : ∀ j θ, |η * (r₂ j θ - r₂ 0 θ)| ≤ η * (c + 1) ∧
      |η * (z₂ j θ - z₂ 0 θ)| ≤ 2 * (η * (c + 1)) := fun j θ => by
    obtain ⟨p1, p2, p3⟩ := hb₂ j θ
    obtain ⟨q1, q2, q3⟩ := hb₂ 0 θ
    push_cast at p2 q2
    rw [abs_le] at p3 q3
    rw [abs_mul, abs_mul, abs_of_pos hη]
    constructor
    · exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hη.le
    · rw [show 2 * (η * ((c : ℝ) + 1)) = η * (2 * ((c : ℝ) + 1)) by ring]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hη.le
  -- the loop
  set P : Fin (c + (m + 1)) → Fin (c + (m + 1)) :=
    Fin.addCases (fun j => rowPoint (strandPerm v j.succ)) fun k => Fin.natAdd c (strandPerm u k)
  set R' : Fin (c + (m + 1)) → ℝ → ℝ :=
    Fin.addCases (fun j θ => r₁ 0 θ + η * (r₂ j.succ θ - r₂ 0 θ)) r₁
  set Z' : Fin (c + (m + 1)) → ℝ → ℝ :=
    Fin.addCases (fun j θ => z₁ 0 θ + η * (z₂ j.succ θ - z₂ 0 θ)) z₁
  have hrowP : ∀ j, P (rowPoint j) = rowPoint (strandPerm v j) := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [P, rowPoint, hu, hv]
  have hrowR : ∀ j θ, R' (rowPoint j) θ = r₁ 0 θ + η * (r₂ j θ - r₂ 0 θ) ∧
      Z' (rowPoint j) θ = z₁ 0 θ + η * (z₂ j θ - z₂ 0 θ) := fun j θ => by
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [R', Z', rowPoint]
  have houtP : ∀ k, P (Fin.natAdd c k) = Fin.natAdd c (strandPerm u k) := fun k => by simp [P]
  have houtR : ∀ k θ, R' (Fin.natAdd c k) θ = r₁ k θ ∧ Z' (Fin.natAdd c k) θ = z₁ k θ :=
    fun k θ => by simp [R', Z']
  set π : Equiv.Perm (Fin (c + (m + 1))) := Equiv.ofBijective P
    (Finite.surjective_iff_bijective.1 fun k => by
      rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨b, -, rfl⟩
      · exact ⟨rowPoint ((strandPerm v).symm j), by rw [hrowP, Equiv.apply_symm_apply]⟩
      · exact ⟨Fin.natAdd c ((strandPerm u).symm b), by rw [houtP, Equiv.apply_symm_apply]⟩)
  have hfar : ∀ j b θ, b ≠ 0 → R' (rowPoint j) θ = r₁ b θ → Z' (rowPoint j) θ = z₁ b θ → False := by
    intro j b θ hb e1 e2
    rw [(hrowR j θ).1] at e1
    rw [(hrowR j θ).2] at e2
    obtain ⟨d1, d2⟩ := hdr j θ
    rw [abs_le] at d1 d2
    rcases hsep₁ θ b 0 hb with d | d <;> rcases le_abs.1 d with d | d <;> linarith
  have h : IsConfLoop π R' Z' := by
    refine ⟨fun k => ?_, fun k => ?_, fun k θ => ?_, fun θ k l e1 e2 => ?_, fun k θ => ?_,
      fun k θ => ?_⟩
    · induction k using Fin.addCases with
      | left j =>
        simpa [R'] using (h₁.contDiff_r 0).add
          (contDiff_const.mul ((h₂.contDiff_r j.succ).sub (h₂.contDiff_r 0)))
      | right k => simpa [R'] using h₁.contDiff_r k
    · induction k using Fin.addCases with
      | left j =>
        simpa [Z'] using (h₁.contDiff_z 0).add
          (contDiff_const.mul ((h₂.contDiff_z j.succ).sub (h₂.contDiff_z 0)))
      | right k => simpa [Z'] using h₁.contDiff_z k
    · rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨b, -, rfl⟩
      · rw [(hrowR j θ).1]
        linarith [(hb₁ 0 θ).1, (abs_le.1 (hdr j θ).1).1]
      · rw [(houtR b θ).1]
        exact h₁.pos b θ
    · rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨b, hb, rfl⟩ <;>
        rcases eq_rowPoint_or_eq_natAdd l with ⟨j', rfl⟩ | ⟨b', hb', rfl⟩
      · rw [(hrowR j θ).1, (hrowR j' θ).1, add_right_inj] at e1
        rw [(hrowR j θ).2, (hrowR j' θ).2, add_right_inj] at e2
        rw [h₂.inj θ j j' (by linarith [mul_left_cancel₀ hη.ne' e1])
          (by linarith [mul_left_cancel₀ hη.ne' e2])]
      · exact (hfar j b' θ hb' (e1.trans (houtR b' θ).1) (e2.trans (houtR b' θ).2)).elim
      · exact (hfar j' b θ hb (e1.symm.trans (houtR b θ).1) (e2.symm.trans (houtR b θ).2)).elim
      · rw [(houtR b θ).1, (houtR b' θ).1] at e1
        rw [(houtR b θ).2, (houtR b' θ).2] at e2
        rw [h₁.inj θ b b' e1 e2]
    · show _ = R' (P k) θ
      rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨b, -, rfl⟩
      · rw [hrowP, (hrowR _ _).1, (hrowR _ _).1, h₁.shift_r, h₂.shift_r, h₂.shift_r, hu, hv]
      · rw [houtP, (houtR _ _).1, (houtR _ _).1, h₁.shift_r]
    · show _ = Z' (P k) θ
      rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨b, -, rfl⟩
      · rw [hrowP, (hrowR _ _).2, (hrowR _ _).2, h₁.shift_z, h₂.shift_z, h₂.shift_z, hu, hv]
      · rw [houtP, (houtR _ _).2, (houtR _ _).2, h₁.shift_z]
  -- it reads the word
  set e' := slotsAfter u (Equiv.refl (Fin (m + 1))) with he'
  have he0 : e' 0 = 0 := by rw [he', slotsAfter_apply, Equiv.refl_apply, hu]
  have hAdata : ∀ θ ∈ Icc 0 Real.pi, ∀ k,
      R' k θ = ((m : ℝ) + 1) -
        (rowPos η (fun b => strand u ((Equiv.refl _ : Fin (m + 1) ≃ Fin (m + 1)) b)
          ((θ - 0) / δ₁)) k).re ∧
      Z' k θ = -(rowPos η (fun b => strand u ((Equiv.refl _ : Fin (m + 1) ≃ Fin (m + 1)) b)
          ((θ - 0) / δ₁)) k).im := fun θ hθ k => by
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
    rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨b, -, rfl⟩
    · rw [(hrowR j θ).1, (hrowR j θ).2, (hrz₁ θ hθ' 0).1, (hrz₁ θ hθ' 0).2, (hrz₂ θ hθ' j).1,
        (hrz₂ θ hθ' j).2, (hrz₂ θ hθ' 0).1, (hrz₂ θ hθ' 0).2,
        strand_of_nonpos v _ (div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) hδ₂.le),
        strand_of_nonpos v _ (div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) hδ₂.le)]
      constructor
      · simp
        ring
      · simp
    · rw [(houtR b θ).1, (houtR b θ).2, (hrz₁ θ hθ' b).1, (hrz₁ θ hθ' b).2]
      constructor <;> simp
  obtain ⟨hA, hA'⟩ := readsOn_insertRow (R := R') (Z := Z') (C := (m : ℝ) + 1) hη hηc hδ₁ u
    (Equiv.refl _) hlen₁ (fun θ hθ k => (hAdata θ hθ k).1) fun θ hθ k => (hAdata θ hθ k).2
  have hB : ReadsOn R' Z' (v.map (shiftLetter 0 (show 0 + (c + 1) ≤ c + (m + 1) by omega)))
      (rowSlots c e') Real.pi (2 * Real.pi) := by
    refine readsOn_block _ rowPoint hread₂' (fun j => ?_) (fun θ _ j j' hlt => ?_)
      (fun θ _ j j' hlt => ?_) fun θ hθ x y hy hxy => ?_
    · simp [rowSlots_val, rowSlotVal, he0]
    · rw [(hrowR j θ).1, (hrowR j' θ).1]
      nlinarith
    · rw [(hrowR j θ).2, (hrowR j' θ).2]
      nlinarith
    have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨by linarith [hθ.1], hθ.2⟩
    have hr : ∀ b, r₁ b θ = ((m + 1 : ℕ) : ℝ) - (e' b : ℕ) := fun b => by
      rw [(hrz₁ θ hθ' b).1, strand_of_length_le u _ (by rw [le_div_iff₀ hδ₁]; linarith [hθ.1]),
        Complex.natCast_re, he', slotsAfter_apply, Equiv.refl_apply]
    rw [rowSlots_val] at hy
    rcases eq_rowPoint_or_eq_natAdd y with ⟨j, rfl⟩ | ⟨b, hb, rfl⟩
    · simp [rowSlotVal, he0] at hy
      omega
    rw [(houtR b θ).1, hr]
    rcases eq_rowPoint_or_eq_natAdd x with ⟨j, rfl⟩ | ⟨b', hb', rfl⟩
    · rw [(hrowR j θ).1, hr, he0]
      have h1 : (1 : ℝ) ≤ (e' b : ℕ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h0 => hb (e'.injective (Fin.ext (by
          rw [he0]; exact h0)))
      have := (abs_le.1 (hdr j θ).1).1
      simp
      linarith
    · rcases slot_order (Fin.lt_def.1 hxy) with hlt | ⟨-, hlt⟩
      · rw [(houtR b' θ).1, hr]
        simp only [rowBase_natAdd, Fin.lt_def] at hlt
        exact sub_lt_sub_left (by exact_mod_cast hlt) _
      · simp at hlt
  have hread := hA.append (hA'.symm ▸ hB)
  have h0 : π (Fin.natAdd c (0 : Fin (m + 1))) = Fin.natAdd c 0 := by
    show P _ = _
    rw [houtP, hu]
  have ho : rowSlots c (Equiv.refl (Fin (m + 1))) (Fin.natAdd c (0 : Fin (m + 1))) = 0 := by
    ext
    simp [rowSlots_val, rowSlotVal]
  have hclosed := closure_eq_loopValue a z δ h h0 (ConfHomotopic.refl h) hread
  rw [ho] at hclosed
  -- its two parts
  refine hclosed.trans ((loopValue_eq_mul a z δ (ι := Fin.natAdd c) (κ := rowPoint)
    (o₁ := (0 : Fin (m + 1))) (o₂ := (0 : Fin (c + 1))) (π₁ := strandPerm u) (π₂ := strandPerm v)
    h h0 (Fin.natAdd_injective _ _) (fun k => houtP k) rfl
    (fun j j' hj => by simpa [Fin.ext_iff] using congrArg rowOffset hj) (fun j => hrowP j) rfl
    (fun k => ?_) (fun θ b j hb hj => ?_)).trans ?_)
  · rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨b, -, rfl⟩
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
  · have hre : ∀ k, rel (Fin.natAdd c 0) R' Z' k θ =
        ((-(R' k θ - r₁ 0 θ) : ℝ) : ℂ) + ((Z' k θ - z₁ 0 θ : ℝ) : ℂ) * Complex.I := fun k => by
      rw [rel, (houtR 0 θ).1, (houtR 0 θ).2]
    refine lt_of_lt_of_le (b := σ) ?_ ?_
    · refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      rw [hre]
      simp only [(hrowR j θ).1, (hrowR j θ).2, add_sub_cancel_left]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_add, abs_neg]
      linarith [(hdr j θ).1, (hdr j θ).2]
    · rw [hre, (houtR b θ).1, (houtR b θ).2]
      rcases hsep₁ θ b 0 hb with hd | hd
      · refine le_trans hd (le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _))
        simp [abs_sub_comm]
      · refine le_trans hd (le_trans (le_of_eq ?_) (Complex.abs_im_le_norm _))
        simp
  congr 1
  · refine (closure_eq_loopValue a z δ (o := (0 : Fin (m + 1))) _ hu ?_
      (e := Equiv.refl _) hread₁).symm
    have e1 : (fun b => R' (Fin.natAdd c b)) = r₁ := by funext b θ; exact (houtR b θ).1
    have e2 : (fun b => Z' (Fin.natAdd c b)) = z₁ := by funext b θ; exact (houtR b θ).2
    rw [e1, e2]
    exact ConfHomotopic.refl h₁
  · refine (closure_eq_loopValue a z δ (o := (0 : Fin (c + 1))) _ hv ?_
      (e := Equiv.refl _) hread₂).symm
    -- the points near the axis are magnified
    refine ⟨fun s j θ => (1 - s) * R' (rowPoint j) θ + s * r₂ j θ,
      fun s j θ => (1 - s) * Z' (rowPoint j) θ + s * z₂ j θ,
      fun j => ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_r _).comp contDiff_snd)).add
        (contDiff_fst.mul ((h₂.contDiff_r j).comp contDiff_snd)),
      fun j => ((contDiff_const.sub contDiff_fst).mul ((h.contDiff_z _).comp contDiff_snd)).add
        (contDiff_fst.mul ((h₂.contDiff_z j).comp contDiff_snd)),
      fun s hs => ⟨fun j => (contDiff_const.mul (h.contDiff_r _)).add
          (contDiff_const.mul (h₂.contDiff_r j)),
        fun j => (contDiff_const.mul (h.contDiff_z _)).add (contDiff_const.mul (h₂.contDiff_z j)),
        fun j θ => ?_, fun θ j j' e1 e2 => ?_, fun j θ => ?_, fun j θ => ?_⟩, ?_, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa using h.pos _ θ
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) (h.pos _ θ).le)
          (mul_pos hs0 (h₂.pos j θ))
    · simp only [(hrowR j θ).1, (hrowR j' θ).1] at e1
      simp only [(hrowR j θ).2, (hrowR j' θ).2] at e2
      have hk : (1 - s) * η + s ≠ 0 := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simpa using hη.ne'
        · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hη.le]
      exact h₂.inj θ j j' (mul_left_cancel₀ hk (by linarith))
        (mul_left_cancel₀ hk (by linarith))
    · show (1 - s) * R' (rowPoint j) (θ + 2 * Real.pi) + s * r₂ j (θ + 2 * Real.pi) = _
      rw [h.shift_r, h₂.shift_r]
      exact congrArg (fun x => (1 - s) * R' x θ + s * _) (hrowP j)
    · show (1 - s) * Z' (rowPoint j) (θ + 2 * Real.pi) + s * z₂ j (θ + 2 * Real.pi) = _
      rw [h.shift_z, h₂.shift_z]
      exact congrArg (fun x => (1 - s) * Z' x θ + s * _) (hrowP j)
    all_goals funext j θ; simp

/-- The product formula for a word given by the numbers of the slots of its letters. -/
theorem closure_eq_mul_of_slots {N : ℕ} (hN : N = c + (m + 1)) {o : Fin N} (ho : (o : ℕ) = 0)
    {W : List (Fin (N - 1) × Bool)} {u : List (Fin (m + 1 - 1) × Bool)}
    {v : List (Fin (c + 1 - 1) × Bool)} (hu : strandPerm u 0 = 0) (hv : strandPerm v 0 = 0)
    (hW : W.map (fun l => ((l.1 : ℕ), l.2)) = (insertRow c u 0).map (fun l => ((l.1 : ℕ), l.2)) ++
      v.map (fun l => ((l.1 : ℕ), l.2))) :
    closure a z δ o (BraidGroup.mk N (FreeGroup.mk W)) =
      closure a z δ (0 : Fin (m + 1)) (BraidGroup.mk _ (FreeGroup.mk u)) *
        closure a z δ (0 : Fin (c + 1)) (BraidGroup.mk _ (FreeGroup.mk v)) := by
  subst hN
  obtain rfl : o = 0 := Fin.ext (by simpa using ho)
  obtain rfl : W = insertRow c u 0 ++
      v.map (shiftLetter 0 (show 0 + (c + 1) ≤ c + (m + 1) by omega)) := by
    refine List.map_injective_iff.2 (fun l l' h => ?_) (hW.trans ?_)
    · exact Prod.ext (Fin.ext (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
    · simp [List.map_map, Function.comp_def, shiftLetter]
  exact closure_insertRow_append a z δ u v hu hv

end SkeinStructure.TorusLoops
