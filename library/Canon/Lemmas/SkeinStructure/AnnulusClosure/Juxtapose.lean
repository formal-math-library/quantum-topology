/-
The stacking product of two closed braids is the closed braid of the two braids side by side.
-/
import Canon.Lemmas.Homfly.Annulus.SideBySide
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Loops
import Canon.Lemmas.SkeinStructure.AnnulusClosure.SideCycles

/-!
# Juxtaposition of closed braids in the skein of the annulus

Two stacked loops of configurations have heights of opposite signs.  Keeping these, the radii of
the upper loop are moved outside those of the lower one; then the heights are restored.  What is
left is the loop of the two braids side by side.

## Main results

* `SkeinStructure.AnnulusClosure.confHomotopic_stack`: the two moves.
* `SkeinStructure.AnnulusClosure.closure_juxtapose`: the product of two closures.
-/

noncomputable section

namespace SkeinStructure.AnnulusClosure

open Set Braid Braid.ClosedBraid Skein Homfly AnnulusLoop
open scoped Manifold ContDiff

variable {m n : ℕ} {σ₁ : Equiv.Perm (Fin m)} {σ₂ : Equiv.Perm (Fin n)}
  {r₁ z₁ : Fin m → ℝ → ℝ} {r₂ z₂ : Fin n → ℝ → ℝ}

/-- The heights of two stacked loops. -/
def stackZ (z₁ : Fin m → ℝ → ℝ) (z₂ : Fin n → ℝ → ℝ) : Fin (m + n) → ℝ → ℝ :=
  Fin.append (fun a θ => Height.up (z₁ a θ)) fun c θ => Height.down (z₂ c θ)

/-- Two stacked loops form a loop. -/
theorem isConfLoop_stack (h₁ : IsConfLoop σ₁ r₁ z₁) (h₂ : IsConfLoop σ₂ r₂ z₂) :
    IsConfLoop (sideEquiv σ₁ σ₂) (Fin.append r₁ r₂) (stackZ z₁ z₂) where
  contDiff_r k := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simpa using h₁.contDiff_r a
    · simpa using h₂.contDiff_r c
  contDiff_z k := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simpa [stackZ, Function.comp_def] using Height.contDiff_up.comp (h₁.contDiff_z a)
    · simpa [stackZ, Function.comp_def] using Height.contDiff_down.comp (h₂.contDiff_z c)
  pos k θ := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simpa using h₁.pos a θ
    · simpa using h₂.pos c θ
  inj θ k l := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      refine Fin.addCases (fun a' => ?_) (fun c' => ?_) l <;> intro hr hz <;>
      simp only [stackZ, Fin.append_left, Fin.append_right] at hr hz
    · rw [h₁.inj θ a a' hr (Height.injective_up hz)]
    · exact absurd hz (Height.up_ne_down _ _)
    · exact absurd hz.symm (Height.up_ne_down _ _)
    · rw [h₂.inj θ c c' hr (Height.injective_down hz)]
  shift_r k θ := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      simp [sideEquiv_castAdd, sideEquiv_natAdd, h₁.shift_r, h₂.shift_r]
  shift_z k θ := by
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      simp [stackZ, sideEquiv_castAdd, sideEquiv_natAdd, h₁.shift_z, h₂.shift_z]

/-- A strictly increasing change keeps the sign of a difference. -/
theorem mul_pos_of_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ} (hf : StrictMonoOn f s) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (h : x ≠ y) : 0 < (x - y) * (f x - f y) := by
  rcases h.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (hf hx hy h))
  · exact mul_pos (sub_pos.2 h) (sub_pos.2 (hf hy hx h))

/-- Two stacked loops are homotopic to the two loops side by side, the upper one outside. -/
theorem confHomotopic_stack (h₁ : IsConfLoop σ₁ r₁ z₁) (h₂ : IsConfLoop σ₂ r₂ z₂) :
    ConfHomotopic (sideEquiv σ₁ σ₂) (Fin.append r₁ r₂) (stackZ z₁ z₂) (sideR r₁ r₂)
      (sideZ z₁ z₂) := by
  have hA := isConfLoop_stack h₁ h₂
  have hB := isConfLoop_side h₁ h₂
  have hout : StrictMonoOn (fun t : ℝ => 2 * t + 1) univ := fun x _ y _ h => by
    show 2 * x + 1 < 2 * y + 1
    linarith
  have hin : StrictMonoOn (fun t : ℝ => t / (t + 2)) (Ioi 0) := fun x hx y _ h =>
    inner_lt_inner hx h
  have hud : ∀ s t : ℝ, Height.down t < Height.up s :=
    fun s t => (Height.down_neg t).trans (Height.up_pos s)
  -- the radii
  have step₁ : ConfHomotopic (sideEquiv σ₁ σ₂) (Fin.append r₁ r₂) (stackZ z₁ z₂) (sideR r₁ r₂)
      (stackZ z₁ z₂) := by
    refine ConfHomotopic.of_pattern hA hB.contDiff_r hA.contDiff_z hB.pos hB.shift_r hA.shift_z
      fun θ k l => ?_
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      refine Fin.addCases (fun a' => ?_) (fun c' => ?_) l <;> intro hkl <;>
      simp only [stackZ, sideR, Fin.append_left, Fin.append_right]
    · rcases eq_or_ne (r₁ a θ) (r₁ a' θ) with hr | hr
      · refine Or.inr (mul_self_pos.2 (sub_ne_zero.2 fun hz => hkl ?_))
        rw [h₁.inj θ a a' hr (Height.injective_up hz)]
      · exact Or.inl (mul_pos_of_strictMonoOn hout (mem_univ _) (mem_univ _) hr)
    · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 (hud _ _).ne'))
    · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 (hud _ _).ne))
    · rcases eq_or_ne (r₂ c θ) (r₂ c' θ) with hr | hr
      · refine Or.inr (mul_self_pos.2 (sub_ne_zero.2 fun hz => hkl ?_))
        rw [h₂.inj θ c c' hr (Height.injective_down hz)]
      · exact Or.inl (mul_pos_of_strictMonoOn hin (h₂.pos _ _) (h₂.pos _ _) hr)
  -- the heights
  refine step₁.trans (ConfHomotopic.of_pattern step₁.isConfLoop_right hB.contDiff_r hB.contDiff_z
    hB.pos hB.shift_r hB.shift_z fun θ k l hkl => ?_)
  rcases eq_or_ne (sideR r₁ r₂ k θ) (sideR r₁ r₂ l θ) with hr | hr
  · right
    revert hkl hr
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      refine Fin.addCases (fun a' => ?_) (fun c' => ?_) l <;> intro hkl hr <;>
      simp only [stackZ, sideZ, Fin.append_left, Fin.append_right]
    · rw [mul_comm]
      exact mul_pos_of_strictMonoOn (Height.strictMono_up.strictMonoOn _) (mem_univ _)
        (mem_univ _) fun hz => hkl (hB.inj θ _ _ hr (by simpa [sideZ] using hz))
    · exact absurd hr.symm (side_radius_lt h₁ h₂ a c' θ).ne
    · exact absurd hr (side_radius_lt h₁ h₂ a' c θ).ne
    · rw [mul_comm]
      exact mul_pos_of_strictMonoOn (Height.strictMono_down.strictMonoOn _) (mem_univ _)
        (mem_univ _) fun hz => hkl (hB.inj θ _ _ hr (by simpa [sideZ] using hz))
  · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 hr))

variable {R : Type*} [CommRing R] (a z δ : R)

/-- **The product of two closed braids is the closed braid of the two words side by side**, the
first on the first strands. -/
theorem closure_juxtapose (u : List (Fin (m - 1) × Bool)) (v : List (Fin (n - 1) × Bool)) :
    FramedAnnulus.closure a z δ (u.map (shiftLetter 0 (show 0 + m ≤ m + n by omega)) ++
        v.map (shiftLetter m (le_refl (m + n)))) =
      FramedAnnulus.closure a z δ u * FramedAnnulus.closure a z δ v := by
  have hπ := Real.pi_pos
  obtain ⟨r₁, z₁, h₁, -, hr₁, hj₁, hi₁⟩ :=
    exists_delayed_loop mem_interior_region_of u le_rfl hπ (by linarith)
  obtain ⟨r₂, z₂, h₂, -, hr₂, hi₂, hj₂⟩ :=
    exists_delayed_loop mem_interior_region_of v hπ.le
      (show Real.pi < 2 * Real.pi by linarith) le_rfl
  obtain ⟨ε₁, hε₁⟩ := LoopBands.exists_width h₁
  obtain ⟨ε₂, hε₂⟩ := LoopBands.exists_width h₂
  set ε := min ε₁ ε₂ with hε
  have hpos : 0 < ε := lt_min hε₁.1 hε₂.1
  have w₁ := hε₁.mono hpos (min_le_left _ _)
  have w₂ := hε₂.mono hpos (min_le_right _ _)
  have hid : sideEquiv (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) = Equiv.refl (Fin (m + n)) := by
    ext k : 1
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      simp [sideEquiv_castAdd, sideEquiv_natAdd]
  have hread : ReadsOn (sideR r₁ r₂) (sideZ z₁ z₂)
      (u.map (shiftLetter 0 (show 0 + m ≤ m + n by omega)) ++
        v.map (shiftLetter m (le_refl (m + n)))) (Equiv.refl _) 0 (2 * Real.pi) := by
    rw [← hid]
    refine ReadsOn.append (readsOn_side_left h₁ h₂ hr₁ hi₂) ?_
    rw [slotsAfter_side]
    exact readsOn_side_right h₁ h₂ hr₂ hi₁
  have hw : LoopBands.IsWidth (Fin.append r₁ r₂) (stackZ z₁ z₂) ε := by
    refine ⟨hpos, fun θ k l => ?_⟩
    refine Fin.addCases (fun a => ?_) (fun c => ?_) k <;>
      refine Fin.addCases (fun a' => ?_) (fun c' => ?_) l <;> intro hz hr <;>
      simp only [stackZ, Fin.append_left, Fin.append_right] at hz hr
    · rw [w₁.2 θ a a' (Height.injective_up hz) hr]
    · exact absurd hz (Height.up_ne_down _ _)
    · exact absurd hz.symm (Height.up_ne_down _ _)
    · rw [w₂.2 θ c c' (Height.injective_down hz) hr]
  have hb₁ := existsUnique_sameCycle_cycleMin (strandPerm u)
  have hb₂ := existsUnique_sameCycle_cycleMin (strandPerm v)
  rw [closure_eq_mk_band a z δ h₁ (ConfHomotopic.refl h₁) (ι := Equiv.refl _)
      (ReadsOn.extend_right hr₁ (by linarith) hi₁) w₁ hb₁,
    closure_eq_mk_band a z δ h₂ (ConfHomotopic.refl h₂) (ι := Equiv.refl _)
      (ReadsOn.extend_left hπ.le hi₂ hr₂) w₂ hb₂,
    closure_eq_mk_band a z δ (isConfLoop_stack h₁ h₂) (confHomotopic_stack h₁ h₂) hread hw
      (existsUnique_sameCycle_side hb₁ hb₂)]
  refine Eq.trans ?_ (FramedSkeinAlgebra.mul_mk _ a z δ _ _ _ _).symm
  refine FramedSkein.mk_congr _ a z δ
    (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun c => ?_)
  funext p
  induction c using Fin.addCases <;>
    simp [LoopBands.band, LoopBands.angle, stackZ, period_castAdd, period_natAdd]

end SkeinStructure.AnnulusClosure
