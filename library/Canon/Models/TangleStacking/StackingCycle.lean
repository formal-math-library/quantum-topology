import Canon.Models.TangleStacking.StackingData

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

variable (h) in
/-- The `n`-th piece of the cycle through `q`, `n ∈ ℤ`. -/
def cyclePiece (q : CyclePoint (stackNext T₁ T₂ h)) (n : ℤ) : StackPiece T₁ T₂ :=
  ((stackCycle T₁ T₂ h ^ n) q).1

/-- Consecutive pieces of a cycle are joined by `stackNext`. -/
theorem cyclePiece_next (q : CyclePoint (stackNext T₁ T₂ h)) (n : ℤ) :
    stackNext T₁ T₂ h (cyclePiece h q n) = some (cyclePiece h q (n + 1)) := by
  unfold cyclePiece
  rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  exact next_cyclePerm partialInj_stackNext _

/-- The pieces of a cycle repeat with period its length. -/
theorem cyclePiece_add_len (q : CyclePoint (stackNext T₁ T₂ h)) (n : ℤ) :
    cyclePiece h q (n + cycleLen partialInj_stackNext q) = cyclePiece h q n := by
  unfold cyclePiece
  have hL : (stackCycle T₁ T₂ h ^ (cycleLen partialInj_stackNext q : ℤ)) q = q := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact cyclePerm_iterate_cycleLen partialInj_stackNext q
  rw [zpow_add, Equiv.Perm.mul_apply, hL]

/-- The `n`-th piece of a cycle for `n ∈ ℕ` is the `n`-th iterate. -/
theorem cyclePiece_natCast (q : CyclePoint (stackNext T₁ T₂ h)) (n : ℕ) :
    cyclePiece h q n = ((stackCycle T₁ T₂ h)^[n] q).1 := by
  unfold cyclePiece
  rw [zpow_natCast, Equiv.Perm.coe_pow]

variable (T₁ T₂ h) in
/-- The `n`-th piece of a cycle, laid on `[n, n + 1]`. -/
def cycleSeg (q : CyclePoint (stackNext T₁ T₂ h)) (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  pieceMap T₁ T₂ (cyclePiece h q n) (p.1 - n, p.2)

variable (T₁ T₂ h) in
/-- The glued map of a cycle: the `⌊x⌋`-th piece at `x`. -/
def cycleGlue (q : CyclePoint (stackNext T₁ T₂ h)) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cycleSeg T₁ T₂ h q ⌊p.1⌋ p

/-- Consecutive pieces of a cycle agree around their joint. -/
theorem cycleSeg_seam (q : CyclePoint (stackNext T₁ T₂ h)) (n : ℤ) {p : ℝ × ℝ}
    (hp : |p.1 - (n + 1)| < stackWidth T₁ T₂) :
    cycleSeg T₁ T₂ h q (n + 1) p = cycleSeg T₁ T₂ h q n p := by
  have h1 := (abs_lt.1 hp).1
  have h2 := (abs_lt.1 hp).2
  unfold cycleSeg
  have := pieceMap_seam (cyclePiece_next q n) (x := p.1 - (n + 1)) p.2
    (by linarith [stackWidth_le_eps' (T₁ := T₁) (T₂ := T₂) (cyclePiece h q n)])
    (by linarith [stackWidth_le_eps' (T₁ := T₁) (T₂ := T₂) (cyclePiece h q (n + 1))])
  rw [show (1 : ℝ) + (p.1 - (n + 1)) = p.1 - n by ring] at this
  push_cast
  exact this.symm

/-- The glued map of a cycle is the `m`-th piece on the open strip `m - w < x < m + 1 + w`. -/
theorem cycleGlue_eq (q : CyclePoint (stackNext T₁ T₂ h)) (m : ℤ) {p : ℝ × ℝ}
    (h1 : (m : ℝ) - stackWidth T₁ T₂ < p.1) (h2 : p.1 < m + 1 + stackWidth T₁ T₂) :
    cycleGlue T₁ T₂ h q p = cycleSeg T₁ T₂ h q m p := by
  have hw := stackWidth_le (T₁ := T₁) (T₂ := T₂)
  have hw0 := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
  unfold cycleGlue
  rcases lt_or_ge p.1 m with hlt | hge
  ·
    have hf : ⌊p.1⌋ = m - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hf]
    have := cycleSeg_seam q (m - 1) (p := p) (by
      rw [abs_lt]
      push_cast
      constructor <;> linarith)
    rw [show m - 1 + 1 = m by ring] at this
    exact this.symm
  · rcases lt_or_ge p.1 (m + 1) with hlt' | hge'
    · have hf : ⌊p.1⌋ = m := by
        rw [Int.floor_eq_iff]
        exact ⟨hge, hlt'⟩
      rw [hf]
    ·
      have hf : ⌊p.1⌋ = m + 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hf]
      exact cycleSeg_seam q m (p := p) (by
        rw [abs_lt]
        constructor <;> linarith)

/-- Each piece of a cycle is smooth. -/
theorem contDiff_cycleSeg (q : CyclePoint (stackNext T₁ T₂ h)) (n : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cycleSeg T₁ T₂ h q n) :=
  (contDiff_pieceMap _).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)

/-- The glued map of a cycle is smooth. -/
theorem contDiff_cycleGlue (q : CyclePoint (stackNext T₁ T₂ h)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cycleGlue T₁ T₂ h q) := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  have hw0 := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
  set m := ⌊p₀.1⌋
  have hopen : IsOpen {p : ℝ × ℝ | (m : ℝ) - stackWidth T₁ T₂ < p.1 ∧
      p.1 < m + 1 + stackWidth T₁ T₂} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hmem : p₀ ∈ {p : ℝ × ℝ | (m : ℝ) - stackWidth T₁ T₂ < p.1 ∧
      p.1 < m + 1 + stackWidth T₁ T₂} :=
    ⟨by linarith [Int.floor_le p₀.1], by linarith [Int.lt_floor_add_one p₀.1]⟩
  have hev : cycleGlue T₁ T₂ h q =ᶠ[𝓝 p₀] cycleSeg T₁ T₂ h q m :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) fun p hp => cycleGlue_eq q m hp.1 hp.2
  exact ((contDiff_cycleSeg q m).contDiffAt).congr_of_eventuallyEq hev

/-- The glued map of a cycle is periodic with period its length. -/
theorem cycleGlue_add_len (q : CyclePoint (stackNext T₁ T₂ h)) (x s : ℝ) :
    cycleGlue T₁ T₂ h q (x + cycleLen partialInj_stackNext q, s) =
      cycleGlue T₁ T₂ h q (x, s) := by
  unfold cycleGlue cycleSeg
  simp only
  rw [show x + (cycleLen partialInj_stackNext q : ℝ) =
      x + ((cycleLen partialInj_stackNext q : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast,
    cyclePiece_add_len]
  congr 2
  push_cast
  ring

/-- The glued map of a cycle has injective differential on the closed annulus. -/
theorem injective_fderiv_cycleGlue (q : CyclePoint (stackNext T₁ T₂ h)) (x : ℝ) (s : I) :
    Function.Injective (fderiv ℝ (cycleGlue T₁ T₂ h q) (x, (s : ℝ))) := by
  have hw0 := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
  set m := ⌊x⌋
  have hopen : IsOpen {p : ℝ × ℝ | (m : ℝ) - stackWidth T₁ T₂ < p.1 ∧
      p.1 < m + 1 + stackWidth T₁ T₂} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hev : cycleGlue T₁ T₂ h q =ᶠ[𝓝 (x, (s : ℝ))] cycleSeg T₁ T₂ h q m :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨by simp only; linarith [Int.floor_le x],
      by simp only; linarith [Int.lt_floor_add_one x]⟩) fun p hp => cycleGlue_eq q m hp.1 hp.2
  rw [hev.fderiv_eq]
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - m, p.2)
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => (p.1 + m, p.2) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hseg : cycleSeg T₁ T₂ h q m = pieceMap T₁ T₂ (cyclePiece h q m) ∘ φ := rfl
  have hmem : x - m ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  rw [hseg, fderiv_comp _ ((differentiable_of_top (contDiff_pieceMap _)) _)
    ((differentiable_of_top hφ) _), ContinuousLinearMap.coe_comp]
  exact (injective_fderiv_pieceMap (cyclePiece h q m) ⟨x - m, hmem⟩ s).comp
    (injective_fderiv_of_leftInverse ((differentiable_of_top hφ) _)
      ((differentiable_of_top hψ) _) fun p => by simp [φ])

/-- On `[j, j + 1]` the glued map of a cycle is the `j`-th band of the cycle, squeezed. -/
theorem cycleGlue_coe (q : CyclePoint (stackNext T₁ T₂ h)) (j : ℕ) {x : ℝ} (h1 : (j : ℝ) ≤ x)
    (h2 : x ≤ j + 1) (s : I) :
    cycleGlue T₁ T₂ h q (x, (s : ℝ)) =
      pieceVal T₁ T₂ ((stackCycle T₁ T₂ h)^[j] q).1 ⟨x - j, by constructor <;> linarith⟩ s := by
  have hw0 := stackWidth_pos (T₁ := T₁) (T₂ := T₂)
  rw [cycleGlue_eq q j (p := (x, (s : ℝ))) (by dsimp only; rw [Int.cast_natCast]; linarith)
    (by dsimp only; rw [Int.cast_natCast]; linarith), ← cyclePiece_natCast]
  unfold cycleSeg
  push_cast
  exact pieceMap_coe _ ⟨x - j, _⟩ s

/-- The glued map of a cycle of bands, read in the angle: smooth, `2π`-periodic, with injective
differential on the closed annulus, and equal to the `j`-th squeezed band of the cycle on the
`j`-th arc. -/
theorem exists_cycleMap (q : CyclePoint (stackNext T₁ T₂ h)) :
    ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ θ s, g (θ + 2 * Real.pi, s) = g (θ, s)) ∧
      (∀ (θ : ℝ) (s : I), Function.Injective (fderiv ℝ g (θ, (s : ℝ)))) ∧
      ∀ j < cycleLen partialInj_stackNext q, ∀ θ : ℝ,
        (j : ℝ) ≤ cycleLen partialInj_stackNext q * (θ / (2 * Real.pi)) →
        cycleLen partialInj_stackNext q * (θ / (2 * Real.pi)) ≤ j + 1 → ∀ s : I,
        ∃ u : I, g (θ, s) = pieceVal T₁ T₂ ((stackCycle T₁ T₂ h)^[j] q).1 u s := by
  set L : ℝ := (cycleLen partialInj_stackNext q : ℝ) with hLdef
  have hL : 0 < L := by rw [hLdef]; exact_mod_cast cycleLen_pos partialInj_stackNext q
  have hπ : 0 < 2 * Real.pi := by positivity
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => (L * (p.1 / (2 * Real.pi)), p.2)
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
    (contDiff_const.mul (contDiff_fst.div_const _)).prodMk contDiff_snd
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => (2 * Real.pi * p.1 / L, p.2) :=
    ((contDiff_const.mul contDiff_fst).div_const _).prodMk contDiff_snd
  refine ⟨cycleGlue T₁ T₂ h q ∘ φ, (contDiff_cycleGlue q).comp hφ, fun θ s => ?_,
    fun θ s => ?_, fun j hj θ h1 h2 s => ⟨_, cycleGlue_coe q j h1 h2 s⟩⟩
  · simp only [Function.comp, φ]
    rw [← cycleGlue_add_len q (L * (θ / (2 * Real.pi))) s]
    congr 2
    field_simp
    rw [← hLdef]
    ring
  · rw [fderiv_comp _ ((differentiable_of_top (contDiff_cycleGlue q)) _)
      ((differentiable_of_top hφ) _), ContinuousLinearMap.coe_comp]
    exact (injective_fderiv_cycleGlue q _ s).comp
      (injective_fderiv_of_leftInverse ((differentiable_of_top hφ) _)
        ((differentiable_of_top hψ) _) fun p => by
          simp only [φ]
          ext
          · field_simp
          · rfl)

end TangleStacking
