import Canon.Models.TangleStacking.StackingBandEnds
import Canon.Models.TangleStacking.StackingData

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w} {T₁ T₂ : RibbonTangle Lab} {h : T₁.target = T₂.source}

/-- The inverse of a ramp is monotone. -/
theorem monotone_ramp_symm {α β w : ℝ} (hp : RampParams α β w) :
    Monotone (rampHomeomorph hp).symm := by
  intro a b hab
  by_contra hlt
  push Not at hlt
  have := (strictMono_ramp hp) hlt
  rw [← rampHomeomorph_apply hp, ← rampHomeomorph_apply hp, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply] at this
  linarith

/-- A monotone path in the square of the `j`-th piece of a composite band is a monotone path of
the composite band, with the values of the squeezed piece. -/
theorem stackBand_piece_path (i : Fin (stackBands T₁ T₂ h)) {j : ℕ}
    (hj : j < bandLen T₁ T₂ h i) (t : C(I, I)) (ht : Monotone t) :
    ∃ τ : C(I, I), Monotone τ ∧ ∀ u s : I, stackBandMap T₁ T₂ h i ((τ u : ℝ), (s : ℝ)) =
      pieceVal T₁ T₂ (bandChain T₁ T₂ h i j) (t u) s := by
  set L := bandLen T₁ T₂ h i
  have hL : (0 : ℝ) < L := by exact_mod_cast bandLen_pos h i
  have hjL : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  have hp := rampParams_chain (bandLen_pos h i) j stackWidth_pos
    (stackWidth_le (T₁ := T₁) (T₂ := T₂))
  set ψ := (rampHomeomorph hp).symm
  have hψI : ∀ u : I, ψ (t u) ∈ Icc (0 : ℝ) 1 := fun u => ramp_symm_mem_I hp (t u).2
  have hτI : ∀ u : I, (j + ψ (t u)) / L ∈ Icc (0 : ℝ) 1 := fun u => by
    have := hψI u
    constructor
    · exact div_nonneg (by linarith [this.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hL.le
    · rw [div_le_one hL]
      linarith [this.2]
  let τ : C(I, I) := ⟨fun u => ⟨(j + ψ (t u)) / L, hτI u⟩,
    ((continuous_const.add (ψ.continuous.comp (continuous_subtype_val.comp t.continuous))).div_const
      _).subtype_mk _⟩
  refine ⟨τ, fun a b hab => ?_, fun u s => ?_⟩
  · show (j + ψ (t a)) / L ≤ (j + ψ (t b)) / L
    have := monotone_ramp_symm hp (show ((t a : I) : ℝ) ≤ t b from ht hab)
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  · have hLτ : (L : ℝ) * ((j + ψ (t u)) / L) = j + ψ (t u) := by field_simp
    have h1 : (j : ℝ) ≤ L * (τ u : ℝ) := by
      show (j : ℝ) ≤ L * ((j + ψ (t u)) / L)
      rw [hLτ]
      linarith [(hψI u).1]
    have h2 : (L : ℝ) * (τ u : ℝ) ≤ j + 1 := by
      show (L : ℝ) * ((j + ψ (t u)) / L) ≤ j + 1
      rw [hLτ]
      linarith [(hψI u).2]
    unfold stackBandMap
    rw [chainMap_coe (bandLen_pos h i) (bandChain_next h i) stackWidth_pos stackWidth_le
      stackWidth_le_eps' hj h1 h2 s]
    congr 1
    apply Subtype.ext
    show ramp (slopeIn L j) (slopeOut L j) (stackWidth T₁ T₂) (L * ((j + ψ (t u)) / L) - j) = t u
    rw [hLτ, add_sub_cancel_left, ← rampHomeomorph_apply hp, Homeomorph.apply_symm_apply]

end TangleStacking
