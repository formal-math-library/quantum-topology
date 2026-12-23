/-
The function of a middle surface, with its normal forms at the zeros.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.NodeFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ReversedRegluing

/-!
# Heights

A flow with one source and one sink increases a function that has the middle surface as a level and
is quadratic near the zeros. The reversed flow has such a function, too.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsHeight m f`: such a function.
* `SeibergWitten.HeegaardPlug.exists_isHeight`: it exists.
* `SeibergWitten.HeegaardPlug.IsHeight.strictMono`: it increases along the flow.
* `SeibergWitten.HeegaardPlug.IsHeight.reverse`: reversal of the flow.
-/

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {N : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow N}

/-- A function which increases along the flow, has the middle surface as a level and is quadratic
near the zeros, in charts in which the field is linear. -/
structure IsHeight (m : H.MiddleSurface) (f : N.carrier → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  pos (x : N.carrier) (hx : H.field x ≠ 0) :
    0 < Canon.differential (𝓡 3) 𝓘(ℝ, ℝ) f x (H.field x)
  apply_collar (p : m.surface.carrier) : f (m.collar (p, 0)) = 3 / 2
  apply_zero (i : ℕ) (q : N.carrier) (hq : q ∈ H.zeros i) : f q = i
  exists_chart (i : ℕ) (q : N.carrier) (hq : q ∈ H.zeros i) :
    ∃ χ, Canon.IsLinearChart H.field q i χ ∧ Canon.IsMorseChart f q i χ

/-- A middle surface has such a function. -/
theorem exists_isHeight (m : H.MiddleSurface) : ∃ f, IsHeight m f := by
  obtain ⟨f, h1, h2, h3, -, -, h4⟩ := FloerAnalysis.SpinClass.exists_function_cut_isMorseChart m
  exact ⟨f, h1, h2, h3, fun i q hq => (h4 i q hq).1, fun i q hq => (h4 i q hq).2⟩

variable {m : H.MiddleSurface} {f : N.carrier → ℝ}

/-- The derivative along the flow. -/
theorem IsHeight.hasDerivAt (hf : IsHeight m f) (x : N.carrier) (t : ℝ) :
    HasDerivAt (fun s => f (H.flow s x))
      (Canon.differential (𝓡 3) 𝓘(ℝ, ℝ) f (H.flow t x) (H.field (H.flow t x))) t :=
  H.isFlow.hasDerivAt_comp (hf.contMDiff.mdifferentiable (by simp)) x t

/-- The derivative along the flow is positive off the zeros. -/
theorem IsHeight.deriv_pos (hf : IsHeight m f) {x : N.carrier} (hx : H.field x ≠ 0) (t : ℝ) :
    0 < Canon.differential (𝓡 3) 𝓘(ℝ, ℝ) f (H.flow t x) (H.field (H.flow t x)) :=
  hf.pos _ fun h => hx <| by
    have := H.isFlow.eq_self_of_field_eq_zero H.contMDiff_field h (-t)
    rw [H.isFlow.neg_apply] at this
    rwa [this]

/-- A height increases along the flow. -/
theorem IsHeight.strictMono (hf : IsHeight m f) {x : N.carrier} (hx : H.field x ≠ 0) :
    StrictMono fun t => f (H.flow t x) :=
  strictMono_of_hasDerivAt_pos (hf.hasDerivAt x) (hf.deriv_pos hx)

/-- The height at the end of a line. -/
theorem IsHeight.lt_of_tendsto_atTop (hf : IsHeight m f) {x q : N.carrier} (hx : H.field x ≠ 0)
    (hq : Tendsto (fun t => H.flow t x) atTop (𝓝 q)) : f x < f q := by
  have h := (hf.strictMono hx).monotone.ge_of_tendsto
    ((hf.contMDiff.continuous.tendsto q).comp hq) 1
  have h1 := hf.strictMono hx zero_lt_one
  simp only [H.isFlow.map_zero] at h1
  exact h1.trans_le h

/-- The height at the beginning of a line. -/
theorem IsHeight.lt_of_tendsto_atBot (hf : IsHeight m f) {x q : N.carrier} (hx : H.field x ≠ 0)
    (hq : Tendsto (fun t => H.flow t x) atBot (𝓝 q)) : f q < f x := by
  have h := (hf.strictMono hx).monotone.le_of_tendsto
    ((hf.contMDiff.continuous.tendsto q).comp hq) (-1)
  have h1 := hf.strictMono hx (show (-1 : ℝ) < 0 by norm_num)
  simp only [H.isFlow.map_zero] at h1
  exact h.trans_lt h1

/-- Reversal of the flow. -/
theorem IsHeight.reverse (hf : IsHeight m f) : IsHeight m.reverse fun x => 3 - f x where
  contMDiff := contMDiff_const.sub hf.contMDiff
  pos x hx := by
    have hd : Canon.differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => 3 - f x) x =
        -Canon.differential (𝓡 3) 𝓘(ℝ, ℝ) f x := by
      have h := (hf.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
      have h' := (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (3 : ℝ) x).sub h
      refine h'.mfderiv.trans ?_
      exact zero_sub _
    have h := hf.pos x fun h => hx (by change -H.field x = 0; rw [h, neg_zero])
    change 0 < Canon.differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => 3 - f x) x (-H.field x)
    rw [hd, map_neg, neg_apply, neg_neg]
    exact h
  apply_collar p := by
    have h : 3 - f (m.collar (p, -0)) = 3 / 2 := by
      rw [neg_zero]
      linarith [hf.apply_collar p]
    exact h
  apply_zero i q hq := by
    have hi := H.reverse.le_three_of_mem_zeros hq
    change q ∈ H.toLinearZeroFlow.reverse.zeros i at hq
    rw [H.toLinearZeroFlow.reverse_zeros hi] at hq
    rw [hf.apply_zero _ q hq, Nat.cast_sub hi]
    norm_num
  exists_chart i q hq := by
    have hi := H.reverse.le_three_of_mem_zeros hq
    change q ∈ H.toLinearZeroFlow.reverse.zeros i at hq
    rw [H.toLinearZeroFlow.reverse_zeros hi] at hq
    obtain ⟨χ, hχ, -, -, -, hv⟩ := hf.exists_chart _ q hq
    have hat := Canon.transHomeomorph_revCoords_mem_maximalAtlas hχ.mem_atlas
    have h0 : χ.transHomeomorph (Canon.revCoords 3).toHomeomorph q = 0 := by simp [hχ.map_center]
    refine ⟨χ.transHomeomorph (Canon.revCoords 3).toHomeomorph,
      ⟨hat, hχ.mem_source, h0, fun x hx l => ?_⟩, hat, hχ.mem_source, h0, fun x hx => ?_⟩
    · have h := Canon.differential_revCoords_neg hχ.mem_atlas hχ.differential_apply hx l
      rw [Nat.sub_sub_self hi] at h
      exact h
    · change 3 - f x = 3 - f q + _
      rw [hv x hx, ← sub_sub, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h := Canon.morseSign_sub (3 - i) l
      rw [Nat.sub_sub_self hi] at h
      simp [Canon.revCoords_apply, h]

end SeibergWitten.HeegaardPlug
