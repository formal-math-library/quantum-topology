/-
Operations on functions with the bounds of the scaling.
-/
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Window

/-!
# The bounds of the scaling

The functions with the bounds `∂^l f = O(y^(s - |l|))` on the compact subsets of an open set are
closed under sums, linear maps and multiplication by functions smooth up to `y = 0`, and the
inverse of the height is one of weight `-1`.

## Main results

* `KapustinWitten.StatementNotions.IsScaled.smul`: multiplication by a smooth function.
* `KapustinWitten.StatementNotions.isScaled_inv_height`: the inverse of the height.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {Ω O : Set Coord} {s : ℝ} {f g : Coord → F}

/-- The last entry of a list of partial derivatives acts first. -/
theorem partialDeriv_append_singleton (l : List (Fin 4)) (μ : Fin 4) (f : Coord → F) :
    partialDeriv (l ++ [μ]) f = partialDeriv l fun z => fderiv ℝ f z (Pi.single μ 1) := by
  induction l with
  | nil => rfl
  | cons ν l ih => simp only [List.cons_append, partialDeriv, ih]

/-- Partial derivatives see only the values on an open set. -/
theorem partialDeriv_congr (hO : IsOpen O) (h : EqOn f g O) (l : List (Fin 4)) :
    EqOn (partialDeriv l f) (partialDeriv l g) O := by
  induction l with
  | nil => exact h
  | cons μ l ih =>
    intro z hz
    simp only [partialDeriv, (ih.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq]

/-- The partial derivatives of a smooth function are smooth. -/
theorem contDiffOn_partialDeriv (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (l : List (Fin 4)) :
    ContDiffOn ℝ ∞ (partialDeriv l f) O := by
  induction l with
  | nil => exact hf
  | cons μ l ih => exact (ih.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const

/-- Partial derivatives commute with linear maps. -/
theorem partialDeriv_clm (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (L : F →L[ℝ] E)
    (l : List (Fin 4)) :
    EqOn (partialDeriv l fun z => L (f z)) (fun z => L (partialDeriv l f z)) O := by
  induction l with
  | nil => exact fun z _ => rfl
  | cons μ l ih =>
    intro z hz
    simp only [partialDeriv, (ih.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq]
    exact congrArg (fun T : Coord →L[ℝ] E => T (Pi.single μ 1)) (L.hasFDerivAt.comp z
      (((contDiffOn_partialDeriv hO hf l).contDiffAt (hO.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt).fderiv

/-- Partial derivatives are additive. -/
theorem partialDeriv_add (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (l : List (Fin 4)) :
    EqOn (partialDeriv l fun z => f z + g z) (fun z => partialDeriv l f z + partialDeriv l g z)
      O := by
  induction l with
  | nil => exact fun z _ => rfl
  | cons μ l ih =>
    intro z hz
    simp only [partialDeriv, (ih.eventuallyEq_of_mem (hO.mem_nhds hz)).fderiv_eq]
    rw [fderiv_fun_add
      (((contDiffOn_partialDeriv hO hf l).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      (((contDiffOn_partialDeriv hO hg l).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)),
      add_apply]

/-- A higher weight is a lower one by one step on compact sets. -/
theorem exists_le_rpow_sub_one {K : Set Coord} (hK : IsCompact K) {a C : ℝ} {v : Coord → ℝ}
    (h : ∀ z ∈ K ∩ upperPart, v z ≤ C * z 3 ^ a) :
    ∃ C', ∀ z ∈ K ∩ upperPart, v z ≤ C' * z 3 ^ (a - 1) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_apply (3 : Fin 4)).continuousOn
  refine ⟨|C| * |B|, fun z hz => (h z hz).trans ?_⟩
  have hy : 0 < z 3 := hz.2
  rw [show z 3 ^ a = z 3 * z 3 ^ (a - 1) by
    rw [Real.rpow_sub_one hy.ne', mul_div_cancel₀ _ hy.ne'], mul_assoc |C|]
  exact mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_right
    (((le_abs_self _).trans (hB z hz.1)).trans (le_abs_self _)) (Real.rpow_nonneg hy.le _))
    (by positivity) (abs_nonneg _)

namespace IsScaled

/-- The bounds pass to a function with the same values. -/
theorem congr (hΩ : IsOpen Ω) (hf : IsScaled s Ω f) (h : EqOn g f (Ω ∩ upperPart)) :
    IsScaled s Ω g := by
  refine ⟨hf.1.congr h, fun l K hK hKΩ => (hf.2 l K hK hKΩ).imp fun C hC z hz => ?_⟩
  rw [partialDeriv_congr (hΩ.inter isOpen_upperPart) h l ⟨hKΩ hz.1, hz.2⟩]
  exact hC z hz

/-- A linear image keeps the bounds. -/
theorem clm (hΩ : IsOpen Ω) (hf : IsScaled s Ω f) (L : F →L[ℝ] E) :
    IsScaled s Ω fun z => L (f z) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun l K hK hKΩ => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 l K hK hKΩ
  refine ⟨‖L‖ * C, fun z hz => ?_⟩
  rw [partialDeriv_clm (hΩ.inter isOpen_upperPart) hf.1 L l ⟨hKΩ hz.1, hz.2⟩, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _))

/-- A sum keeps the bounds. -/
theorem add (hΩ : IsOpen Ω) (hf : IsScaled s Ω f) (hg : IsScaled s Ω g) :
    IsScaled s Ω fun z => f z + g z := by
  refine ⟨hf.1.add hg.1, fun l K hK hKΩ => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 l K hK hKΩ
  obtain ⟨C', hC'⟩ := hg.2 l K hK hKΩ
  refine ⟨C + C', fun z hz => ?_⟩
  rw [partialDeriv_add (hΩ.inter isOpen_upperPart) hf.1 hg.1 l ⟨hKΩ hz.1, hz.2⟩, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC z hz) (hC' z hz))

/-- Zero has the bounds. -/
theorem zero (hΩ : IsOpen Ω) (s : ℝ) : IsScaled s Ω fun _ => (0 : F) := by
  refine ⟨contDiffOn_const, fun l K _ hKΩ => ⟨0, fun z hz => ?_⟩⟩
  have h := partialDeriv_clm (E := F) (hΩ.inter isOpen_upperPart) (f := fun _ => (0 : F))
    contDiffOn_const 0 l (⟨hKΩ hz.1, hz.2⟩ : z ∈ Ω ∩ upperPart)
  simp only [zero_apply] at h
  simp [h]

/-- A finite sum keeps the bounds. -/
theorem sum (hΩ : IsOpen Ω) {ι : Type*} (S : Finset ι) {u : ι → Coord → F}
    (hu : ∀ i ∈ S, IsScaled s Ω (u i)) : IsScaled s Ω fun z => ∑ i ∈ S, u i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (F := F) hΩ s
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add hΩ
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

/-- **A factor smooth up to the boundary keeps the bounds.** -/
theorem smul (hΩ : IsOpen Ω) {c : Coord → ℝ} (hc : ContDiffOn ℝ ∞ c Ω) (hf : IsScaled s Ω f) :
    IsScaled s Ω fun z => c z • f z := by
  refine ⟨(hc.mono inter_subset_left).smul hf.1, fun l => ?_⟩
  have hO : IsOpen (Ω ∩ upperPart) := hΩ.inter isOpen_upperPart
  induction l using List.reverseRecOn generalizing c f s with
  | nil =>
    intro K hK hKΩ
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.continuousOn.mono hKΩ)
    obtain ⟨C, hC⟩ := hf.2 [] K hK hKΩ
    refine ⟨|B| * C, fun z hz => ?_⟩
    rw [mul_assoc]
    exact (norm_smul_le _ _).trans (mul_le_mul ((hB z hz.1).trans (le_abs_self _)) (hC z hz)
      (norm_nonneg _) (abs_nonneg _))
  | append_singleton l μ ih =>
    intro K hK hKΩ
    set c' : Coord → ℝ := fun z => fderiv ℝ c z (Pi.single μ 1)
    set f' : Coord → F := fun z => fderiv ℝ f z (Pi.single μ 1)
    have hc' : ContDiffOn ℝ ∞ c' Ω :=
      (hc.fderiv_of_isOpen hΩ le_rfl).clm_apply contDiffOn_const
    have hf' : IsScaled (s - 1) Ω f' := by
      refine ⟨(hf.1.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const, fun l K hK hKΩ =>
        (hf.2 (l ++ [μ]) K hK hKΩ).imp fun C hC z hz => ?_⟩
      rw [← partialDeriv_append_singleton, show s - 1 - (l.length : ℝ) =
        s - ((l ++ [μ]).length : ℝ) by simp; ring]
      exact hC z hz
    obtain ⟨C₁, hC₁⟩ := ih hc' hf K hK hKΩ
    obtain ⟨C₂, hC₂⟩ := exists_le_rpow_sub_one hK hC₁
    obtain ⟨C₃, hC₃⟩ := ih hc hf' K hK hKΩ
    refine ⟨C₂ + C₃, fun z hz => ?_⟩
    have he : EqOn (fun z => fderiv ℝ (fun w => c w • f w) z (Pi.single μ 1))
        (fun z => c' z • f z + c z • f' z) (Ω ∩ upperPart) := fun y hy => by
      show fderiv ℝ (fun w => c w • f w) y _ = _
      rw [fderiv_fun_smul ((hc.contDiffAt (hΩ.mem_nhds hy.1)).differentiableAt (by simp))
        ((hf.1.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp))]
      simp [c', f', add_comm]
    have hzO : z ∈ Ω ∩ upperPart := ⟨hKΩ hz.1, hz.2⟩
    rw [partialDeriv_append_singleton, partialDeriv_congr hO he l hzO,
      partialDeriv_add hO (f := fun z => c' z • f z) (g := fun z => c z • f' z)
        ((hc'.mono inter_subset_left).smul hf.1)
        ((hc.mono inter_subset_left).smul hf'.1) l hzO, add_mul,
      show s - (((l ++ [μ]).length : ℕ) : ℝ) = s - l.length - 1 by simp; ring]
    refine (norm_add_le _ _).trans (add_le_add (hC₂ z hz) ?_)
    rw [show s - (l.length : ℝ) - 1 = s - 1 - l.length by ring]
    exact hC₃ z hz

end IsScaled

/-- The inverse of the height has weight `-1`. -/
theorem isScaled_inv_height (Ω : Set Coord) : IsScaled (-1) Ω fun z : Coord => (z 3)⁻¹ := by
  refine ⟨(contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz =>
    (show 0 < z 3 from hz.2).ne', fun l K _ _ => ?_⟩
  suffices h : ∃ c : ℝ, EqOn (partialDeriv l fun z : Coord => (z 3)⁻¹)
      (fun z => c * z 3 ^ (-1 - (l.length : ℤ))) upperPart by
    obtain ⟨c, hc⟩ := h
    refine ⟨|c|, fun z hz => ?_⟩
    have hy : 0 < z 3 := hz.2
    rw [hc hz.2, Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos hy _), ← Real.rpow_intCast]
    push_cast
    exact le_rfl
  induction l with
  | nil => exact ⟨1, fun z _ => by simp [partialDeriv]⟩
  | cons μ l ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨if μ = 3 then c * (-1 - (l.length : ℤ) : ℤ) else 0, fun z hz => ?_⟩
    have h1 := (hasDerivAt_zpow (-1 - (l.length : ℤ)) (z 3)
      (Or.inl (show 0 < z 3 from hz).ne')).const_mul c
    have hd : HasFDerivAt (fun w : Coord => c * w 3 ^ (-1 - (l.length : ℤ)))
        ((c * ((-1 - (l.length : ℤ) : ℤ) * z 3 ^ (-1 - (l.length : ℤ) - 1))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun y : ℝ => c * y ^ (-1 - (l.length : ℤ))) z h1
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (3 : Fin 4) z)
    show fderiv ℝ (partialDeriv l _) z (Pi.single μ 1) = _
    rw [(hc.eventuallyEq_of_mem (isOpen_upperPart.mem_nhds hz)).fderiv_eq, hd.fderiv]
    obtain rfl | hμ := eq_or_ne μ 3
    · simp [mul_assoc, show -1 - ((l.length : ℤ) + 1) = -1 - (l.length : ℤ) - 1 by ring]
    · simp [hμ]

end KapustinWitten.StatementNotions

end
