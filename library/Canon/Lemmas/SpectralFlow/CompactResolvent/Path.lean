/-
The spectral flow along a path of operators with compact resolvent.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Segment

/-!
# The spectral flow along a path

The flow of a continuous family of self-adjoint operators with compact resolvent, parametrised by a
convex set, along a path in this set is the flow along the segment between its ends.

## Main result

* `SpectralFlow.CompactResolvent.isSpectralFlow_path`
-/

open Set AffineMap

namespace SpectralFlow.CompactResolvent

variable {X 𝓗 Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {j : X →L[ℝ] 𝓗} {S : Y → X →L[ℝ] 𝓗} {C : Set Y} (hC : Convex ℝ C)
  (hS : ContinuousOn S C) (hcr : ∀ p ∈ C, CompactResolvent j (S p)) {a b : ℝ}

include hC hS hcr

/-- The flow along a segment which is run through from `a` to `b`. -/
private theorem isSpectralFlow_segment (hab : a < b) {x y : Y} (hx : x ∈ C) (hy : y ∈ C) :
    IsSpectralFlow (fun t => toPMap j (S (lineMap x y ((b - a)⁻¹ * (t - a))))) a b
      (segmentFlow j S x y) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 := IsSpectralFlow.comp_mul (α := 0) (β := b - a) (inv_pos.2 hba)
    (D := fun t => toPMap j (S (lineMap x y t))) (by
      rw [mul_zero, inv_mul_cancel₀ hba.ne']
      exact isSpectralFlow_segmentFlow hC hS hcr hx hy)
  have h2 := IsSpectralFlow.shift (α := 0) (β := b - a) a
    (D := fun t => toPMap j (S (lineMap x y ((b - a)⁻¹ * (t - a)))))
    (by simpa only [add_sub_cancel_right] using h1)
  rwa [zero_add, sub_add_cancel] at h2

/-- **The flow along a path** is the flow along the segment between its ends. -/
theorem isSpectralFlow_path (hab : a ≤ b) {γ : ℝ → Y} (hγ : ContinuousOn γ (Icc a b))
    (hm : ∀ t ∈ Icc a b, γ t ∈ C) :
    IsSpectralFlow (fun t => toPMap j (S (γ t))) a b (segmentFlow j S (γ a) (γ b)) := by
  have ha := hm a (left_mem_Icc.2 hab)
  have hb := hm b (right_mem_Icc.2 hab)
  obtain rfl | hlt := hab.eq_or_lt
  · rw [add_eq_left.1 (segmentFlow_add hC hS hcr ha ha ha)]
    exact .refl _ _
  have hba : 0 < b - a := sub_pos.2 hlt
  set ℓ : ℝ → Y := fun t => lineMap (γ a) (γ b) ((b - a)⁻¹ * (t - a)) with hℓ
  have hℓC (t : ℝ) (ht : t ∈ Icc a b) : ℓ t ∈ C := by
    refine hC.lineMap_mem ha hb ⟨mul_nonneg (inv_nonneg.2 hba.le) (sub_nonneg.2 ht.1), ?_⟩
    rw [inv_mul_le_iff₀ hba, mul_one]
    exact sub_le_sub_right ht.2 a
  have hends (t : ℝ) (ht : t ∈ ({a, b} : Set ℝ)) : ℓ t = γ t := by
    rcases ht with rfl | rfl
    · simp [hℓ]
    · simp [hℓ, inv_mul_cancel₀ hba.ne']
  have hmem (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) : lineMap (ℓ p.2) (γ p.2) p.1 ∈ C :=
    hC.lineMap_mem (hℓC _ hp.2) (hm _ hp.2) hp.1
  have hc : ContinuousOn (fun p : ℝ × ℝ => lineMap (ℓ p.2) (γ p.2) p.1) (Icc 0 1 ×ˢ Icc a b) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ℓ p.2) (Icc 0 1 ×ˢ Icc a b) :=
      (lineMap_continuous.comp (by fun_prop)).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × ℝ => γ p.2) (Icc 0 1 ×ˢ Icc a b) :=
      hγ.comp continuousOn_snd fun p hp => hp.2
    simp only [lineMap_apply_module']
    exact (continuousOn_fst.smul (h2.sub h1)).add h1
  have h := isSpectralFlow_of_homotopy (G := fun u t => S (lineMap (ℓ t) (γ t) u))
    (D := fun u t => toPMap j (S (lineMap (ℓ t) (γ t) u))) (γ := 0) (ν := 1) hab LinearMap.id
    Function.injective_id (fun _ _ _ _ _ => (Submodule.map_id _).symm)
    (fun u hu t ht => hcr _ (hmem (u, t) ⟨hu, ht⟩)) (hS.comp hc hmem)
    (fun u _ t ht => by simp only [hends t ht, lineMap_same_apply]) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) (n := segmentFlow j S (γ a) (γ b))
    (by simpa only [lineMap_apply_zero] using isSpectralFlow_segment hC hS hcr hlt ha hb)
  simpa only [lineMap_apply_one] using h

end SpectralFlow.CompactResolvent
