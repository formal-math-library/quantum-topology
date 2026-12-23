/-
Closed braids about closed orbits with known linking numbers.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure
import Canon.Lemmas.RefinedNotions.BraidIntersection.Basic

/-!
# Standard braids

About every closed orbit there is a solid torus that fits a given frame, and in this solid torus
there are closed braids with any numbers of strands and a known linking number.

## Main results

* `RefinedNotions.eventually_hasLinkingNumber_exp`: the linking number of two standard braids.
* `RefinedNotions.exists_isFramedTube`: the solid torus.
-/

open Complex EmbeddedContact Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

section Strands

variable {f g : ℝ → ℂ} {a b : ℕ} {l : ℤ}

/-- Strands that run nearer to the core than others have the same linking number with these as the
core. -/
private theorem hasLinkingNumber_of_norm_lt (hf : Continuous f) (hg : Continuous g)
    (hfa : Function.Periodic f a) (hgb : Function.Periodic g b) (h : ∀ θ θ', ‖f θ‖ < ‖g θ'‖)
    (hl : HasLinkingNumber (fun _ => 0) g a b l) : HasLinkingNumber f g a b l := by
  have h1 := Ends.HasWinding.of_isPreconnected (F := fun p => ∏ k : Fin a × Fin b,
    (p.1 * f (p.2 + (k.1 : ℕ)) - g (p.2 + (k.2 : ℕ)))) isPreconnected_Icc
    (Continuous.continuousOn (by fun_prop))
    (fun s hs t => Finset.prod_ne_zero_iff.2 fun k _ h0 => ?_) one_pos (fun s _ t => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by simpa [HasLinkingNumber] using hl)
  · simpa [HasLinkingNumber] using h1
  · refine (h (t + (k.1 : ℕ)) (t + (k.2 : ℕ))).not_ge ?_
    rw [← sub_eq_zero.1 h0, norm_mul, norm_real, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  · have h2 (i : ℕ) : ∏ j : Fin b, (s * f (t + 1 + i) - g (t + 1 + (j : ℕ))) =
        ∏ j : Fin b, (s * f (t + 1 + i) - g (t + (j : ℕ))) := by
      refine Eq.trans ?_ (Ends.prod_fin_add_one (F := fun j => s * f (t + 1 + i) - g (t + j)) ?_)
      · push_cast
        ring_nf
      · simp [hgb t]
    simp only [Fintype.prod_prod_type, h2]
    refine Eq.trans ?_ (Ends.prod_fin_add_one
      (F := fun i => ∏ j : Fin b, (s * f (t + i) - g (t + (j : ℕ)))) ?_)
    · push_cast
      ring_nf
    · simp [hfa t]

/-- The linking number of the core, counted `a` times, with a standard braid. -/
private theorem hasLinkingNumber_zero_exp (σ : ℤˣ) (hb : 0 < b) (x : ℝ) :
    HasLinkingNumber (fun _ => 0) (fun θ => exp (-(2 * Real.pi * (x + (σ : ℤ) * θ * I) / b)))
      a b (-(σ * a)) := by
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  let c (k : Fin a × Fin b) : ℂ := -exp (-(2 * Real.pi * (x + (σ : ℤ) * (k.2 : ℕ) * I) / b))
  have h1 : ∏ k, c k ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => neg_ne_zero.2 (exp_ne_zero _)
  have h2 (θ : ℝ) : ∏ k : Fin a × Fin b,
      (0 - exp (-(2 * Real.pi * (x + (σ : ℤ) * (θ + (k.2 : ℕ) : ℝ) * I) / b))) =
        (∏ k, c k) * exp (2 * Real.pi * ((-(σ * a) : ℤ) * θ : ℝ) * I) := by
    have h3 : (2 * Real.pi * ((-(σ * a) : ℤ) * θ : ℝ) * I : ℂ) =
        (a * b : ℕ) * (-(2 * Real.pi * (σ : ℤ) * θ * I / b)) := by
      push_cast
      field_simp
    have h4 := Finset.prod_mul_pow_card (s := .univ) (f := c)
      (b := exp (-(2 * Real.pi * (σ : ℤ) * θ * I / b)))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h4
    rw [h3, exp_nat_mul, h4]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [zero_sub, neg_mul, ← exp_add]
    push_cast
    ring_nf
  simp only [HasLinkingNumber, h2]
  simpa [HasLinkingNumber, Fintype.prod_prod_type] using hasLinkingNumber_exp h1 (-(σ * a))

/-- **The linking number of two standard braids.**  The first runs nearer to the core. -/
theorem eventually_hasLinkingNumber_exp (σ : ℤˣ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, HasLinkingNumber
      (fun θ => exp (-(2 * Real.pi * (x + (σ : ℤ) * θ * I) * (1 + 1 / a))))
      (fun θ => exp (-(2 * Real.pi * (x + (σ : ℤ) * θ * I) / b))) a b (-(σ * a)) := by
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hb' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  filter_upwards [eventually_gt_atTop 0] with x hx
  refine hasLinkingNumber_of_norm_lt (by fun_prop) (by fun_prop) (fun θ => ?_) (fun θ => ?_)
    (fun θ θ' => ?_) (hasLinkingNumber_zero_exp σ hb x)
  · refine exp_eq_exp_iff_exists_int.2 ⟨-(σ * (a + 1)), ?_⟩
    push_cast
    field_simp
    ring
  · refine exp_eq_exp_iff_exists_int.2 ⟨-σ, ?_⟩
    push_cast
    field_simp
    ring
  · have h1 (c θ : ℝ) :
        (-(2 * Real.pi * (x + (σ : ℤ) * θ * I) * c)).re = -(2 * Real.pi * x * c) := by
      simp
    have h2 := h1 (1 + 1 / a) θ
    have h3 := h1 (1 / b) θ'
    push_cast at h2 h3
    rw [norm_exp, norm_exp, Real.exp_lt_exp, h2, ← mul_one_div (_ * _) (b : ℂ), h3, neg_lt_neg_iff]
    have h4 : (1 : ℝ) / b ≤ 1 := by simpa using Nat.cast_inv_le_one (α := ℝ) b
    gcongr
    exact h4.trans_lt (lt_add_of_pos_right _ (by positivity))

end Strands

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ}

/-- **A solid torus about a closed orbit** that fits the frame. -/
theorem exists_isFramedTube [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hγ : IsReebOrbit α γ T) (h : IsFrameOn α ψ (range γ)) :
    ∃ Ψ, RefinedNotions.IsFramedTube α ψ γ T Ψ := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  obtain ⟨P, hP, hP0, hPc, -⟩ := Manifold.exists_contMDiff_flow hψ (K := univ) isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  obtain ⟨Ψ, hΨ, -, h1⟩ := exists_isOrbitTube hα hJ ⟨hP, hP0, fun x => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (show EuclideanSpace ℝ (Fin 3) from ψ (P 0 x))) := hPc x 0
    rwa [hP0] at h1⟩ hγ h
  refine ⟨Ψ, hγ, hΨ, fun θ => ⟨1, one_pos, ?_⟩⟩
  obtain ⟨h2, h3⟩ := h _ (mem_range_self (T * θ))
  obtain ⟨A, R, hA, h4⟩ := exists_isComplexPlane hα hJ (γ (T * θ))
  have h5 := h1 θ _ h2
  rwa [(frameCoord_eq (α := α) (J := J) ψ _ _).trans (h4.planeCoord_self ((hA _).symm.trans h2) h3),
    ← one_smul ℝ (ψ (γ (T * θ)))] at h5

end RefinedNotions
