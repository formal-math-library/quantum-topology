/-
Semilinear equations, rescaled at a vector.
-/
import Canon.Lemmas.MonopoleFloer.Push.NearbyZeros

/-!
# Rescaling a semilinear equation

Let `Z` be a map of smooth vectors with smooth derivatives `K`.  The maps
`(Z (w₀ + t w) - Z w₀) / t` extend smoothly to the scale `t = 0`, by `K w₀ w`.

## Main results

* `MonopoleFloer.isSmoothFamilyTerm_rescaled`: the rescaled maps.
* `MonopoleFloer.isSmoothFamilyTerm_radial`: multiples of a vector by a function of its norm.
* `MonopoleFloer.hasDerivAt_rescaled`, `MonopoleFloer.hasDerivAt_radial`: their derivatives.
-/

open scoped ContDiff RealInnerProductSpace
open Module UniformSpace
open SpectralFlow (SolvableOperator)
open FurtherProofs.MonopoleKnot (IsSmoothTerm)

noncomputable section

namespace MonopoleFloer

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- Sums of smooth families are smooth. -/
theorem IsSmoothFamilyTerm.add {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N N' : P → S → S} (hN : IsSmoothFamilyTerm hT N) (hN' : IsSmoothFamilyTerm hT N') :
    IsSmoothFamilyTerm hT fun t w => N t w + N' t w :=
  fun n hn => by
    obtain ⟨G, hG, h⟩ := hN n hn
    obtain ⟨G', hG', h'⟩ := hN' n hn
    exact ⟨fun p => G p + G' p, hG.add hG', fun t w => by simp only [h, h', map_add]⟩

/-- **Rescaling at a vector**: the differences of a map with smooth derivatives, divided by the
scale, depend smoothly on the scale, also where it vanishes. -/
theorem isSmoothFamilyTerm_rescaled {Z : S → S} {K : S → End ℝ S} (hK : IsSmoothTerm hT K)
    (hZ : ∀ n, 2 ≤ n → ∀ w v : S, HasDerivAt (fun t : ℝ => hT.embed n (Z (w + t • v)))
      (hT.embed n (K w v)) 0) (w₀ : S) : IsSmoothFamilyTerm hT fun (t : ℝ) w =>
        if t = 0 then K w₀ w else t⁻¹ • (Z (w₀ + t • w) - Z w₀) := fun n hn => by
  obtain ⟨G, hG, h⟩ := exists_contDiff_of_isSmoothTerm hK hn (hZ n hn)
  set f : Completion S → Completion S := fun x => G (hT.embed n w₀ + x) - G (hT.embed n w₀) with hf
  have hfs : ContDiff ℝ ∞ f := (hG.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  refine ⟨fun p => Hadamard.meanFDeriv f (p.1 • p.2) p.2,
    Hadamard.contDiff_meanFDeriv_smul_apply hfs, fun t w => ?_⟩
  beta_reduce
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_smul, Hadamard.meanFDeriv_zero, if_pos rfl, ← (h w₀).2 w, hf, fderiv_sub_const,
      fderiv_comp_add_left, add_zero]
  · rw [Hadamard.meanFDeriv_smul_apply hfs (by simp [f]) ht, if_neg ht, map_smul, map_sub,
      ← (h _).1, ← (h _).1, map_add, map_smul]

/-- **Multiples of a vector** by a smooth function of the norm of a part of it. -/
theorem isSmoothFamilyTerm_radial {J : End ℝ S} (hJ : ∀ n, hT.IsScaleBounded n n J) {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) :
    IsSmoothFamilyTerm hT fun (_ : ℝ) w => k (‖J w‖ ^ 2) • J w := fun n _ => by
  set A := SolvableOperator.scaleMap (hJ n)
  refine ⟨fun p => k (‖(hT.inclusion ^ n) (A p.2)‖ ^ 2) • A p.2, ?_, fun t w => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × Completion S => A p.2 := A.contDiff.comp contDiff_snd
    exact (hk.comp (((hT.inclusion ^ n).contDiff.comp h1).norm_sq ℝ)).smul h1
  · beta_reduce
    rw [SolvableOperator.scaleMap_embed, map_smul,
      FarTopology.InstantonClosed.Cylinder.inclusion_pow_embed_self, Completion.norm_coe]

/-- The derivative of the rescaled map, also where the scale vanishes. -/
theorem hasDerivAt_rescaled {Z : S → S} {K : S → End ℝ S} {n : ℕ}
    (hZ : ∀ w v : S, HasDerivAt (fun t : ℝ => hT.embed n (Z (w + t • v))) (hT.embed n (K w v)) 0)
    (w₀ : S) (t : ℝ) (z v : S) : HasDerivAt (fun s : ℝ => hT.embed n
      (if t = 0 then K w₀ (z + s • v) else t⁻¹ • (Z (w₀ + t • (z + s • v)) - Z w₀)))
        (hT.embed n (K (w₀ + t • z) v)) 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed n (K w₀ v))).const_add
      (hT.embed n (K w₀ z))
    rw [one_smul] at h1
    refine (h1.congr_deriv (by rw [zero_smul, add_zero])).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    simp
  · have h1 : HasDerivAt (fun s : ℝ => hT.embed n (Z (w₀ + t • z + (t * s) • v)))
        (t • hT.embed n (K (w₀ + t • z) v)) 0 := by
      have h2 := hZ (w₀ + t • z) v
      rw [← mul_zero t] at h2
      exact h2.scomp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul t)
    refine (((h1.sub_const (hT.embed n (Z w₀))).const_smul t⁻¹).congr_deriv
      (inv_smul_smul₀ ht _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp [ht, smul_smul, add_assoc]

/-- The derivative of the radial map. -/
theorem hasDerivAt_radial {J : End ℝ S} {n : ℕ} {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (z v : S) :
    HasDerivAt (fun s : ℝ => hT.embed n (k (‖J (z + s • v)‖ ^ 2) • J (z + s • v)))
      (hT.embed n (k (‖J z‖ ^ 2) • J v + (deriv k (‖J z‖ ^ 2) * (2 * ⟪J z, J v⟫)) • J z)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => J z + s • J v) (J v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (J v)).const_add (J z)
  have h2 := h1.norm_sq
  rw [zero_smul, add_zero] at h2
  have h3 : HasDerivAt (fun s : ℝ => k (‖J z + s • J v‖ ^ 2))
      (deriv k (‖J z‖ ^ 2) * (2 * ⟪J z, J v⟫)) 0 :=
    HasDerivAt.comp (h₂ := k) (h := fun s : ℝ => ‖J z + s • J v‖ ^ 2) 0
      (by simpa using (hk.differentiable (by simp) (‖J z‖ ^ 2)).hasDerivAt) h2
  have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (hT.embed n (J v))).const_add (hT.embed n (J z))
  refine ((h3.smul h4).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp
  · simp

end MonopoleFloer
