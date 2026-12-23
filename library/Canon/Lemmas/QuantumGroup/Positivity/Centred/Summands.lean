/-
Polarised centred blocks on sums and summands.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Blocks
import Mathlib.LinearAlgebra.Pi

/-!
# Modules with polarised centred blocks

A space with operators and weights has polarised blocks if complete orthogonal idempotents of
degree `0` cut it into centred blocks with invariant forms.  The property passes to shifts and
to finite products.

## Main definitions and results

* `QuantumGroup.PositivityRoute.HasPolarizedBlocks`
* `QuantumGroup.PositivityRoute.HasPolarizedBlocks.shift`
* `QuantumGroup.PositivityRoute.HasPolarizedBlocks.pi`
-/

open Finset Module

namespace QuantumGroup.PositivityRoute

variable {V Q S : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup Q] [Module ℝ Q]

/-- Complete orthogonal idempotents of degree `0` cut the space into polarised centred blocks. -/
def HasPolarizedBlocks (T : S → End ℝ V) (s₀ : S) (G : ℤ → Submodule ℝ V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (π : J → End ℝ V) (z : J → ℤ) (B : J → V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
    CompleteOrthogonalIdempotents π ∧ (∀ a, π a ∈ degreeMaps T G 0) ∧
      ∀ a, IsPolarizedBlock T s₀ G (π a) (z a) (B a)

variable {T : S → End ℝ V} {s₀ : S} {G : ℤ → Submodule ℝ V}

/-- A shift of the weights keeps polarised blocks. -/
theorem HasPolarizedBlocks.shift (h : HasPolarizedBlocks T s₀ G) (d : ℤ) :
    HasPolarizedBlocks T s₀ fun y => G (y + d) := by
  obtain ⟨J, _, π, z, B, hπ, hπ0, hB⟩ := h
  refine ⟨J, inferInstance, π, fun a => z a - d, B, hπ,
    fun a => ⟨(hπ0 a).1, fun y x hx => ?_⟩,
    fun a => ⟨fun y x hx => ?_, fun k x hx => ?_, fun k y hy hπy => ?_, (hB a).symm,
      (hB a).self_adjoint, fun t t' htt x hx x' hx' => ?_, fun k x hx => ?_⟩⟩
  · change π a x ∈ G (y + 0 + d)
    rw [add_right_comm]
    exact (hπ0 a).2 _ x hx
  · rw [add_right_comm]
    exact (hB a).map_mem _ x hx
  · exact (hB a).injective_pow k x (by convert hx using 2; ring)
  · obtain ⟨x, hx, h1, h2⟩ := (hB a).surjective_pow k y (by convert hy using 2; ring) hπy
    exact ⟨x, by convert hx using 2; ring, h1, h2⟩
  · exact (hB a).orthogonal (t + d) (t' + d) (by simp only at htt; omega) x hx x' hx'
  · exact (hB a).anisotropic k x (by convert hx using 2; ring)

/-- A finite product of spaces with polarised blocks has polarised blocks. -/
theorem HasPolarizedBlocks.pi {W : Type} [Fintype W] [DecidableEq W] {M : W → Type*}
    [∀ w, AddCommGroup (M w)] [∀ w, Module ℝ (M w)] {T : ∀ w, S → End ℝ (M w)}
    {G : ∀ w, ℤ → Submodule ℝ (M w)} (h : ∀ w, HasPolarizedBlocks (T w) s₀ (G w)) :
    HasPolarizedBlocks (fun s => LinearMap.pi fun w => T w s ∘ₗ LinearMap.proj w) s₀
      fun y => Submodule.pi Set.univ fun w => G w y := by
  choose J hJ π z B hπ hπ0 hB using h
  let pr : (Σ w, J w) → End ℝ (∀ w, M w) := fun j =>
    LinearMap.single ℝ M j.1 ∘ₗ π j.1 j.2 ∘ₗ LinearMap.proj j.1
  have happ : ∀ j x, pr j x = Pi.single j.1 (π j.1 j.2 (x j.1)) := fun _ _ => rfl
  have hpow : ∀ (k : ℕ) (x : ∀ w, M w) w,
      ((LinearMap.pi fun w => T w s₀ ∘ₗ LinearMap.proj w) ^ k) x w = (T w s₀ ^ k) (x w) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro x w
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      rfl
  have hfix : ∀ (w : W) (a : J w) (x : ∀ w, M w), pr ⟨w, a⟩ x = x →
      π w a (x w) = x w ∧ x = Pi.single w (x w) := by
    intro w a x hx
    have h1 : π w a (x w) = x w := by
      conv_rhs => rw [← hx]
      rw [happ, Pi.single_eq_same]
    exact ⟨h1, by conv_lhs => rw [← hx, happ]; rw [h1]⟩
  refine ⟨Σ w, J w, inferInstance, pr, fun j => z j.1 j.2,
    fun j => (B j.1 j.2).compl₁₂ (LinearMap.proj j.1) (LinearMap.proj j.1),
    ⟨⟨fun j => LinearMap.ext fun x => ?_, fun i j hij => LinearMap.ext fun x => ?_⟩,
      LinearMap.ext fun x => ?_⟩, fun j => ⟨fun s x => funext fun v => ?_,
      fun y x hx v _ => ?_⟩, ?_⟩
  · have := LinearMap.congr_fun ((hπ j.1).idem j.2).eq (x j.1)
    simp only [Module.End.mul_apply] at this ⊢
    simp [happ, this]
  · obtain ⟨a, i⟩ := i
    obtain ⟨b, j⟩ := j
    by_cases hab : a = b
    · subst hab
      have hne : i ≠ j := fun e => hij (by rw [e])
      have := LinearMap.congr_fun ((hπ a).ortho hne) (x a)
      simp only [Module.End.mul_apply] at this ⊢
      simp [happ, this]
    · simp [happ, Pi.single_eq_of_ne hab]
  · funext w
    rw [LinearMap.sum_apply, Module.End.one_apply, Finset.sum_apply, Fintype.sum_sigma,
      sum_eq_single w (fun b _ hb => sum_eq_zero fun k _ => by
        rw [happ, Pi.single_eq_of_ne (Ne.symm hb)]) (fun h => absurd (mem_univ w) h)]
    have := LinearMap.congr_fun (hπ w).complete (x w)
    simpa [happ] using this
  · by_cases hv : v = j.1
    · subst hv
      simpa [happ] using (hπ0 j.1 j.2).1 s (x j.1)
    · simp [happ, Pi.single_eq_of_ne hv]
  · rw [add_zero, happ]
    by_cases hv : v = j.1
    · subst hv
      simpa using (hπ0 j.1 j.2).2 y _ (hx j.1 trivial)
    · simp [Pi.single_eq_of_ne hv]
  rintro ⟨w, a⟩
  refine ⟨fun y x hx v _ => ?_, fun k x hx hπx h0 => ?_, fun k y hy hπy => ?_,
    fun x y hx hy => ?_, fun s x y hx hy => ?_, fun t t' htt x hx x' hx' h1 h2 => ?_,
    fun k x hx hπx hk hB0 => ?_⟩
  · change T v s₀ (x v) ∈ G v (y + 2)
    rw [← Module.End.one_apply (R := ℝ) (T v s₀ (x v)), ← (hπ v).complete, LinearMap.sum_apply]
    refine sum_mem fun b _ => ?_
    simpa using (hπ0 v b).2 _ _ ((hB v b).map_mem y _ (hx v trivial))
  · obtain ⟨h1, h2⟩ := hfix w a x hπx
    rw [h2, (hB w a).injective_pow k _ (hx w trivial) h1 (by rw [← hpow, h0]; rfl),
      Pi.single_zero]
  · obtain ⟨h1, h2⟩ := hfix w a y hπy
    obtain ⟨x, hx, h3, h4⟩ := (hB w a).surjective_pow k _ (hy w trivial) h1
    refine ⟨Pi.single w x, fun v _ => ?_, by rw [happ, Pi.single_eq_same, h3], funext fun v => ?_⟩
    · by_cases hv : v = w
      · subst hv
        simpa using hx
      · simp [Pi.single_eq_of_ne hv]
    · rw [hpow]
      by_cases hv : v = w
      · subst hv
        rw [Pi.single_eq_same, h4]
      · rw [Pi.single_eq_of_ne hv, map_zero, h2, Pi.single_eq_of_ne hv]
  · exact (hB w a).symm _ _ (hfix w a x hx).1 (hfix w a y hy).1
  · exact (hB w a).self_adjoint s _ _ (hfix w a x hx).1 (hfix w a y hy).1
  · exact (hB w a).orthogonal t t' htt _ (hx w trivial) _ (hx' w trivial) (hfix w a x h1).1
      (hfix w a x' h2).1
  · obtain ⟨h1, h2⟩ := hfix w a x hπx
    rw [h2, (hB w a).anisotropic k _ (hx w trivial) h1 (by rw [← hpow, hk]; rfl)
      (by rw [← hpow]; exact hB0), Pi.single_zero]

end QuantumGroup.PositivityRoute
