/-
The moved representations of a handlebody have complex normal spaces.
-/
import Canon.Lemmas.Walker.Meeting.Differential
import Canon.Lemmas.Walker.Perturbation.Clean
import Canon.Lemmas.Walker.Stability.Pairs

/-!
# The representations of a handlebody

Let `j : Γ → G` be a surjective homomorphism to a free group.  The representations of `Γ` that come
from `G`, moved by a stratified isotopy, form a set with complex normal spaces.

## Main results

* `ComparisonTheorems.Walker.isRegularAt_image_range`
-/

open Matrix SU2Rep
open scoped ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {χ : Γ →* Circle}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- A set of functions that is closed under addition, real multiples and multiplication by `i` is a
complex subspace. -/
theorem exists_submodule_eq {Γ : Type*} {N : Set (Γ → ℂ)} (h0 : N.Nonempty)
    (hadd : ∀ z ∈ N, ∀ w ∈ N, z + w ∈ N) (hreal : ∀ (r : ℝ), ∀ z ∈ N, (r : ℂ) • z ∈ N)
    (hI : ∀ z ∈ N, Complex.I • z ∈ N) : ∃ L : Submodule ℂ (Γ → ℂ), N = L := by
  refine ⟨{ carrier := N
            zero_mem' := ?_
            add_mem' := fun {z w} hz hw => hadd z hz w hw
            smul_mem' := fun c z hz => ?_ }, rfl⟩
  · obtain ⟨z, hz⟩ := h0
    simpa using hreal 0 z hz
  · have h1 := hadd _ (hreal c.re z hz) _ (hI _ (hreal c.im z hz))
    rwa [smul_smul, ← add_smul, mul_comm, Complex.re_add_im] at h1

/-- A curve of representations that come from `G` has a velocity on `G`. -/
theorem exists_hasVelocity_of_comp {j : Γ →* G} (hj : Function.Surjective j)
    {σ : ℝ → G →* specialUnitaryGroup (Fin 2) ℂ} {X : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasVelocity (fun t => (σ t).comp j) X) : ∃ Y, HasVelocity σ Y ∧ X = Y ∘ j := by
  have h1 : HasVelocity σ fun δ => X (Function.surjInv hj δ) := fun δ => by
    simpa only [MonoidHom.comp_apply, Function.surjInv_eq hj] using h (Function.surjInv hj δ)
  exact ⟨_, h1, h.unique (h1.comp j)⟩

/-- **The moved representations of a handlebody have complex normal spaces.** -/
theorem isRegularAt_image_range (x : FreeGroupBasis (Fin g) G) {j : Γ →* G}
    (hj : Function.Surjective j) (hΦ : IsStratifiedIsotopy Φ) (s : ℝ)
    (hχ : abelianRep χ ∈ Set.range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) :
    IsRegularAt (Φ s '' Set.range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ := by
  have hfix : Φ s (abelianRep χ) = abelianRep χ :=
    hΦ.map_reducible s (not_isIrreducible_abelianRep χ)
  obtain ⟨σ₀, hσ₀⟩ := hχ
  change σ₀.comp j = abelianRep χ at hσ₀
  obtain ⟨L, hL⟩ := hΦ.smooth.exists_velocityMap s (abelianRep χ)
  have key : normalVectors
      (Φ s '' Set.range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ =
        {z | ∃ Y ∈ cocycles σ₀, z = fun γ => L (Y ∘ j) γ 0 1} := by
    ext z
    constructor
    · rintro ⟨ρ, X, hρ, h0, hX, hz⟩
      choose σ' hσ' hρ' using hρ
      choose σ hσ using hσ'
      obtain ⟨X', hX'⟩ := hΦ.smooth_symm.exists_hasVelocity hX s
      have h1 : (fun t => (Φ s).symm (ρ t)) = fun t => (σ t).comp j := funext fun t => by
        rw [← hρ', Equiv.symm_apply_apply, ← hσ]
      rw [h1] at hX'
      obtain ⟨Y, hY, rfl⟩ := exists_hasVelocity_of_comp hj hX'
      have h2 : σ 0 = σ₀ := by
        refine (MonoidHom.cancel_right hj).1 ?_
        rw [hσ₀, ← congrFun h1 0, h0, ← hfix, Equiv.symm_apply_apply, hfix]
      refine ⟨Y, h2 ▸ hY.mem_cocycles, ?_⟩
      have h3 := hL (fun t => (σ t).comp j) _ (by simp only [h2, hσ₀]) hX'
      have h4 : (fun t => Φ s ((σ t).comp j)) = ρ := funext fun t => by rw [← hρ', ← hσ]
      rw [h4] at h3
      rw [h3.unique hX]
      exact funext hz
    · rintro ⟨Y, hY, rfl⟩
      obtain ⟨σ, h0, -, hσ⟩ := exists_curve_hasVelocity x hY
      have h1 : (σ 0).comp j = abelianRep χ := by rw [h0, hσ₀]
      exact ⟨fun t => Φ s ((σ t).comp j), _, fun t => ⟨_, ⟨σ t, rfl⟩, rfl⟩,
        (congrArg (Φ s) h1).trans hfix, hL _ _ h1 (hσ.comp j), fun γ => rfl⟩
  refine ⟨?_, ⟨abelianRep χ, ⟨σ₀, hσ₀⟩, hfix⟩, ?_⟩
  · rintro k _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨SU2Rep.conj k (σ.comp j), ⟨SU2Rep.conj k σ, rfl⟩, hΦ.map_conj s k _⟩
  rw [key]
  refine exists_submodule_eq ⟨_, 0, Submodule.zero_mem _, rfl⟩ ?_ ?_ ?_
  · rintro _ ⟨Y₁, h₁, rfl⟩ _ ⟨Y₂, h₂, rfl⟩
    refine ⟨Y₁ + Y₂, Submodule.add_mem _ h₁ h₂, ?_⟩
    rw [show (Y₁ + Y₂) ∘ j = Y₁ ∘ j + Y₂ ∘ j from rfl, map_add]
    rfl
  · rintro r _ ⟨Y, hY, rfl⟩
    refine ⟨r • Y, Submodule.smul_mem _ r hY, ?_⟩
    rw [show (r • Y) ∘ j = r • (Y ∘ j) from rfl, map_smul]
    funext γ
    exact (Complex.real_smul ..).symm
  · rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨σ, h0, -, hσ⟩ := exists_curve_hasVelocity x hY
    let u := Gauge.torusSU2 (Circle.exp (Real.pi / 4))
    have hI : ((Circle.exp (Real.pi / 4) : Circle) : ℂ) ^ 2 = Complex.I := by
      have h1 : ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
          Real.pi / 2 * Complex.I := by
        push_cast
        ring
      rw [Circle.coe_exp, ← Complex.exp_nat_mul, h1, Complex.exp_pi_div_two_mul_I]
    have hu : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, (u.1 * A * u⁻¹.1) 0 1 = Complex.I * A 0 1 := fun A =>
      hI ▸ abelianRep_mul_mul_inv_apply (MonoidHom.id Circle) (Circle.exp (Real.pi / 4)) A
    have h1 : SU2Rep.conj u σ₀ = σ₀ := by
      refine (MonoidHom.cancel_right hj).1 (MonoidHom.ext fun γ => ?_)
      have h2 : σ₀ (j γ) = Gauge.torusSU2 (χ γ) := DFunLike.congr_fun hσ₀ γ
      change u * σ₀ (j γ) * u⁻¹ = σ₀ (j γ)
      rw [h2, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
    have h2 := hσ.conj u
    refine ⟨fun δ => u.1 * Y δ * u⁻¹.1, ?_, ?_⟩
    · exact (congrArg cocycles (show SU2Rep.conj u (σ 0) = σ₀ by rw [h0, h1])).le h2.mem_cocycles
    · have h3 := hL (fun t => (SU2Rep.conj u (σ t)).comp j) _ (by rw [h0, h1, hσ₀]) (h2.comp j)
      have h4 := (hL (fun t => (σ t).comp j) _ (by rw [h0, hσ₀]) (hσ.comp j)).conj u
      have h5 : (fun t => Φ s ((SU2Rep.conj u (σ t)).comp j)) =
          fun t => SU2Rep.conj u (Φ s ((σ t).comp j)) := funext fun t =>
        (congrArg (Φ s) (rfl : _ = SU2Rep.conj u ((σ t).comp j))).trans (hΦ.map_conj s u _)
      rw [h5] at h3
      funext γ
      exact (hu _).symm.trans (congrFun (congrFun (congrFun (h4.unique h3) γ) 0) 1)

end ComparisonTheorems.Walker

end
