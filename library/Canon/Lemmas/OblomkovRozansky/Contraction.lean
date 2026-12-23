import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.Abel

/-!
# Perturbed contractions

A map `ρ` of factorisations with a section `s` is a homotopy equivalence as soon as some operator
`ι` preserves the kernel of `ρ` and its anticommutator `L` with the differential is invertible on
that kernel. No filtration of the differential is needed: the corrections of an equivariant
factorisation enter only through `L`, and there they are nilpotent relative to the Euler operator
of a free unipotent action. So this is the form in which the polynomial Poincaré lemma applies to
arbitrary equivariant factorisations, for the unit law and for the passage to a slice.
-/

namespace OblomkovRozansky

section Bijective

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

/-- An endomorphism that is bijective on each subquotient of an exhaustive filtration starting
at `⊥` is bijective. -/
theorem bijective_of_filtration {L : Module.End S M} (F : ℕ → Submodule S M) (h0 : F 0 = ⊥)
    (hex : ∀ x, ∃ j, x ∈ F j)
    (hinj : ∀ j x, x ∈ F (j + 1) → L x ∈ F j → x ∈ F j)
    (hsurj : ∀ j x, x ∈ F (j + 1) → ∃ y ∈ F (j + 1), x - L y ∈ F j) :
    Function.Bijective L := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨j, hj⟩ := hex x
    induction j with
    | zero => rwa [h0, Submodule.mem_bot] at hj
    | succ j ih => exact ih (hinj j x hj (hx ▸ zero_mem _))
  · suffices key : ∀ j, ∀ x ∈ F j, ∃ y, L y = x from fun x => by
      obtain ⟨j, hj⟩ := hex x
      exact key j x hj
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [h0, Submodule.mem_bot] at hx
      exact ⟨0, by rw [map_zero, hx]⟩
    | succ j ih =>
      intro x hx
      obtain ⟨y, -, hy⟩ := hsurj j x hx
      obtain ⟨z, hz⟩ := ih _ hy
      exact ⟨y + z, by rw [map_add, hz, add_sub_cancel]⟩

/-- A triangular perturbation of an endomorphism that is bijective on every step of an
exhaustive filtration is bijective. -/
theorem bijective_add_of_filtration {L N : Module.End S M} (F : ℕ → Submodule S M) (h0 : F 0 = ⊥)
    (hmono : Monotone F) (hex : ∀ x, ∃ j, x ∈ F j) (hL : ∀ j, Set.BijOn L (F j) (F j))
    (hN : ∀ j x, x ∈ F (j + 1) → N x ∈ F j) : Function.Bijective (L + N) := by
  refine bijective_of_filtration F h0 hex (fun j x hx hLx => ?_) fun j x hx => ?_
  · have h := sub_mem hLx (hN j x hx)
    rw [LinearMap.add_apply, add_sub_cancel_right] at h
    obtain ⟨y, hy, hyx⟩ := (hL j).surjOn h
    rwa [← (hL (j + 1)).injOn (hmono j.le_succ hy) hx hyx]
  · obtain ⟨y, hy, rfl⟩ := (hL (j + 1)).surjOn hx
    refine ⟨y, hy, ?_⟩
    rw [LinearMap.add_apply, sub_add_cancel_left]
    exact neg_mem (hN j y hy)

end Bijective

section Homotopy

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

/-- A map `ρ` with a section whose kernel carries an operator `ι` with invertible anticommutator
`D ι + ι D` is a homotopy equivalence: the section corrected by the contraction is a chain map,
inverse to `ρ` up to homotopy. The inverse and the homotopy are given by explicit formulas, so
that they inherit every symmetry of `s`, `ι` and `D`. -/
theorem homotopy_inverse_of_anticommutator {D : Module.End S M} {D' : Module.End S N}
    {ρ : M →ₗ[S] N} {s : N →ₗ[S] M} {ι Linv : Module.End S M}
    (hρ : ∀ x, ρ (D x) = D' (ρ x)) (hs : ∀ y, ρ (s y) = y)
    (hsq : ∀ y, D (D (s y)) = s (D' (D' y))) (hι : ∀ x, ρ x = 0 → ρ (ι x) = 0)
    (hLρ : ∀ x, ρ x = 0 → ρ (Linv x) = 0)
    (hleft : ∀ x, ρ x = 0 → Linv (D (ι x) + ι (D x)) = x)
    (hcomm : ∀ x, ρ x = 0 → D (Linv x) = Linv (D x)) :
    (∀ y, ρ ((s - Linv ∘ₗ ι ∘ₗ (D ∘ₗ s - s ∘ₗ D')) y) = y) ∧
      (∀ y, D ((s - Linv ∘ₗ ι ∘ₗ (D ∘ₗ s - s ∘ₗ D')) y) =
        (s - Linv ∘ₗ ι ∘ₗ (D ∘ₗ s - s ∘ₗ D')) (D' y)) ∧
      ∀ x, x - (s - Linv ∘ₗ ι ∘ₗ (D ∘ₗ s - s ∘ₗ D')) (ρ x) =
        D ((Linv ∘ₗ ι ∘ₗ (LinearMap.id - s ∘ₗ ρ)) x) +
          (Linv ∘ₗ ι ∘ₗ (LinearMap.id - s ∘ₗ ρ)) (D x) := by
  set k := D ∘ₗ s - s ∘ₗ D'
  have hk : ∀ y, ρ (k y) = 0 := fun y => by simp [k, hρ, hs]
  have hp : ∀ x, ρ (x - s (ρ x)) = 0 := fun x => by simp [hs]
  refine ⟨fun y => by simp [hs, hLρ _ (hι _ (hk y))], fun y => ?_, fun x => ?_⟩
  · have hk' : k (D' y) = -D (k y) := by
      simp only [k, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hsq, neg_sub]
    have h1 := hleft _ (hk y)
    rw [map_add] at h1
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hcomm _ (hι _ (hk y)), hk',
      map_neg]
    rw [eq_sub_of_add_eq h1]
    simp only [k, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  · have h1 := hleft _ (hp x)
    rw [map_add] at h1
    have h2 : D (x - s (ρ x)) = (D x - s (ρ (D x))) - k (ρ x) := by
      simp only [k, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hρ]
      abel
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
    rw [hcomm _ (hι _ (hp x)), eq_sub_of_add_eq h1, h2]
    simp only [map_sub]
    abel

end Homotopy

end OblomkovRozansky
