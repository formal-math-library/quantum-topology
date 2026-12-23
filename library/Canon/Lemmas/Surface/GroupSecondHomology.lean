/-
The second homology class of a surface group and an automorphism that changes its sign.
-/
import Canon.Lemmas.GroupHomology.CommutatorClass
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.GroupTheory.PresentedGroup

/-!
# The second homology of a surface group

The relator of the surface group gives a two-cycle on which the product of the exponent sums in
`a₀` and in `b₀` takes the value one, so that the class has infinite order; the automorphism
exchanging `aᵢ` with `b_{g-1-i}` changes the sign of that value.

## Main results

* `Surface.exists_cycle_homPairing_eq_one`
-/

open groupHomology

noncomputable section

namespace Surface

variable {g : ℕ}

private theorem lift_surfaceRelator {H : Type*} [Group H] (v : Fin g ⊕ Fin g → H) :
    FreeGroup.lift v (surfaceRelator g) =
      (List.ofFn fun i : Fin g =>
        v (.inl i) * v (.inr i) * (v (.inl i))⁻¹ * (v (.inr i))⁻¹).prod := by
  simp [surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def]

private theorem reverse_ofFn {H : Type*} {n : ℕ} (f : Fin n → H) :
    (List.ofFn f).reverse = List.ofFn fun i => f i.rev := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  ext
  simp [Fin.val_rev]
  omega

/-- An exchange of `aᵢ` with `b_{g-1-i}`. -/
private def flip (g : ℕ) : Fin g ⊕ Fin g → Fin g ⊕ Fin g :=
  Sum.elim (fun i => .inr i.rev) fun i => .inl i.rev

private theorem lift_flip_surfaceRelator :
    FreeGroup.lift (fun j => (PresentedGroup.of (flip g j) : PresentedGroup {surfaceRelator g}))
      (surfaceRelator g) = 1 := by
  have h : FreeGroup.lift (fun j => FreeGroup.of (flip g j)) (surfaceRelator g) =
      (surfaceRelator g)⁻¹ := by
    rw [lift_surfaceRelator, surfaceRelator, List.prod_inv_reverse, List.map_ofFn, reverse_ofFn]
    exact congrArg (fun l => (List.ofFn l).prod) (funext fun i => by simp [flip, mul_assoc])
  have h' := congrArg (PresentedGroup.mk {surfaceRelator g}) h
  rw [map_inv, PresentedGroup.one_of_mem (Set.mem_singleton _), inv_one] at h'
  have e : FreeGroup.lift (fun j =>
      (PresentedGroup.of (flip g j) : PresentedGroup {surfaceRelator g})) =
      (PresentedGroup.mk {surfaceRelator g}).comp
        (FreeGroup.lift fun j => FreeGroup.of (flip g j)) :=
    FreeGroup.ext_hom _ _ fun j => by simp; rfl
  rw [e]
  exact h'

private def flipHom (g : ℕ) :
    PresentedGroup {surfaceRelator g} →* PresentedGroup {surfaceRelator g} :=
  PresentedGroup.toGroup (f := fun j => PresentedGroup.of (flip g j))
    fun _ hr => by rw [Set.mem_singleton_iff.1 hr]; exact lift_flip_surfaceRelator

private theorem flipHom_flipHom (g : ℕ) : (flipHom g).comp (flipHom g) = MonoidHom.id _ :=
  PresentedGroup.ext fun j => by cases j <;> simp [flipHom, flip]

/-- **The class of the relator.** In positive genus a surface group has a two-cycle, two
homomorphisms to the integers and an automorphism such that the value of the homomorphisms on the
cycle is `1`, and on its image under the automorphism `-1`. -/
theorem exists_cycle_homPairing_eq_one (hg : 1 ≤ g) :
    ∃ (z : cycles₂ (Rep.trivial ℤ (PresentedGroup {surfaceRelator g}) ℤ))
      (A B : PresentedGroup {surfaceRelator g} →* Multiplicative ℤ)
      (φ : MulAut (PresentedGroup {surfaceRelator g})),
      homPairing A B z.1 = 1 ∧
        homPairing (A.comp φ.toMonoidHom) (B.comp φ.toMonoidHom) z.1 = -1 := by
  let G := PresentedGroup {surfaceRelator g}
  let k₀ : Fin g := ⟨0, hg⟩
  let L : List (G × G) :=
    List.ofFn fun i => (PresentedGroup.of (.inl i), PresentedGroup.of (.inr i))
  have hL : (L.map fun x => x.1 * x.2 * x.1⁻¹ * x.2⁻¹).prod = 1 := by
    have h := PresentedGroup.one_of_mem (Set.mem_singleton (surfaceRelator g))
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (map_list_prod (PresentedGroup.mk {surfaceRelator g})
      (List.ofFn fun i : Fin g => FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
        (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹)).symm
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg (fun l => (List.ofFn l).prod) (funext fun i => by
      simp only [Function.comp_apply, map_mul, map_inv]; rfl)
  let χ : Fin g ⊕ Fin g → G →* Multiplicative ℤ := fun s =>
    PresentedGroup.toGroup (f := fun j => Multiplicative.ofAdd (if j = s then (1 : ℤ) else 0))
      fun _ hr => by
        rw [Set.mem_singleton_iff.1 hr, lift_surfaceRelator]
        simp [List.ofFn_const]
  have hχ : ∀ s j, (χ s (PresentedGroup.of j)).toAdd = if j = s then 1 else 0 := fun s j => by
    exact (congrArg Multiplicative.toAdd (PresentedGroup.toGroup.of _)).trans (toAdd_ofAdd _)
  let φ : MulAut G := MonoidHom.toMulEquiv (flipHom g) (flipHom g) (flipHom_flipHom g)
    (flipHom_flipHom g)
  have hφ : ∀ j, φ (PresentedGroup.of j) = PresentedGroup.of (flip g j) := fun j => by
    show flipHom g (PresentedGroup.of j) = _
    rw [flipHom, PresentedGroup.toGroup.of]
  refine ⟨⟨_, commutatorChain_mem_cycles₂ hL⟩, χ (.inl k₀), χ (.inr k₀), φ, ?_, ?_⟩
  · rw [homPairing_commutatorChain, List.map_ofFn, List.sum_ofFn,
      Finset.sum_eq_single k₀ (fun i _ hi => by simp [hχ, hi]) (by simp)]
    simp [hχ]
  · rw [homPairing_commutatorChain, List.map_ofFn, List.sum_ofFn,
      Finset.sum_eq_single k₀.rev (fun i _ hi => ?_) (by simp)]
    · simp [hχ, hφ, flip]
    · have : i.rev ≠ k₀ := fun h => hi (by rw [← h, Fin.rev_rev])
      simp [hχ, hφ, flip, this]

end Surface
