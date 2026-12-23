/-
The level maps on the basis vectors.
-/
import Canon.Lemmas.StableMappingClass.Torelli.LevelHomology

/-!
# The twists of the handles on the lattice

The twists `levelA`, `levelB` and `levelD` act on the classes of the handle generators by
elementary matrices, and a permutation of the handles is an isometry.

## Main results

* `StableMappingClass.Torelli.homAction_levelA_expo`, `homAction_levelB_expo`,
  `homAction_levelD_expo`
* `StableMappingClass.Torelli.exists_isometry_perm`
-/

noncomputable section

namespace StableMappingClass.Torelli

open Surface.Johnson (Homology expo form wordStabilizer)
open StableMappingClass.Unimodular (isometries lower inclVec)
open StableMappingClass.Johnson (homAction homAction_expo)

variable {g n : ℕ}

/-- The classes of the lower handles under the inclusion. -/
theorem inclVec_expo {i : ℕ} (hi : i < n) :
    inclVec (lower n) (expo (handleA n i)) = expo (handleA (n + 1) i) ∧
      inclVec (lower n) (expo (handleB n i)) = expo (handleB (n + 1) i) := by
  rw [expo_handleA hi, expo_handleB hi, expo_handleA (hi.trans n.lt_succ_self),
    expo_handleB (hi.trans n.lt_succ_self), Unimodular.inclVec_single, Unimodular.inclVec_single]
  exact ⟨rfl, rfl⟩

/-- The twist `levelA` on the classes. -/
theorem homAction_levelA_expo {k i : ℕ} (hk : k < g) (hi : i < g) :
    homAction g (levelA g k : MulAut (HandleFree g)) (expo (handleA g i)) = expo (handleA g i) ∧
      homAction g (levelA g k : MulAut (HandleFree g)) (expo (handleB g i)) =
        if i = k then expo (handleB g i) - expo (handleA g i) else expo (handleB g i) := by
  rw [homAction_expo, homAction_expo, (levelA_apply hk hi).1, (levelA_apply hk hi).2]
  refine ⟨rfl, ?_⟩
  split_ifs with h
  · rw [h, Surface.Johnson.expo_mul, Surface.Johnson.expo_inv, sub_eq_add_neg]
  · rfl

/-- The twist `levelB` on the classes. -/
theorem homAction_levelB_expo {k i : ℕ} (hk : k < g) (hi : i < g) :
    homAction g (levelB g k : MulAut (HandleFree g)) (expo (handleA g i)) =
        (if i = k then expo (handleA g i) + expo (handleB g i) else expo (handleA g i)) ∧
      homAction g (levelB g k : MulAut (HandleFree g)) (expo (handleB g i)) =
        expo (handleB g i) := by
  rw [homAction_expo, homAction_expo, (levelB_apply hk hi).1, (levelB_apply hk hi).2]
  refine ⟨?_, rfl⟩
  split_ifs with h
  · rw [h, Surface.Johnson.expo_mul]
  · rfl

/-- The twist `levelD` on the classes: it fixes every `a` and adds differences of two to their
partners. -/
theorem homAction_levelD_expo {k i : ℕ} (hk : k + 1 < g) (hi : i < g) :
    homAction g (levelD g k : MulAut (HandleFree g)) (expo (handleA g i)) = expo (handleA g i) ∧
      homAction g (levelD g k : MulAut (HandleFree g)) (expo (handleB g i)) =
        if i = k then expo (handleB g i) + expo (handleA g (k + 1)) - expo (handleA g k)
        else if i = k + 1 then expo (handleB g i) + expo (handleA g k) - expo (handleA g (k + 1))
        else expo (handleB g i) := by
  have hk0 : k < g := by omega
  have hne : k + 1 ≠ k := by omega
  have eC : ∀ j, ∀ hj : j < g,
      homAction g (levelC g k : MulAut (HandleFree g)) (expo (handleA g j)) =
        (if j = k then expo (handleA g j) - expo (gapWord g k)
          else if j = k + 1 then expo (gapWord g k) + expo (handleA g j)
          else expo (handleA g j)) ∧
      homAction g (levelC g k : MulAut (HandleFree g)) (expo (handleB g j)) =
        (if j = k then expo (gapWord g k) + expo (handleB g j)
          else if j = k + 1 then expo (handleB g j) - expo (gapWord g k)
          else expo (handleB g j)) := by
    intro j hj
    rw [homAction_expo, homAction_expo, (levelC_apply hk hj).1, (levelC_apply hk hj).2]
    constructor <;> split_ifs with h h' <;>
      simp only [*, Surface.Johnson.expo_mul, Surface.Johnson.expo_inv, sub_eq_add_neg]
  have eu : expo (gapWord g k) = -expo (handleA g k) - expo (handleB g k) +
      expo (handleA g (k + 1)) + expo (handleB g (k + 1)) := by
    simp only [gapWord, Surface.Johnson.expo_mul, Surface.Johnson.expo_inv]
    abel
  set β := homAction g (levelB g k : MulAut (HandleFree g)) *
    homAction g (levelB g (k + 1) : MulAut (HandleFree g))
  have hD : ∀ x y, homAction g (levelC g k : MulAut (HandleFree g)) (β x) = β y →
      homAction g (levelD g k : MulAut (HandleFree g)) x = y := fun x y h => by
    simp only [levelD, Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv]
    exact (LinearEquiv.symm_apply_eq _).2 h
  refine ⟨hD _ _ ?_, hD _ _ ?_⟩ <;>
    (by_cases h₁ : i = k <;> by_cases h₂ : i = k + 1) <;> first | omega | skip
  all_goals
    simp only [β, LinearEquiv.mul_apply, map_add, map_sub, homAction_levelB_expo hk0 hk0,
      homAction_levelB_expo hk0 hk, homAction_levelB_expo hk hk0, homAction_levelB_expo hk hk,
      homAction_levelB_expo hk hi, homAction_levelB_expo hk0 hi, eC _ hk0, eC _ hk, eC _ hi, eu,
      h₁, h₂, hne, hne.symm, if_true, if_false]
    try abel

/-- A permutation of the handles is an isometry. -/
theorem exists_isometry_perm (σ : Equiv.Perm (Fin g)) :
    ∃ C ∈ isometries (form (g := g)), ∀ i : Fin g,
      C (expo (handleA g i)) = expo (handleA g (σ i)) ∧
        C (expo (handleB g i)) = expo (handleB g (σ i)) := by
  set C : Homology g ≃ₗ[ℤ] Homology g := Finsupp.domLCongr (Equiv.sumCongr σ σ)
  refine ⟨C, ?_, fun i => ?_⟩
  · suffices h : (form (g := g)).compl₁₂ C.toLinearMap C.toLinearMap = form from
      fun u v => LinearMap.congr_fun (LinearMap.congr_fun h u) v
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.lhom_ext' fun y =>
      LinearMap.ext_ring ?_)
    rcases x with a | a <;> rcases y with b | b <;>
      simp [C, Surface.Johnson.form_single, Surface.Johnson.J_entries]
  · rw [expo_handleA i.isLt, expo_handleB i.isLt, expo_handleA (σ i).isLt,
      expo_handleB (σ i).isLt]
    constructor <;> simp [C]

end StableMappingClass.Torelli
