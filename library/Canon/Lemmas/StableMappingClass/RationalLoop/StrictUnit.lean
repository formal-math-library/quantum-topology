import Canon.Lemmas.StableMappingClass.RationalLoop.Spheres
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.BasedSphere

/-!
# Strict units and the classes of spheres

A multiplication may be changed within its homotopy class to fix the pair of units. Then the
multiples of the identity multiply the class of a based simplex, which the linear part fixes.

## Main results

* `StableMappingClass.RationalLoop.HMonoid.exists_strictUnit`: strictification.
* `StableMappingClass.RationalLoop.HMonoid.linearPart_sphereClass`: the linear part on spheres.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

namespace HMonoid

variable {L X : SSet.{0}}

/-- A homotopic multiplication with the same unit is again a homotopy monoid. -/
def withMul (A : HMonoid X) (μ : X ⊗ X ⟶ X) (h : Homotopic A.mul μ) : HMonoid X where
  mul := μ
  one := A.one
  one_mul := ((h.symm.comp_left _).trans A.one_mul)
  mul_assoc := by
    have e₁ : ∀ ν : X ⊗ X ⟶ X, X ◁ ν = lift (fst X (X ⊗ X)) (snd X (X ⊗ X) ≫ ν) := fun ν => by
      ext : 1 <;> simp
    have e₂ : ∀ ν : X ⊗ X ⟶ X, ν ▷ X = lift (fst (X ⊗ X) X ≫ ν) (snd (X ⊗ X) X) := fun ν => by
      ext : 1 <;> simp
    have h₁ : Homotopic ((α_ X X X).hom ≫ X ◁ μ ≫ μ) ((α_ X X X).hom ≫ X ◁ A.mul ≫ A.mul) := by
      refine Homotopic.comp_left _ ?_
      rw [e₁, e₁]
      exact ((Homotopic.lift_right _ (h.symm.comp_left _)).comp_right μ).trans
        (h.symm.comp_left _)
    have h₂ : Homotopic (A.mul ▷ X ≫ A.mul) (μ ▷ X ≫ μ) := by
      rw [e₂, e₂]
      exact (((h.comp_left _).lift_left _).comp_right A.mul).trans (h.comp_left _)
    exact h₁.trans (A.mul_assoc.trans h₂)
  mul_comm := (h.symm.comp_left _).trans (A.mul_comm.trans h)

/-- Homotopic multiplications give homotopic multiples. -/
theorem multiple_withMul (A : HMonoid X) (μ : X ⊗ X ⟶ X) (h : Homotopic A.mul μ) (f : L ⟶ X) :
    ∀ k, Homotopic (A.multiple f k) ((A.withMul μ h).multiple f k)
  | 0 => Homotopic.refl _
  | k + 1 => (A.prod_congr (Homotopic.refl f) (multiple_withMul A μ h f k)).trans (h.comp_left _)

/-- A monoid with small spheres has the same with a multiplication fixing the pair of units. -/
theorem exists_strictUnit [SSet.KanComplex X] {A : HMonoid X} (hA : HasSmallSpheres A) :
    ∃ B : HMonoid X, HasSmallSpheres B ∧ B.mul.app (op ⦋0⦌) (B.one, B.one) = B.one := by
  let i : (Δ[0] : SSet.{0}) ⟶ X ⊗ X := SSet.const ((A.one, A.one) : (X ⊗ X) _⦋0⦌)
  have : Mono i := by
    have hi : ∀ k, Mono (i.app k) := fun k => (mono_iff_injective _).2 fun x y _ =>
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.mono_of_mono_app _
  obtain ⟨ed⟩ := hA.edge (A.mul.app (op ⦋0⦌) (A.one, A.one))
  obtain ⟨μ, hμ, hμ'⟩ := exists_extension_homotopic i A.mul
    (a := SSet.const A.one) ((Homotopic.of_eq (SSet.const_comp ..)).trans (homotopic_const ed).symm)
  refine ⟨A.withMul μ hμ', ⟨hA.edge, fun n b hb => ?_, hA.odd, hA.even⟩, ?_⟩
  · obtain ⟨k, hk, c, hc⟩ := hA.null n b hb
    obtain ⟨c', hc', -⟩ := exists_extension_homotopic (∂Δ[n + 2]).ι c
      (a := b ≫ (A.withMul μ hμ').power k)
      ((Homotopic.of_eq hc).trans ((A.multiple_withMul μ hμ' (𝟙 X) k).comp_left b))
    exact ⟨k, hk, c', hc'⟩
  · have h := congrArg SSet.yonedaEquiv ((SSet.const_comp ..).symm.trans hμ)
    exact (basePoint_zero _).symm.trans (h.trans (basePoint_zero _))

variable (A : HMonoid X) (h1 : A.mul.app (op ⦋0⦌) (A.one, A.one) = A.one)

include h1 in
/-- The multiples of the identity fix a strict unit. -/
theorem power_app_one : ∀ k, (A.power k).app (op ⦋0⦌) A.one = A.one
  | 0 => basePoint_zero A.one
  | k + 1 => (congrArg (fun v => A.mul.app (op ⦋0⦌) (A.one, v)) (power_app_one k)).trans h1

include h1 in
/-- The multiples of the identity multiply the class of a based simplex. -/
theorem exists_sphereClass_power {n : ℕ} {s : X _⦋n + 1⦌} (hs : IsBased A.one s) :
    ∀ k : ℕ, ∃ h : IsBased A.one ((A.power k).app (op ⦋n + 1⦌) s),
      sphereClass A.one _ h = (k : ℚ) • sphereClass A.one s hs
  | 0 => by
    refine ⟨isBased_basePoint A.one n, ?_⟩
    rw [Nat.cast_zero, zero_smul]
    exact sphereClass_basePoint A.one n
  | k + 1 => by
    obtain ⟨hk, hk'⟩ := exists_sphereClass_power hs k
    obtain ⟨h, h'⟩ := sphereClass_mul A h1 hs hk
    refine ⟨h, h'.trans ?_⟩
    rw [hk', Nat.cast_succ, add_smul, one_smul]
    exact add_comm _ _

include h1 in
/-- The linear part of the identity fixes the classes of based simplices. -/
theorem linearPart_sphereClass {n : ℕ} {s : X _⦋n + 1⦌} (hs : IsBased A.one s) :
    A.linearPart (𝟙 X) (n + 1) (sphereClass A.one s hs) = sphereClass A.one s hs := by
  have hk : ∀ k : ℕ, mapH (A.power k) (n + 1) (sphereClass A.one s hs) =
      (k : ℚ) ^ 1 • sphereClass A.one s hs := fun k => by
    obtain ⟨h, h'⟩ := A.exists_sphereClass_power h1 hs k
    rw [pow_one, mapH_sphereClass, ← h']
    exact sphereClass_congr (A.power_app_one h1 k) rfl _
  let ev : (homol (freeS.obj X) (n + 1) →ₗ[ℚ] homol (freeS.obj X) (n + 1)) →ₗ[ℚ]
      homol (freeS.obj X) (n + 1) := LinearMap.applyₗ (sphereClass A.one s hs)
  show ev (seqCoeff (n + 1) 1 fun k => mapH (A.power k) (n + 1)) = _
  rw [map_seqCoeff]
  refine (congrArg (seqCoeff (n + 1) 1) (funext hk)).trans ?_
  rw [seqCoeff_pow (Nat.le_add_left 1 n), if_pos rfl]

end HMonoid

end StableMappingClass.RationalLoop
