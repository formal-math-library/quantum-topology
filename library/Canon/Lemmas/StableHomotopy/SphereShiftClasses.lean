import Canon.Lemmas.StableHomotopy.HomotopyGroupAdditive
import Canon.Lemmas.StableHomotopy.IntegerShift
import Canon.Lemmas.StableHomotopy.LoopSuspensionEquivalence
import Canon.Lemmas.StableHomotopy.Sphere
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Homotopy classes of maps out of the suspensions and the loop spectra of the sphere spectrum

The suspension and the loop functor of the homotopy category of spectra are inverse
equivalences, so they are additive for the sum of morphisms, and the bijections
`[X ∧ S¹, Y] ≃ [X, ΩY]` and `[ΩX, Y] ≃ [X, Y ∧ S¹]` of the adjunctions between them take sums to
sums.  Together with the bijection `[S, X] ≃ π_0 X` for the sphere spectrum `S` and the shifts
of the homotopy groups, this computes the groups of homotopy classes of maps out of the
suspensions and the loop spectra of the sphere spectrum: `[S^k, X] ≅ π_k X` for every
integer `k`.
-/

universe u

open CategoryTheory

namespace SequentialSpectrum

variable (X Y : SequentialSpectrum.{u})

/-- The bijection `[X ∧ S¹, Y] ≃ [X, ΩY]` of the adjunction between the suspension and the loop
functor of the homotopy category of spectra takes sums to sums. -/
theorem exists_equiv_homotopyClasses_suspension :
    ∃ e : HomotopyClasses X.suspension Y ≃ HomotopyClasses X Y.loop,
      ∀ f g, e (hoAdd Y f g) = hoAdd Y.loop (e f) (e g) := by
  let _ := hoPreadditive.{u}
  have : hoSuspension.{u}.Additive := Functor.additive_of_preserves_binary_products _
  have hadd {A : HomotopyCategory.{u}} (Z : SequentialSpectrum.{u})
      (f g : A ⟶ toHomotopyCategory.obj Z) : f + g = hoAdd Z f g := rfl
  refine ⟨hoSuspensionLoopAdjunction.homEquiv (toHomotopyCategory.obj X)
    (toHomotopyCategory.obj Y), fun f g => ?_⟩
  rw [← hadd, ← hadd]
  exact hoSuspensionLoopAdjunction.homAddEquiv_add (toHomotopyCategory.obj X)
    (toHomotopyCategory.obj Y) f g

/-- The loop functor of the homotopy category of spectra is an equivalence with inverse the
suspension functor, so it is also left adjoint to it; the bijection `[ΩX, Y] ≃ [X, Y ∧ S¹]` of
this adjunction takes sums to sums. -/
theorem exists_equiv_homotopyClasses_loop :
    ∃ e : HomotopyClasses X.loop Y ≃ HomotopyClasses X Y.suspension,
      ∀ f g, e (hoAdd Y f g) = hoAdd Y.suspension (e f) (e g) := by
  let _ := hoPreadditive.{u}
  have : hoSuspension.{u}.Additive := Functor.additive_of_preserves_binary_products _
  have hloop : hoLoop.{u}.Additive := hoSuspensionLoopAdjunction.right_adjoint_additive
  have : hoSuspensionLoopEquivalence.{u}.symm.functor.Additive := hloop
  have hadd {A : HomotopyCategory.{u}} (Z : SequentialSpectrum.{u})
      (f g : A ⟶ toHomotopyCategory.obj Z) : f + g = hoAdd Z f g := rfl
  refine ⟨hoSuspensionLoopEquivalence.symm.toAdjunction.homEquiv (toHomotopyCategory.obj X)
    (toHomotopyCategory.obj Y), fun f g => ?_⟩
  rw [← hadd, ← hadd]
  exact hoSuspensionLoopEquivalence.symm.toAdjunction.homAddEquiv_add (toHomotopyCategory.obj X)
    (toHomotopyCategory.obj Y) f g

/-- The bijection `[S, X] ≃ π_0 X` for the sphere spectrum `S` takes the sum of two morphisms to
the product of their images. -/
theorem sphereHomotopyClassesEquiv_hoAdd (φ ψ : HomotopyClasses sphereSpectrum.{u} X) :
    sphereHomotopyClassesEquiv X (hoAdd X φ ψ) =
      sphereHomotopyClassesEquiv X φ * sphereHomotopyClassesEquiv X ψ := by
  have h (χ : HomotopyClasses sphereSpectrum.{u} X) : sphereHomotopyClassesEquiv X χ =
      ((hoHomotopyGroupCommGrp 0).map χ).hom sphereUnit :=
    (sphereHomotopyClassesEquiv_apply χ).trans (hoHomotopyGroup_map_apply 0 χ sphereUnit)
  rw [h, h, h]
  exact map_hoAdd_hom_apply (F := hoHomotopyGroupCommGrp 0)
    (inferInstanceAs (Subsingleton (point.{u}.homotopyGroup 0)))
    (fun _ _ _ _ h₁ h₂ => homotopyGroupMap_prod_injective 0 h₁ h₂) X φ ψ sphereUnit

/-- `[S^k, X] ≅ π_k X` for `k ≥ 0`: there is a bijection from the set of homotopy classes of maps
from the `k`-fold suspension of the sphere spectrum into `X` onto `π_k X` that takes sums to
products. -/
theorem exists_equiv_homotopyClasses_iterate_suspension_sphereSpectrum (k : ℕ) :
    ∀ X : SequentialSpectrum.{u},
      ∃ e : HomotopyClasses (suspension^[k] sphereSpectrum.{u}) X ≃ X.homotopyGroup k,
        ∀ f g, e (hoAdd X f g) = e f * e g := by
  induction k with
  | zero => exact fun X => ⟨sphereHomotopyClassesEquiv X, sphereHomotopyClassesEquiv_hoAdd X⟩
  | succ k ih =>
    intro X
    obtain ⟨e, he⟩ := ih X.loop
    obtain ⟨a, ha⟩ := exists_equiv_homotopyClasses_suspension (suspension^[k] sphereSpectrum.{u}) X
    rw [Function.iterate_succ_apply']
    exact ⟨(a.trans e).trans (X.loopHomotopyGroupEquiv k).toEquiv, fun f g =>
      (congrArg (X.loopHomotopyGroupEquiv k) ((congrArg e (ha f g)).trans (he _ _))).trans
        (map_mul (X.loopHomotopyGroupEquiv k) _ _)⟩

/-- `[S^{-k}, X] ≅ π_{-k} X` for `k ≥ 0`: there is a bijection from the set of homotopy classes
of maps from the `k`-fold loop spectrum of the sphere spectrum into `X` onto `π_{-k} X` that
takes sums to products. -/
theorem exists_equiv_homotopyClasses_iterate_loop_sphereSpectrum (k : ℕ) :
    ∀ X : SequentialSpectrum.{u},
      ∃ e : HomotopyClasses (loop^[k] sphereSpectrum.{u}) X ≃ X.homotopyGroup (-(k : ℤ)),
        ∀ f g, e (hoAdd X f g) = e f * e g := by
  induction k with
  | zero => exact fun X => ⟨sphereHomotopyClassesEquiv X, sphereHomotopyClassesEquiv_hoAdd X⟩
  | succ k ih =>
    intro X
    obtain ⟨e, he⟩ := ih X.suspension
    obtain ⟨a, ha⟩ := exists_equiv_homotopyClasses_loop (loop^[k] sphereSpectrum.{u}) X
    obtain ⟨c⟩ := nonempty_mulEquiv_homotopyGroup_of_eq X.suspension
      (show (-((k + 1 : ℕ) : ℤ)) + 1 = -(k : ℤ) by push_cast; ring)
    rw [Function.iterate_succ_apply']
    let d := ((X.suspensionHomotopyGroupEquiv (-((k + 1 : ℕ) : ℤ))).trans c).symm
    exact ⟨(a.trans e).trans d.toEquiv, fun f g =>
      (congrArg d ((congrArg e (ha f g)).trans (he _ _))).trans (map_mul d _ _)⟩

end SequentialSpectrum
