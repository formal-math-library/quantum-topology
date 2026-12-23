import Canon.Lemmas.StableHomotopy.LoopShift
import Canon.Lemmas.StableHomotopy.LoopSuspension
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The adjunction between suspension and loops of spectra

The suspension `X ↦ X ∧ S¹` and the loop spectrum `Z ↦ ΩZ` are adjoint functors on the category
of spectra: the unit is the map `X → Ω(X ∧ S¹)`, `x ↦ (u ↦ [x, u])`, and the counit is the
evaluation `ΩZ ∧ S¹ → Z`, `[p, u] ↦ p u`.  Both are weak equivalences, and the suspension of a weak
equivalence is a weak equivalence.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

variable (X Z : SequentialSpectrum.{u})

/-- The evaluation map `ΩZ ∧ S¹ → Z` of spectra, sending the class `[p, u]` of a loop and a time
to the point `p u`. -/
def loopCounit : Z.loop.suspension ⟶ Z where
  app n :=
    ⟨Quot.lift (fun q : Path (Z.base n) (Z.base n) × I => q.1 q.2) (by
        have key : ∀ q : Path (Z.base n) (Z.base n) × I, Z.loop.IsCollapsed I {0, 1} n q →
            q.1 q.2 = Z.base n := by
          rintro ⟨p, t⟩ (h | h | h)
          · exact congrArg (fun γ : Path (Z.base n) (Z.base n) => γ t) h
          · exact (congrArg p h).trans p.source
          · exact (congrArg p (Set.mem_singleton_iff.1 h)).trans p.target
        exact fun q q' h => (key q h.1).trans (key q' h.2).symm),
      continuous_quot_lift _ continuous_eval⟩
  app_base _ := rfl
  app_structMap _ _ := Quot.ind fun _ => rfl

/-- The evaluation map `ΩZ ∧ S¹ → Z` on the class of a loop and a time. -/
@[simp]
theorem loopCounit_app_mk (n : ℕ) (p : Path (Z.base n) (Z.base n)) (t : I) :
    Hom.app Z.loopCounit n (Z.loop.suspensionMk n (p, t)) = p t := rfl

variable {X Z} in
/-- The evaluation map `ΩZ ∧ S¹ → Z` is natural in the spectrum. -/
theorem loopCounit_naturality {Z' : SequentialSpectrum.{u}} (j : Z ⟶ Z') :
    suspensionMap (loopMap j) ≫ Z'.loopCounit = Z.loopCounit ≫ j :=
  hom_ext fun _ => Quot.ind fun _ => rfl

/-- The first triangle identity: `X ∧ S¹ → Ω(X ∧ S¹) ∧ S¹ → X ∧ S¹` is the identity. -/
theorem suspensionMap_loopUnit_loopCounit :
    suspensionMap X.loopUnit ≫ X.suspension.loopCounit = 𝟙 X.suspension :=
  hom_ext fun _ => Quot.ind fun _ => rfl

/-- The second triangle identity: `ΩZ → Ω(ΩZ ∧ S¹) → ΩZ` is the identity. -/
theorem loopUnit_loopMap_loopCounit :
    Z.loop.loopUnit ≫ loopMap Z.loopCounit = 𝟙 Z.loop :=
  hom_ext fun _ _ => Path.ext (funext fun _ => rfl)

/-- The suspension of spectra as a functor. -/
def suspensionFunctor : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj X := X.suspension
  map f := suspensionMap f
  map_id _ := hom_ext fun _ => Quot.ind fun _ => rfl
  map_comp _ _ := hom_ext fun _ => Quot.ind fun _ => rfl

/-- The loop spectrum as a functor. -/
def loopFunctor : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj Z := Z.loop
  map j := loopMap j
  map_id _ := hom_ext fun _ _ => Path.ext (funext fun _ => rfl)
  map_comp _ _ := hom_ext fun _ _ => Path.ext (funext fun _ => rfl)

/-- The suspension of spectra is left adjoint to the loop spectrum. -/
def suspensionLoopAdjunction : suspensionFunctor.{u} ⊣ loopFunctor.{u} :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun X => X.loopUnit, naturality := fun _ _ f => loopUnit_naturality f }
      counit := { app := fun Z => Z.loopCounit
                  naturality := fun _ _ j => loopCounit_naturality j }
      left_triangle := NatTrans.ext (funext fun X =>
        (Category.comp_id _).trans (X.suspensionMap_loopUnit_loopCounit))
      right_triangle := NatTrans.ext (funext fun Z =>
        (Category.comp_id _).trans (Z.loopUnit_loopMap_loopCounit)) }

/-- The evaluation map `ΩZ ∧ S¹ → Z` is a weak equivalence of spectra. -/
theorem weakEquivalences_loopCounit : weakEquivalences Z.loopCounit := by
  rw [← weakEquivalences_loopMap_iff]
  refine weakEquivalences.of_precomp _ _ Z.loop.weakEquivalences_loopUnit ?_
  rw [Z.loopUnit_loopMap_loopCounit]
  exact weakEquivalences.id_mem _

variable {X} in
/-- The suspension of a weak equivalence of spectra is a weak equivalence. -/
theorem weakEquivalences_suspensionMap {Y : SequentialSpectrum.{u}} (f : X ⟶ Y)
    (hf : weakEquivalences f) : weakEquivalences (suspensionMap f) := by
  rw [← weakEquivalences_loopMap_iff]
  refine weakEquivalences.of_precomp _ _ X.weakEquivalences_loopUnit ?_
  rw [← loopUnit_naturality]
  exact weakEquivalences.comp_mem _ _ hf Y.weakEquivalences_loopUnit

end SequentialSpectrum
