/-
Endomorphisms of surface groups given handle by handle.
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Data.Finite.Prod
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-!
# The surface group, handle by handle

* `Surface.surfaceGroup.ofHandles`: the homomorphism with given values at the handles.
* `Surface.surfaceGroup.prod_handles`: the relation.
* `Surface.surfaceGroup.precompAction`: the action of the automorphisms on the homomorphisms.
* `Surface.surfaceGroup.finite_monoidHom`: finitely many homomorphisms to a finite group.
-/

noncomputable section

namespace Surface

/-- The group presented by the surface relator of genus `g`. -/
abbrev surfaceGroup (g : ℕ) : Type := PresentedGroup {surfaceRelator g}

namespace surfaceGroup

variable {g : ℕ} {G : Type*} [Group G]

/-- The first generator of a handle. -/
def genA (i : Fin g) : surfaceGroup g := PresentedGroup.of (Sum.inl i)

/-- The second generator of a handle. -/
def genB (i : Fin g) : surfaceGroup g := PresentedGroup.of (Sum.inr i)

/-- A homomorphism from the free group carries the relator to the product of the commutators. -/
theorem lift_surfaceRelator (v : Fin g ⊕ Fin g → G) :
    FreeGroup.lift v (surfaceRelator g) =
      (List.ofFn fun i : Fin g =>
        v (.inl i) * v (.inr i) * (v (.inl i))⁻¹ * (v (.inr i))⁻¹).prod := by
  simp [surfaceRelator, map_list_prod, List.map_ofFn, Function.comp_def]

/-- **The relation**: the commutators of the handles multiply to `1`. -/
theorem prod_handles :
    (List.ofFn fun i : Fin g => genA i * genB i * (genA i)⁻¹ * (genB i)⁻¹).prod = 1 := by
  have h :
      FreeGroup.lift (PresentedGroup.of (rels := {surfaceRelator g})) (surfaceRelator g) = 1 := by
    rw [show FreeGroup.lift (PresentedGroup.of (rels := {surfaceRelator g})) =
      PresentedGroup.mk {surfaceRelator g} from FreeGroup.ext_hom _ _ fun _ => by
        rw [FreeGroup.lift_apply_of]; rfl]
    exact PresentedGroup.one_of_mem rfl
  rwa [lift_surfaceRelator] at h

/-- The homomorphism with the given values at the handles, whose commutators multiply to `1`. -/
def ofHandles (α β : Fin g → G)
    (h : (List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod = 1) : surfaceGroup g →* G :=
  PresentedGroup.toGroup (f := Sum.elim α β) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, lift_surfaceRelator]
    exact h

/-- The value at a first generator. -/
@[simp]
theorem ofHandles_genA (α β : Fin g → G) (h) (i : Fin g) : ofHandles α β h (genA i) = α i :=
  PresentedGroup.toGroup.of _

/-- The value at a second generator. -/
@[simp]
theorem ofHandles_genB (α β : Fin g → G) (h) (i : Fin g) : ofHandles α β h (genB i) = β i :=
  PresentedGroup.toGroup.of _

/-- A homomorphism is determined by its values at the handles. -/
theorem hom_ext {φ ψ : surfaceGroup g →* G} (hA : ∀ i, φ (genA i) = ψ (genA i))
    (hB : ∀ i, φ (genB i) = ψ (genB i)) : φ = ψ :=
  PresentedGroup.ext (Sum.rec hA hB)

/-- The handles generate. -/
theorem induction_on {P : surfaceGroup g → Prop} (x : surfaceGroup g) (hA : ∀ i, P (genA i))
    (hB : ∀ i, P (genB i)) (one : P 1) (mul : ∀ x y, P x → P y → P (x * y))
    (inv : ∀ x, P x → P x⁻¹) : P x := by
  have h : x ∈ Subgroup.closure
      (Set.range (PresentedGroup.of : _ → surfaceGroup g)) := by
    rw [PresentedGroup.closure_range_of]
    exact Subgroup.mem_top x
  induction h using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i | i, rfl⟩ := hy
    · exact hA i
    · exact hB i
  | one => exact one
  | mul y z _ _ hy hz => exact mul y z hy hz
  | inv y _ hy => exact inv y hy

/-- There are finitely many homomorphisms to a finite group. -/
theorem finite_monoidHom [Finite G] : Finite (surfaceGroup g →* G) :=
  Finite.of_injective (fun φ => (fun i => φ (genA i), fun i => φ (genB i))) fun φ ψ h => by
    simp only [Prod.mk.injEq, funext_iff] at h
    exact hom_ext h.1 h.2

/-- An automorphism from two endomorphisms inverse to each other at the handles. -/
def autOfInverse (φ ψ : surfaceGroup g →* surfaceGroup g)
    (h₁ : ∀ i, ψ (φ (genA i)) = genA i) (h₂ : ∀ i, ψ (φ (genB i)) = genB i)
    (h₃ : ∀ i, φ (ψ (genA i)) = genA i) (h₄ : ∀ i, φ (ψ (genB i)) = genB i) :
    MulAut (surfaceGroup g) :=
  MonoidHom.toMulEquiv φ ψ (hom_ext h₁ h₂) (hom_ext h₃ h₄)

/-- The automorphism from two inverse endomorphisms applied to an element. -/
@[simp]
theorem autOfInverse_apply (φ ψ : surfaceGroup g →* surfaceGroup g) (h₁ h₂ h₃ h₄)
    (x : surfaceGroup g) : autOfInverse φ ψ h₁ h₂ h₃ h₄ x = φ x := rfl

/-- Automorphisms act on the homomorphisms to a group by composition with the inverse. -/
def precompAction (g : ℕ) (T : Type) [Group T] :
    MulAut (surfaceGroup g) →* Equiv.Perm (surfaceGroup g →* T) where
  toFun α :=
    { toFun := fun φ => φ.comp α.symm.toMonoidHom
      invFun := fun φ => φ.comp α.toMonoidHom
      left_inv := fun φ => MonoidHom.ext fun x => by simp
      right_inv := fun φ => MonoidHom.ext fun x => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A product of conjugates by one element is the conjugate of the product. -/
theorem prod_ofFn_conj (u : G) {n : ℕ} (f : Fin n → G) :
    (List.ofFn fun i => u * f i * u⁻¹).prod = u * (List.ofFn f).prod * u⁻¹ := by
  have h := map_list_prod (MulAut.conj u) (List.ofFn f)
  rw [List.map_ofFn] at h
  simpa [Function.comp_def] using h.symm

end surfaceGroup

end Surface
