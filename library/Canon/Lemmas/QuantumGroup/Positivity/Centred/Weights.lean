/-
Maps of weighted spaces commuting with given operators.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Maps of a given degree commuting with given operators

## Main definitions

* `QuantumGroup.PositivityRoute.degreeMaps`: the endomorphisms that commute with the operators
  `T` and shift the weights `G` by a given integer.
* `QuantumGroup.PositivityRoute.commutant`, `QuantumGroup.PositivityRoute.commutantDegree`: the
  algebra of the endomorphisms that commute with the operators, and its maps of a given degree.
-/

namespace QuantumGroup.PositivityRoute

variable {K V S : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The endomorphisms that commute with the operators `T` and shift the weights by `δ`. -/
def degreeMaps (T : S → Module.End K V) (G : ℤ → Submodule K V) (δ : ℤ) :
    Submodule K (Module.End K V) where
  carrier := {φ | (∀ s x, φ (T s x) = T s (φ x)) ∧ ∀ y, ∀ x ∈ G y, φ x ∈ G (y + δ)}
  add_mem' {φ ψ} hφ hψ := ⟨fun s x => by simp [hφ.1, hψ.1],
    fun y x hx => add_mem (hφ.2 y x hx) (hψ.2 y x hx)⟩
  zero_mem' := ⟨fun s x => by simp, fun y x _ => zero_mem _⟩
  smul_mem' r φ hφ := ⟨fun s x => by simp [hφ.1],
    fun y x hx => Submodule.smul_mem _ r (hφ.2 y x hx)⟩

variable {T : S → Module.End K V} {G : ℤ → Submodule K V}

instance degreeMaps.gradedMonoid : SetLike.GradedMonoid (degreeMaps T G) where
  one_mem := ⟨fun _ _ => rfl, fun y x hx => by simpa using hx⟩
  mul_mem i j φ ψ hφ hψ := ⟨fun s x => by simp [hφ.1, hψ.1], fun y x hx => by
    rw [show y + (i + j) = y + j + i by ring]
    exact hφ.2 _ _ (hψ.2 y x hx)⟩

/-- The algebra of the endomorphisms that commute with the operators `T`. -/
def commutant (T : S → Module.End K V) : Subalgebra K (Module.End K V) :=
  Subalgebra.centralizer K (Set.range T)

theorem commutant_apply (φ : commutant T) (s : S) (x : V) :
    (φ : Module.End K V) (T s x) = T s ((φ : Module.End K V) x) :=
  (LinearMap.congr_fun (Subalgebra.mem_centralizer_iff K |>.1 φ.2 _ ⟨s, rfl⟩) x).symm

theorem mem_commutant_of_mem_degreeMaps {δ : ℤ} {φ : Module.End K V}
    (h : φ ∈ degreeMaps T G δ) : φ ∈ commutant T := by
  refine Subalgebra.mem_centralizer_iff K |>.2 ?_
  rintro _ ⟨s, rfl⟩
  exact LinearMap.ext fun x => (h.1 s x).symm

instance (T : S → Module.End K V) : Ring (commutant T) := Subalgebra.toRing _

/-- The endomorphisms of degree `δ`, inside the commutant. -/
def commutantDegree (T : S → Module.End K V) (G : ℤ → Submodule K V) (δ : ℤ) :
    Submodule K (commutant T) :=
  (degreeMaps T G δ).comap (commutant T).val.toLinearMap

theorem mem_commutantDegree {δ : ℤ} {φ : commutant T} : φ ∈ commutantDegree T G δ ↔
    ∀ y, ∀ x ∈ G y, (φ : Module.End K V) x ∈ G (y + δ) :=
  ⟨fun h => h.2, fun h => ⟨commutant_apply φ, h⟩⟩

instance commutantDegree.gradedMonoid : SetLike.GradedMonoid (commutantDegree T G) where
  one_mem := SetLike.one_mem_graded (degreeMaps T G)
  mul_mem _ _ _ _ hφ hψ := SetLike.mul_mem_graded (A := degreeMaps T G) hφ hψ

end QuantumGroup.PositivityRoute
