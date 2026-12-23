import Canon.Published3.SpinSystem.LocalObservables

/-!
# Elements and maps of the algebra of local observables

Every local observable is an operator of a finite set of sites, and compatible maps of the algebras
of the finite sets of sites define maps of the algebra of local observables.

* `Published3.LocalObservables.exists_of`, `Published3.LocalObservables.exists_of₂`: elements as
  operators of a finite set of sites.
* `Published3.LocalObservables.of_injective`: the algebras of finite sets of sites are subalgebras.
* `Published3.LocalObservables.liftLinear`, `Published3.LocalObservables.lift`: maps out of it.
* `Published3.LocalObservables.hom_ext`: such maps are determined on the finite sets of sites.
-/

open Quantum.Lattice Published3.SpinSystem

namespace Published3.LocalObservables

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {X Y : Finset V}

/-- The embeddings are compatible with the inclusions `x ↦ x ⊗ 1`. -/
theorem of_includeOp (h : X ⊆ Y) (x : VolumeOp d X) : of Y (includeOp h x) = of X x :=
  StarDirectLimit.of_apply (fun _ _ h => inclusion (d := d) h) h x

/-- The embeddings are compatible with the inclusions `x ↦ x ⊗ 1`. -/
theorem of_inclusion (h : X ⊆ Y) (x : VolumeOp d X) : of Y (inclusion h x) = of X x :=
  of_includeOp h x

/-- Every element lies in the algebra of a finite set of sites. -/
theorem exists_of (a : LocalObservables d) : ∃ X x, of X x = a :=
  StarDirectLimit.exists_of (fun _ _ h => inclusion (d := d) h) a

/-- Two elements lie in the algebra of a common finite set of sites. -/
theorem exists_of₂ (a b : LocalObservables d) : ∃ X x y, of X x = a ∧ of X y = b := by
  obtain ⟨X, x, rfl⟩ := exists_of a
  obtain ⟨Y, y, rfl⟩ := exists_of b
  exact ⟨X ∪ Y, _, _, of_includeOp Finset.subset_union_left x,
    of_includeOp Finset.subset_union_right y⟩

/-- An element lies in the algebra of a finite set of sites that contains any given one. -/
theorem exists_of_superset (a : LocalObservables d) (X : Finset V) :
    ∃ Y x, X ⊆ Y ∧ of Y x = a := by
  obtain ⟨Y, x, rfl⟩ := exists_of a
  exact ⟨X ∪ Y, _, Finset.subset_union_left, of_includeOp Finset.subset_union_right x⟩

/-- The algebras of the finite sets of sites are subalgebras if every site has a level. -/
theorem of_injective [∀ x, NeZero (d x)] (X : Finset V) : Function.Injective (of (d := d) X) :=
  StarDirectLimit.of_injective (fun _ _ h => inclusion (d := d) h)
    (fun _ _ h => inclusion_injective (d := d) h) X

/-- Compatible linear maps of the algebras of the finite sets of sites define a linear map of the
algebra of local observables. -/
noncomputable def liftLinear {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (g : ∀ X : Finset V, VolumeOp d X →ₗ[ℂ] M)
    (hg : ∀ (X Y : Finset V) (h : X ⊆ Y) x, g Y (includeOp h x) = g X x) :
    LocalObservables d →ₗ[ℂ] M :=
  StarDirectLimit.liftLinear (fun _ _ h => inclusion (d := d) h) g hg

/-- The linear map defined by a compatible family on the algebra of a finite set of sites. -/
theorem liftLinear_of {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (g : ∀ X : Finset V, VolumeOp d X →ₗ[ℂ] M)
    (hg : ∀ (X Y : Finset V) (h : X ⊆ Y) x, g Y (includeOp h x) = g X x) (X : Finset V)
    (x : VolumeOp d X) : liftLinear g hg (of X x) = g X x := rfl

/-- Compatible star homomorphisms of the algebras of the finite sets of sites define a star
homomorphism of the algebra of local observables. -/
noncomputable def lift {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    (g : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] B)
    (hg : ∀ (X Y : Finset V) (h : X ⊆ Y) x, g Y (includeOp h x) = g X x) :
    LocalObservables d →⋆ₐ[ℂ] B :=
  StarDirectLimit.lift (fun _ _ h => inclusion (d := d) h) g hg

/-- The star homomorphism defined by a compatible family on the algebra of a finite set of sites. -/
theorem lift_of {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    (g : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] B)
    (hg : ∀ (X Y : Finset V) (h : X ⊆ Y) x, g Y (includeOp h x) = g X x) (X : Finset V)
    (x : VolumeOp d X) : lift g hg (of X x) = g X x := rfl

/-- Two star homomorphisms that agree on the algebras of the finite sets of sites are equal. -/
theorem hom_ext {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] {f g : LocalObservables d →⋆ₐ[ℂ] B}
    (h : ∀ X x, f (of X x) = g (of X x)) : f = g :=
  StarAlgHom.ext fun a => by
    obtain ⟨X, x, rfl⟩ := exists_of a
    exact h X x

/-- Two linear maps that agree on the algebras of the finite sets of sites are equal. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : LocalObservables d →ₗ[ℂ] M}
    (h : ∀ X x, f (of X x) = g (of X x)) : f = g :=
  LinearMap.ext fun a => by
    obtain ⟨X, x, rfl⟩ := exists_of a
    exact h X x

/-- The normalised trace on the algebra of a finite set of sites. -/
theorem normalizedTrace_of [∀ x, NeZero (d x)] (X : Finset V) (x : VolumeOp d X) :
    normalizedTrace (of X x) = (∑ u, opMatrix x u u) / Fintype.card (∀ x : X, Fin (d x)) :=
  trace_eq_mean (volumeTrace X) volumeTrace_one volumeTrace_mul_comm x

end Published3.LocalObservables
