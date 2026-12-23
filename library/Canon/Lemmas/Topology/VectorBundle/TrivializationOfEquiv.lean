import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Trivializations from bijections with a product

A bijection from the total space of a family of types over `X` onto a product `X × F` that commutes
with the projections to `X` is a trivialization over all of `X` once the total space is given the
topology induced by the bijection.
-/

open Bundle

namespace Bundle.Trivialization

variable {X : Type*} {F : Type*} {R : Type*} {E : X → Type*} [TopologicalSpace X]
  [TopologicalSpace F]

/-- A bijection `φ` from the total space of the family `E` onto `X × F` that commutes with the
projections to `X`, as a trivialization over all of `X` for the topology induced by `φ` on the total
space. -/
def ofEquivProd (φ : TotalSpace R E ≃ X × F) (hφ : ∀ z, (φ z).1 = z.proj) :
    @Trivialization X F (TotalSpace R E) _ _ (TopologicalSpace.induced φ inferInstance) (π R E) :=
  letI : TopologicalSpace (TotalSpace R E) := TopologicalSpace.induced φ inferInstance
  { toOpenPartialHomeomorph := (φ.toHomeomorphOfIsInducing ⟨rfl⟩).toOpenPartialHomeomorph
    baseSet := Set.univ
    open_baseSet := isOpen_univ
    source_eq := rfl
    target_eq := Set.univ_prod_univ.symm
    proj_toFun z _ := hφ z }

/-- The trivialization `ofEquivProd φ hφ` acts on points as `φ`. -/
@[simp]
theorem ofEquivProd_apply (φ : TotalSpace R E ≃ X × F) (hφ : ∀ z, (φ z).1 = z.proj)
    (z : TotalSpace R E) :
    letI : TopologicalSpace (TotalSpace R E) := TopologicalSpace.induced φ inferInstance
    ofEquivProd φ hφ z = φ z :=
  rfl

/-- The base set of the trivialization `ofEquivProd φ hφ` is the whole base. -/
@[simp]
theorem baseSet_ofEquivProd (φ : TotalSpace R E ≃ X × F) (hφ : ∀ z, (φ z).1 = z.proj) :
    letI : TopologicalSpace (TotalSpace R E) := TopologicalSpace.induced φ inferInstance
    (ofEquivProd φ hφ).baseSet = Set.univ :=
  rfl

end Bundle.Trivialization
