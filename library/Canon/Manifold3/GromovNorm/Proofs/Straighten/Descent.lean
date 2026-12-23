/-
Straightening on a complete hyperbolic 3-manifold.
-/
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Homotopy
import Canon.Lemmas.AlgebraicTopology.SimplexLift
import Canon.Lemmas.Hyperbolic.StructureTransport

/-!
# Straightening on a complete hyperbolic 3-manifold

An operator on the singular chains of hyperbolic 3-space that commutes with a group of isometries
acting freely and properly discontinuously descends to the chains of the quotient: a simplex is
lifted, the operator is applied and the result is projected. So straightening, and its chain
homotopy to the identity, are defined on every complete hyperbolic manifold.

## Main results

* `Manifold3.Straighten.descend_push`: the descended operator computed on any lift.
* `Manifold3.Straighten.straightenBase_single`: the straightening of a simplex from any lift.
* `Manifold3.Straighten.sbdry_homotopyBase`: straightening is homotopic to the identity.
-/

open Finsupp Hyperbolic SingularSubdivision

noncomputable section

namespace Manifold3.Straighten

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {n m : ℕ}

/-- The covering projection as a continuous map. -/
def projMap : C(UpperHalfSpace, X) :=
  ⟨S.proj, S.proj_isQuotientCoveringMap.isCoveringMap.continuous⟩

/-- A chosen lift of a singular simplex. -/
def simplexLift (σ : C(Splx n, X)) : C(Splx n, UpperHalfSpace) :=
  (S.proj_isQuotientCoveringMap.isCoveringMap.exists_stdSimplex_lift
    S.proj_isQuotientCoveringMap.surjective σ).choose

/-- The chosen lift projects to the simplex. -/
theorem projMap_comp_simplexLift (σ : C(Splx n, X)) : (projMap S).comp (simplexLift S σ) = σ :=
  ContinuousMap.ext (S.proj_isQuotientCoveringMap.isCoveringMap.exists_stdSimplex_lift
    S.proj_isQuotientCoveringMap.surjective σ).choose_spec

/-- A deck transformation does not change the projection. -/
theorem push_projMap_push {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ)
    (c : SChain UpperHalfSpace n) :
    push (projMap S) n (push (isometryMap g) n c) = push (projMap S) n c := by
  have hcomp : (projMap S).comp (isometryMap g) = projMap S := ContinuousMap.ext fun p =>
    S.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨⟨g, hg⟩, rfl⟩
  suffices h : push (projMap S) n ∘ₗ push (isometryMap g) n = push (projMap S) n from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, push_single]
  rw [← ContinuousMap.comp_assoc, hcomp]

/-- Every chain is the projection of a chain. -/
theorem exists_push_projMap_eq (c : SChain X n) :
    ∃ d : SChain UpperHalfSpace n, push (projMap S) n d = c := by
  refine ⟨lmapDomain ℤ ℤ (simplexLift S) c, ?_⟩
  suffices h : push (projMap S) n ∘ₗ lmapDomain ℤ ℤ (simplexLift S) = LinearMap.id from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp [lmapDomain_apply, mapDomain_single, push_single, projMap_comp_simplexLift]

/-- The operator on the chains of the quotient that an operator on the chains of hyperbolic space
defines: apply it to the chosen lifts and project. -/
def descend (T : SChain UpperHalfSpace n →ₗ[ℤ] SChain UpperHalfSpace m) :
    SChain X n →ₗ[ℤ] SChain X m :=
  push (projMap S) m ∘ₗ T ∘ₗ lmapDomain ℤ ℤ (simplexLift S)

/-- A descended equivariant operator can be computed on every lift. -/
theorem descend_push {T : SChain UpperHalfSpace n →ₗ[ℤ] SChain UpperHalfSpace m}
    (hT : ∀ g ∈ S.Γ, ∀ c, push (isometryMap g) m (T c) = T (push (isometryMap g) n c))
    (c : SChain UpperHalfSpace n) :
    descend S T (push (projMap S) n c) = push (projMap S) m (T c) := by
  suffices h : descend S T ∘ₗ push (projMap S) n = push (projMap S) m ∘ₗ T from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  obtain ⟨⟨g, hg⟩, hσ⟩ := S.proj_isQuotientCoveringMap.exists_smul_eq_of_stdSimplex_lifts
    (F := σ) (F' := simplexLift S ((projMap S).comp σ))
    (ContinuousMap.congr_fun (projMap_comp_simplexLift S _))
  have hlift : simplexLift S ((projMap S).comp σ) = (isometryMap g).comp σ :=
    ContinuousMap.ext hσ
  simp only [descend, LinearMap.comp_apply, push_single, lmapDomain_apply, mapDomain_single]
  rw [hlift, ← push_single (isometryMap g), ← hT g hg, push_projMap_push S hg]

/-- Straightening on the quotient. -/
def straightenBase (n : ℕ) : SChain X n →ₗ[ℤ] SChain X n :=
  descend S (straightenChain n)

/-- The straightening of a simplex is the projection of the straightening of any lift. -/
theorem straightenBase_single (σ : C(Splx n, UpperHalfSpace)) (a : ℤ) :
    straightenBase S n (single ((projMap S).comp σ) a) =
      single ((projMap S).comp (straighten σ)) a := by
  rw [← push_single, straightenBase, descend_push S fun g _ => push_straightenChain g,
    straightenChain_single, push_single]

/-- The chain homotopy on the quotient. -/
def homotopyBase (n : ℕ) : SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  descend S (homotopy n)

/-- The homotopy on the quotient is the projection of the homotopy on any lift. -/
theorem homotopyBase_push (c : SChain UpperHalfSpace n) :
    homotopyBase S n (push (projMap S) n c) = push (projMap S) (n + 1) (homotopy n c) :=
  descend_push S (fun g _ => push_homotopy g) c

/-- On the quotient straightening is chain homotopic to the identity. -/
theorem sbdry_homotopyBase (c : SChain X (n + 1)) :
    sbdry X (n + 1) (homotopyBase S (n + 1) c) + homotopyBase S n (sbdry X n c) =
      straightenBase S (n + 1) c - c := by
  obtain ⟨d, rfl⟩ := exists_push_projMap_eq S c
  rw [straightenBase, descend_push S (fun g _ => push_straightenChain g), homotopyBase_push,
    ← push_sbdry, ← push_sbdry, homotopyBase_push, ← map_add, sbdry_homotopy, map_sub]

end Manifold3.Straighten
