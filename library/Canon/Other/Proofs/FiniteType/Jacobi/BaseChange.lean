import Canon.Other.Proofs.FiniteType.JacobiSpace
import Mathlib.Data.Finsupp.SMul

/-!
# Change of coefficients in spaces of Jacobi diagrams

A homomorphism of coefficient rings acts on combinations of diagrams coefficient by coefficient.
The relations have coefficients `1` and `-1`, so they are carried to relations.

## Main definitions

* `Canon.FiniteType.JacobiModule.mapCoeff`: the induced semilinear map between modules of diagrams.
-/

namespace Canon.FiniteType

variable {R S : Type*} [CommRing R] [CommRing S] {X : Skeleton} {C : Type*}

/-- A ring homomorphism carries the relations between Jacobi diagrams to relations. -/
theorem mapRange_mem_jacobiRelations (f : R →+* S) {r : JacobiDiagram X C →₀ R}
    (h : r ∈ jacobiRelations R) :
    r.mapRange f (map_zero f) ∈ jacobiRelations S := by
  rcases h with ((⟨D, D', e, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, he, rfl⟩) |
    ⟨T, x, p, hp, rfl⟩
  · exact Or.inl <| Or.inl <| Or.inl ⟨D, D', e, by
      simp [Finsupp.mapRange_sub, Finsupp.mapRange_single]⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨D, w, by
      simp [Finsupp.mapRange_add, Finsupp.mapRange_single]⟩
  · exact Or.inl <| Or.inr ⟨D, u, i, w, j, huw, he, by
      simp [Finsupp.mapRange_add, Finsupp.mapRange_single]⟩
  · exact Or.inr ⟨T, x, p, hp, by
      simp [Finsupp.mapRange_add, Finsupp.mapRange_sub, Finsupp.mapRange_single]⟩

namespace JacobiModule

variable {P : JacobiDiagram X C → Prop}

/-- Change of coefficients along a ring homomorphism `f`: a combination of diagrams goes to the
combination of the same diagrams with `f` applied to every coefficient.

-/
noncomputable def mapCoeff (f : R →+* S) : JacobiModule R P →ₛₗ[f] JacobiModule S P :=
  (jacobiRelationSubmodule R P).liftQ
    { toFun := fun r => JacobiModule.ofCombination (r.mapRange f (map_zero f))
      map_add' := fun r r' => by rw [Finsupp.mapRange_add (map_add f), map_add]
      map_smul' := fun c r => by
        rw [Finsupp.mapRange_smul' c (f c) r fun x => by simp, map_smul] } <| by
    rw [jacobiRelationSubmodule, Submodule.span_le]
    intro r hr
    refine JacobiModule.ofCombination_eq_zero ?_
    rw [Finsupp.mapDomain_mapRange _ _ _ _ (map_add f)]
    exact mapRange_mem_jacobiRelations f hr

/-- Change of coefficients fixes the class of each diagram. -/
@[simp]
theorem mapCoeff_mk (f : R →+* S) (D : JacobiDiagram X C) (h : P D) :
    mapCoeff f (mk D h : JacobiModule R P) = mk D h := by
  change ofCombination ((Finsupp.single ⟨D, h⟩ (1 : R)).mapRange f (map_zero f)) = _
  rw [Finsupp.mapRange_single, map_one]
  rfl

/-- Change of coefficients on a combination of diagrams. -/
theorem mapCoeff_ofCombination (f : R →+* S) (r : {D // P D} →₀ R) :
    mapCoeff f (ofCombination r : JacobiModule R P) =
      ofCombination (r.mapRange f (map_zero f)) :=
  rfl

/-- A semilinear map out of a module of Jacobi diagrams is fixed by its values on diagrams. -/
theorem semilinearMap_ext {M : Type*} [AddCommGroup M] [Module S M] {f : R →+* S}
    {g h : JacobiModule R P →ₛₗ[f] M} (e : ∀ D hD, g (mk D hD) = h (mk D hD)) : g = h := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨r, rfl⟩ : ∃ r, ofCombination r = u := Submodule.Quotient.mk_surjective _ u
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add r r' hr hr' => simp [map_add, hr, hr']
  | single D c =>
    simp only [← Finsupp.smul_single_one D c, map_smulₛₗ, RingHom.id_apply]
    exact congrArg (f c • ·) (e D.1 D.2)

end JacobiModule

end Canon.FiniteType
