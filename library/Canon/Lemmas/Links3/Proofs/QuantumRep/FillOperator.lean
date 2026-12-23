import Canon.Lemmas.Links3.Proofs.QuantumRep.PuncturedNullSkeins
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ForgetPuncture
import Canon.Published3.QuantumRep.FillOperator

/-!
# Filling punctures in operator algebras

The algebra `Canon.QuantumRep.OperatorAlgebra` of a surface without boundary is a quotient of the
official operator algebra, the skein algebra modulo the radical.  The quotient maps carry the
official homomorphism of filling punctures to `Canon.QuantumRep.fillOperator`.  For a connected
closed surface with finitely many punctures and a parameter of order `2 p`, `p ≥ 3`, they are
isomorphisms.

## Main definitions

* `Published3.Links.FillOperator.toOperator`: the quotient map.

## Main results

* `Published3.Links.FillOperator.toOperator_fillOperator`: the homomorphisms of filling punctures.
* `Published3.Links.FillOperator.bijective_toOperator_of_closed`,
  `Published3.Links.FillOperator.bijective_toOperator_of_punctured`: closed and punctured surfaces.
-/

open Function Module Set
open Skein Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.FillOperator

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [SecondCountableTopology F]
  (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) {o' : Canon.ManifoldOrientation (𝓡 2) F}
  (h : o.toOther = o')

/-- The map of skein algebras that sends the class of a framed link to the class of the same framed
link, for an orientation `o'` that is `o` in another form. -/
def toSkein : SkeinAlgebra o ℂ A →ₐ[ℂ] Canon.SkeinAlgebra o' ℂ A :=
  (Canon.SkeinAlgebra.inducedMap ℂ A contMDiff_id injective_id
    (h ▸ Canon.isOrientationPreserving_id o.toOther)).comp
      (skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin).symm.toAlgHom

/-- The map of skein algebras is the isomorphism between them. -/
theorem toSkein_rfl (x : SkeinAlgebra o ℂ A) :
    toSkein o A rfl x = (skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin).symm x :=
  Canon.SkeinAlgebra.map_id_apply _

/-- The skeins of the radical go to null skeins. -/
theorem toSkein_mem_nullSkeinIdeal {x : SkeinAlgebra o ℂ A}
    (hx : x ∈ QuantumRep.radical (thickenedOrientation o) A) :
    toSkein o A h x ∈ Canon.QuantumRep.nullSkeinIdeal o' ℂ A := by
  subst h
  rw [toSkein_rfl]
  refine NullSkeins.mem_nullSkeinIdeal_of_mem_radical o A ?_
  rwa [AlgEquiv.apply_symm_apply]

/-- **The quotient map**: the class of a skein goes to the class of the same skein. -/
def toOperator :
    (QuantumRep.radicalIdeal o A).ringCon.Quotient →ₐ[ℂ] Canon.QuantumRep.OperatorAlgebra o' ℂ A :=
  (QuantumRep.radicalIdeal o A).ringCon.liftₐ
    ((Ideal.Quotient.mkₐ ℂ (Canon.QuantumRep.nullSkeinIdeal o' ℂ A)).comp (toSkein o A h))
    fun x y hxy => Ideal.Quotient.eq.2 (map_sub (toSkein o A h) x y ▸
      toSkein_mem_nullSkeinIdeal o A h (QuantumRep.mem_radicalIdeal.1
        ((TwoSidedIdeal.rel_iff _ _ _).1 hxy)))

/-- The map of skein algebras carries the official map of an inclusion to the other one. -/
theorem toSkein_mapAlgHom (U : TopologicalSpace.Opens F)
    (x : SkeinAlgebra (o.restrictOpens U) ℂ A) :
    toSkein o A rfl (SkeinAlgebra.mapAlgHom (R := ℂ) (A := A) contMDiff_subtype_val
        Subtype.val_injective (o.restrictOpens_preserves U) x) =
      Canon.SkeinAlgebra.inducedMap ℂ A contMDiff_subtype_val Subtype.val_injective
        (o.toOther.isOrientationPreserving_restrict U) (toSkein (o.restrictOpens U) A
          (Manifold.Orientation.toOther_restrictOpens o U) x) := by
  obtain ⟨z, rfl⟩ := (skeinAlgebraEquiv ℂ A (o.restrictOpens U)
    finrank_euclideanSpace_fin).surjective x
  have hv : Canon.IsOrientationPreserving (o.restrictOpens U).toOther o.toOther Subtype.val :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).2 (o.restrictOpens_preserves U)
  have h1 := SkeinAction.skeinAlgebraEquiv_inducedMap (o.restrictOpens U)
    finrank_euclideanSpace_fin ℂ A o finrank_euclideanSpace_fin contMDiff_subtype_val
    Subtype.val_injective hv z
  rw [toSkein_rfl]
  refine ((AlgEquiv.symm_apply_eq _).2 h1.symm).trans ?_
  rw [toSkein, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  exact Canon.SkeinAlgebra.map_map contMDiff_subtype_val Subtype.val_injective
    (o.toOther.isOrientationPreserving_restrict U) contMDiff_id injective_id
    (Manifold.Orientation.toOther_restrictOpens o U ▸ Canon.isOrientationPreserving_id _) z

/-- **Filling punctures.**  The quotient maps carry the official homomorphism of filling the
punctures `P` to that of the other operator algebras. -/
theorem toOperator_fillOperator (P : Finset F) (x : (QuantumRep.radicalIdeal
      (o.restrictOpens (Canon.QuantumRep.puncturedOpens P)) A).ringCon.Quotient) :
    toOperator o A (o' := o.toOther) rfl
        (Published3.QuantumRep.fillOperator o (Canon.QuantumRep.puncturedOpens P) A x) =
      Canon.QuantumRep.fillOperator (P := P) o.toOther ℂ A
        (toOperator (o.restrictOpens (Canon.QuantumRep.puncturedOpens P)) A
          (Manifold.Orientation.toOther_restrictOpens o _) x) := by
  obtain ⟨y, rfl⟩ := QuantumRep.radicalQuotientMk_surjective _ A x
  exact congrArg (Ideal.Quotient.mk (Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A))
    (toSkein_mapAlgHom o A _ y)

/-- The quotient map is an isomorphism if all null skeins lie in the radical. -/
theorem bijective_toOperator (H : ∀ x ∈ Canon.QuantumRep.nullSkeinIdeal o.toOther ℂ A,
    skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin x ∈
      QuantumRep.radical (thickenedOrientation o) A) : Bijective (toOperator o A h) := by
  subst h
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := QuantumRep.radicalQuotientMk_surjective _ A x
    have h1 := H (toSkein o A rfl y) (Ideal.Quotient.eq_zero_iff_mem.1 hx)
    rw [toSkein_rfl, AlgEquiv.apply_symm_apply] at h1
    exact (QuantumRep.radicalQuotientMk_eq_iff.2 ((sub_zero y).symm ▸ h1)).trans (map_zero _)
  · intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨QuantumRep.radicalQuotientMk o A (skeinAlgebraEquiv ℂ A o finrank_euclideanSpace_fin x),
      congrArg (Ideal.Quotient.mk _) ?_⟩
    exact (toSkein_rfl o A _).trans (AlgEquiv.symm_apply_apply _ _)

section Closed

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
  (S : BordismB.ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
  [SecondCountableTopology S.carrier]
include hp hA

/-- **Closed surfaces.**  For a connected closed surface the quotient map is an isomorphism. -/
theorem bijective_toOperator_of_closed :
    Bijective (toOperator S.orientation A (o' := S.orientation.toOther) rfl) :=
  bijective_toOperator _ A _ fun _ => (NullSkeins.mem_nullSkeinIdeal_iff_of_closed hp hA S).1

/-- **Punctured surfaces.**  For a connected closed surface without finitely many points the
quotient map is an isomorphism. -/
theorem bijective_toOperator_of_punctured (P : Finset S.carrier) :
    Bijective (toOperator (S.orientation.restrictOpens (Canon.QuantumRep.puncturedOpens P)) A
      (Manifold.Orientation.toOther_restrictOpens S.orientation _)) := by
  have key : ∀ U, QuantumRep.punctured (P : Set S.carrier) = U →
      Bijective (toOperator (S.orientation.restrictOpens U) A
        (Manifold.Orientation.toOther_restrictOpens S.orientation U)) := by
    rintro _ rfl
    exact bijective_toOperator _ A _ fun _ =>
      (PuncturedNullSkeins.mem_nullSkeinIdeal_iff_of_punctured hp hA S P.finite_toSet).1
  exact key _ (TopologicalSpace.Opens.ext (congrArg compl P.finite_toSet.isClosed.closure_eq))

end Closed

end Published3.Links.FillOperator
