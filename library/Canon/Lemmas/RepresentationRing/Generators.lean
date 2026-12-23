/-
The operators of the generators on a representation of `U_h(sl₂)`.
-/
import Canon.Lemmas.RepresentationRing.Linear
import Canon.Lemmas.RepresentationRing.Unique
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Representation

/-!
# The operators of `H`, `E` and `F`

A representation of `U_h(sl₂)` is determined by the operators of the generators `H`, `E` and `F`.  A
linear equivalence that commutes with them is an isomorphism of representations, and a submodule
that is stable under them is a subrepresentation.

## Main results

* `ComparisonTheorems.RepresentationRing.isTriple_op`: the operators satisfy the relations.
* `ComparisonTheorems.RepresentationRing.equivOfOperators`: isomorphisms of representations.
* `ComparisonTheorems.RepresentationRing.smul_mem_of_op_mem`: subrepresentations.
* `ComparisonTheorems.RepresentationRing.exists_equiv_of_mem_irreducibleClass`: the operators on an
  irreducible representation.
-/

open PowerSeries QuantumSl2 QuantumSl2.UhRibbon SharedLemmasB.HadicSlTwo

noncomputable section

namespace ComparisonTheorems.RepresentationRing

variable (M : Type*) [AddCommGroup M] [Module ℚ⟦X⟧ M] [Module Uh M] [IsScalarTower ℚ⟦X⟧ Uh M]

/-- The operator of a generator of `U_h(sl₂)` on a representation. -/
def op (g : Generator) : Module.End ℚ⟦X⟧ M :=
  Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ M (gen 0 g : Uh)

variable {M}

/-- The operator of a generator is the action of the generator. -/
theorem op_apply (g : Generator) (x : M) : op M g x = (gen 0 g : Uh) • x :=
  rfl

variable [Module.Free ℚ⟦X⟧ M] [Module.Finite ℚ⟦X⟧ M]

variable (M) in
/-- The operators of the generators satisfy the relations. -/
theorem isTriple_op : IsTriple (op M .E) (op M .F) (op M .H) :=
  isTriple_algHom (Algebra.lsmul ℚ⟦X⟧ ℚ⟦X⟧ M)

section Equiv

variable {N : Type*} [AddCommGroup N] [Module ℚ⟦X⟧ N] [Module Uh N] [IsScalarTower ℚ⟦X⟧ Uh N]
  [Module.Free ℚ⟦X⟧ N] [Module.Finite ℚ⟦X⟧ N]

/-- A linear map that commutes with the operators of the generators is a homomorphism of
representations. -/
theorem map_smul_of_op {θ : M →ₗ[ℚ⟦X⟧] N} (hθ : ∀ g x, θ (op M g x) = op N g (θ x)) (u : Uh)
    (x : M) : θ (u • x) = u • θ x :=
  map_smul_of_generators (S := Set.range fun g => (gen 0 g : Uh))
    (fun _ _ h => TensorPower.hom_ext fun i g => Subsingleton.elim 0 i ▸ h _ ⟨g, rfl⟩)
    (by rintro _ ⟨g, rfl⟩ x; exact hθ g x) u x

/-- A linear equivalence that commutes with the operators of the generators is an isomorphism of
representations. -/
def equivOfOperators (θ : M ≃ₗ[ℚ⟦X⟧] N) (hθ : ∀ g x, θ (op M g x) = op N g (θ x)) : M ≃ₗ[Uh] N :=
  { θ with map_smul' := map_smul_of_op (θ := θ.toLinearMap) hθ }

end Equiv

/-- A submodule over `ℚ⟦X⟧` that is stable under the generators is stable under `U_h(sl₂)`. -/
theorem smul_mem_of_op_mem {W : Submodule ℚ⟦X⟧ M} (hW : ∀ g, ∀ x ∈ W, op M g x ∈ W) (u : Uh)
    {x : M} (hx : x ∈ W) : u • x ∈ W := by
  obtain ⟨ρ, hE, hF, hH⟩ := exists_algHom (isTriple_of_injective (isTriple_op M)
    W.injective_subtype (e' := (op M .E).restrict (hW .E)) (f' := (op M .F).restrict (hW .F))
    (h' := (op M .H).restrict (hW .H)) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  let _ : Module Uh W := Module.compHom W ρ.toRingHom
  have hρ : ∀ (u : Uh) (y : W), u • y = ρ u y := fun _ _ => rfl
  have : IsScalarTower ℚ⟦X⟧ Uh W := ⟨fun a u y => by
    rw [hρ, hρ, map_smul, LinearMap.smul_apply]⟩
  have key := map_smul_of_op (θ := W.subtype) (fun g y => by
    rw [op_apply (M := W), hρ]
    cases g
    · rw [hH]; rfl
    · rw [hE]; rfl
    · rw [hF]; rfl) u ⟨x, hx⟩
  rw [Submodule.subtype_apply, Submodule.subtype_apply] at key
  exact key ▸ Subtype.prop _

/-- The operators of the generators on an irreducible representation of rank `n + 1` are those of
`V_n` in a suitable basis. -/
theorem exists_equiv_of_mem_irreducibleClass {n : ℕ} {V : FinRep} (hV : V ∈ irreducibleClass n) :
    ∃ θ : V ≃ₗ[ℚ⟦X⟧] (Fin (n + 1) → ℚ⟦X⟧), ∀ g x,
      θ (op V g x) = (repGen n (0, g)).mulVec (θ x) :=
  exists_equiv_of_irreducible (isTriple_op V) hV.2 fun W hW hg => by
    have key := hV.1.2 { W with smul_mem' := fun u _ hx => smul_mem_of_op_mem hg u hx } hW
    refine key.imp (fun h => ?_) fun h => ?_
    · exact SetLike.ext fun x => SetLike.ext_iff.1 h x
    · exact SetLike.ext fun x => SetLike.ext_iff.1 h x

end ComparisonTheorems.RepresentationRing

end
