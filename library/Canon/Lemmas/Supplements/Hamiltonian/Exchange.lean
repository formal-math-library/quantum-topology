/-
Exchanging the two factors of a gluing.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Associativity
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite

/-!
# Exchanging the factors of a gluing

A subquotient of the product of two Hamiltonian algebras of powers of a group, glued along one
factor of each, is one of the product in the other order.

## Main definitions

* `Supplements.Hamiltonian.toFactor`, `Supplements.Hamiltonian.fromFactor`: an algebra as a
  morphism to or from one of its factors.
* `Supplements.Hamiltonian.exchange`: the exchange of the factors of the product.

## Main results

* `Supplements.Hamiltonian.exists_isSubquotient_exchange`: subquotients in the other order.
-/

noncomputable section

open TensorProduct HamiltonianAlgebra FurtherNotions.Hamiltonian

namespace Supplements.Hamiltonian

variable {G : ComplexAlgebraicGroup} {α β γ : Type} {symplectic : Prop}

/-- The algebra `X` as a morphism to its factor `i`. -/
abbrev toFactor (X : HamiltonianAlgebra (fun _ : α ↦ G) symplectic) (i : α) :
    HamiltonianAlgebra (Sum.elim (fun _ : {a // a ≠ i} ↦ G) fun _ : Unit ↦ G) symplectic :=
  (X.reindex (factorLast i)).split

/-- The algebra `X` as a morphism from its factor `i`. -/
abbrev fromFactor (X : HamiltonianAlgebra (fun _ : α ↦ G) symplectic) (i : α) :
    HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : {a // a ≠ i} ↦ G) symplectic :=
  (X.reindex ((Equiv.sumComm _ _).trans (factorLast i))).split

section

variable (X : HamiltonianAlgebra (fun _ : α ↦ G) symplectic)
  (Y : HamiltonianAlgebra (fun _ : β ↦ G) symplectic) (i : α) (j : β)

/-- The exchange of the factors of the product. -/
def exchange : (toFactor Y j).carrier ⊗[ℂ] (fromFactor X i).carrier ≃ₐ[ℂ]
    (toFactor X i).carrier ⊗[ℂ] (fromFactor Y j).carrier :=
  Algebra.TensorProduct.comm ℂ Y.carrier X.carrier

variable {X Y i j}

/-- The exchange of a product of maps of the factors. -/
theorem exchange_map (f : (toFactor Y j).carrier →ₐ[ℂ] (toFactor Y j).carrier)
    (g : (fromFactor X i).carrier →ₐ[ℂ] (fromFactor X i).carrier)
    (z : (toFactor Y j).carrier ⊗[ℂ] (fromFactor X i).carrier) :
    exchange X Y i j (Algebra.TensorProduct.map f g z) =
      Algebra.TensorProduct.map (g : (toFactor X i).carrier →ₐ[ℂ] (toFactor X i).carrier)
        (f : (fromFactor Y j).carrier →ₐ[ℂ] (fromFactor Y j).carrier) (exchange X Y i j z) :=
  DFunLike.congr_fun (Algebra.TensorProduct.ext' (fun _ _ ↦ rfl) :
    (exchange X Y i j).toAlgHom.comp (Algebra.TensorProduct.map f g) =
      (Algebra.TensorProduct.map g f).comp (exchange X Y i j).toAlgHom) z

/-- The moment ideals of the two orders correspond. -/
theorem exchange_mem_momentIdeal_iff
    (z : (toFactor Y j).carrier ⊗[ℂ] (fromFactor X i).carrier) :
    exchange X Y i j z ∈ momentIdeal (toFactor X i).underlying (fromFactor Y j).underlying ↔
      z ∈ momentIdeal (toFactor Y j).underlying (fromFactor X i).underlying := by
  have hmap : (momentIdeal (toFactor Y j).underlying (fromFactor X i).underlying).map
      (exchange X Y i j).toRingEquiv.toRingHom =
        momentIdeal (toFactor X i).underlying (fromFactor Y j).underlying := by
    rw [momentIdeal, momentIdeal, Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun p ↦ (map_add (exchange X Y i j) _ _).trans (add_comm _ _))
  rw [← hmap]
  exact Ideal.apply_mem_of_equiv_iff (f := (exchange X Y i j).toRingEquiv)

/-- The functions invariant modulo corresponding ideals correspond. -/
theorem exchange_mem_invariantsModulo_iff
    {I : Ideal ((toFactor X i).carrier ⊗[ℂ] (fromFactor Y j).carrier)}
    {I' : Ideal ((toFactor Y j).carrier ⊗[ℂ] (fromFactor X i).carrier)}
    (hI : ∀ z, exchange X Y i j z ∈ I ↔ z ∈ I')
    (z : (toFactor Y j).carrier ⊗[ℂ] (fromFactor X i).carrier) :
    exchange X Y i j z ∈ invariantsModulo (toFactor X i).underlying (fromFactor Y j).underlying I ↔
      z ∈ invariantsModulo (toFactor Y j).underlying (fromFactor X i).underlying I' :=
  forall_congr' fun k ↦ forall_congr' fun g ↦ by
    rw [← hI, map_sub]
    exact iff_of_eq (congrArg (· - exchange X Y i j z ∈ I) (exchange_map _ _ z).symm)

variable {Z : HamiltonianAlgebra (fun _ : γ ↦ G) symplectic} {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ}

/-- A subquotient of the product is one of the product in the other order. -/
theorem exists_isSubquotient_exchange
    {I : Ideal ((toFactor X i).carrier ⊗[ℂ] (fromFactor Y j).carrier)}
    {S M : Subalgebra ℂ ((toFactor X i).carrier ⊗[ℂ] (fromFactor Y j).carrier)}
    {π : M →ₐ[ℂ] (Z.reindex e).split.carrier}
    (h : IsSubquotient (outer (toFactor X i).underlying (fromFactor Y j).underlying)
      (Z.reindex e).split.underlying I S π)
    {I' : Ideal ((toFactor Y j).carrier ⊗[ℂ] (fromFactor X i).carrier)}
    {S' M' : Subalgebra ℂ ((toFactor Y j).carrier ⊗[ℂ] (fromFactor X i).carrier)}
    (hI : ∀ z, exchange X Y i j z ∈ I ↔ z ∈ I') (hS : ∀ z, exchange X Y i j z ∈ S ↔ z ∈ S')
    (hM : ∀ z, exchange X Y i j z ∈ M ↔ z ∈ M') :
    ∃ π' : M' →ₐ[ℂ] (Z.reindex ((Equiv.sumComm _ _).trans e)).split.carrier,
      IsSubquotient (outer (toFactor Y j).underlying (fromFactor X i).underlying)
        (Z.reindex ((Equiv.sumComm _ _).trans e)).split.underlying I' S' π' ∧
      ∀ (r' : M') (r : M), exchange X Y i j r'.1 = r.1 → π' r' = π r := by
  obtain ⟨hex, hker, hbr, hl, hr, hml, hmr⟩ := isSubquotient_outer_iff.1 h
  let φ : M' →ₐ[ℂ] M := ((exchange X Y i j).toAlgHom.comp M'.val).codRestrict _ fun z ↦
    (hM z.1).2 z.2
  have key : ∀ (w : (toFactor X i).carrier ⊗[ℂ] (fromFactor Y j).carrier)
      (x : (Z.reindex e).split.carrier) (v : (toFactor Y j).carrier ⊗[ℂ] (fromFactor X i).carrier),
      exchange X Y i j v = w → (∃ r : M, r.1 = w ∧ π r = x) →
        ∃ r : M', r.1 = v ∧ π.comp φ r = x := by
    rintro w x v rfl ⟨r, hr, rfl⟩
    exact ⟨⟨v, (hM v).1 (hr ▸ r.2)⟩, rfl, congrArg π (Subtype.ext hr.symm)⟩
  refine ⟨π.comp φ, isSubquotient_outer_iff.2 ⟨fun x ↦ ?_, fun z ↦ (hker _).trans (hI z.1),
    fun z w hz hw ↦ ?_, fun b g z ↦ ?_, fun a g z ↦ ?_, fun b ξ ↦ ?_, fun a ξ ↦ ?_⟩,
    fun r' r h ↦ congrArg π (Subtype.ext h)⟩
  · obtain ⟨r, hr, hr'⟩ := hex x
    obtain ⟨s, hs, hs'⟩ := key r.1 x ((exchange X Y i j).symm r.1)
      ((exchange X Y i j).apply_symm_apply _) ⟨r, rfl, hr'⟩
    exact ⟨s, (hS s.1).1 (by rw [hs, AlgEquiv.apply_symm_apply]; exact hr), hs'⟩
  · exact key _ _ _ (PoissonAlgebra.comm_tensorProduct_bracket _ _ _ _)
      (hbr (φ z) (φ w) ((hS _).2 hz) ((hS _).2 hw))
  · exact key _ _ _ (exchange_map _ _ _) (hr b g (φ z))
  · exact key _ _ _ (exchange_map _ _ _) (hl a g (φ z))
  · exact key _ _ _ rfl (hmr b ξ)
  · exact key _ _ _ rfl (hml a ξ)

end

end Supplements.Hamiltonian

end
