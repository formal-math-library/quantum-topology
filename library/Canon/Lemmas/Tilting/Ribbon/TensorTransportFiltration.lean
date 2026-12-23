/-
Transport of the filtration of the lattice of a tensor product from Kashiwara's coproduct to the
coproduct of the Hopf algebra structure.
-/
import Canon.Lemmas.Tilting.FiltrationTransport
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum
import Canon.Lemmas.Tilting.Ribbon.TensorTransport

/-!
# The lattice of `V(n) ⊗ V(m)` for the Hopf algebra structure and its filtrations

Let `U_A'` be Lusztig's form over `A' = ℚ[q, q⁻¹]` of the generic quantum group of the root
lattice datum.  The lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product module `V(n) ⊗ V(m)` of the
Hopf algebra `U_q(𝔤)` is stable under `U_A'`.  The transport `θ = c ⊗ c`
(`Tilting.tensorTransport`) maps the same lattice of `V(n) ⊗ V(m)` with Kashiwara's coproduct
onto it, and the bar involution `c` of `V(z)` preserves the lattice `V_A'(z) = U_A' v_z`; both are
semilinear for the bar involution of `U_A'`.  Hence a filtration of the first lattice by
submodules over `U_A'` with subquotients among the `V_A'(z)` gives such a filtration of the
second.

## Main definitions

* `Tilting.tensorModuleRationalForm C n m`: the lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product
  module of the Hopf algebra, a submodule over `U_A'`.

## Main results

* `Tilting.bar_mem_span_lusztigForm_vector`: the bar involution of `V(z)` preserves `U_A' v_z`.
* `Tilting.hasFiltration_tensorModuleRationalForm_of`: the transport of a filtration.
-/

namespace Tilting

open QuantumGroup IntegrableModule IntegrableModule.RootForm
open scoped TensorProduct

variable {I : Type*} (C : CartanDatum I) (n m : I → ℕ)

/-- The lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product module `V(n) ⊗ V(m)` of the Hopf algebra
`U_q(𝔤)`: the span over `A' = ℚ[q, q⁻¹]` of the tensors of two vectors of the rational forms, a
submodule over Lusztig's form `U_A'`. -/
noncomputable def tensorModuleRationalForm :
    Submodule (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
      (TensorModule (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m)) where
  carrier := rationalTensorMap (TensorModule.mk (RatFunc ℚ)
    (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (IntegrableModule.RootForm C n) (IntegrableModule.RootForm C m))
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' := by
    rintro ⟨u, hu⟩ x hx
    obtain ⟨u', hu', h, -⟩ := exists_mem_lusztigForm_smul_tensorTransport C n m hu
    have h1 : u • x = tensorTransport C n m (u' • tensorTransportSymm C n m x) := by
      rw [h, tensorTransport_tensorTransportSymm]
    change u • x ∈ rationalTensorMap _
    rw [h1, tensorTransport_mem_rationalTensorMap_iff]
    refine smul_mem_tensorRationalForm hu' ?_
    rw [← tensorTransport_mem_rationalTensorMap_iff, tensorTransport_tensorTransportSymm]
    exact hx

/-- The bar involution of `V(z)` preserves the lattice `U_A' v_z`. -/
theorem bar_mem_span_lusztigForm_vector (z : I → ℕ) {w : IntegrableModule.RootForm C z}
    (hw : w ∈ Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C z}) :
    IntegrableModule.RootForm.bar C z w ∈
      Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C z} := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨u', hu', -, h⟩ := exists_mem_lusztigForm_smul_tensorTransport C z z hu
  have h1 : u • vector C z = IntegrableModule.RootForm.bar C z (u' • vector C z) := by
    rw [h, bar_vector]
  change IntegrableModule.RootForm.bar C z (u • vector C z) ∈ _
  rw [h1, bar_bar]
  exact Submodule.mem_span_singleton.mpr ⟨⟨u', hu'⟩, rfl⟩

/-- **Transport of a filtration from Kashiwara's coproduct to the Hopf algebra structure.**  If a
submodule over Lusztig's form `U_A'` of `V(n) ⊗ V(m)` with Kashiwara's coproduct, with the
elements of the lattice `V_A'(n) ⊗ V_A'(m)`, has a filtration with subquotients among the lattices
`V_A'(z) = U_A' v_z`, then so has the lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product module of
the Hopf algebra `U_q(𝔤)`. -/
theorem hasFiltration_tensorModuleRationalForm_of
    (N : Submodule (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (TensorMinus C n m))
    (hN : ∀ t, t ∈ N ↔ t ∈ tensorRationalForm C n m)
    (h : HasFiltration (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (RationalWeyl C) N) :
    HasFiltration (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (RationalWeyl C)
      (tensorModuleRationalForm C n m) := by
  -- the transport, restricted to the lattices
  let c : N ≃+ tensorModuleRationalForm C n m :=
    { toFun := fun t => ⟨tensorTransport C n m t.1,
        (tensorTransport_mem_rationalTensorMap_iff C n m t.1).mpr ((hN t.1).mp t.2)⟩
      invFun := fun t => ⟨tensorTransportSymm C n m t.1, (hN _).mpr
        ((tensorTransport_mem_rationalTensorMap_iff C n m _).mp
          (by rw [tensorTransport_tensorTransportSymm]; exact t.2))⟩
      left_inv := fun t => Subtype.ext (tensorTransportSymm_tensorTransport C n m t.1)
      right_inv := fun t => Subtype.ext (tensorTransport_tensorTransportSymm C n m t.1)
      map_add' := fun s t => Subtype.ext (map_add (tensorTransport C n m) s.1 t.1) }
  -- the bar involutions, restricted to the lattices
  let b : ∀ z : I → ℕ, RationalWeyl C z ≃+ RationalWeyl C z := fun z =>
    { toFun := fun w => (⟨IntegrableModule.RootForm.bar C z w.1,
        bar_mem_span_lusztigForm_vector C z w.2⟩ :
          Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C z})
      invFun := fun w => (⟨IntegrableModule.RootForm.bar C z w.1,
        bar_mem_span_lusztigForm_vector C z w.2⟩ :
          Submodule.span (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) {vector C z})
      left_inv := fun w => Subtype.ext (bar_bar C z w.1)
      right_inv := fun w => Subtype.ext (bar_bar C z w.1)
      map_add' := fun v w => Subtype.ext (map_add (IntegrableModule.RootForm.bar C z) v.1 w.1) }
  refine HasFiltration.of_addEquiv
    (fun u u' : Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C) =>
      (∀ t : TensorMinus C n m,
        tensorTransport C n m (u.1 • t) = u'.1 • tensorTransport C n m t) ∧
      ∀ (z : I → ℕ) (w : IntegrableModule.RootForm C z),
        IntegrableModule.RootForm.bar C z (u.1 • w) = u'.1 • IntegrableModule.RootForm.bar C z w)
    (fun u' => ?_) c (fun u u' huu t => Subtype.ext (huu.1 t.1)) b
    (fun z u u' huu w => Subtype.ext (huu.2 z w.1)) h
  obtain ⟨u, hu, h1, h2⟩ := exists_mem_lusztigForm_smul_tensorTransport C n m u'.2
  exact ⟨⟨u, hu⟩, h1, h2⟩

end Tilting
