import Canon.QuantumTeichmuller.QuantumTeichmullerSpace
import Canon.Lemmas.QuantumTeichmuller.CoordinateChangeFamily

/-!
# Representatives in the quantum Teichmüller space

An element of the quantum Teichmüller space `FareySet.quantumTeichmullerSpace G p cusp ι κ` is
the family of the representatives of a class, one in the fraction algebra of every ideal
triangulation.  Since a family of Chekhov–Fock coordinate changes exists and is unique, an
element is determined by its representative in one triangulation, and every element of a
fraction algebra is a representative.

## Main results

* `FareySet.quantumTeichmullerSpace.mem_iff`, `FareySet.quantumTeichmullerSpace.apply_eq`: the
  elements are the families compatible with a family of coordinate changes.
* `FareySet.quantumTeichmullerSpace.existsUnique_apply_eq`,
  `FareySet.quantumTeichmullerSpace.ext_of_apply_eq`: exactly one element has a given
  representative in a given triangulation.
* `FareySet.quantumTeichmullerSpace.exists_algEquiv_apply`: the chart of a triangulation is an
  isomorphism of algebras from its fraction algebra onto the space.
-/

namespace FareySet

namespace quantumTeichmullerSpace

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- The elements of the quantum Teichmüller space are the families of elements of the fraction
algebras that are compatible with one family of coordinate changes. -/
theorem mem_iff (hΘ : IsCoordinateChange κ Θ)
    (x : ∀ T : IdealTriangulation G p cusp ι, T.InnerFractionAlgebra R κ) :
    x ∈ quantumTeichmullerSpace G p cusp ι κ ↔ ∀ T T', x T = Θ T T' (x T') := by
  have h := (existsUnique_isCoordinateChange G p cusp ι R κ).choose_spec.1
  change (∀ T T', x T = (existsUnique_isCoordinateChange G p cusp ι R κ).choose T T' (x T')) ↔ _
  rw [h.unique hΘ]

/-- The representatives of an element of the quantum Teichmüller space correspond under the
coordinate changes. -/
theorem apply_eq (hΘ : IsCoordinateChange κ Θ) (x : quantumTeichmullerSpace G p cusp ι κ)
    (T T' : IdealTriangulation G p cusp ι) : x.1 T = Θ T T' (x.1 T') :=
  (mem_iff hΘ x.1).1 x.2 T T'

/-- For an ideal triangulation `T` and an element `y` of its fraction algebra, exactly one
element of the quantum Teichmüller space has the representative `y` in the fraction algebra of
`T`. -/
theorem existsUnique_apply_eq (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (y : T.InnerFractionAlgebra R κ) :
    ∃! x : quantumTeichmullerSpace G p cusp ι κ, x.1 T = y := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  refine ⟨⟨fun T' => Θ T' T y, (mem_iff hΘ _).2 fun T₁ T₂ => hΘ.2.1 T₁ T₂ T y⟩, hΘ.1 T y, ?_⟩
  rintro x rfl
  exact Subtype.ext (funext fun T' => apply_eq hΘ x T' T)

/-- Two elements of the quantum Teichmüller space with the same representative in one
triangulation are equal. -/
theorem ext_of_apply_eq {x y : quantumTeichmullerSpace G p cusp ι κ}
    (T : IdealTriangulation G p cusp ι) (h : x.1 T = y.1 T) : x = y :=
  (existsUnique_apply_eq κ T (y.1 T)).unique h rfl

/-- The chart of a triangulation: the map that sends an element of the fraction algebra of `T`
to the element of the quantum Teichmüller space that it represents is an isomorphism of
algebras. -/
theorem exists_algEquiv_apply (κ : Rˣ) (T : IdealTriangulation G p cusp ι) :
    ∃ e : T.InnerFractionAlgebra R κ ≃ₐ[R] quantumTeichmullerSpace G p cusp ι κ,
      ∀ y, (e y).1 T = y := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  refine ⟨AlgEquiv.ofAlgHom
    { toFun := fun y => ⟨fun T' => Θ T' T y, (mem_iff hΘ _).2 fun T₁ T₂ => hΘ.2.1 T₁ T₂ T y⟩
      map_one' := Subtype.ext (funext fun T' => map_one _)
      map_mul' := fun y y' => Subtype.ext (funext fun T' => map_mul _ y y')
      map_zero' := Subtype.ext (funext fun T' => map_zero _)
      map_add' := fun y y' => Subtype.ext (funext fun T' => map_add _ y y')
      commutes' := fun r => Subtype.ext (funext fun T' => (Θ T' T).commutes r) }
    ((Pi.evalAlgHom R (fun T : IdealTriangulation G p cusp ι => T.InnerFractionAlgebra R κ)
      T).comp (quantumTeichmullerSpace G p cusp ι κ).val) ?_ ?_, fun y => hΘ.1 T y⟩
  · exact AlgHom.ext fun x => Subtype.ext (funext fun T' => (apply_eq hΘ x T' T).symm)
  · exact AlgHom.ext fun y => hΘ.1 T y

end quantumTeichmullerSpace

end FareySet
