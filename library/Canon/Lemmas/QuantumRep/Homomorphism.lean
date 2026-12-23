/-
The quantum representation in operator form: values, identity, products, inverses.
-/
import Canon.QuantumRep.Basic
import Canon.Lemmas.QuantumRep.InducedAlgebra

/-!
# The quantum representation is a homomorphism

`QuantumRep.rep o P A c d φ hφ` is defined, for a mapping class `φ` all of whose representatives
preserve the colours of the marked points (the hypothesis `hφ`), as the automorphism of the
operator space induced by `φ`: the definition takes the unique such automorphism, which exists
under the hypothesis.  This file computes it on the classes of framed links and shows that it
is multiplicative.

## Main results

* `QuantumRep.rep_isInducedBy`, `QuantumRep.rep_mk_of_shadow`: `rep` sends the class of a framed
  link to the class of its image under `f × id`, for every representative `f`.
* `QuantumRep.rep_eq_of_isInducedBy`: `rep` is the only automorphism with this property.
* `QuantumRep.rep_congr`: equal classes have equal images, whatever the proofs that they
  preserve the colours.
* `QuantumRep.rep_one`, `QuantumRep.rep_mul`, `QuantumRep.rep_inv`: the identity, products and
  inverses.
* `QuantumRep.repHom`: when every mapping class preserves the colours, in particular without
  marked points, `rep` is a group homomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ}
  {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}
  [T2Space S]

/-- The quantum representation of a mapping class all of whose representatives preserve the
colours is the automorphism of the operator space induced by the class. -/
theorem rep_isInducedBy {φ : Surface.Mod o P} (hφ : PreservesColours d φ) :
    IsInducedBy φ (rep o P A c d φ hφ) :=
  (existsUnique_linearEquiv_operatorSpace o P A c d φ hφ).exists.choose_spec

/-- **Value on classes of framed links.**  For a mapping class `φ` all of whose representatives
preserve the colours, and a representative `f` of `φ`, the quantum representation of `φ` sends
the class of a framed link `L` to the class of any framed link whose shadow is the image of the
shadow of `L` under `f × id`. -/
theorem rep_mk_of_shadow {φ : Surface.Mod o P} (hφ : PreservesColours d φ)
    (f : Surface.diffeoGroup o P) (hf : (QuotientGroup.mk f : Surface.Mod o P) = φ)
    {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (h : shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L) :
    rep o P A c d φ hφ (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o P A c d L' :=
  rep_isInducedBy hφ f hf L L' h

/-- The quantum representation of a mapping class that preserves the colours is the only
automorphism of the operator space induced by it. -/
theorem rep_eq_of_isInducedBy {φ : Surface.Mod o P} (hφ : PreservesColours d φ)
    {T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d} (hT : IsInducedBy φ T) :
    rep o P A c d φ hφ = T :=
  (rep_isInducedBy hφ).eq hT

/-- The quantum representation does not depend on the proof that the class preserves the
colours, and equal classes have equal images. -/
theorem rep_congr {φ ψ : Surface.Mod o P} (h : φ = ψ) (hφ : PreservesColours d φ)
    (hψ : PreservesColours d ψ) : rep o P A c d φ hφ = rep o P A c d ψ hψ := by
  subst h
  rfl

/-- The quantum representation of the trivial mapping class is the identity. -/
theorem rep_one (h : PreservesColours d (1 : Surface.Mod o P)) :
    rep o P A c d (1 : Surface.Mod o P) h = 1 :=
  rep_eq_of_isInducedBy h (isInducedBy_one h)

/-- The quantum representation is multiplicative on the mapping classes that preserve the
colours. -/
theorem rep_mul {φ ψ : Surface.Mod o P} (hφ : PreservesColours d φ) (hψ : PreservesColours d ψ) :
    rep o P A c d (φ * ψ) (hφ.mul hψ) = rep o P A c d φ hφ * rep o P A c d ψ hψ :=
  rep_eq_of_isInducedBy (hφ.mul hψ) ((rep_isInducedBy hφ).mul (rep_isInducedBy hψ))

/-- The quantum representation of the inverse of a mapping class that preserves the colours is
the inverse automorphism. -/
theorem rep_inv {φ : Surface.Mod o P} (hφ : PreservesColours d φ) :
    rep o P A c d φ⁻¹ hφ.inv = (rep o P A c d φ hφ)⁻¹ :=
  rep_eq_of_isInducedBy hφ.inv (rep_isInducedBy hφ).inv

/-- When every mapping class preserves the colours of the marked points, the quantum
representation is a homomorphism from the mapping class group to the group of linear
automorphisms of the operator space. -/
def repHom (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (h : ∀ φ : Surface.Mod o P, PreservesColours d φ) :
    Surface.Mod o P →* (OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d) where
  toFun φ := rep o P A c d φ (h φ)
  map_one' := rep_one (h 1)
  map_mul' φ ψ := rep_mul (h φ) (h ψ)

/-- The homomorphism `repHom` is the quantum representation. -/
theorem repHom_apply (h : ∀ φ : Surface.Mod o P, PreservesColours d φ) (φ : Surface.Mod o P) :
    repHom o P A c d h φ = rep o P A c d φ (h φ) :=
  rfl

/-- On a surface without marked points, the mapping classes sent to the identity by the quantum
representation form a normal subgroup: the kernel of `repHom`. -/
theorem rep_eq_one_iff_mem_ker (φ : Surface.Mod o (∅ : Set S)) :
    rep o ∅ A c d φ = 1 ↔ φ ∈ (repHom o ∅ A c d (preservesColours_empty d)).ker :=
  Iff.rfl

/-- On a surface without marked points, conjugate mapping classes are sent to the identity
together. -/
theorem rep_conj_eq_one_iff (φ ψ : Surface.Mod o (∅ : Set S)) :
    rep o ∅ A c d (ψ * φ * ψ⁻¹) = 1 ↔ rep o ∅ A c d φ = 1 := by
  rw [rep_eq_one_iff_mem_ker, rep_eq_one_iff_mem_ker]
  exact (MonoidHom.normal_ker _).mem_comm_iff.trans (by rw [inv_mul_cancel_left])

end QuantumRep
