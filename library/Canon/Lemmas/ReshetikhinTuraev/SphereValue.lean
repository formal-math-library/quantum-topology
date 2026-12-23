/-
The Reshetikhin–Turaev invariant of the 3-sphere.
-/
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Manifold.OrientedDiffeomorphic
import Canon.ReshetikhinTuraev.Invariant

/-!
# The Reshetikhin–Turaev invariant of the 3-sphere

The 3-sphere is presented by the empty link, whose value is `D⁻¹`.

## Main statements

* `ReshetikhinTuraev.IsInvariant.of_isSurgeryValue`, `ReshetikhinTuraev.IsInvariant.isSurgeryValue`:
  on a connected manifold, the invariants are the values of the surgery presentations.
* `ReshetikhinTuraev.braidClosureValue_nil_zero`: the value of the empty word on no strands is
  `D⁻¹`.
* `ReshetikhinTuraev.isInvariant_sphere_inv`: the 3-sphere has the invariant `D⁻¹`, for every
  modular category whose simple objects have only scalar endomorphisms and every square root
  `D` of its dimension.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat braidClosureValue
open scoped Manifold ContDiff

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) (D : k)

/-- The value of the empty word on no strands, which presents the 3-sphere by the empty link,
is `D⁻¹`, for a twist on a category whose unit object is not zero. -/
theorem braidClosureValue_nil_zero [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    braidClosureValue k θ D ([] : List (Fin (0 - 1) × Bool)) = D⁻¹ := by
  have hE : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
  have hrep : ∀ X : C, (BraidRep.rep X 0 (Braid.BraidGroup.mk 0
      (FreeGroup.mk ([] : List (Fin (0 - 1) × Bool))))).hom = 𝟙 _ := fun _ => rfl
  have hcol : ∀ col : Component ([] : List (Fin (0 - 1) × Bool)) → SimpleClass C,
      colouredTrace θ (fun a : SimpleClass C => a.out) ([] : List (Fin (0 - 1) × Bool)) col =
        𝟙 (𝟙_ C) := by
    intro col
    unfold colouredTrace
    rw [hrep, Category.comp_id]
    exact ribbonDim_unit θ hθ.app_unit
  unfold braidClosureValue ofFamily kirbySum signature
  rw [signature_linkingMatrix_nil_zero, card_component_nil_zero, Fintype.sum_unique, hcol,
    endScalar_id k h1, Finset.univ_eq_empty, Finset.prod_empty]
  simp

variable {k θ D}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {z : k}

/-- On a connected manifold the value of a surgery presentation is an invariant, for a modular
category whose simple objects have only scalar endomorphisms and a square root `D` of its
dimension: the product over the components has one factor. -/
theorem IsInvariant.of_isSurgeryValue [ConnectedSpace M] (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (hs : IsInvariant.IsSurgeryValue k θ D M o z) :
    IsInvariant k θ D M o z := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let _ : Unique (ConnectedComponents M) := uniqueOfSubsingleton (ConnectedComponents.mk x₀)
  obtain ⟨n, w, hw, hz⟩ := hs
  have hbij : Function.Bijective (Subtype.val : (⊤ : TopologicalSpace.Opens M) → M) :=
    ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  have hd : o.Diffeomorphic (o.restrictOpens ⊤) :=
    ⟨((Manifold.isLocalDiffeomorph_subtype_val ⊤).diffeomorphOfBijective hbij).symm,
      (o.restrictOpens_preserves ⊤).diffeomorph_symm
        (f := (Manifold.isLocalDiffeomorph_subtype_val ⊤).diffeomorphOfBijective hbij)⟩
  exact ⟨⟨hθ, hS⟩, hD, hw.finrank_eq, hw.compactSpace, fun _ => z, fun c => ⟨⊤,
    (Set.eq_univ_of_forall fun x => Subsingleton.elim _ _).symm, n, w, hw.of_diffeomorphic hd,
    hz⟩, (finprod_unique fun _ : ConnectedComponents M => z).symm⟩

/-- On a connected manifold an invariant is the value of a surgery presentation. -/
theorem IsInvariant.isSurgeryValue [ConnectedSpace M] (h : IsInvariant k θ D M o z) :
    IsInvariant.IsSurgeryValue k θ D M o z := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let _ : Unique (ConnectedComponents M) := uniqueOfSubsingleton (ConnectedComponents.mk x₀)
  obtain ⟨-, -, -, -, τ, hτ, rfl⟩ := h
  obtain ⟨U, hU, n, w, hw, hz⟩ := hτ default
  have hbij : Function.Bijective (Subtype.val : U → M) :=
    ⟨Subtype.val_injective, fun x => ⟨⟨x, hU.ge (Subsingleton.elim _ _)⟩, rfl⟩⟩
  rw [finprod_unique]
  exact ⟨n, w, hw.of_diffeomorphic
    ⟨(Manifold.isLocalDiffeomorph_subtype_val U).diffeomorphOfBijective hbij,
      o.restrictOpens_preserves U⟩, hz⟩

variable (k θ D)

/-- The 3-sphere with its standard orientation, presented by the empty link, has the invariant
`D⁻¹`, for every modular category whose simple objects have only scalar endomorphisms and every
square root `D` of its dimension. -/
theorem isInvariant_sphere_inv (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) :
    IsInvariant k θ D (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) D⁻¹ := by
  have hF := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have := Manifold.connectedSpace_sphere 3
  exact IsInvariant.of_isSurgeryValue hθ hS hD ⟨0, [], Braid.isClosureSurgery_nil_sphere, ‹_›,
    inferInstance, (braidClosureValue_nil_zero k θ D hθ.1.2.1
      (id_ne_zero_of_bijective_algebraMap hF.unit_end)).symm⟩

end ReshetikhinTuraev
