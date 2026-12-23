/-
Finite-dimensional representations of a finite group as a fusion category.
-/
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SemisimpleSplitting
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# Finite-dimensional representations of a finite group form a fusion category

Let `G` be a finite group and `k` a field in which the order of `G` is not zero. Mathlib's
category `FDRep k G` of finite-dimensional representations of `G` over `k`, with its tensor
product, is a fusion category in the sense of `Canon.TensorCat.Basic`.

The proof is the classical one. By Maschke's theorem every object is injective, so every
subrepresentation is a direct summand; a non-zero representation has a simple
subrepresentation (one of least dimension), and splitting it off lowers the dimension. Hence
every object is a finite direct sum of simple objects and has finite length. Every simple
object is a quotient of the regular representation, so it is isomorphic to one of the finitely
many simple summands of the regular representation. The unit object is the trivial
representation on `k`, whose endomorphisms are the scalars.

## Main results

* `TensorCat.fdRep_exists_simple_mono`: a non-zero representation has a simple
  subrepresentation.
* `TensorCat.fdRep_isSemisimpleObject`, `TensorCat.fdRep_hasFiniteLength`.
* `TensorCat.fdRep_finite_simples`: finitely many simple objects up to isomorphism.
* `TensorCat.fdRep_isFusion`: `FDRep k G` is a fusion category over `k`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe u

variable {k : Type u} [Field k] {G : Type u} [Group G]

section Morphisms

/-- The linear map underlying a morphism of finite-dimensional representations. -/
def fdRepLin {V W : FDRep k G} (f : V ⟶ W) : V →ₗ[k] W := f.hom.hom.hom

/-- The linear map of a composite is the composite of the linear maps. -/
theorem fdRepLin_comp {U V W : FDRep k G} (f : U ⟶ V) (g : V ⟶ W) :
    fdRepLin (f ≫ g) = fdRepLin g ∘ₗ fdRepLin f := rfl

/-- The linear map of the zero morphism is zero. -/
theorem fdRepLin_zero (V W : FDRep k G) : fdRepLin (0 : V ⟶ W) = 0 := rfl

/-- A morphism of representations is determined by its linear map. -/
theorem fdRepLin_injective {V W : FDRep k G} :
    Function.Injective (fdRepLin : (V ⟶ W) → (V →ₗ[k] W)) := by
  intro f g h
  ext x
  exact congrArg (fun l : V →ₗ[k] W => l x) h

/-- A monomorphism of representations is injective. -/
theorem fdRep_injective_of_mono {V W : FDRep k G} (f : V ⟶ W) [Mono f] :
    Function.Injective (fdRepLin f) := by
  have h1 : Mono ((forget₂ (FDRep k G) (Rep k G)).map f) := inferInstance
  rw [Rep.mono_iff_injective] at h1
  exact h1

/-- An epimorphism of representations is surjective. -/
theorem fdRep_surjective_of_epi {V W : FDRep k G} (f : V ⟶ W) [Epi f] :
    Function.Surjective (fdRepLin f) := by
  have h1 : Epi ((forget₂ (FDRep k G) (Rep k G)).map f) := inferInstance
  rw [Rep.epi_iff_surjective] at h1
  exact h1

/-- A morphism of representations whose linear map is bijective is an isomorphism. -/
theorem fdRep_isIso_of_bijective {V W : FDRep k G} (f : V ⟶ W)
    (h : Function.Bijective (fdRepLin f)) : IsIso f := by
  have : IsIso f.hom := by
    have : IsIso ((forget₂ (FGModuleCat k) (ModuleCat k)).map f.hom) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact h
    exact isIso_of_reflects_iso f.hom (forget₂ (FGModuleCat k) (ModuleCat k))
  exact Action.isIso_of_hom_isIso f

/-- A representation on a space of dimension zero is a zero object. -/
theorem fdRep_isZero_of_finrank_eq_zero (V : FDRep k G) (h : finrank k V = 0) : IsZero V := by
  rw [IsZero.iff_id_eq_zero]
  have : Subsingleton V := Module.finrank_zero_iff.mp h
  apply fdRepLin_injective
  ext x
  exact Subsingleton.elim _ _

/-- A representation that is not a zero object has positive dimension. -/
theorem fdRep_finrank_pos (V : FDRep k G) (h : ¬ IsZero V) : 0 < finrank k V :=
  Nat.pos_of_ne_zero fun h0 => h (fdRep_isZero_of_finrank_eq_zero V h0)

end Morphisms

section Simple

/-- A non-zero finite-dimensional representation has a simple subrepresentation: a non-zero
subrepresentation of least dimension. -/
theorem fdRep_exists_simple_mono (V : FDRep k G) (hV : ¬ IsZero V) :
    ∃ (S : FDRep k G) (i : S ⟶ V), Simple S ∧ Mono i := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ (S : FDRep k G) (i : S ⟶ V), Mono i ∧ ¬ IsZero S ∧ finrank k S = n
  have hP : ∃ n, P n := ⟨_, V, 𝟙 V, inferInstance, hV, rfl⟩
  obtain ⟨S, i, hi, hS, hn⟩ := Nat.find_spec hP
  refine ⟨S, i, ⟨fun {Y} f _ => ⟨fun hf habs => ?_, fun hf => ?_⟩⟩, hi⟩
  · rw [habs, isIsoZero_iff_source_target_isZero] at hf
    exact hS hf.2
  · have hY : ¬ IsZero Y := fun hY => hf (hY.eq_of_src _ _)
    have h1 : Nat.find hP ≤ finrank k Y :=
      Nat.find_min' hP ⟨Y, f ≫ i, mono_comp f i, hY, rfl⟩
    have h2 : finrank k Y ≤ finrank k S :=
      LinearMap.finrank_le_finrank_of_injective (fdRep_injective_of_mono f)
    have h3 : finrank k Y = finrank k S := le_antisymm h2 (hn ▸ h1)
    exact fdRep_isIso_of_bijective f ⟨fdRep_injective_of_mono f,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3).mp
        (fdRep_injective_of_mono f)⟩

/-- Dividing a representation by a non-zero subrepresentation lowers the dimension. -/
theorem fdRep_finrank_cokernel_lt {S V : FDRep k G} (i : S ⟶ V) [Mono i] (hS : ¬ IsZero S) :
    finrank k (cokernel i : FDRep k G) < finrank k V := by
  have hsurj := fdRep_surjective_of_epi (cokernel.π i)
  have hker : LinearMap.ker (fdRepLin (cokernel.π i)) ≠ ⊥ := by
    obtain ⟨s, hs⟩ : ∃ s : S, s ≠ 0 :=
      (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp (fdRep_finrank_pos S hS)
    intro hbot
    have h1 : fdRepLin i s ∈ LinearMap.ker (fdRepLin (cokernel.π i)) := by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← fdRepLin_comp, cokernel.condition,
        fdRepLin_zero]
      rfl
    rw [hbot, Submodule.mem_bot] at h1
    exact hs (fdRep_injective_of_mono i (h1.trans (map_zero _).symm))
  have h2 := LinearMap.finrank_range_add_finrank_ker (fdRepLin (cokernel.π i))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h2
  have h3 : 0 < finrank k (LinearMap.ker (fdRepLin (cokernel.π i))) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hker
    exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  omega

variable [Finite G] [NeZero (Nat.card G : k)]

/-- Maschke's theorem in the form used here: every non-zero representation has a simple
subrepresentation that is a direct summand and whose quotient has smaller dimension. -/
theorem fdRep_exists_simple_splitting (V : FDRep k G) (hV : ¬ IsZero V) :
    ∃ (S : FDRep k G) (i : S ⟶ V) (c : CokernelCofork i),
      Simple S ∧ IsSplitMono i ∧ Nonempty (IsColimit c) ∧ finrank k c.pt < finrank k V := by
  obtain ⟨S, i, hS, hi⟩ := fdRep_exists_simple_mono V hV
  refine ⟨S, i, CokernelCofork.ofπ (cokernel.π i) (cokernel.condition i), hS,
    IsSplitMono.mk' ⟨Injective.factorThru (𝟙 S) i, Injective.comp_factorThru (𝟙 S) i⟩,
    ⟨cokernelIsCokernel i⟩, ?_⟩
  exact fdRep_finrank_cokernel_lt i (Simple.not_isZero S)

/-- Every finite-dimensional representation of a finite group whose order is invertible in
`k` is a finite direct sum of simple representations. -/
theorem fdRep_isSemisimpleObject (V : FDRep k G) : IsSemisimpleObject V :=
  (isSemisimpleObject_and_hasFiniteLength_of_splitting (fun V : FDRep k G => finrank k V)
    fdRep_exists_simple_splitting V).1

/-- Every finite-dimensional representation of a finite group whose order is invertible in
`k` has finite length. -/
theorem fdRep_hasFiniteLength (V : FDRep k G) : HasFiniteLength V :=
  (isSemisimpleObject_and_hasFiniteLength_of_splitting (fun V : FDRep k G => finrank k V)
    fdRep_exists_simple_splitting V).2

end Simple

section Regular

/-- A morphism of finite-dimensional vector spaces from a linear map. -/
def fgModuleCatHomOfLinearMap {V W : FGModuleCat k} (l : V →ₗ[k] W) : V ⟶ W :=
  ObjectProperty.homMk (ModuleCat.ofHom l)

/-- The linear map from the group algebra to a representation `V` that sends a group element
`g` to `g • x`, for a vector `x` of `V`. -/
noncomputable def fdRepOrbitLin (V : FDRep k G) (x : V) : MonoidAlgebra k G →ₗ[k] V :=
  Finsupp.lift V k G (fun g ↦ V.ρ g x) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The orbit map on basis vectors: `r g ↦ r • (g • x)`. -/
theorem fdRepOrbitLin_single (V : FDRep k G) (x : V) (g : G) (r : k) :
    fdRepOrbitLin V x (MonoidAlgebra.single g r) = r • V.ρ g x := by
  simp [fdRepOrbitLin]

variable [Finite G]

/-- The morphism from the regular representation to a representation `V` that sends a group
element `g` to `g • x`. -/
noncomputable def fdRepOrbitHom (V : FDRep k G) (x : V) :
    FDRep.of (Representation.leftRegular k G) ⟶ V where
  hom := fgModuleCatHomOfLinearMap (V := FGModuleCat.of k (MonoidAlgebra k G))
    (fdRepOrbitLin V x)
  comm g := by
    ext h : 2
    refine LinearMap.ext_ring ?_
    show fdRepOrbitLin V x (Representation.leftRegular k G g (MonoidAlgebra.single h 1)) =
      V.ρ g (fdRepOrbitLin V x (MonoidAlgebra.single h 1))
    simp [fdRepOrbitLin_single]

/-- The orbit morphism sends the unit of the group algebra to the chosen vector. -/
theorem fdRepLin_orbitHom (V : FDRep k G) (x : V) :
    fdRepLin (fdRepOrbitHom V x) (MonoidAlgebra.single (1 : G) (1 : k)) = x := by
  show fdRepOrbitLin V x (MonoidAlgebra.single 1 1) = x
  simp [fdRepOrbitLin_single]

variable [NeZero (Nat.card G : k)]

/-- A finite group whose order is invertible in `k` has only finitely many simple
finite-dimensional representations over `k` up to isomorphism: each is isomorphic to a
simple summand of the regular representation. -/
theorem fdRep_finite_simples :
    ∃ (n : ℕ) (S : Fin n → FDRep k G),
      (∀ i, Simple (S i)) ∧ ∀ X : FDRep k G, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ :=
    (fdRep_isSemisimpleObject (FDRep.of (Representation.leftRegular k G))).exists_bicone
  refine ⟨n, S, hS, fun X hX => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp
      (fdRep_finrank_pos X (Simple.not_isZero X))
  have hφ : fdRepOrbitHom X x ≠ 0 := by
    intro h0
    apply hx
    rw [← fdRepLin_orbitHom X x, h0, fdRepLin_zero]
    rfl
  by_contra hcon
  have hzero : ∀ i, b.ι i ≫ e.inv ≫ fdRepOrbitHom X x = 0 := by
    intro i
    by_contra hne
    have := hS i
    have hiso : IsIso (b.ι i ≫ e.inv ≫ fdRepOrbitHom X x) := isIso_of_hom_simple hne
    exact hcon ⟨i, ⟨(asIso (b.ι i ≫ e.inv ≫ fdRepOrbitHom X x)).symm⟩⟩
  apply hφ
  have h1 : e.inv ≫ fdRepOrbitHom X x = 0 := by
    calc e.inv ≫ fdRepOrbitHom X x
        = (∑ i, b.π i ≫ b.ι i) ≫ e.inv ≫ fdRepOrbitHom X x := by
          rw [IsBilimit.total hb, Category.id_comp]
      _ = 0 := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hzero i, comp_zero]
  calc fdRepOrbitHom X x = e.hom ≫ e.inv ≫ fdRepOrbitHom X x := by
        rw [Iso.hom_inv_id_assoc]
    _ = 0 := by rw [h1, comp_zero]

end Regular

section Fusion

variable (k G) [Finite G] [NeZero (Nat.card G : k)]

/-- The finite-dimensional representations of a finite group over a field in which its order
is invertible form a fusion category. Rigidity comes from Mathlib's right duals (the
contragredient representation) and the symmetric braiding, which turns them into left
duals. -/
theorem fdRep_isFusion : IsFusion k (FDRep k G) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom _ _ := inferInstance
  hasFiniteLength := fdRep_hasFiniteLength
  rigid := ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  enoughProjectives := ⟨fun X => ⟨⟨X, 𝟙 X⟩⟩⟩
  finite_simples := fdRep_finite_simples
  isSemisimpleObject := fdRep_isSemisimpleObject
  unit_end := fdRep_unit_end_bijective k G

end Fusion

end TensorCat
