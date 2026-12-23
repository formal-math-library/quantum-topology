/-
Dual bases for the theta pairing.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Triangles
import Canon.Lemmas.RelativeModular.StateSum.Basic.Theta
import Canon.Lemmas.TensorCat.Ambidexterity.DualBases

/-!
# The theta pairing is perfect

Bending a vertex is a bijection, so the theta pairing of three colours is the composition pairing
of `Hom(V, P)` with `Hom(P, V)` for the tensor product `P` of two of the ends. In a relative
spherical category it has dual bases when the degree of `P` is generic.

## Main results

* `CategoryTheory.PivotalCategoryB.mergeFirstEquiv`: the vectors as the mergings at the first leg.
* `RelativeModular.IsAmbidextrousSpherical.exists_thetaDualBases`: dual bases for the pairing.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w₁ w v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (k : Type w) [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {A B D : C} (B' D' : C)

/-- The vectors with three legs as the mergings at the first leg. -/
noncomputable def mergeFirstEquiv [ExactPairing B' B] [ExactPairing D' D] :
    (𝟙_ C ⟶ A ⊗ (B ⊗ D)) ≃ₗ[k] (D' ⊗ B' ⟶ A) :=
  (splitEquiv k D').trans (LinearEquiv.ofBijective
    ({ toFun := (tensorRightHomEquiv D' B' B A).symm
       map_add' := fun x y => by simp [tensorRightHomEquiv]
       map_smul' := fun a x => by simp [tensorRightHomEquiv] } : _ →ₗ[k] _)
    (tensorRightHomEquiv D' B' B A).symm.bijective)

end CategoryTheory.PivotalCategoryB

namespace RelativeModular

open PivotalCategoryB TensorCat ModifiedTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

attribute [local instance] leftDualPairing flipPairing flipPairing'

/-- In a relative spherical category the theta pairing has dual bases, with the two expansions,
when its first colour is generic simple and the tensor product of the other two ends at the
second vertex has a generic degree. -/
theorem IsAmbidextrousSpherical.exists_thetaDualBases (hC : IsAmbidextrousSpherical k 𝒞 X d)
    {e₁ e₂ e₃ : C × Bool} (h₁ : IsGenericSimple k 𝒞 X e₁.1) {g : G} (hg : g ∉ X)
    (hP : 𝒞 g (signedEnd id (flipEnd e₃) ⊗ signedEnd id (flipEnd e₂))) :
    ∃ (n : ℕ) (bx : Fin n → (𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])))
      (bt : Fin n → (𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))),
      (∀ i j, thetaPairing k (IsGenericSimple k 𝒞 X) d (bx i) (bt j) = if i = j then 1 else 0) ∧
      (∀ x, x = ∑ i, thetaPairing k (IsGenericSimple k 𝒞 X) d x (bt i) • bx i) ∧
      ∀ y, y = ∑ i, thetaPairing k (IsGenericSimple k 𝒞 X) d (bx i) y • bt i := by
  have h := hC.isTrivalentAmbidextrous
  have hA := (h.signedEnd h₁).1
  set P := signedEnd id (flipEnd e₃) ⊗ signedEnd id (flipEnd e₂) with hPdef
  obtain ⟨n, T, a, b, hT, hs⟩ := hC.splitsThrough hg hP
  have hz : ∀ U V, IsGenericSimple k 𝒞 X U → IsGenericSimple k 𝒞 X V → IsEmpty (U ≅ V) →
      ∀ f : U ⟶ V, f = 0 := fun U V hU hV he f => by_contra fun hf =>
    have := hC.isIso_of_ne_zero hU hV f hf
    he.false (asIso f)
  have hd : ∀ U, IsGenericSimple k 𝒞 X U → d U ≠ 0 := hC.dim_ne_zero
  have hp := h.isPerfPair_pairing hz hd hT b a hs hA
  have : FiniteDimensional k (signedEnd id e₁ ⟶ P) := by
    have := fun t => h.finiteDimensional_hom hz hA (hT t)
    refine FiniteDimensional.of_injective
      (LinearMap.pi fun t => Linear.rightComp k (signedEnd id e₁) (a t)) fun g g' hg => ?_
    rw [← Category.comp_id g, ← Category.comp_id g', ← hs]
    simp only [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [← Category.assoc, show g ≫ a t = g' ≫ a t from congrFun hg t, Category.assoc]
  obtain ⟨D⟩ := h.exists_dualBases hA hp
  let T := mergeFirstEquiv k (A := signedEnd id e₁) (B := signedEnd id e₂) (D := signedEnd id e₃)
    (signedEnd id (flipEnd e₂)) (signedEnd id (flipEnd e₃))
  let S := splitEquiv k (A := signedEnd id (flipEnd e₃)) (B := signedEnd id (flipEnd e₂))
    (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁)
  have key : ∀ x y, thetaPairing k (IsGenericSimple k 𝒞 X) d x y = h.value hA (S y ≫ T x) :=
    h.thetaPairing_eq h₁
  refine ⟨D.card, fun i => T.symm (D.out i), fun j => S.symm (D.into j), fun i j => ?_,
    fun x => T.injective ?_, fun y => S.injective ?_⟩
  · rw [key, T.apply_symm_apply, S.apply_symm_apply, D.value_comp]
    simp [eq_comm]
  · refine (D.expand_out (T x)).trans ?_
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [key, S.apply_symm_apply]
  · refine (D.expand_into (S y)).trans ?_
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [key, T.apply_symm_apply]

end RelativeModular
