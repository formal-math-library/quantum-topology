/-
The algebraic data of open-closed theories in vector spaces.
-/
import Canon.Bordism.OpenClosed.InducedMaps
import Canon.Lemmas.Frobenius.OpenClosed.FreeEquivalence
import Canon.Lemmas.Frobenius.OpenClosed.KnowledgeableModuleCat

/-!
# The algebraic data of a theory in vector spaces

If the generators of `2Cob^ext` are the structure maps of a knowledgeable Frobenius object on the
interval and the circle, the states of a theory in vector spaces with the induced maps form a
knowledgeable Frobenius algebra.

## Main definitions and results

* `OpenClosedTQFT.IsGeneratedBy P eA eC`: the generators are the structure maps of `P`.
* `OpenClosedTQFT.IsDataIso`: linear isomorphisms onto an algebra carry the induced maps to it.
* `OpenClosedTQFT.exists_isDataIso_imageObj`: the algebra of a theory.
* `OpenClosedTQFT.IsDataIso.cardy`: the Cardy condition on the states.
-/

open CategoryTheory MonoidalCategory Module
open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

universe u

noncomputable section

namespace OpenClosedTQFT

open OpenClosedWord

variable {k : Type u} [Field k] {Z : OpenClosedTQFT (ModuleCat.{u} k)}

/-- Linear isomorphisms from the states of `Z` onto the algebras of `K` carry the products,
units and forms of the generators and the map of the zipper to those of `K`. -/
structure IsDataIso (Z : OpenClosedTQFT (ModuleCat.{u} k))
    (K : OpenClosed.KnowledgeableAlgebra.{u, u} k) (φ : Z.obj circle ≃ₗ[k] K.closedAlgebra)
    (ψ : Z.obj interval ≃ₗ[k] K.openAlgebra) : Prop where
  /-- The closed products agree. -/
  closedMul : ∀ x y, φ (Z.closedMul x y) = φ x * φ y
  /-- The closed units agree. -/
  closedUnit : φ Z.closedUnit = 1
  /-- The closed forms agree. -/
  closedCounit : ∀ x, K.closedAlgebra.form (φ x) = Z.closedCounit x
  /-- The open products agree. -/
  openMul : ∀ a b, ψ (Z.openMul a b) = ψ a * ψ b
  /-- The open units agree. -/
  openUnit : ψ Z.openUnit = 1
  /-- The open forms agree. -/
  openCounit : ∀ a, K.openCounit (ψ a) = Z.openCounit a
  /-- The closed-to-open maps agree. -/
  closedToOpen : ∀ x, ψ (Z.closedToOpen x) = K.toOpen (φ x)

/-- A knowledgeable Frobenius object on the interval and the circle whose structure maps are the
generators. -/
structure IsGeneratedBy (P : KnowledgeableFrobenius OpenClosedWord) (eA : P.A = interval)
    (eC : P.C = circle) : Prop where
  /-- The product of circles is the pair of pants. -/
  mulC : (eqToHom eC.symm ⊗ₘ eqToHom eC.symm) ≫ MonObj.mul (X := P.C) ≫ eqToHom eC = pantsHom
  /-- The unit of the circle is the disc. -/
  oneC : MonObj.one (X := P.C) ≫ eqToHom eC = discHom
  /-- The counit of the circle is the cap. -/
  counitC : eqToHom eC.symm ≫ ComonObj.counit (X := P.C) = capHom
  /-- The product of intervals is the merging strip. -/
  mulA : (eqToHom eA.symm ⊗ₘ eqToHom eA.symm) ≫ MonObj.mul (X := P.A) ≫ eqToHom eA = mergeHom
  /-- The unit of the interval is the half disc. -/
  oneA : MonObj.one (X := P.A) ≫ eqToHom eA = halfDiscHom
  /-- The counit of the interval is the half disc read backwards. -/
  counitA : eqToHom eA.symm ≫ ComonObj.counit (X := P.A) = halfDiscCapHom
  /-- The map from the circle to the interval is the zipper. -/
  ι : eqToHom eC.symm ≫ P.ι ≫ eqToHom eA = zipperHom

/-- The algebra of the image of the generating object receives the states isomorphically. -/
theorem exists_isDataIso_imageObj {P : KnowledgeableFrobenius OpenClosedWord}
    {eA : P.A = interval} {eC : P.C = circle} (hP : IsGeneratedBy P eA eC)
    (Z : OpenClosedTQFT (ModuleCat.{u} k)) :
    ∃ φ ψ, IsDataIso Z (ModuleCat.knowledgeableAlgebra (P.imageObj Z.toFunctor)) φ ψ := by
  cases P with | mk A C ι ιStar =>
  dsimp only at eA eC
  subst eA eC
  obtain ⟨hmC, hoC, hεC, hmA, hoA, hεA, hι⟩ := hP
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_tensorHom_id] at hmC hoC hεC hmA hoA hεA hι
  refine ⟨{ toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl },
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }, ?_⟩
  constructor <;>
    simp only [closedMul, closedUnit, closedCounit, openMul, openUnit, openCounit, closedToOpen,
      ← hmC, ← hoC, ← hεC, ← hmA, ← hoA, ← hεA, ← hι] <;>
    intros <;> rfl

namespace IsDataIso

variable {K : OpenClosed.KnowledgeableAlgebra.{u, u} k} {φ : Z.obj circle ≃ₗ[k] K.closedAlgebra}
  {ψ : Z.obj interval ≃ₗ[k] K.openAlgebra} (h : IsDataIso Z K φ ψ)

include h

/-- The open form is cyclic. -/
theorem openCounit_comm (a a' : Z.obj interval) :
    Z.openCounit (Z.openMul a a') = Z.openCounit (Z.openMul a' a) := by
  rw [← h.openCounit, ← h.openCounit, h.openMul, h.openMul]
  exact sub_eq_zero.1 ((map_sub K.openCounit _ _).symm.trans
    (K.isNondegenerateTrace.map_commutator _ _))

/-- The closed product is commutative. -/
theorem closedMul_comm (c c' : Z.obj circle) : Z.closedMul c c' = Z.closedMul c' c :=
  φ.injective (by rw [h.closedMul, h.closedMul, mul_comm])

/-- The closed form is nondegenerate. -/
theorem closed_nondegenerate (c : Z.obj circle)
    (hc : ∀ c', Z.closedCounit (Z.closedMul c c') = 0) : c = 0 := by
  refine φ.injective ?_
  rw [map_zero, ← Ideal.span_singleton_eq_bot]
  refine K.closedAlgebra.isFrobeniusForm.eq_bot_of_le_ker _ fun x hx => ?_
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨c', rfl⟩ := φ.surjective y
  rw [mul_comm, ← h.closedMul, h.closedCounit, hc]

/-- The open form is nondegenerate. -/
theorem open_nondegenerate (a : Z.obj interval)
    (ha : ∀ a', Z.openCounit (Z.openMul a a') = 0) : a = 0 := by
  refine ψ.injective ((map_zero ψ).symm ▸ K.isNondegenerateTrace.bijective.1 ?_)
  refine LinearMap.ext fun b => ?_
  obtain ⟨a', rfl⟩ := ψ.surjective b
  simp [← h.openMul, h.openCounit, ha a']

/-- The map of the zipper has exactly one adjoint, the one of the algebra. -/
theorem eq_adjoint (g : Z.obj interval →ₗ[k] Z.obj circle)
    (hg : ∀ a c, Z.closedCounit (Z.closedMul (g a) c) =
      Z.openCounit (Z.openMul a (Z.closedToOpen c))) :
    g = φ.symm.toLinearMap ∘ₗ K.toClosed ∘ₗ ψ.toLinearMap := by
  refine LinearMap.ext fun a => sub_eq_zero.1 (h.closed_nondegenerate _ fun c => ?_)
  rw [map_sub, LinearMap.sub_apply, map_sub, hg, ← h.openCounit, h.openMul, h.closedToOpen,
    ← h.closedCounit, h.closedMul]
  simp [K.adjoint_spec]

/-- The adjoint of the algebra is one of the map of the zipper. -/
theorem adjoint_spec (a : Z.obj interval) (c : Z.obj circle) :
    Z.closedCounit (Z.closedMul (φ.symm (K.toClosed (ψ a))) c) =
      Z.openCounit (Z.openMul a (Z.closedToOpen c)) := by
  rw [← h.closedCounit, h.closedMul, φ.apply_symm_apply, K.adjoint_spec, ← h.openCounit,
    h.openMul, h.closedToOpen]

/-- The Cardy condition on the states. -/
theorem cardy (g : Z.obj interval →ₗ[k] Z.obj circle)
    (hg : ∀ a c, Z.closedCounit (Z.closedMul (g a) c) =
      Z.openCounit (Z.openMul a (Z.closedToOpen c)))
    (n : ℕ) (e : Basis (Fin n) k (Z.obj interval)) :
    ∃ e' : Basis (Fin n) k (Z.obj interval),
      (∀ i j, Z.openCounit (Z.openMul (e' i) (e j)) = if i = j then 1 else 0) ∧
        ∀ a, Z.closedToOpen (g a) = ∑ j, Z.openMul (Z.openMul (e j) a) (e' j) := by
  obtain rfl := h.eq_adjoint g hg
  obtain ⟨f, hf⟩ := K.exists_dualBasis (e.map ψ)
  have hf' : ∀ i j, K.openCounit (e.map ψ i * f j) = if i = j then 1 else 0 := fun i j => by
    rw [sub_eq_zero.1 ((map_sub K.openCounit _ _).symm.trans
      (K.isNondegenerateTrace.map_commutator _ _)), hf]
    exact if_congr eq_comm rfl rfl
  refine ⟨f.map ψ.symm, fun i j => ?_, fun a => ψ.injective ?_⟩
  · rw [← h.openCounit, h.openMul]
    simpa using hf i j
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_sum, h.closedToOpen, h.openMul,
      φ.apply_symm_apply, Basis.map_apply, ψ.apply_symm_apply]
    exact K.cardy n (e.map ψ) f hf' (ψ a)

end IsDataIso

end OpenClosedTQFT
