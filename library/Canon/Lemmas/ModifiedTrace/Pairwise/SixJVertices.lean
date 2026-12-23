/-
The vectors at the vertices of a labelled tetrahedron.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJDrawing
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Symmetrised vectors at the vertices of a tetrahedron

The cyclic map at a vertex has order three, so a symmetrised family of vectors is the same as an
arbitrary vector at one chosen first edge of each vertex
(`TetrahedralLabelling.bijective_symmetrized`), and every value of such a family is a linear
function of the chosen one at its vertex (`TetrahedralLabelling.IsSymmetrized.eq_carry`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

/-- The rotation of a vertex is additive. -/
theorem Pivotal.rotateFirst_add {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {A B D : C} (A' : C) [ExactPairing A A'] [ExactPairing A' A]
    (x y : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    Pivotal.rotateFirst A' (x + y) = Pivotal.rotateFirst A' x + Pivotal.rotateFirst A' y := by
  simp [Pivotal.rotateFirst, Pivotal.splitFirst]

/-- The rotation of a vertex commutes with scalars. -/
theorem Pivotal.rotateFirst_smul {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    {A B D : C} (A' : C) [ExactPairing A A'] [ExactPairing A' A] (c : k)
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) :
    Pivotal.rotateFirst A' (c • x) = c • Pivotal.rotateFirst A' x := by
  simp [Pivotal.rotateFirst, Pivotal.splitFirst]

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

namespace TetrahedralLabelling

variable (L : TetrahedralLabelling C)

attribute [local instance] edgePairing

omit [PivotalCategoryB C] in
/-- Equal first edges give equal vectors, transported. -/
theorem vector_congr {σ τ : alternatingGroup (Fin 4)} (h : σ = τ)
    (x : ∀ τ, L.multiplicitySpace τ) :
    x σ = x τ ≫ eqToHom (congrArg (fun ρ => rowObj (endRow id (L.ends ρ))) h.symm) := by
  subst h
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] [Category.{v} C] in
/-- The turn at a vertex fixes the vertex. -/
theorem turn_mul_apply_zero (τ : alternatingGroup (Fin 4)) : (τ * turn).1 0 = τ.1 0 := by
  simp [turn, Equiv.swap_apply_def]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] [Category.{v} C] in
/-- The first edges at one vertex are the three turns of one of them. -/
theorem eq_turn_or (τ σ : alternatingGroup (Fin 4)) (h : σ.1 0 = τ.1 0) :
    σ = τ ∨ σ = τ * turn ∨ σ = τ * turn * turn := by
  revert h
  revert τ σ
  decide +kernel

/-- The cyclic map, three times, is the identity. -/
theorem cyclicMap_three (τ : alternatingGroup (Fin 4)) (φ : L.multiplicitySpace τ) :
    L.cyclicMap (τ * turn * turn) (L.cyclicMap (τ * turn) (L.cyclicMap τ φ)) ≫
        eqToHom (congrArg (fun ρ => rowObj (endRow id (L.ends ρ)))
          (by
            rw [mul_assoc τ, mul_assoc τ,
              (by decide +kernel : turn * turn * turn = (1 : alternatingGroup (Fin 4))), mul_one] :
            τ * turn * turn * turn = τ)) = φ := by
  rw [cyclicMap_eq, cyclicMap_eq, cyclicMap_eq]
  refine (Category.comp_id _).trans ?_
  exact rotateFirst_rotateFirst_rotateFirst
    (A := L.edgeObj (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide)))
    (B := L.edgeObj (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide)))
    (D := L.edgeObj (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide)))
    (L.edgeObj (τ.1 1) (τ.1 0) (τ.1.injective.ne (by decide)))
    (L.edgeObj (τ.1 3) (τ.1 0) (τ.1.injective.ne (by decide)))
    (L.edgeObj (τ.1 2) (τ.1 0) (τ.1.injective.ne (by decide)))
    (L.edgePairing_compatible _ _ _) (L.edgePairing_compatible _ _ _)
    (L.edgePairing_compatible _ _ _) φ

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The cyclic map as a linear map. -/
noncomputable def cyclicLinearMap (τ : alternatingGroup (Fin 4)) :
    L.multiplicitySpace τ →ₗ[k] L.multiplicitySpace (τ * turn) where
  toFun := L.cyclicMap τ
  map_add' φ ψ := by
    rw [cyclicMap_eq, cyclicMap_eq, cyclicMap_eq]
    exact Pivotal.rotateFirst_add _ φ ψ
  map_smul' c φ := by
    rw [cyclicMap_eq, cyclicMap_eq]
    exact Pivotal.rotateFirst_smul _ c φ

/-- The transport of vectors along an equality of first edges, as a linear map. -/
noncomputable def transportLinearMap {σ τ : alternatingGroup (Fin 4)} (h : σ = τ) :
    L.multiplicitySpace σ →ₗ[k] L.multiplicitySpace τ where
  toFun φ := φ ≫ eqToHom (congrArg (fun ρ => rowObj (endRow id (L.ends ρ))) h)
  map_add' φ ψ := by simp
  map_smul' c φ := by simp

/-- The vector at the first edge `σ` determined by one at the first edge `τ` of the same
vertex. -/
noncomputable def carry (τ σ : alternatingGroup (Fin 4)) (h : σ.1 0 = τ.1 0) :
    L.multiplicitySpace τ →ₗ[k] L.multiplicitySpace σ :=
  if h₀ : σ = τ then L.transportLinearMap h₀.symm
  else if h₁ : σ = τ * turn then
    (L.transportLinearMap h₁.symm).comp (L.cyclicLinearMap τ)
  else
    (L.transportLinearMap (((eq_turn_or τ σ h).resolve_left h₀).resolve_left h₁).symm).comp
      ((L.cyclicLinearMap (τ * turn)).comp (L.cyclicLinearMap τ))

/-- Carrying to the same first edge changes nothing. -/
theorem carry_self (τ : alternatingGroup (Fin 4)) (h : τ.1 0 = τ.1 0)
    (φ : L.multiplicitySpace τ) : L.carry (k := k) τ τ h φ = φ := by
  rw [carry, dif_pos rfl]
  exact Category.comp_id φ

/-- Carrying commutes with the cyclic map. -/
theorem carry_turn (τ σ : alternatingGroup (Fin 4)) (h : σ.1 0 = τ.1 0)
    (h' : (σ * turn).1 0 = τ.1 0) (φ : L.multiplicitySpace τ) :
    L.carry (k := k) τ (σ * turn) h' φ = L.cyclicMap σ (L.carry (k := k) τ σ h φ) := by
  have h₁ : turn ≠ 1 := by decide +kernel
  have h₂ : turn * turn ≠ 1 := by decide +kernel
  have h₃ : turn * turn * turn = 1 := by decide +kernel
  obtain rfl | rfl | rfl := eq_turn_or τ σ h
  · rw [carry_self, carry, dif_neg (by simpa using h₁), dif_pos rfl]
    exact Category.comp_id _
  · rw [carry, dif_neg (by simpa [mul_assoc] using h₂), dif_neg (by simpa using h₁), carry,
      dif_neg (by simpa using h₁), dif_pos rfl]
    exact (Category.comp_id _).trans
      (congrArg (L.cyclicMap (τ * turn)) (Category.comp_id (L.cyclicMap τ φ)).symm)
  · have e : τ * turn * turn * turn = τ := by rw [mul_assoc τ, mul_assoc τ, h₃, mul_one]
    rw [carry, dif_pos e, carry, dif_neg (by simpa [mul_assoc] using h₂),
      dif_neg (by simpa using h₁)]
    change φ ≫ eqToHom _ = L.cyclicMap _ (L.cyclicMap _ (L.cyclicMap τ φ) ≫ 𝟙 _)
    rw [Category.comp_id]
    conv_lhs => rw [← L.cyclicMap_three τ φ]
    simp

variable {L}

/-- A symmetrised family takes the carried values. -/
theorem IsSymmetrized.eq_carry {x : ∀ τ, L.multiplicitySpace τ} (hx : L.IsSymmetrized x)
    (τ σ : alternatingGroup (Fin 4)) (h : σ.1 0 = τ.1 0) :
    x σ = L.carry (k := k) τ σ h (x τ) := by
  have ht := turn_mul_apply_zero τ
  have hs : ∀ σ (h : σ.1 0 = τ.1 0), x σ = L.carry (k := k) τ σ h (x τ) →
      x (σ * turn) = L.carry (k := k) τ (σ * turn) ((turn_mul_apply_zero σ).trans h) (x τ) :=
    fun σ h hσ => by rw [hx σ, hσ, ← L.carry_turn]
  obtain rfl | rfl | rfl := eq_turn_or τ σ h
  · rw [carry_self]
  · exact hs τ rfl (L.carry_self (k := k) τ rfl (x τ)).symm
  · exact hs _ ht (hs τ rfl (L.carry_self (k := k) τ rfl (x τ)).symm)

variable (L)

include k in
/-- A symmetrised family is one vector at a chosen first edge of each vertex. -/
theorem bijective_symmetrized (t : Fin 4 → alternatingGroup (Fin 4)) (ht : ∀ v, (t v).1 0 = v) :
    Function.Bijective
      (fun (x : {x : ∀ τ, L.multiplicitySpace τ // L.IsSymmetrized x}) (v : Fin 4) =>
        x.1 (t v)) := by
  refine ⟨fun x y hxy => Subtype.ext (funext fun σ => ?_), fun y => ?_⟩
  · rw [x.2.eq_carry (k := k) (t (σ.1 0)) σ (ht _).symm,
      y.2.eq_carry (k := k) (t (σ.1 0)) σ (ht _).symm]
    exact congrArg _ (congrFun hxy (σ.1 0))
  · have key : ∀ (σ : alternatingGroup (Fin 4)) (v : Fin 4) (hv : σ.1 0 = v)
        (h : σ.1 0 = (t (σ.1 0)).1 0), L.carry (k := k) (t (σ.1 0)) σ h (y (σ.1 0)) =
          L.carry (k := k) (t v) σ (hv.trans (ht v).symm) (y v) := by
      intro σ v hv h
      subst hv
      rfl
    refine ⟨⟨fun σ => L.carry (k := k) (t (σ.1 0)) σ (ht _).symm (y (σ.1 0)), fun σ => ?_⟩,
      funext fun v => ?_⟩
    · dsimp only
      rw [key (σ * turn) (σ.1 0) (turn_mul_apply_zero σ)]
      exact L.carry_turn _ σ _ _ _
    · change L.carry (k := k) (t ((t v).1 0)) (t v) (ht _).symm (y ((t v).1 0)) = y v
      rw [key (t v) v (ht v)]
      exact L.carry_self _ _ _

end TetrahedralLabelling

end CategoryTheory.PivotalCategoryB
