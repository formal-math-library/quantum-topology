import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Quot
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Algebra.Group.End

/-!
# The three-torus over translations of the two-torus

The map from the two-torus times the line to the three-torus that winds by a translation vector
is a local diffeomorphism with a constant shear as differential.
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff

namespace Canon.TorusTranslation

open FlatTorus

/-- The model of the product of the plane and the line. -/
abbrev PlaneLine : Type := EuclideanSpace ℝ (Fin 2) × ℝ

/-- The two-torus as a closed oriented surface. -/
abbrev surface : ClosedOrientedManifold 2 where
  carrier := Space 2
  orientation := FlatTorus.orientation 2

/-- The shear `(v, t) ↦ (v - t α, t)`. -/
def shear (α : EuclideanSpace ℝ (Fin 2)) : PlaneLine ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1 0 - p.2 * α 0, p.1 1 - p.2 * α 1, p.2]
      invFun := fun w ↦ (WithLp.toLp 2 ![w 0 + w 2 * α 0, w 1 + w 2 * α 1], w 2)
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun p ↦ by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp }

/-- The three-torus, oriented by the sheared product of the plane and the line. -/
abbrev total (α : EuclideanSpace ℝ (Fin 2)) : ClosedOrientedManifold 3 where
  carrier := Space 3
  orientation :=
    { orient := fun _ ↦ pushOrientation (shear α).toLinearEquiv
        (prodOrientation (stdBasis 2).orientation realOrientation)
      eventually_preserves := fun x ↦ by
        filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source.mem_nhds
          (mem_chart_source _ x)] with y hy
        rw [tangentCoordChange_eq x y hy]
        exact preservesOrientation_id _ }

theorem isLocalDiffeomorph_quot {k : ℕ} :
    IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ (quot (d := k)) := fun v ↦
  ⟨{ toPartialEquiv := (chart v).symm.toPartialEquiv
     open_source := (chart v).open_target
     open_target := (chart v).open_source
     contMDiffOn_toFun := contMDiff_quot.contMDiffOn
     contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas
       (IsManifold.subset_maximalAtlas (mem_range_self v)) },
    fun i ↦ by simp, fun _ _ ↦ rfl⟩

/-- The map adding the class of `a` on the two-torus. -/
def addClass (a : EuclideanSpace ℝ (Fin 2)) (x : surface.carrier) : surface.carrier :=
  fun i ↦ x i + (a i : UnitAddCircle)

theorem addClass_quot (a v : EuclideanSpace ℝ (Fin 2)) : addClass a (quot v) = quot (v + a) :=
  funext fun i ↦ by simp [addClass, quot]

theorem contMDiff_addClass (a : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (addClass a) := fun x ↦ by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_quot.surjective x
  rw [← (isLocalDiffeomorph_quot y).contMDiffAt_comp_iff_o,
    show addClass a ∘ quot = quot ∘ fun z ↦ z + a from funext (addClass_quot a)]
  exact contMDiff_quot.contMDiffAt.comp y
    (contDiff_id.add contDiff_const).contMDiff.contMDiffAt

/-- The translation of the two-torus by the class of `α`. -/
def translation (α : EuclideanSpace ℝ (Fin 2)) :
    surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ surface.carrier where
  toFun := addClass α
  invFun := addClass (-α)
  left_inv x := funext fun i ↦ by simp [addClass]
  right_inv x := funext fun i ↦ by simp [addClass]
  contMDiff_toFun := contMDiff_addClass α
  contMDiff_invFun := contMDiff_addClass (-α)

/-- The quotient map of the mapping torus of a translation. -/
def torusMap (α : EuclideanSpace ℝ (Fin 2)) (p : surface.carrier × ℝ) : (total α).carrier :=
  ![p.1 0 - ((p.2 * α 0 : ℝ) : UnitAddCircle), p.1 1 - ((p.2 * α 1 : ℝ) : UnitAddCircle),
    (p.2 : UnitAddCircle)]

theorem torusMap_quot (α v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    torusMap α (quot v, t) = quot (shear α (v, t)) :=
  funext fun i ↦ by fin_cases i <;> simp [torusMap, quot, shear]

/-- The shear as a diffeomorphism of the product manifold with space. -/
def shearDiffeomorph (α : EuclideanSpace ℝ (Fin 2)) :
    PlaneLine ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toEquiv := (shear α).toLinearEquiv.toEquiv
  contMDiff_toFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (shear α).contDiff.contMDiff
  contMDiff_invFun := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (shear α).symm.contDiff.contMDiff

theorem isLocalDiffeomorph_torusMap (α : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (torusMap α) := by
  rintro ⟨x, t⟩
  obtain ⟨v, rfl⟩ := isOpenQuotientMap_quot.surjective x
  have hl : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (quot (d := 2)) id) (v, t) :=
    (isLocalDiffeomorph_quot v).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
  refine hl.of_comp_right (h := torusMap α) ?_
  rw [show torusMap α ∘ Prod.map quot id = quot ∘ shear α from
    funext fun p ↦ torusMap_quot α p.1 p.2]
  have hs : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (shear α) (v, t) :=
    (shearDiffeomorph α).isLocalDiffeomorph (v, t)
  exact hs.comp (K := 𝓡 3) (P := Space 3) (isLocalDiffeomorph_quot _)

theorem differential_torusMap (α v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    differential ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (torusMap α) (quot v, t) =
      (shear α : PlaneLine →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  have h : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (quot (d := 2)) id) (v, t) (ContinuousLinearMap.id ℝ PlaneLine) := by
    have h := HasMFDerivAt.prodMap (p := (v, t)) (hasMFDerivAt_quot v)
      (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t)
    rw [(hasMFDerivAt_quot v).mfderiv, (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).mfderiv] at h
    exact h
  have hπ := ((isLocalDiffeomorph_torusMap α (quot v, t)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h₁ := hπ.comp (v, t) h
  have h₂ : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (torusMap α ∘ Prod.map quot id) (v, t)
      (shear α : PlaneLine →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [show torusMap α ∘ Prod.map quot id = quot ∘ shear α from
      funext fun p ↦ torusMap_quot α p.1 p.2]
    have hs : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (shear α) (v, t)
        (shear α : PlaneLine →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      have := ((shear α).hasFDerivAt (x := (v, t))).hasMFDerivAt
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact (hasMFDerivAt_quot _).comp (v, t) hs
  exact hasMFDerivAt_unique h₁ h₂

theorem zpow_translation (α : EuclideanSpace ℝ (Fin 2)) (n : ℤ) (x : surface.carrier) (i : Fin 2) :
    (((translation α).toEquiv : Equiv.Perm surface.carrier) ^ n) x i =
      x i + ((n * α i : ℝ) : UnitAddCircle) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    show addClass α x i + _ = _
    rw [addClass, add_assoc, ← AddCircle.coe_add]
    congr 2
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    show addClass (-α) x i + _ = _
    rw [addClass, add_assoc, ← AddCircle.coe_add]
    congr 2
    push_cast
    simp only [PiLp.neg_apply]
    ring

end Canon.TorusTranslation

end
