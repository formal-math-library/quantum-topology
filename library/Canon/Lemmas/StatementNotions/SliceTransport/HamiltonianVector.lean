/-
Hamiltonian vectors on the bundle over a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Differential
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Split
import Canon.Lemmas.StatementNotions.SliceTransport.Basic

/-!
# Hamiltonian vectors on `G × S`

Let `S` be the Kostant slice of a principal triple `(e, h, f)` of a group `G`.  The bracket of a
function `F` on `G × S` with another one is, at the point `(y, e + v)`, the derivative of the latter
along a tangent vector `(-x, w)` of `G × S`, where `w` is killed by `f`.  The pairing of this vector
with a tangent vector, for the symplectic form of `G × S`, is the derivative of `F`.

## Main results

* `StatementNotions.exists_groupDerivative`, `StatementNotions.exists_sliceDerivative`: the derivatives
  of functions on `G × S` in the two directions are linear and obey the Leibniz rule.
* `StatementNotions.exists_hamiltonianVector`: the Hamiltonian vector of a function.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup}

section Group

variable [Algebra.Smooth ℂ G.functions] {S : Set (Dual ℂ G.LieAlg)}

/-- A function on `G × S` is a function on the group along the right translations of a point. -/
theorem exists_groupFunction (y : PointGroup G) (s : S) :
    ∃ ρ : bundleFunctions S →ₐ[ℂ] G.functions,
      ∀ (F : bundleFunctions S) (k : PointGroup G), F.1 (y * k, s) = k.ofConv (ρ F) := by
  have h : ∀ F : bundleFunctions S, ∃ φ : G.functions, ∀ k : PointGroup G,
      F.1 (y * k, s) = k.ofConv φ := fun F ↦ by
    obtain ⟨z, rfl⟩ := bundleMap_surjective F
    exact ⟨leftShift y.ofConv (levelRestrict s.1 z), fun k ↦ by
      rw [apply_leftShift, apply_levelRestrict]
      rfl⟩
  choose ρ hρ using h
  exact ⟨{
    toFun := ρ
    map_one' := ext_of_forall_point fun k ↦ by rw [← hρ, map_one]; rfl
    map_mul' := fun F F' ↦ ext_of_forall_point fun k ↦ by rw [← hρ, map_mul, ← hρ, ← hρ]; rfl
    map_zero' := ext_of_forall_point fun k ↦ by rw [← hρ, map_zero]; rfl
    map_add' := fun F F' ↦ ext_of_forall_point fun k ↦ by rw [← hρ, map_add, ← hρ, ← hρ]; rfl
    commutes' := fun c ↦ ext_of_forall_point fun k ↦ by rw [← hρ, AlgHom.commutes]; rfl }, hρ⟩

/-- The derivatives of functions on `G × S` along the right translations of the group. -/
theorem exists_groupDerivative (y : PointGroup G) (s : S) :
    ∃ α : bundleFunctions S →ₗ[ℂ] Dual ℂ G.LieAlg,
      (∀ F ζ, α F ζ = unitDerivative ζ fun k ↦ F.1 (y * k, s)) ∧
      ∀ F F', α (F * F') = F.1 (y, s) • α F' + F'.1 (y, s) • α F := by
  obtain ⟨ρ, hρ⟩ := exists_groupFunction y s
  refine ⟨(PointDerivation.toForm ℂ G.functions).flip ∘ₗ ρ.toLinearMap,
    fun F ζ ↦ (unitDerivative_eq (hρ F) ζ).symm, fun F F' ↦ LinearMap.ext fun ζ ↦ ?_⟩
  have h1 : ∀ F : bundleFunctions S, F.1 (y, s) = Coalgebra.counit (R := ℂ) (ρ F) := fun F ↦ by
    have := hρ F 1
    rwa [mul_one] at this
  change PointDerivation.toForm ℂ G.functions ζ (ρ (F * F')) = _
  rw [map_mul, PointDerivation.toForm_mul, h1, h1, mul_comm (PointDerivation.toForm _ _ _ _)]
  rfl

end Group

variable [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)

/-- A function on the group does not depend on the point of the slice. -/
theorem bundleMap_baseFunction_slicePoint (φ : G.functions) (y : PointGroup G) :
    (fun u : SliceSpace f ↦
      (bundleMap _ (baseFunction φ)).1 (y, slicePoint hehf u)) = fun _ ↦ y.ofConv φ :=
  funext fun _ ↦ cotangentEval_baseFunction _ _ _

/-- An element of the Lie algebra is an affine function on the slice. -/
theorem bundleMap_fibreFunction_slicePoint (η : G.LieAlg) (y : PointGroup G) :
    (fun u : SliceSpace f ↦ (bundleMap _ (fibreFunction η)).1 (y, slicePoint hehf u)) =
      (fun _ ↦ killingForm ℂ G.LieAlg η e) +
        ⇑(killingForm ℂ G.LieAlg η ∘ₗ (LinearMap.ker (ad ℂ G.LieAlg f)).subtype) :=
  funext fun u ↦ (cotangentEval_fibreFunction _ _ _).trans
    ((LieModule.traceForm_comm ℂ G.LieAlg G.LieAlg (e + u) η).trans (map_add _ _ _))

/-- A function on `G × S` is polynomial along the slice. -/
theorem mem_polynomialFunctions_slicePoint (F : bundleFunctions (kostantSlice hehf))
    (y : PointGroup G) :
    (fun u : SliceSpace f ↦ F.1 (y, slicePoint hehf u)) ∈ polynomialFunctions ℂ (SliceSpace f) := by
  have hF : F ∈ Algebra.adjoin ℂ _ :=
    (adjoin_bundleMap (S := kostantSlice hehf)).symm ▸ Algebra.mem_top
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨φ, rfl⟩ | ⟨η, rfl⟩ := hF
    · rw [bundleMap_baseFunction_slicePoint]
      exact algebraMap_mem (polynomialFunctions ℂ _) _
    · rw [bundleMap_fibreFunction_slicePoint]
      exact add_mem (algebraMap_mem (polynomialFunctions ℂ _) _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  | algebraMap r => exact algebraMap_mem (polynomialFunctions ℂ _) r
  | add F₁ F₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
  | mul F₁ F₂ _ _ h₁ h₂ => exact mul_mem h₁ h₂

/-- The derivatives of functions on `G × S` along the slice. -/
theorem exists_sliceDerivative (y : PointGroup G) (v : SliceSpace f) :
    ∃ β : bundleFunctions (kostantSlice hehf) →ₗ[ℂ] Dual ℂ (SliceSpace f),
      (∀ F, β F = differential (fun u ↦ F.1 (y, slicePoint hehf u)) v) ∧
      ∀ F F', β (F * F') =
        F.1 (y, slicePoint hehf v) • β F' + F'.1 (y, slicePoint hehf v) • β F := by
  have h := fun F ↦ isDifferential_differential (mem_polynomialFunctions_slicePoint hehf F y)
  refine ⟨{
    toFun := fun F ↦ differential (fun u ↦ F.1 (y, slicePoint hehf u)) v
    map_add' := fun F F' ↦ congrFun (differential_eq ((h F).add (h F'))) v
    map_smul' := fun c F ↦ (congrFun (differential_eq ((isDifferential_const c).mul (h F)))
      v).trans (by simp) }, fun F ↦ rfl, fun F F' ↦ congrFun (differential_eq ((h F).mul (h F'))) v⟩

/-- **Hamiltonian vectors on `G × S`.**  The bracket with a function `F` is, at a point, the
derivative along a vector `(-x, w)`, which is given by the derivatives of `F` along the slice and
along the group. -/
theorem exists_hamiltonianVector [Algebra.Smooth ℂ G.functions]
    (F : bundleFunctions (kostantSlice hehf)) (y : PointGroup G) (v : SliceSpace f) :
    ∃ (x : G.LieAlg) (w : SliceSpace f),
      (∀ F', ((bundlePoisson hehf).bracket F F').1 (y, slicePoint hehf v) =
        differential (fun u ↦ F'.1 (y, slicePoint hehf u)) v w -
          unitDerivative x fun k ↦ F'.1 (y * k, slicePoint hehf v)) ∧
      (∀ w' : SliceSpace f, killingForm ℂ G.LieAlg x w' =
        differential (fun u ↦ F.1 (y, slicePoint hehf u)) v w') ∧
      ∀ ζ, killingForm ℂ G.LieAlg w ζ =
        (unitDerivative ζ fun k ↦ F.1 (y * k, slicePoint hehf v)) -
          killingForm ℂ G.LieAlg ⁅e + (v : G.LieAlg), x⁆ ζ := by
  obtain ⟨α, hα, hαm⟩ := exists_groupDerivative y (slicePoint hehf v)
  obtain ⟨β, hβ, hβm⟩ := exists_sliceDerivative hehf y v
  simp only [← hβ, ← hα]
  have hκ := IsKilling.killingForm_nondegenerate ℂ G.LieAlg
  have hf : ∀ (w : SliceSpace f) u, killingForm ℂ G.LieAlg ⁅f, u⁆ w = 0 := fun w u ↦ by
    rw [LieModule.traceForm_apply_lie_apply', show ⁅f, (w : G.LieAlg)⁆ = 0 from w.2, map_zero,
      neg_zero]
  -- the derivatives of the generators
  have hβφ : ∀ φ, β (bundleMap _ (baseFunction φ)) = 0 := fun φ ↦ by
    rw [hβ, bundleMap_baseFunction_slicePoint, differential_eq (isDifferential_const _)]
    rfl
  have hβη : ∀ η w, β (bundleMap _ (fibreFunction η)) w = killingForm ℂ G.LieAlg η w := fun η w ↦ by
    rw [hβ, bundleMap_fibreFunction_slicePoint,
      differential_eq ((isDifferential_const _).add (isDifferential_linear _))]
    simp
  have hαφ : ∀ φ ζ, α (bundleMap _ (baseFunction φ)) ζ =
      unitDerivative ζ fun k ↦ (y * k).ofConv φ := fun φ ζ ↦ by
    rw [hα]
    simp only [bundleMap_apply, cotangentEval_baseFunction]
  have hαη : ∀ η, α (bundleMap _ (fibreFunction η)) = 0 := fun η ↦ LinearMap.ext fun ζ ↦ by
    rw [hα]
    simp only [bundleMap_apply, cotangentEval_fibreFunction, unitDerivative_const,
      LinearMap.zero_apply]
  have hF : F ∈ Algebra.adjoin ℂ _ :=
    (adjoin_bundleMap (S := kostantSlice hehf)).symm ▸ Algebra.mem_top
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨φ, rfl⟩ | ⟨η, rfl⟩ := hF
    · obtain ⟨p, hp⟩ : ∃ p, killingForm ℂ G.LieAlg p = α (bundleMap _ (baseFunction φ)) :=
        (LinearMap.BilinForm.toDual _ hκ).surjective _
      obtain ⟨w, u, hw, rfl⟩ := exists_add_lie_lie ℂ hehf.1 v.2 p
      rw [map_add] at hp
      refine ⟨⁅f, u⁆, ⟨w, hw⟩, fun F' ↦ ?_, fun w' ↦ ?_, fun ζ ↦ ?_⟩
      · let χ : bundleFunctions (kostantSlice hehf) →ₐ[ℂ] ℂ :=
          (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (y, slicePoint hehf v)).comp (bundleFunctions _).val
        let D : bundleFunctions (kostantSlice hehf) →ₗ[ℂ] ℂ :=
          χ.toLinearMap ∘ₗ (bundlePoisson hehf).bracket (bundleMap _ (baseFunction φ)) -
            (LinearMap.applyₗ ⟨w, hw⟩ ∘ₗ β - LinearMap.applyₗ ⁅f, u⁆ ∘ₗ α)
        refine sub_eq_zero.1 (LinearMap.congr_fun (eq_zero_of_leibniz χ (D := D) (fun a b ↦ ?_)
          (adjoin_bundleMap (S := kostantSlice hehf)) fun F' hF' ↦ ?_) F')
        · have hχ : ∀ a : bundleFunctions _, a.1 (y, slicePoint hehf v) = χ a := fun _ ↦ rfl
          simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
            AlgHom.toLinearMap_apply, PoissonAlgebra.leibniz, hβm, hαm, map_add, map_mul,
            LinearMap.smul_apply, smul_eq_mul, hχ]
          ring
        · obtain ⟨φ', rfl⟩ | ⟨η, rfl⟩ := hF'
          · refine sub_eq_zero.2
              ((bundlePoisson_baseFunction hehf (u := u) (fun w' ↦ ?_) φ').trans ?_)
            · rw [← hαφ, ← hp, LinearMap.add_apply, LieModule.traceForm_comm, hf ⟨w, hw⟩, zero_add,
                LieModule.traceForm_apply_lie_apply]
              rfl
            · rw [← hαφ]
              simp [hβφ]
          · obtain ⟨x, u', hη, hx⟩ := exists_centraliser_add hehf (slicePoint hehf v) η
            have h1 : killingForm ℂ G.LieAlg ⁅e + (v : G.LieAlg), ⁅f, u⁆⁆ x = 0 := by
              rw [LieModule.traceForm_apply_lie_apply, ← lie_skew, map_neg, neg_eq_zero]
              exact hx _
            have h := bundlePoisson_linear hehf hη hx (bundleMap _ (baseFunction φ)) y
            rw [← hα, ← hp, LinearMap.add_apply, h1, add_zero] at h
            refine sub_eq_zero.2 (((congrArg χ (PoissonAlgebra.bracket_swap _ _ _)).trans
              (congrArg Neg.neg h)).trans ?_)
            simp [hβη, hαη, hη, hf ⟨w, hw⟩, LieModule.traceForm_comm ℂ G.LieAlg G.LieAlg w x]
      · rw [hβφ, LinearMap.zero_apply, hf w']
      · rw [← hp, LinearMap.add_apply, add_sub_cancel_right]
    · obtain ⟨x, u, hη, hx⟩ := exists_centraliser_add hehf (slicePoint hehf v) η
      refine ⟨x, 0, fun F' ↦ ?_, fun w' ↦ ?_, fun ζ ↦ ?_⟩
      · rw [bundlePoisson_linear hehf hη hx, map_zero, zero_sub, hα]
      · rw [hβη, hη, map_add, LinearMap.add_apply, hf, add_zero]
      · rw [hαη, LieModule.traceForm_apply_lie_apply, ZeroMemClass.coe_zero, map_zero,
          LinearMap.zero_apply, zero_sub, zero_eq_neg]
        exact hx ζ
  | algebraMap r =>
    refine ⟨0, 0, fun F' ↦ ?_, fun w' ↦ ?_, fun ζ ↦ ?_⟩
    · rw [PoissonAlgebra.bracket_swap, bracket_algebraMap, neg_zero, map_zero, map_zero, sub_zero]
      rfl
    · rw [hβ, map_zero]
      exact (LinearMap.congr_fun (congrFun (differential_eq (isDifferential_const r)) v) w').symm
    · rw [hα, lie_zero, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, sub_zero]
      exact (unitDerivative_const ζ r).symm
  | add F₁ F₂ _ _ h₁ h₂ =>
    obtain ⟨x₁, w₁, h₁, h₁', h₁''⟩ := h₁
    obtain ⟨x₂, w₂, h₂, h₂', h₂''⟩ := h₂
    refine ⟨x₁ + x₂, w₁ + w₂, fun F' ↦ ?_, fun w' ↦ ?_, fun ζ ↦ ?_⟩
    · rw [map_add, LinearMap.add_apply, map_add, map_add, add_sub_add_comm, ← h₁, ← h₂]
      rfl
    · rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h₁', h₂']
    · rw [Submodule.coe_add, map_add, map_add, lie_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm, h₁'', h₂'']
  | mul F₁ F₂ _ _ h₁ h₂ =>
    obtain ⟨x₁, w₁, h₁, h₁', h₁''⟩ := h₁
    obtain ⟨x₂, w₂, h₂, h₂', h₂''⟩ := h₂
    let c₁ := F₁.1 (y, slicePoint hehf v)
    let c₂ := F₂.1 (y, slicePoint hehf v)
    refine ⟨c₁ • x₂ + c₂ • x₁, c₁ • w₂ + c₂ • w₁, fun F' ↦ ?_, fun w' ↦ ?_, fun ζ ↦ ?_⟩
    · rw [(bundlePoisson hehf).bracket_skew_and_leibniz.2]
      change c₁ * _ + c₂ * _ = _
      rw [h₁, h₂]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    · rw [hβm]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h₁', h₂']
      rfl
    · rw [hαm]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, lie_add, lie_smul, h₁'', h₂'', smul_eq_mul]
      ring

end StatementNotions
