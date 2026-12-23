import Canon.OblomkovRozansky.FreeHilbertBundle
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Tests of the tautological bundle of the free flag Hilbert scheme
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization
open scoped TensorProduct

namespace OblomkovRozansky.FreeHilbertBundleSanity

open FreeTriple

variable {n k : ℕ}

/-- The structure sheaf, in even period with zero differential. -/
def structureSheaf (n : ℕ) : PeriodicComplex n where
  carrier := functions n
  rep := functionRep n
  rational := isRationalRep_functionRep
  rep_smul h f g := functionRep_mul h f g
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

/-- The structure sheaf in odd period with zero differential. -/
def oddStructureSheaf (n : ℕ) : PeriodicComplex n :=
  { structureSheaf n with
    sign := -LinearMap.id
    sign_sign := fun _ => neg_neg _
    sign_rep := fun h m => ((functionRep n h).map_neg m).symm
    sign_differential := fun _ => by simp only [structureSheaf]; exact neg_zero.trans neg_zero.symm }

/-- The group element `(b, λ, μ)`. -/
def element (b : borelSubgroup n) (l m : ℂˣ) : EquivGroup Unit n 1 :=
  ((), fun _ => b, l, m)

theorem tautologicalRep_scalar (l m : ℂˣ) (v : Fin n → ℂ) :
    tautologicalRep n (element (1 : borelSubgroup n) l m) v = (l : ℂ) • v := by
  simp [tautologicalRep, element, matrixPart]

theorem tautologicalRep_transvection (t : ℂ) (v : Fin 2 → ℂ) :
    tautologicalRep 2 (element (borelTransvection (0 : Fin 2) 1 (by decide) t) 1 1) v =
      ![v 0 + t * v 1, v 1] := by
  ext i
  fin_cases i <;>
    simp [tautologicalRep, element, matrixPart, borelTransvection, transvection, mulVec,
      dotProduct, Fin.sum_univ_two]

/-- The vector of a triple is an equivariant section of the bundle. -/
theorem tautological_section (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    (h • p).v = tautologicalRep n h p.v :=
  rfl

theorem tautologicalRep_preserves_line (h : EquivGroup Unit 2 1) :
    tautologicalRep 2 h ![1, 0] 1 = 0 := by
  have hb : (matrixPart h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    blockTriangular_matrixPart h (show (0 : Fin 2) < 1 by decide)
  simp [tautologicalRep, mulVec, dotProduct, Fin.sum_univ_two, hb]

theorem tautologicalRep_moves_second :
    tautologicalRep 2 (element (borelTransvection (0 : Fin 2) 1 (by decide) 1) 1 1) ![0, 1] ≠
      ![0, 1] := fun h => by
  rw [tautologicalRep_transvection] at h
  simpa using congrFun h 0

/-- The first exterior power pairs invariantly with the bundle. -/
theorem exteriorDualRep_one_pairing (h : EquivGroup Unit n 1)
    (x : ⋀[ℂ]^1 (Module.Dual ℂ (Fin n → ℂ))) (v : Fin n → ℂ) :
    exteriorPower.oneEquiv ℂ _ (exteriorDualRep n 1 h x) (tautologicalRep n h v) =
      exteriorPower.oneEquiv ℂ _ x v := by
  obtain ⟨φ, rfl⟩ := (exteriorPower.oneEquiv ℂ _).symm.surjective x
  simp [exteriorPower.oneEquiv_symm_apply, exteriorDualRep, Module.Dual.transpose_apply]

/-- On a wedge of linear forms the group acts on every factor, by the inverse on the vectors. -/
theorem exteriorDualRep_ιMulti (h : EquivGroup Unit n 1)
    (f : Fin k → Module.Dual ℂ (Fin n → ℂ)) :
    exteriorDualRep n k h (exteriorPower.ιMulti ℂ k f) =
      exteriorPower.ιMulti ℂ k fun i => f i ∘ₗ tautologicalRep n h⁻¹ :=
  exteriorPower.map_apply_ιMulti _ _

theorem exteriorDualRep_zero (h : EquivGroup Unit n 1)
    (x : ⋀[ℂ]^0 (Module.Dual ℂ (Fin n → ℂ))) : exteriorDualRep n 0 h x = x :=
  (exteriorPower.zeroEquiv ℂ _).injective
    (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality ((tautologicalRep n).dual h)) x)

theorem exteriorDualRep_scalar (l m : ℂˣ) (x : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :
    exteriorDualRep n k (element (1 : borelSubgroup n) l m) x = ((l : ℂ)⁻¹) ^ k • x := by
  have hd : ∀ φ : Module.Dual ℂ (Fin n → ℂ),
      (tautologicalRep n).dual (element (1 : borelSubgroup n) l m) φ = (l : ℂ)⁻¹ • φ := by
    intro φ
    refine LinearMap.ext fun v => ?_
    simp [Module.Dual.transpose_apply, tautologicalRep, element, matrixPart]
  have := congrArg (fun f => f x) (exteriorPower.linearMap_ext (R := ℂ) (n := k)
    (f := exteriorDualRep n k (element (1 : borelSubgroup n) l m))
    (g := ((l : ℂ)⁻¹) ^ k • LinearMap.id) ?_)
  · simpa using this
  refine AlternatingMap.ext fun f => ?_
  show exteriorPower.map k _ (exteriorPower.ιMulti ℂ k f) = _
  rw [exteriorPower.map_apply_ιMulti,
    show _ ∘ f = fun i => (l : ℂ)⁻¹ • f i from funext fun i => hd (f i)]
  exact ((exteriorPower.ιMulti ℂ k).toMultilinearMap.map_smul_univ _ f).trans (by simp)

/-- On the top exterior power the group acts by the inverse of the determinant. -/
theorem exteriorDualRep_top (h : EquivGroup Unit n 1)
    (x : ⋀[ℂ]^n (Module.Dual ℂ (Fin n → ℂ))) :
    exteriorDualRep n n h x = LinearMap.det (tautologicalRep n h⁻¹) • x := by
  have key : ∀ (L : Module.Dual ℂ (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ)),
      exteriorPower.map n L = LinearMap.det L • LinearMap.id := by
    intro L
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun f => ?_)
    show exteriorPower.map n L (exteriorPower.ιMulti ℂ n f) = _
    rw [exteriorPower.map_apply_ιMulti]
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun c => ?_)
    let e := (Pi.basisFun ℂ (Fin n)).dualBasis
    let A := c.compAlternatingMap (exteriorPower.ιMulti ℂ n)
    rw [map_sub, sub_eq_zero]
    show A (L ∘ f) = c (LinearMap.det L • exteriorPower.ιMulti ℂ n f)
    rw [map_smul, smul_eq_mul]
    show A (L ∘ f) = LinearMap.det L * A f
    rw [A.eq_smul_basis_det e, AlternatingMap.smul_apply, AlternatingMap.smul_apply,
      Module.Basis.det_comp, smul_eq_mul, smul_eq_mul]
    ring
  show exteriorPower.map n ((tautologicalRep n).dual h) x = _
  rw [key, LinearMap.smul_apply, LinearMap.id_apply]
  exact congrArg (· • x) (LinearMap.det_dualMap _)

theorem exteriorDualRep_finrank :
    Module.finrank ℂ (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) = n.choose k := by
  rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun]

theorem exteriorDualRep_subsingleton (hk : n < k) :
    Subsingleton (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :=
  Module.finrank_zero_iff.1 (exteriorDualRep_finrank.trans (Nat.choose_eq_zero_of_lt hk))

variable (P : PeriodicComplex n)

theorem tensor_rep_tmul (h : EquivGroup Unit n 1) (m : P.carrier)
    (x : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :
    (P.tensorExteriorDual k).rep h (m ⊗ₜ x) = P.rep h m ⊗ₜ exteriorDualRep n k h x :=
  rfl

theorem tensor_sign_tmul (m : P.carrier) (x : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :
    (P.tensorExteriorDual k).sign (m ⊗ₜ x) = P.sign m ⊗ₜ x :=
  rfl

theorem tensor_differential_tmul (m : P.carrier) (x : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :
    (P.tensorExteriorDual k).differential (m ⊗ₜ x) = P.differential m ⊗ₜ x :=
  rfl

/-- The bundle is even, so the tensor product of the structure sheaf is. -/
theorem tensor_structureSheaf_even (k : ℕ)
    (z : ((structureSheaf n).tensorExteriorDual k).carrier) :
    ((structureSheaf n).tensorExteriorDual k).sign z = z := by
  exact LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.map_id (R := ℂ) (A := functions n)
    (M := functions n) (N := ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)))) z

theorem tensor_oddStructureSheaf_odd (f : functions n)
    (x : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :
    ((oddStructureSheaf n).tensorExteriorDual k).sign (f ⊗ₜ x) = (-f) ⊗ₜ x :=
  rfl

/-- The torus acts on the constants tensored with the bundle through its weight. -/
theorem tensor_structureSheaf_weight (l m : ℂˣ)
    (x : ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) :
    ((structureSheaf n).tensorExteriorDual k).rep (element (1 : borelSubgroup n) l m)
        ((1 : functions n) ⊗ₜ x) =
      ((1 : functions n) ⊗ₜ (((l : ℂ)⁻¹) ^ k • x)) :=
  congrArg₂ (TensorProduct.tmul ℂ) rfl (exteriorDualRep_scalar l m x)

/-- Tensoring with the zeroth power changes nothing. -/
theorem tensor_zero_iso (P : PeriodicComplex n) :
    Nonempty (P.tensorExteriorDual 0 ≅ P) := by
  let e : P.carrier ⊗[ℂ] ⋀[ℂ]^0 (Module.Dual ℂ (Fin n → ℂ)) ≃ₗ[functions n] P.carrier :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (functions n) P.carrier)
      (exteriorPower.zeroEquiv ℂ _)).trans
        (TensorProduct.AlgebraTensorModule.rid ℂ (functions n) P.carrier)
  have h₁ : ∀ h z, e ((P.tensorExteriorDual 0).rep h z) = P.rep h (e z) := by
    intro h (z : P.carrier ⊗[ℂ] ⋀[ℂ]^0 (Module.Dual ℂ (Fin n → ℂ)))
    show e (TensorProduct.map (P.rep h) (exteriorDualRep n 0 h) z) = P.rep h (e z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m x =>
      simp [e, exteriorDualRep_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have h₂ : ∀ z, e ((P.tensorExteriorDual 0).sign z) = P.sign (e z) := by
    intro (z : P.carrier ⊗[ℂ] ⋀[ℂ]^0 (Module.Dual ℂ (Fin n → ℂ)))
    show e (TensorProduct.AlgebraTensorModule.map P.sign LinearMap.id z) = P.sign (e z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m x =>
      simp [e]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have h₃ : ∀ z, e ((P.tensorExteriorDual 0).differential z) = P.differential (e z) := by
    intro (z : P.carrier ⊗[ℂ] ⋀[ℂ]^0 (Module.Dual ℂ (Fin n → ℂ)))
    show e (TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id z) = P.differential (e z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m x =>
      simp [e]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  exact ⟨{
    hom := ⟨e.toLinearMap, h₁, h₂, h₃⟩
    inv := ⟨e.symm.toLinearMap,
      fun h z => e.symm_apply_eq.2 (by rw [h₁]; exact congrArg _ (e.apply_symm_apply z).symm),
      fun z => e.symm_apply_eq.2 (by rw [h₂]; exact congrArg _ (e.apply_symm_apply z).symm),
      fun z => e.symm_apply_eq.2 (by rw [h₃]; exact congrArg _ (e.apply_symm_apply z).symm)⟩
    hom_inv_id := PeriodicComplex.Hom.ext (LinearMap.ext e.symm_apply_apply)
    inv_hom_id := PeriodicComplex.Hom.ext (LinearMap.ext e.apply_symm_apply) }⟩

theorem tensor_above_rank (hk : n < k) : Subsingleton (P.tensorExteriorDual k).carrier := by
  have := exteriorDualRep_subsingleton hk
  show Subsingleton (P.carrier ⊗[ℂ] ⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ)))
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul m x => rw [Subsingleton.elim x 0]; exact TensorProduct.tmul_zero _ m
  | add a b ha hb => rw [ha, hb, add_zero]

/-- The vector of a triple gives an equivariant map from the dual bundle to the functions. -/
theorem exists_evaluation :
    ∃ f : (structureSheaf n).tensorExteriorDual 1 ⟶ structureSheaf n, ∀ i : Fin n,
      f.linear ((1 : functions n) ⊗ₜ exteriorPower.ιMulti ℂ 1
        fun _ => (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ)) = vecEntry i := by
  let ev : Module.Dual ℂ (Fin n → ℂ) →ₗ[ℂ] functions n :=
    ∑ i, (LinearMap.applyₗ (Pi.single i 1 : Fin n → ℂ)).smulRight (vecEntry i)
  have hev : ∀ φ p, evalAt p (ev φ) = φ p.v := by
    intro φ p
    conv_rhs => rw [pi_eq_sum_univ' p.v, map_sum]
    simp [ev, evalAt, vecEntry, mul_comm]
  let L : functions n ⊗[ℂ] ⋀[ℂ]^1 (Module.Dual ℂ (Fin n → ℂ)) →ₗ[functions n] functions n :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton (functions n) _
      (ev ∘ₗ (exteriorPower.oneEquiv ℂ _).toLinearMap))
  have hL : ∀ g x, L (g ⊗ₜ x) = g * ev (exteriorPower.oneEquiv ℂ _ x) := fun g x => rfl
  refine ⟨⟨L, ?_, ?_, ?_⟩, fun i => ?_⟩
  · intro h (z : functions n ⊗[ℂ] ⋀[ℂ]^1 (Module.Dual ℂ (Fin n → ℂ)))
    show L (TensorProduct.map (functionRep n h) (exteriorDualRep n 1 h) z) = functionRep n h (L z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g x =>
      rw [TensorProduct.map_tmul]
      rw [hL, hL, functionRep_mul]
      congr 1
      refine Subtype.ext (funext fun p => ?_)
      refine (hev _ p).trans (Eq.trans ?_ (hev _ (h⁻¹ • p)).symm)
      conv_lhs => rw [← smul_inv_smul h p, tautological_section]
      exact exteriorDualRep_one_pairing h x _
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  · intro z
    exact congrArg L (tensor_structureSheaf_even 1 z)
  · intro (z : functions n ⊗[ℂ] ⋀[ℂ]^1 (Module.Dual ℂ (Fin n → ℂ)))
    show L (TensorProduct.AlgebraTensorModule.map (0 : functions n →ₗ[functions n] functions n)
      LinearMap.id z) = 0
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g x =>
      show L ((0 : functions n) ⊗ₜ x) = 0
      rw [TensorProduct.zero_tmul, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  · show L _ = _
    refine (hL _ _).trans ?_
    rw [one_mul, exteriorPower.oneEquiv_ιMulti]
    refine Subtype.ext (funext fun p => ?_)
    exact hev _ p

end OblomkovRozansky.FreeHilbertBundleSanity

end
