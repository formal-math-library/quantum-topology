import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkProducts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.EigenvalueBounds

/-!
# The eigenvalues on the product of the members of a projective system

The elements of the product of the members that the transition maps fix are the elements of the
limit. So the eigenvalues on the limit of an endomorphism of the system are those on the fixed
elements. If the system is adic up to torsion, a polynomial kills the endomorphism of the product,
if it kills that of the limit.

## Main results

* `WebsterWilliamson.hasEigenvaluesIn_productRep`, `WebsterWilliamson.isKilledBy_productRep`
-/

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {O : Type} [CommRing O] {A : Endofunctor.Algebra (𝟭 (ℕᵒᵖ ⥤ ModuleCat.{0} O))}

variable (A) in
/-- The elements of the limit as families of elements of the members. -/
def limitProduct : (limit A.a : ModuleCat O) →ₗ[O] ∀ m : ULift.{1} ℕ, A.a.obj (op m.down) :=
  LinearMap.pi fun m ↦ (limit.π A.a (op m.down)).hom

theorem injective_limitProduct : Function.Injective (limitProduct A) := fun _ _ h ↦
  Concrete.limit_ext _ _ _ fun m ↦ congrFun h ⟨m.unop⟩

theorem exact_limitProduct :
    Function.Exact (limitProduct A) (productShift A - 1 : Module.End O _) := fun x ↦ by
  rw [LinearMap.sub_apply, sub_eq_zero, Module.End.one_apply]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx {m n : ℕ} (hmn : m ≤ n) : A.a.map (homOfLE hmn).op (x ⟨n⟩) = x ⟨m⟩ := by
      induction n, hmn using Nat.le_induction with
      | base => exact congr($(A.a.map_id _) _)
      | succ n hmn ih =>
        exact (congr($(A.a.map_comp (homOfLE n.le_succ).op (homOfLE hmn).op) _)).trans
          ((congrArg _ (congrFun h ⟨n⟩)).trans ih)
    let s : Cone A.a :=
      { pt := .of O O
        π.app m := ModuleCat.ofHom (LinearMap.toSpanSingleton O _ (x ⟨m.unop⟩))
        π.naturality m n f := by
          ext
          refine (one_smul O _).trans ((hx (leOfHom f.unop)).symm.trans ?_)
          exact congrArg (A.a.map f) (one_smul O _).symm }
    refine ⟨limit.lift A.a s (1 : O), funext fun m ↦ ?_⟩
    exact (congr($(limit.lift_π s (op m.down)) (1 : O))).trans (one_smul O _)
  · rintro ⟨y, rfl⟩
    exact funext fun m ↦ congr($(limit.w A.a (homOfLE m.down.le_succ).op) y)

variable (A) in
/-- The endomorphism of the limit. -/
def limitEnd : Module.End O (limit A.a : ModuleCat O) := (lim.map A.str).hom

theorem limitProduct_comp : limitProduct A ∘ₗ limitEnd A = productEnd A ∘ₗ limitProduct A :=
  LinearMap.ext fun y ↦ funext fun m ↦ congr($(limMap_π A.str (op m.down)) y)

theorem productRep_ρ : ((productRep O).obj A).ρ (.ofAdd 1, 1) = productEnd A ∧
    ((productRep O).obj A).ρ (1, .ofAdd 1) = productShift A :=
  ⟨(mul_one _).trans (pow_one _), (one_mul _).trans (pow_one _)⟩

variable {K : Type} [Field K] [Algebra O K]

theorem hasEigenvaluesIn_productRep [Module.Flat O K] {U : Set K}
    (h : ∀ α, withEigenvalue α ((mapEndomorphism lim).obj A) → α ∈ U) :
    HasEigenvaluesIn U ((productRep O ⋙ extendRep O K _).obj A) := fun α v hv h₁ h₂ ↦ by
  replace h₁ : (productShift A).baseChange K v = v :=
    (congrArg (fun f ↦ LinearMap.baseChange K f v) productRep_ρ.2).symm.trans h₁
  replace h₂ : (productEnd A).baseChange K v = α • v :=
    (congrArg (fun f ↦ LinearMap.baseChange K f v) productRep_ρ.1).symm.trans h₂
  obtain ⟨w, rfl⟩ := (Module.Flat.lTensor_exact K exact_limitProduct v).1 (by
    rw [LinearMap.lTensor_sub]
    exact sub_eq_zero.2 (h₁.trans congr($(LinearMap.lTensor_id K _) v).symm))
  refine h α (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩ (x := w))
  · have h₃ := congr(LinearMap.baseChange K $(limitProduct_comp (A := A)) w)
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h₃
    exact Module.Flat.lTensor_preserves_injective_linearMap _ injective_limitProduct
      (h₃.trans (h₂.trans (map_smul ((limitProduct A).baseChange K) α w).symm))
  · rintro rfl
    exact hv (map_zero _)

open Polynomial

/-- A polynomial that kills the endomorphism of the limit of a nearly adic system kills the
endomorphism of the product of the members. -/
theorem aeval_productEnd_eq_zero {a : O} (ha : algebraMap O K a ≠ 0) (hA : IsNearlyAdic a A.a)
    {p : K[X]} (hp : aeval ((limitEnd A).baseChange K) p = 0) :
    aeval ((productEnd A).baseChange K) p = 0 := by
  have := hA.finite_limit
  obtain ⟨c, hc⟩ := hA.exists_isAdicUpTo
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := O) (M := (limit A.a : ModuleCat O))
  refine TensorProduct.AlgebraTensorModule.curry_injective
    (LinearMap.ext_ring (LinearMap.ext fun x ↦ ?_))
  choose y hy using fun m : ULift.{1} ℕ ↦ ((hc m.down).1 (x m)).2
  choose b hb using fun m ↦ (Submodule.mem_span_range_iff_exists_fun O).1
    (hg.ge (Submodule.mem_top (x := y m)))
  -- the families of multiples of the elements of the limit
  let ψ (i : Fin r) : (limit A.a : ModuleCat O) →ₗ[O] ∀ m : ULift.{1} ℕ, A.a.obj (op m.down) :=
    LinearMap.pi fun m ↦ b m i • (limit.π A.a (op m.down)).hom
  have hψ (i : Fin r) : ψ i ∘ₗ limitEnd A = productEnd A ∘ₗ ψ i :=
    LinearMap.ext fun y ↦ funext fun m ↦ (congrArg (b m i • ·)
      congr($(limMap_π A.str (op m.down)) y)).trans (map_smul (A.str.app _).hom _ _).symm
  have hx : a ^ c • x = ∑ i, ψ i (g i) := funext fun m ↦ by
    rw [Finset.sum_apply]
    refine (hy m).symm.trans ?_
    rw [← hb m, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have key : aeval ((productEnd A).baseChange K) p ((1 : K) ⊗ₜ (a ^ c • x)) = 0 := by
    rw [hx, tmul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h₁ := comp_aeval_eq (f := (limitEnd A).baseChange K) (g := (productEnd A).baseChange K)
      (h := (ψ i).baseChange K)
      (by rw [← LinearMap.baseChange_comp, hψ, LinearMap.baseChange_comp]) p
    exact (congr($h₁ (1 ⊗ₜ g i))).symm.trans (by rw [hp]; simp)
  rw [tmul_smul, ← algebraMap_smul K, map_smul] at key
  exact (smul_eq_zero.1 key).resolve_left (by simpa using fun h ↦ absurd h ha)

theorem isKilledBy_productRep {a : O}
    (ha : algebraMap O K a ≠ 0) (hA : IsNearlyAdic a A.a) {U : Set K}
    (h : ∀ α, withEigenvalue α ((mapEndomorphism lim).obj A) → α ∈ U) :
    IsKilledBy U ((productRep O ⋙ extendRep O K _).obj A) := by
  have := hA.finite_limit
  let f := (limitEnd A).baseChange K
  refine ⟨minpoly K f, minpoly.ne_zero (Algebra.IsIntegral.isIntegral f), fun α hα ↦ h α ?_, ?_⟩
  · exact Module.End.hasEigenvalue_of_isRoot (f := f) hα
  · exact (congrArg (fun F : Module.End O _ ↦ aeval (F.baseChange K) (minpoly K f))
      productRep_ρ.1).trans (aeval_productEnd_eq_zero ha hA (minpoly.aeval K f))

end WebsterWilliamson
